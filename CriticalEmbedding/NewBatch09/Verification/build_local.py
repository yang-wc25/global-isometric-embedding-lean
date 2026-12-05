#!/usr/bin/env python3
"""Serial Lean compilation with read-only dependency caches and local outputs.

This runner does not replace the required Lake build. It compiles the requested
modules and missing import closure with the pinned Lean binary, recording real
exit codes and complete compiler output. External source roots stay read-only.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def uncomment(text: str) -> str:
    out: list[str] = []
    i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == '\n':
                out.append('\n')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('modules', nargs='+')
    parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument('--toolchain', type=Path, default=Path('/workspace/scratch/f5a7ae6d542e/toolchain/lean-4.35.0-linux'))
    parser.add_argument('--strict', action='store_true')
    parser.add_argument('--force-targets', action='store_true')
    parser.add_argument('--plan', action='store_true')
    parser.add_argument('--tag', default='local')
    parser.add_argument('--build-lock', type=Path,
                        default=Path('/workspace/shared/critical-lean-build.lock'))
    args = parser.parse_args()
    repo = args.repo.resolve()
    out = repo / '.lake/build/lib/lean'
    logdir = repo / 'CriticalEmbedding/NewBatch09/Logs' / args.tag
    logdir.mkdir(parents=True, exist_ok=True)
    packages = repo / '.lake/packages'
    cache_roots = [out] + [p / '.lake/build/lib/lean' for p in packages.iterdir() if p.is_dir()]
    cache_roots.append(args.toolchain / 'lib/lean')
    source_roots = [repo] + [p for p in packages.iterdir() if p.is_dir()]
    source_roots.extend((packages / 'globalEmbedding/src').iterdir())
    source_roots.append(packages / 'globalEmbedding/src')
    env = dict(os.environ)
    env['PATH'] = str(args.toolchain / 'bin') + ':' + env.get('PATH', '')
    env['LEAN_PATH'] = ':'.join(map(str, cache_roots))
    records: list[dict] = []
    done: dict[str, Path] = {}
    active: set[str] = set()
    planned: list[str] = []

    def link_cache() -> None:
        # Lean resolves a top-level namespace at one search-path root. A partial
        # local Mathlib directory would shadow the shared Mathlib cache. Merge
        # read-only artifacts as file symlinks instead; never replace local work.
        for cache in cache_roots[1:-1]:
            if not cache.is_dir():
                continue
            for artifact in cache.rglob('*'):
                if not artifact.is_file():
                    continue
                destination = out / artifact.relative_to(cache)
                if destination.exists() or destination.is_symlink():
                    continue
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.symlink_to(artifact.resolve())

    link_cache()

    def path_for(root: Path, name: str, extension: str) -> Path:
        return root / (name.replace('.', '/') + extension)

    def visit(name: str, target: bool = False) -> Path:
        if name in done:
            return done[name]
        if name in active:
            raise RuntimeError('Import cycle: ' + name)
        output = path_for(out, name, '.olean')
        for cache in cache_roots[1:]:
            candidate = path_for(cache, name, '.olean')
            if candidate.is_file() and not target:
                done[name] = candidate
                return candidate
        source = root = None
        for candidate_root in source_roots:
            candidate = path_for(candidate_root, name, '.lean')
            if candidate.is_file():
                source, root = candidate, candidate_root
                break
        if source is None:
            raise FileNotFoundError('No pinned source or cached object for ' + name)
        active.add(name)
        imports: list[str] = []
        for line in uncomment(source.read_text()).splitlines():
            match = re.match(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(.*)$', line)
            if match:
                imports.extend(match.group(1).split())
        dependency_paths = [visit(dep) for dep in imports]
        stamp = output.with_suffix('.b09.json')
        current_hash = sha256(source)
        reusable = output.is_file() and stamp.is_file() and not (target and args.force_targets)
        if reusable:
            info = json.loads(stamp.read_text())
            reusable = info.get('source_sha256') == current_hash
            reusable = reusable and all(not p.exists() or p.stat().st_mtime <= output.stat().st_mtime for p in dependency_paths)
        if not reusable:
            planned.append(name)
            if not args.plan:
                link_cache()
                output.parent.mkdir(parents=True, exist_ok=True)
                # Even an explicitly requested cached target is compiled into
                # this window: Lean must never follow an output link and write
                # through to a shared cache artifact.
                for suffix in ('.olean', '.ilean', '.olean.private', '.olean.server'):
                    artifact = output.with_suffix(suffix)
                    if artifact.is_symlink():
                        artifact.unlink()
                command = [str(args.toolchain / 'bin/lean'), '-j', '1', '--root=' + str(root)]
                if target and args.strict:
                    command.append('-DwarningAsError=true')
                command += ['-o', str(output), '-i', str(output.with_suffix('.ilean')), str(source)]
                log = logdir / (name.replace('.', '_') + '.log')
                queued = time.time()
                args.build_lock.parent.mkdir(parents=True, exist_ok=True)
                # Cooperate with the other windows without changing their jobs.
                # Only the actual compiler process holds this shared lock.
                with args.build_lock.open('a') as lock:
                    fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
                    started = time.time()
                    with log.open('w') as stream:
                        result = subprocess.run(command, cwd=repo, env=env, stdout=stream,
                                                stderr=subprocess.STDOUT)
                    finished = time.time()
                record = dict(module=name, command=command, source=str(source), source_sha256=current_hash,
                              imports=imports, output=str(output), queued_unix=queued,
                              build_lock=str(args.build_lock), started_unix=started, finished_unix=finished,
                              exit_code=result.returncode, log=str(log.relative_to(repo)), log_sha256=sha256(log))
                records.append(record)
                (logdir / 'receipts.json').write_text(json.dumps(records, indent=2) + '\n')
                print(f'{name}: exit {result.returncode}, {record["finished_unix"] - started:.1f}s', flush=True)
                if result.returncode:
                    print(log.read_text()[-18000:], flush=True)
                    raise RuntimeError('Lean compilation failed: ' + name)
                if sha256(source) != current_hash:
                    raise RuntimeError('Source changed during compilation: ' + name)
                stamp.write_text(json.dumps(record, indent=2) + '\n')
        active.remove(name)
        done[name] = output
        return output

    try:
        for module in args.modules:
            visit(module.removesuffix('.lean').replace('/', '.'), target=True)
    except Exception as error:
        print(type(error).__name__ + ': ' + str(error), flush=True)
        return 1
    if args.plan:
        print(json.dumps({'missing_count': len(planned), 'modules': planned}, indent=2))
    else:
        print(json.dumps({'compiled': len(records), 'exit_code': 0, 'receipt': str(logdir / 'receipts.json')}))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
