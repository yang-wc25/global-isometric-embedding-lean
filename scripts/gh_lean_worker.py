#!/usr/bin/env python3
"""GitHub Actions Lean 4.35.0 Native Build Worker for queue #778 and final acceptance #217.

Produces the exact same receipt schema (`colab.lean.build.receipt.v3`),
`colab-builds` branch commits (`runs/<run_id>/receipt.json` & `build.log`),
and Issue #217 comment format as the Colab High-RAM pool, while running on
elastic parallel GitHub Actions runners using `GITHUB_TOKEN`.
"""

import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from pathlib import Path

from lean_targets import lake_target, lean_name

REPO_SLUG = os.environ.get("GITHUB_REPOSITORY", "yang-wc25/global-isometric-embedding-lean")
BUILD_BRANCH = "colab-builds"
ISSUE_NUM = int(os.environ.get("BUILD_ISSUE", "778"))
ACCEPTANCE_ISSUE = 217

TOP_LEVEL_GUARDED_TARGETS = {
    "CriticalEmbedding",
    "CriticalEmbedding.Coefficients.NativeSmoothedShapeElection",
    "CriticalEmbedding.Endpoint.AbsoluteEndpointThreshold",
}
MAX_TARGETS_PER_BUILD = 2
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FINAL_TARGET = "CriticalEmbedding.PrescribedMetricTarget"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
DECL_NAME = re.compile(r"[\w']+(?:\.[\w']+)*")
AXIOM_LIST = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")


def final_query(decl: str) -> str:
    """Inspect the actual kernel declaration, without unfolding the target."""
    return """open Lean in
run_cmd do
  let .thmInfo proof ← getConstInfo `DECL
    | throwError "expected a theorem"
  let [u] := proof.levelParams
    | throwError "expected one arbitrary manifold universe"
  unless proof.type == mkConst `CriticalEmbedding.PrescribedMetricTarget [.param u] do
    throwError "expected an unconditional proof of PrescribedMetricTarget"
  let axs ← collectAxioms proof.name
  unless axs.size == 3 && [`propext, `Classical.choice, `Quot.sound].all axs.contains do
    throwError "unexpected axioms: {axs}"
  logInfo "verified unconditional PrescribedMetricTarget"
""".replace("DECL", decl)


def verify_output(steps, queried, final=False):
    """Lean can exit zero for sorry. Inspect multiline reports and the separate query."""
    for step in steps:
        out = step["output"]
        if "sorryAx" in out or "uses 'sorry'" in out or "uses `sorry`" in out:
            return "Lean reported a placeholder proof"
        rows = AXIOM_LIST.findall(out)
        if len(rows) != out.count("depends on axioms:"):
            return "Incomplete axiom report"
        for row in set(rows):
            # pp.universes prints the universe parameter on polymorphic axioms.
            extra = {a.strip() for a in row.split(",")} - STANDARD_AXIOMS - {
                "Classical.choice.{u}", "Quot.sound.{u}"}
            if extra:
                return f"Nonstandard axioms: {sorted(extra)}"
    if final:
        if (len(steps) != 2 or steps[0].get("cmd") != "lake build CriticalEmbedding"
                or steps[1].get("cmd") != "lake env lean /tmp/gh_axiom_query.lean"
                or "Build completed successfully" not in steps[0]["output"] or len(queried) != 1):
            return "Incomplete final build or query"
    if queried:
        output = steps[-1]["output"]
        for decl in queried:
            if (f"'{decl}' depends on axioms:" not in output and
                    f"'{decl}' does not depend on any axioms" not in output):
                return f"Missing #print axioms output for {decl}"
        if final and "verified unconditional PrescribedMetricTarget" not in output:
            return "Missing kernel declaration check"
    return None


def scan_source(label, text):
    """Ignore docstrings, nested block comments and strings, preserving line numbers."""
    depth = 0
    string = False
    for idx, line in enumerate(text.splitlines(), 1):
        parts = []
        pos = 0
        while pos < len(line):
            if depth:
                token = re.search(r"/-|-/", line[pos:])
                if not token:
                    break
                depth += 1 if token[0] == "/-" else -1
                pos += token.end()
            elif string:
                token = re.search(r'\\.|"', line[pos:])
                if not token:
                    break
                string = token[0] != '"'
                pos += token.end()
            else:
                token = re.search(r'/-|--|"', line[pos:])
                if not token:
                    parts.append(line[pos:])
                    break
                parts.append(line[pos:pos+token.start()])
                if token[0] == "--":
                    break
                string = token[0] == '"'
                depth = int(not string)
                pos += token.end()
        code = re.sub(r"#print\s+axioms\b", "", " ".join(parts))
        if re.search(r"\b(sorry|admit|axioms?)\b", code):
            yield f"{label}:{idx}: {line.strip()[:120]}"


def load_config(repo: Path) -> dict:
    cfg = {
        "auto_shard": False,
        "max_target_lines": 2500,
        "shard_div": 3,
        "shard_remainders": [1, 2],
    }
    cfg_path = repo / "scripts" / "gh_worker_config.json"
    if cfg_path.exists():
        try:
            loaded = json.loads(cfg_path.read_text(encoding="utf-8"))
            if isinstance(loaded, dict):
                cfg.update(loaded)
        except Exception as e:
            print(f"[gh-worker] Warning: failed to parse {cfg_path}: {e}", file=sys.stderr)
    # Optional explicit env overrides
    if "GH_AUTO_SHARD" in os.environ and os.environ["GH_AUTO_SHARD"] != "":
        cfg["auto_shard"] = os.environ["GH_AUTO_SHARD"].lower() in ("1", "true", "yes")
    if "GH_MAX_TARGET_LINES" in os.environ and os.environ["GH_MAX_TARGET_LINES"] != "":
        cfg["max_target_lines"] = int(os.environ["GH_MAX_TARGET_LINES"])
    if "GH_SHARD_DIV" in os.environ and os.environ["GH_SHARD_DIV"] != "":
        cfg["shard_div"] = int(os.environ["GH_SHARD_DIV"])
    return cfg


def run_cmd(cmd, cwd=None, timeout=900, check=True, input_bytes=None, env=None):
    p = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        input=input_bytes,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=timeout,
    )
    out = p.stdout.decode("utf-8", errors="replace")
    err = p.stderr.decode("utf-8", errors="replace")
    if check and p.returncode != 0:
        raise RuntimeError(f"Command failed ({p.returncode}): {cmd}\nSTDOUT:\n{out[-1200:]}\nSTDERR:\n{err[-1200:]}")
    return p.returncode, out, err


def sh_budget(cmd, cwd: Path, deadline: float, timeout: int = 1800):
    t0 = time.time()
    eff = max(30, min(timeout, int(deadline - t0) - 60))
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + env.get("PATH", "")
    p = subprocess.Popen(
        ["bash", "-lc", cmd],
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        start_new_session=True,
    )
    try:
        out, _ = p.communicate(timeout=eff)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except Exception:
            pass
        try:
            out, _ = p.communicate(timeout=30)
        except Exception:
            out = ""
        out = (out or "") + f"\n[gh-worker] TIMEOUT after {eff}s; process group killed.\n"
        rc = 124
    return {
        "cmd": cmd,
        "exit_code": rc,
        "duration_sec": round(time.time() - t0, 2),
        "output": out or "",
    }


def blob_sha(data: bytes) -> str:
    return hashlib.sha1(f"blob {len(data)}\0".encode("ascii") + data).hexdigest()


def gh_api(method: str, path: str, body=None, token: str | None = None):
    tok = token or os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    if not tok:
        raise RuntimeError("Missing GITHUB_TOKEN / GH_TOKEN")
    url = f"https://api.github.com{path}"
    data = json.dumps(body).encode("utf-8") if body is not None else None
    req = urllib.request.Request(url, data=data, method=method)
    req.add_header("Authorization", f"Bearer {tok}")
    req.add_header("Accept", "application/vnd.github+json")
    if data is not None:
        req.add_header("Content-Type", "application/json")
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, timeout=60) as resp:
                raw = resp.read().decode("utf-8")
                return json.loads(raw) if raw else {}
        except urllib.error.HTTPError as e:
            err_body = e.read().decode("utf-8", errors="replace")
            if e.code >= 500 and attempt < 3:
                time.sleep(2 * (attempt + 1))
                continue
            raise RuntimeError(f"GitHub API {method} {path} -> {e.code}: {err_body[:500]}")
        except Exception:
            if attempt < 3:
                time.sleep(2 * (attempt + 1))
                continue
            raise


def find_release_by_tag_or_name(tag: str):
    rels = gh_api("GET", f"/repos/{REPO_SLUG}/releases?per_page=30")
    for r in rels:
        if r.get("tag_name") == tag or r.get("name") == tag:
            return r
    return None


def cache_asset(assets, name):
    """An interrupted rotation can leave the canonical name temporarily absent."""
    usable = [a for a in assets if a.get("state") == "uploaded" and a.get("size", 0) > 0]
    exact = next((a for a in usable if a["name"] == name), None)
    return exact or max((a for a in usable if re.fullmatch(
        re.escape(name) + r"\.previous-\d+", a["name"])), key=lambda a: a["id"], default=None)


def rotate_cache(assets, name, uploaded, expected_name, size):
    """Keep the previous good asset downloadable even if promotion fails."""
    if (uploaded.get("name") != expected_name or uploaded.get("state") != "uploaded"
            or uploaded.get("size") != size or size <= 0 or type(uploaded.get("id")) is not int):
        raise RuntimeError("Staged cache was not completely uploaded")
    base = f"/repos/{REPO_SLUG}/releases/assets/"
    old = cache_asset(assets, name)
    moved = old and old["name"] == name
    if moved:
        gh_api("PATCH", base + str(old["id"]), {"name": f"{name}.previous-{old['id']}"})
    try:
        promoted = gh_api("PATCH", base + str(uploaded["id"]), {"name": name})
        if (promoted.get("id") != uploaded["id"] or promoted.get("name") != name
                or promoted.get("state") != "uploaded" or promoted.get("size") != size):
            raise RuntimeError("Failed to confirm the new cache")
    except Exception:
        if moved:
            gh_api("PATCH", base + str(old["id"]), {"name": name})
        raise
    for a in assets:
        if old and a["id"] != old["id"] and a["name"] == f"{name}.previous-{a['id']}":
            gh_api("DELETE", base + str(a["id"]))


def cmd_download_release(args):
    tok = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    rel = find_release_by_tag_or_name(args.tag)
    if not rel:
        raise RuntimeError(f"Release '{args.tag}' not found in {REPO_SLUG}")
    asset = cache_asset(rel.get("assets", []), args.asset)
    if not asset:
        raise RuntimeError(f"Asset '{args.asset}' not found in release '{args.tag}'")
    aid = asset["id"]
    url = f"https://api.github.com/repos/{REPO_SLUG}/releases/assets/{aid}"
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.time()
    run_cmd([
        "curl", "-fSL", "--retry", "3", "--retry-delay", "2",
        "-H", "@-",
        "-H", "Accept: application/octet-stream",
        url, "-o", str(out_p),
    ], timeout=600, input_bytes=f"Authorization: Bearer {tok}\n".encode())
    if out_p.stat().st_size != asset["size"]:
        raise RuntimeError("Incomplete cache download")
    mb = out_p.stat().st_size / 1024 / 1024
    print(f"[gh-worker] Downloaded {args.asset} ({mb:.1f} MB) in {time.time()-t0:.1f}s -> {out_p}", flush=True)


def cmd_upload_release(args):
    tok = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    src_p = Path(args.file)
    if not src_p.is_file() or not src_p.stat().st_size:
        raise RuntimeError(f"Empty or missing upload: {src_p}")
    rel = find_release_by_tag_or_name(args.tag)
    if not rel:
        rel = gh_api("POST", f"/repos/{REPO_SLUG}/releases", {
            "tag_name": args.tag,
            "name": args.tag,
            "body": "Internal unified .lake/build .olean cache relay (draft, auto-updated).",
            "draft": True,
            "prerelease": True,
        })
    release_id = rel["id"]
    if not rel.get("draft"):
        raise RuntimeError("Cache rotation requires a draft release")
    staged = args.asset + ".pending-" + uuid.uuid4().hex
    url = f"https://uploads.github.com/repos/{REPO_SLUG}/releases/{release_id}/assets?" + urllib.parse.urlencode({"name": staged})
    t0 = time.time()
    _, response, _ = run_cmd([
        "curl", "-fSL", "--retry", "3", "--retry-delay", "2",
        "-X", "POST",
        "-H", "@-",
        "-H", "Content-Type: application/octet-stream",
        "-T", str(src_p),
        url,
    ], timeout=900, input_bytes=f"Authorization: Bearer {tok}\n".encode())
    rotate_cache(rel.get("assets", []), args.asset, json.loads(response), staged, src_p.stat().st_size)
    mb = src_p.stat().st_size / 1024 / 1024
    print(f"[gh-worker] Uploaded {args.asset} ({mb:.1f} MB) in {time.time()-t0:.1f}s to release {release_id}", flush=True)


def cmd_prune_caches(args):
    prefix = args.prefix
    keep = int(args.keep)
    data = gh_api("GET", f"/repos/{REPO_SLUG}/actions/caches?per_page=100&sort=created_at&direction=desc")
    matches = [c for c in data.get("actions_caches", []) if (c.get("key") or "").startswith(prefix)]
    to_del = matches[keep:]
    print(f"[gh-worker] Cache prune prefix='{prefix}': total={len(matches)}, keep={keep}, delete={len(to_del)}", flush=True)
    for c in to_del:
        try:
            gh_api("DELETE", f"/repos/{REPO_SLUG}/actions/caches/{c['id']}")
            print(f"  deleted cache id={c['id']} key={c.get('key')} size={c.get('size_in_bytes')}", flush=True)
        except Exception as e:
            print(f"  warn: failed deleting cache id={c['id']}: {e}", flush=True)


def parse_build_request(body: str) -> dict | None:
    if not body:
        return None
    if "Colab Lean 4.35.0 Native Build Receipt" in body or "GitHub Actions Lean 4.35.0 Native Build Receipt" in body:
        return None
    is_gh_cmd = "/gh-build" in body
    is_colab_cmd = "/colab-build" in body
    if not is_gh_cmd and not is_colab_cmd:
        return None

    req = {
        "ref": "origin/main",
        "targets": [],
        "files": [],
        "overlays": [],
        "axioms": [],
        "allow_top": False,
        "runner": "github" if is_gh_cmd else "auto",
    }
    for line in body.splitlines():
        s = line.strip()
        if s.startswith("```"):
            continue
        for prefix in ("/gh-build", "/colab-build"):
            if s.startswith(prefix):
                rest = s[len(prefix):].strip()
                s = rest if rest else ""
                break
        if not s:
            continue
        m = re.match(r"^(ref|commit|sha)\s*:\s*(.+)$", s, re.I)
        if m:
            req["ref"] = m.group(2).strip().strip("`")
            continue
        m = re.match(r"^(targets?|modules?)\s*:\s*(.+)$", s, re.I)
        if m:
            raw_vals = re.split(r"[\s,]+", m.group(2).strip())
            req["targets"].extend(v.strip("`,;") for v in raw_vals if v.strip("`,;"))
            continue
        m = re.match(r"^(files?)\s*:\s*(.+)$", s, re.I)
        if m:
            raw_vals = re.split(r"[\s,]+", m.group(2).strip())
            req["files"].extend(v.strip("`,;") for v in raw_vals if v.strip("`,;"))
            continue
        m = re.match(r"^(overlay)\s*:\s*(.+?)\s*->\s*(.+)$", s, re.I)
        if m:
            req["overlays"].append({"src": m.group(2).strip().strip("`"), "dst": m.group(3).strip().strip("`")})
            continue
        m = re.match(r"^(axioms?|check)\s*:\s*(.+)$", s, re.I)
        if m:
            raw_vals = re.split(r"[\s,]+", m.group(2).strip())
            req["axioms"].extend(v.strip("`,;") for v in raw_vals if v.strip("`,;"))
            continue
        m = re.match(r"^(allow[-_]?top|gate)\s*:\s*(true|yes|final|1)$", s, re.I)
        if m:
            req["allow_top"] = True
            continue
        m = re.match(r"^(runner|backend)\s*:\s*(github|gh|actions|colab)$", s, re.I)
        if m:
            val = m.group(2).lower()
            req["runner"] = "colab" if val == "colab" else "github"
            continue
    if not req["targets"] and not req["files"] and not req["overlays"]:
        req["targets"] = ["CriticalEmbedding.Foundations.Target"]
    return req


def check_build_policy(req: dict) -> str | None:
    targets = req.get("targets") or []
    axioms = req.get("axioms") or []
    if any(not DECL_NAME.fullmatch(d) for d in axioms):
        return "Invalid declaration name in axioms request"
    if "CriticalEmbedding" in targets and req.get("allow_top"):
        if targets != ["CriticalEmbedding"] or req.get("files") or req.get("overlays"):
            return "Final library build requires a single unmodified CriticalEmbedding target"
        if len(axioms) != 1 or axioms[0] == FINAL_TARGET:
            return "Supply the single unconditional theorem proving PrescribedMetricTarget"
    norm = [t.lstrip("+").split(":", 1)[0] for t in targets]
    if not req.get("allow_top"):
        hit_top = [t for t, nt in zip(targets, norm) if nt in TOP_LEVEL_GUARDED_TARGETS]
        if hit_top:
            return (
                f"禁止修错阶段空打顶层全量门（命中 `{', '.join(hit_top)}`）。"
                "请先用单模块目标逐个拿齐直接上游 PASS；仅当所有前置均已单点 PASS、准备最终合拢验收时，"
                "再加一行 `allow-top: true` 提交。"
            )
    if len(targets) > MAX_TARGETS_PER_BUILD:
        return (
            f"单次请求包含 {len(targets)} 个目标，超过上限 {MAX_TARGETS_PER_BUILD} 个。"
            "修错阶段请一律单点爆破（推荐 1 个、极强耦合最多 2 个叶子/前沿模块），拆单重提。"
        )
    return None


def resolve_commit(repo: Path, ref: str) -> str:
    ref = (ref or "origin/main").strip()
    if ref in ("main", "origin/main", "HEAD"):
        run_cmd(["git", "fetch", "--depth=1", "origin", "main"], cwd=repo, timeout=120)
        _, sha, _ = run_cmd(["git", "rev-parse", "FETCH_HEAD"], cwd=repo, timeout=30)
        return sha.strip()
    rc, _, _ = run_cmd(["git", "cat-file", "-e", f"{ref}^{{commit}}"], cwd=repo, check=False, timeout=30)
    if rc != 0:
        run_cmd(["git", "fetch", "--depth=1", "origin", ref], cwd=repo, check=False, timeout=120)
        rc, _, _ = run_cmd(["git", "cat-file", "-e", f"{ref}^{{commit}}"], cwd=repo, check=False, timeout=30)
    if rc != 0:
        run_cmd(
            ["git", "fetch", "origin", "+refs/heads/*:refs/remotes/origin/*", "+refs/pull/*/head:refs/remotes/origin/pr/*"],
            cwd=repo,
            check=False,
            timeout=180,
        )
    _, sha, _ = run_cmd(["git", "rev-parse", f"{ref}^{{commit}}"], cwd=repo, timeout=30)
    return sha.strip()


def max_target_lines(repo: Path, commit_sha: str, req: dict) -> int:
    paths = []
    for t in req.get("targets") or []:
        mod = t.lstrip("+").split(":", 1)[0]
        paths.append(mod.replace(".", "/") + ".lean")
    for f in req.get("files") or []:
        paths.append(f.strip().lstrip("./"))
    for ov in req.get("overlays") or []:
        paths.append(ov["src"].strip().lstrip("./"))
    mx = 0
    for rel in paths:
        rc, out, _ = run_cmd(["git", "show", f"{commit_sha}:{rel}"], cwd=repo, check=False, timeout=30)
        if rc == 0:
            mx = max(mx, out.count("\n") + 1)
    return mx


def should_run_on_github(req: dict, comment_id: int, max_lines: int, cfg: dict) -> tuple[bool, str]:
    runner = req.get("runner", "auto")
    if runner == "github":
        return True, "explicit runner=github or /gh-build"
    if runner == "colab":
        return False, "explicit runner=colab"
    if not cfg.get("auto_shard", False):
        return False, "auto_shard=false (waiting for explicit /gh-build or runner: github)"
    if req.get("allow_top"):
        return False, "allow-top reserved for Colab High-RAM"
    max_gh_lines = int(cfg.get("max_target_lines", 2500))
    if max_lines > max_gh_lines:
        return False, f"target lines={max_lines} > {max_gh_lines} (reserved for Colab High-RAM 50GB)"
    div = int(cfg.get("shard_div", 3))
    rems = set(int(x) for x in cfg.get("shard_remainders", [1, 2]))
    if comment_id > 0 and div > 1:
        if (comment_id % div) not in rems:
            return False, f"deterministic shard cid%{div}={comment_id % div} not in {sorted(rems)} (reserved for Colab pool)"
    return True, f"auto-sharded to GitHub Actions (lines={max_lines} <= {max_gh_lines}, cid%{div}={comment_id % div if div > 0 else 0})"


def checkout_source_preserving_lake(repo: Path, commit_sha: str, extra_paths: list[str] | None = None):
    """Update tracked Lean source files to commit_sha without wiping .lake/build or scripts/!"""
    rc, _, _ = run_cmd(["git", "cat-file", "-e", f"{commit_sha}^{{commit}}"], cwd=repo, check=False, timeout=30)
    if rc != 0:
        raise RuntimeError(f"Commit {commit_sha} not available in git object db")
    _, files_out, _ = run_cmd(["git", "ls-tree", "-rz", "--name-only", commit_sha], cwd=repo, timeout=60)
    tracked = set(files_out.split("\0")) - {""}
    extras = {p.strip().lstrip("./") for p in (extra_paths or []) if p and ".." not in p}
    wanted = [
        f for f in sorted(tracked)
        if f in {"lean-toolchain", "lakefile.lean", "lake-manifest.json", "CriticalEmbedding.lean"}
        or (f.startswith("CriticalEmbedding/") and f.endswith(".lean"))
        or (f.startswith("CriticalEmbedding/NewBatch07/Sublevel/Verification/")
            and f.endswith("/declarations.json"))
        or f in extras
    ]
    p = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        cwd=str(repo),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    assert p.stdin and p.stdout
    queries = "".join(f"{commit_sha}:{f}\n" for f in wanted).encode("utf-8")

    def _writer():
        try:
            p.stdin.write(queries)
            p.stdin.close()
        except Exception:
            pass

    wt = threading.Thread(target=_writer, daemon=True)
    wt.start()

    written = 0
    removed = 0
    root_keep = {"lean-toolchain", "lakefile.lean", "lake-manifest.json", "CriticalEmbedding.lean"}
    root_prov = {}
    wanted_set = set(wanted)
    for f in wanted:
        header = p.stdout.readline().decode("utf-8", errors="replace").strip()
        parts = header.split()
        if len(parts) != 3 or parts[1] != "blob":
            raise RuntimeError(f"Missing source blob for {f}")
        sz = int(parts[2])
        data = p.stdout.read(sz)
        if len(data) != sz or p.stdout.read(1) != b"\n" or blob_sha(data) != parts[0]:
            raise RuntimeError(f"Incomplete source sync for {f}")
        if f in root_keep:
            root_prov[f] = {"bytes": len(data), "git_blob_sha": blob_sha(data)}
        dest = repo / f
        if dest.exists() and dest.read_bytes() == data:
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        written += 1
    wt.join(timeout=60)
    if p.wait(timeout=60) != 0:
        raise RuntimeError("git cat-file failed during source sync")

    ce_dir = repo / "CriticalEmbedding"
    if ce_dir.exists():
        manifests = ce_dir / "NewBatch07/Sublevel/Verification"
        for existing in [*ce_dir.rglob("*.lean"), *manifests.rglob("declarations.json")]:
            rel = existing.relative_to(repo).as_posix()
            if rel not in wanted_set:
                existing.unlink()
                removed += 1
    return written, removed, root_prov


def publish_receipt_plumbing(repo: Path, run_id: str, receipt: dict) -> str:
    full_log = receipt.get("full_log", "").encode("utf-8")
    receipt_meta = {k: v for k, v in receipt.items() if k != "full_log"}
    meta_bytes = json.dumps(receipt_meta, indent=2).encode("utf-8")
    status = "PASS" if receipt["overall_ok"] else "FAIL"
    msg = f"gh-actions-build({status}): {run_id} @ {receipt['commit_sha'][:10]}"

    for attempt in range(8):
        rc_f, _, err_f = run_cmd(["git", "fetch", "--depth=1", "origin", BUILD_BRANCH], cwd=repo, check=False, timeout=120)
        if rc_f != 0:
            if attempt == 7:
                raise RuntimeError(f"fetch {BUILD_BRANCH} failed: {err_f}")
            time.sleep(2 * (attempt + 1))
            continue
        _, parent, _ = run_cmd(["git", "rev-parse", "FETCH_HEAD"], cwd=repo, timeout=30)
        parent = parent.strip()
        _, blob_meta, _ = run_cmd(["git", "hash-object", "-w", "--stdin"], cwd=repo, input_bytes=meta_bytes, timeout=30)
        _, blob_log, _ = run_cmd(["git", "hash-object", "-w", "--stdin"], cwd=repo, input_bytes=full_log, timeout=30)
        blob_meta, blob_log = blob_meta.strip(), blob_log.strip()
        with tempfile.TemporaryDirectory() as td:
            idx = str(Path(td) / "index")
            env = dict(
                os.environ,
                GIT_INDEX_FILE=idx,
                GIT_AUTHOR_NAME="github-actions[bot]",
                GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
                GIT_COMMITTER_NAME="github-actions[bot]",
                GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
            )
            run_cmd(["git", "read-tree", parent], cwd=repo, env=env, timeout=30)
            run_cmd(["git", "update-index", "--add", "--cacheinfo", f"100644,{blob_meta},runs/{run_id}/receipt.json"], cwd=repo, env=env, timeout=30)
            run_cmd(["git", "update-index", "--add", "--cacheinfo", f"100644,{blob_log},runs/{run_id}/build.log"], cwd=repo, env=env, timeout=30)
            _, tree, _ = run_cmd(["git", "write-tree"], cwd=repo, env=env, timeout=30)
            _, commit, _ = run_cmd(["git", "commit-tree", tree.strip(), "-p", parent, "-m", msg], cwd=repo, env=env, timeout=30)
            commit = commit.strip()
            rc, _, err = run_cmd(["git", "push", "origin", f"{commit}:refs/heads/{BUILD_BRANCH}"], cwd=repo, check=False, env=env, timeout=120)
            if rc == 0:
                return f"https://github.com/{REPO_SLUG}/tree/{commit}/runs/{run_id}"
            time.sleep(1.5 * (attempt + 1))
            if attempt == 7:
                raise RuntimeError(f"Failed pushing to {BUILD_BRANCH}: {err}")
    raise RuntimeError("unreachable")


def post_issue_comment(issue_num: int, body: str):
    return gh_api("POST", f"/repos/{REPO_SLUG}/issues/{issue_num}/comments", {"body": body})


def format_issue_comment(run_id: str, receipt: dict, log_url: str, reply_to_comment_id: int) -> str:
    badge = "✅ PASS" if receipt["overall_ok"] else "❌ FAIL"
    req_line = f"- **Request comment**: `#issuecomment-{reply_to_comment_id}`" if reply_to_comment_id else "- **Trigger**: `workflow_dispatch`"
    if receipt.get("source_issue") == ACCEPTANCE_ISSUE:
        req_line = f"- **Trigger**: owner edit of #{ACCEPTANCE_ISSUE} on the exact main commit"
    lines = [
        f"### {badge} — Colab Lean 4.35.0 Native Build Receipt (`{run_id}`)",
        "",
        req_line,
        f"- **Worker**: `{receipt.get('worker_session', 'gh-actions')}` | {receipt['host']} | sync `{receipt.get('sync_stats', {})}`",
        f"- **Commit**: `{receipt['commit_sha']}`",
        f"- **Toolchain**: `{receipt['lean_version']}` / `{receipt['lake_version']}`",
        f"- **Total wall time**: `{receipt.get('total_wall_sec', '?')}s`",
        f"- **Full raw log & receipt (`colab-builds`)**: {log_url}",
        "",
        "| Command | Exit | Duration |",
        "|---|---:|---:|",
    ]
    for s in receipt.get("steps", []):
        lines.append(f"| `{s['cmd']}` | `{s['exit_code']}` | `{s['duration_sec']}s` |")

    if receipt.get("sorry_or_axiom_scan"):
        lines.append("")
        lines.append("⚠️ **`sorry` / `admit` / `axiom` matches found:**")
        for hit in receipt["sorry_or_axiom_scan"][:20]:
            lines.append(f"- `{hit}`")

    full_log = receipt.get("full_log", "").strip()
    if full_log:
        excerpt = full_log if len(full_log) <= 4000 else "...(truncated, see full build.log)...\n" + full_log[-4000:]
        lines += [
            "",
            "<details>",
            "<summary>Native Lean output</summary>",
            "",
            "```text",
            excerpt,
            "```",
            "</details>",
        ]
    return "\n".join(lines)


def _write_outputs(kv: dict):
    gh_out = os.environ.get("GITHUB_OUTPUT")
    if not gh_out:
        return
    with open(gh_out, "a", encoding="utf-8") as f:
        for k, v in kv.items():
            f.write(f"{k}={v}\n")


def final_request(event: dict) -> dict | None:
    """Only a new, single, owner-authored command in the full queue's body."""
    issue = event.get("issue") or {}
    owner = ((event.get("repository") or {}).get("owner") or {}).get("id")
    old = ((event.get("changes") or {}).get("body") or {}).get("from")
    if (event.get("action") != "edited" or issue.get("number") != ACCEPTANCE_ISSUE
            or not owner or (event.get("sender") or {}).get("id") != owner
            or not isinstance(old, str) or issue.get("pull_request")):
        return None
    def commands(body):
        return [line.split() for line in body.splitlines() if line.strip().startswith("/lean-final")]
    lines = commands(issue.get("body") or "")
    if len(lines) != 1 or lines[0] in commands(old):
        return None
    if len(lines[0]) != 3 or lines[0][0] != "/lean-final":
        raise ValueError("Use one /lean-final line with the main SHA and theorem name")
    _, sha, theorem = lines[0]
    req = dict(ref=sha, targets=["CriticalEmbedding"], files=[], overlays=[], axioms=[theorem],
               allow_top=True, runner="github")
    if not re.fullmatch(r"[0-9a-f]{40}", sha) or check_build_policy(req):
        raise ValueError("Expected the full main SHA and one unconditional theorem")
    return req


def require_current_main(repo, sha):
    current = resolve_commit(repo, "origin/main")
    _, head, _ = run_cmd(["git", "rev-parse", "HEAD"], cwd=repo, timeout=30)
    if current != sha or head.strip() != sha:
        raise RuntimeError("Final request, worker checkout and current origin/main must match")
    return current


def event_request(event, req, kind):
    if kind == "issues":
        if req != final_request(event) or req is None:
            raise ValueError("Invalid acceptance request")
    elif "CriticalEmbedding" in req["targets"]:
        raise ValueError("Request final library acceptance through the owner edit of #217")


def cmd_route(args):
    repo = Path(args.repo).resolve()
    cfg = load_config(repo)
    kind = os.environ.get("GITHUB_EVENT_NAME", "")
    ev = {}
    if kind == "issues":
        ev = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))
        req = final_request(ev)
        if not req:
            _write_outputs({"run": "false", "reason": "no new owner command"})
            return
        cid = 0
        require_current_main(repo, req["ref"])
    elif args.mode == "dispatch":
        req = {
            "ref": args.commit or "origin/main",
            "targets": [t.strip() for t in re.split(r"[\s,]+", args.targets or "") if t.strip()],
            "files": [],
            "overlays": [],
            "axioms": [a.strip() for a in re.split(r"[\s,]+", args.axioms or "") if a.strip()],
            "allow_top": str(args.allow_top).lower() in ("true", "1", "yes"),
            "runner": "github",
        }
        cid = int(args.comment_id or 0)
    else:
        ev = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))
        issue_num = (ev.get("issue") or {}).get("number", 0)
        if issue_num != ISSUE_NUM:
            print(f"SKIP: issue #{issue_num} != #{ISSUE_NUM}")
            _write_outputs({"run": "false", "reason": f"issue #{issue_num} != #{ISSUE_NUM}"})
            return
        comment = ev.get("comment") or {}
        cid = int(comment.get("id") or 0)
        body = comment.get("body") or ""
        req = parse_build_request(body)
        if not req:
            print("SKIP: not a build request")
            _write_outputs({"run": "false", "reason": "not a build request"})
            return

    event_request(ev, req, kind)
    try:
        resolved_sha = resolve_commit(repo, req["ref"])
        max_lines = max_target_lines(repo, resolved_sha, req)
    except Exception as e:
        if kind == "issues":
            raise
        if req.get("runner") == "github":
            if cid:
                post_issue_comment(ISSUE_NUM, f"### ❌ FAIL — GitHub Actions Commit Resolution Error (`#issuecomment-{cid}`)\n\nCould not resolve ref `{req['ref']}`:\n```\n{str(e)[:800]}\n```")
            print(f"ERROR resolving ref for explicit github build: {e}")
        else:
            print(f"SKIP auto-shard due to ref resolution error (falling back to Colab): {e}")
        _write_outputs({"run": "false", "reason": f"ref resolve error: {e}"})
        return

    ok, reason = should_run_on_github(req, cid, max_lines, cfg)
    policy_err = check_build_policy(req)
    if ok and policy_err:
        if cid:
            post_issue_comment(ISSUE_NUM, f"### ⛔ REJECTED (Build Policy) — `#issuecomment-{cid}`\n\n{policy_err}")
        _write_outputs({"run": "false", "reason": "invalid build request"})
        raise SystemExit(policy_err)
    print(f"ROUTE cid={cid} sha={resolved_sha[:10]} targets={req['targets']} max_lines={max_lines} cfg={cfg} -> run={ok} ({reason})")
    spec = {
        "comment_id": cid,
        "commit_sha": resolved_sha,
        "req": req,
        "max_lines": max_lines,
        "reason": reason,
    }
    Path(args.spec_out).write_text(json.dumps(spec, indent=2), encoding="utf-8")
    _write_outputs({
        "run": "true" if ok else "false",
        "reason": reason,
        "commit_sha": resolved_sha,
        "comment_id": str(cid),
    })


def lake_build_timeout(kind, req, extended=False):
    """Time limit in seconds for Lake, independent of the axiom and acceptance gates."""
    if kind == "issues":
        return 11100
    if kind == "workflow_dispatch" and extended:
        targets = req.get("targets") or []
        if (len(targets) != 1 or req.get("files") or req.get("overlays")
                or not re.fullmatch(r"\+?CriticalEmbedding(?:\.[\w-]+)+", targets[0])):
            raise ValueError("Extended builds require exactly one CriticalEmbedding submodule")
        return 9000
    return 2400


def cmd_build(args):
    t0 = time.time()
    repo = Path(args.repo).resolve()
    spec = json.loads(Path(args.spec).read_text(encoding="utf-8"))
    cid = int(spec.get("comment_id") or 0)
    commit_sha = spec["commit_sha"]
    req = spec["req"]
    gh_run_id = os.environ.get("GITHUB_RUN_ID", "local")
    run_id = time.strftime("%Y%m%d-%H%M%S", time.gmtime()) + (f"-c{cid}" if cid else f"-gh{gh_run_id}")
    deadline = t0 + int(os.environ.get("GH_BUDGET_SEC", "2700"))
    kind = os.environ.get("GITHUB_EVENT_NAME", "")
    ev = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8")) if kind == "issues" else {}
    event_request(ev, req, kind)
    final = kind == "issues"
    if final:
        if cid or req["ref"] != commit_sha:
            raise ValueError("Final build spec differs from the original #217 request")
        require_current_main(repo, commit_sha)

    policy_err = check_build_policy(req)
    if policy_err:
        if cid:
            post_issue_comment(ISSUE_NUM, f"### ⛔ REJECTED (Build Policy) — `#issuecomment-{cid}`\n\n{policy_err}")
        raise SystemExit(f"REJECTED by policy: {policy_err}")

    lake_timeout = lake_build_timeout(kind, req, os.environ.get("GH_EXTENDED_BUILD") == "true")
    extra_paths = list(req.get("files") or []) + [ov["src"] for ov in (req.get("overlays") or [])]
    written, removed, root_prov = checkout_source_preserving_lake(repo, commit_sha, extra_paths=extra_paths)
    print(f"[gh-worker] Source synced to {commit_sha[:10]} in {repo} (written={written}, removed={removed})", flush=True)

    lean_ver = sh_budget("lean --version", repo, deadline, timeout=30)["output"].strip()
    lake_ver = sh_budget("lake --version", repo, deadline, timeout=30)["output"].strip()
    host_info = sh_budget("echo \"cpus=$(nproc) ram=$(free -h | awk '/Mem:/{print $2}')\"", repo, deadline, timeout=30)["output"].strip()

    steps = []
    overall_ok = True
    compiled_inputs = {}
    temp_backups = []
    temp_created = []

    try:
        for ov in req.get("overlays") or []:
            src_rel = ov["src"].strip().lstrip("./")
            dst_rel = ov["dst"].strip().lstrip("./")
            if ".." in src_rel or ".." in dst_rel:
                steps.append({"cmd": f"overlay {src_rel} -> {dst_rel}", "exit_code": 2, "duration_sec": 0.0, "output": "Unsafe path rejected"})
                overall_ok = False
                continue
            src_p, dst_p = repo / src_rel, repo / dst_rel
            if not src_p.exists():
                steps.append({"cmd": f"overlay {src_rel} -> {dst_rel}", "exit_code": 2, "duration_sec": 0.0, "output": f"Source not found: {src_rel}"})
                overall_ok = False
                continue
            if dst_p.exists():
                temp_backups.append((dst_p, dst_p.read_bytes()))
            else:
                temp_created.append(dst_p)
            data = src_p.read_bytes()
            dst_p.parent.mkdir(parents=True, exist_ok=True)
            dst_p.write_bytes(data)
            compiled_inputs[f"overlay:{src_rel}->{dst_rel}"] = {"bytes": len(data), "git_blob_sha": blob_sha(data)}

        safe_targets = []
        for t in req.get("targets") or []:
            if not re.fullmatch(r"\+?[A-Za-z0-9_.:-]+", t):
                steps.append({"cmd": f"reject unsafe target {t}", "exit_code": 2, "duration_sec": 0.0, "output": "Invalid target"})
                overall_ok = False
            else:
                safe_targets.append(t)

        if safe_targets and overall_ok:
            for t in safe_targets:
                mod = t.lstrip("+").split(":", 1)[0]
                p = repo / (mod.replace(".", "/") + ".lean")
                if p.exists():
                    data = p.read_bytes()
                    compiled_inputs[p.relative_to(repo).as_posix()] = {"bytes": len(data), "git_blob_sha": blob_sha(data)}
            cmd = "lake build " + " ".join(map(lake_target, safe_targets))
            res = sh_budget(cmd, repo, deadline, timeout=lake_timeout)
            steps.append(res)
            if res["exit_code"] != 0:
                overall_ok = False

        for f in req.get("files") or []:
            fc = f.strip().lstrip("./")
            if not re.fullmatch(r"[A-Za-z0-9_./-]+", fc) or ".." in fc:
                steps.append({"cmd": f"reject unsafe path {fc}", "exit_code": 2, "duration_sec": 0.0, "output": "Invalid path"})
                overall_ok = False
                continue
            src_p = repo / fc
            if not src_p.exists():
                steps.append({"cmd": f"lake env lean {fc}", "exit_code": 2, "duration_sec": 0.0, "output": f"Not found: {fc}"})
                overall_ok = False
                continue
            data = src_p.read_bytes()
            compiled_inputs[fc] = {"bytes": len(data), "git_blob_sha": blob_sha(data)}
            res = sh_budget(f"lake env lean {fc}", repo, deadline, timeout=1800)
            steps.append(res)
            if res["exit_code"] != 0:
                overall_ok = False

        axioms = req.get("axioms") or []
        if axioms and overall_ok:
            imports = {t.lstrip("+").split(":", 1)[0] for t in safe_targets}
            if not imports:
                imports.add("CriticalEmbedding")
            lines = [f"import {lean_name(m)}" for m in sorted(imports)]
            if final:
                lines.insert(0, "import Lean")
            for decl in axioms:
                lines.append(f"#check @{decl}")
                lines.append(f"#print axioms {decl}")
            if final:
                lines.append(final_query(axioms[0]))
            qfile = Path("/tmp/gh_axiom_query.lean")
            qfile.write_text("\n".join(lines) + "\n", encoding="utf-8")
            res = sh_budget("lake env lean /tmp/gh_axiom_query.lean", repo, deadline, timeout=900 if final else 300)
            steps.append(res)
            if res["exit_code"] != 0:
                overall_ok = False

        sorry_hits = []
        scan_paths = []
        if final:
            for p in sorted((repo / "CriticalEmbedding").rglob("*.lean")):
                scan_paths.append((p.relative_to(repo).as_posix(), p))
        for t in safe_targets:
            mod = t.lstrip("+").split(":", 1)[0]
            p = repo / (mod.replace(".", "/") + ".lean")
            if p.exists():
                scan_paths.append((p.relative_to(repo).as_posix(), p))
        for f in req.get("files") or []:
            p = repo / f.strip().lstrip("./")
            if p.exists():
                scan_paths.append((f.strip().lstrip("./"), p))
        seen = set()
        for label, p in scan_paths:
            if label in seen:
                continue
            seen.add(label)
            txt = p.read_text(encoding="utf-8", errors="replace")
            sorry_hits.extend(scan_source(label, txt))
        if overall_ok:
            problem = verify_output(steps, axioms, final)
            if not steps:
                problem = "No compilation step"
            elif ("version 4.35.0," not in lean_ver or LEAN_COMMIT not in lean_ver
                  or "Lean version 4.35.0" not in lake_ver):
                problem = "Expected the pinned Lean 4.35.0 release"
            elif sorry_hits:
                problem = "Source scan failed"
            if final and not problem:
                try:
                    require_current_main(repo, commit_sha)
                except RuntimeError as exc:
                    problem = str(exc)
            if problem:
                steps.append({"cmd": "verify Lean evidence", "exit_code": 1,
                              "duration_sec": 0.0, "output": problem})
                overall_ok = False
    finally:
        for p, old_bytes in temp_backups:
            p.write_bytes(old_bytes)
        for p in temp_created:
            if p.exists():
                p.unlink()

    receipt = {
        "schema": "colab.lean.build.receipt.v3",
        "job_id": f"gh-actions-{gh_run_id}",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "commit_sha": commit_sha,
        "worker_session": f"gh-actions-{gh_run_id}",
        "lean_version": lean_ver,
        "lake_version": lake_ver,
        "host": f"GitHub Actions ubuntu-latest ({host_info})",
        "sync_stats": {"mode": "gh-archive", "written": written, "removed": removed},
        "targets": req.get("targets") or [],
        "files": req.get("files") or [],
        "overlays": req.get("overlays") or [],
        "axioms_queried": req.get("axioms") or [],
        "compiled_inputs": compiled_inputs,
        "overall_ok": overall_ok,
        "sorry_or_axiom_scan": sorry_hits,
        "lake_config_provenance": root_prov,
        "total_wall_sec": round(time.time() - t0, 2),
        "steps": [
            {
                "cmd": s["cmd"],
                "exit_code": s["exit_code"],
                "duration_sec": s["duration_sec"],
                "output_bytes": len(s["output"].encode("utf-8")),
            }
            for s in steps
        ],
        "full_log": "\n\n".join(
            f"$ {s['cmd']}\n[exit={s['exit_code']} duration={s['duration_sec']}s]\n{s['output']}"
            for s in steps
        ),
    }

    if final:
        receipt.update(source_issue=ACCEPTANCE_ISSUE, reply_issue=ISSUE_NUM,
                       sender_id=ev["sender"]["id"], trigger="issues.edited",
                       run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"))
    log_url = publish_receipt_plumbing(repo, run_id, receipt)
    comment_body = format_issue_comment(run_id, receipt, log_url, cid)
    try:
        post_issue_comment(ISSUE_NUM, comment_body)
    except RuntimeError as exc:
        # The receipt is already durable. A full queue must not gate an ordinary build's delta.
        prefix = f"GitHub API POST /repos/{REPO_SLUG}/issues/{ISSUE_NUM}/comments -> 403: "
        cap = r'"message"\s*:\s*"Commenting is disabled on issues with more than 2500 comments"'
        error = str(exc)
        if final or not error.startswith(prefix) or not re.search(cap, error[len(prefix):]):
            raise
        print(f"::warning::Queue #{ISSUE_NUM} is full; receipt was already published: {log_url}",
              flush=True)
    print(f"[gh-worker] DONE run_id={run_id} ok={overall_ok} wall={receipt['total_wall_sec']}s url={log_url}", flush=True)
    if not overall_ok:
        raise SystemExit(1)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_route = sub.add_parser("route")
    p_route.add_argument("--repo", default=".")
    p_route.add_argument("--mode", choices=["comment", "dispatch"], default="comment")
    p_route.add_argument("--spec-out", required=True)
    p_route.add_argument("--commit", default="")
    p_route.add_argument("--targets", default="")
    p_route.add_argument("--axioms", default="")
    p_route.add_argument("--allow-top", default="false")
    p_route.add_argument("--comment-id", default="0")

    p_build = sub.add_parser("build")
    p_build.add_argument("--repo", default=".")
    p_build.add_argument("--spec", required=True)

    p_dl = sub.add_parser("download-release")
    p_dl.add_argument("--tag", default="olean-cache-unified")
    p_dl.add_argument("--asset", default="ce_build_unified.tar.zst")
    p_dl.add_argument("--out", required=True)

    p_ul = sub.add_parser("upload-release")
    p_ul.add_argument("--tag", default="olean-cache-unified")
    p_ul.add_argument("--asset", default="ce_build_unified.tar.zst")
    p_ul.add_argument("--file", required=True)

    p_pr = sub.add_parser("prune-caches")
    p_pr.add_argument("--prefix", default="ce-build-v1-")
    p_pr.add_argument("--keep", default="2")

    args = ap.parse_args()
    if args.cmd == "route":
        cmd_route(args)
    elif args.cmd == "build":
        cmd_build(args)
    elif args.cmd == "download-release":
        cmd_download_release(args)
    elif args.cmd == "upload-release":
        cmd_upload_release(args)
    elif args.cmd == "prune-caches":
        cmd_prune_caches(args)


if __name__ == "__main__":
    main()
