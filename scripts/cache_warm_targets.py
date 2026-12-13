"""Choose incremental seeds for the cache-only workflow on main pushes.

Explicit requests, native builds and acceptance never call this planner.
"""
from pathlib import Path
import re
import subprocess
import sys

from strict_cones import parse_header


def git_diff(*args):
    return subprocess.check_output([
        "git", "diff", "--no-renames", "--no-ext-diff", "--no-color",
        *args, "HEAD^", "HEAD", "--", "CriticalEmbedding.lean", "CriticalEmbedding/*.lean",
    ]).decode("utf-8")


def changed(kinds):
    paths = git_diff("--name-only", "-z", "--diff-filter=" + kinds)
    return {path[:-5].replace("/", "."): Path(path) for path in paths.split("\0") if path}


DECL = re.compile(r"^(?:private |protected |noncomputable )*"
                  r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s(:{]+)")


def file_patch(path):
    return subprocess.check_output([
        "git", "diff", "--no-renames", "--no-ext-diff", "--no-color", "-U0",
        "HEAD^", "HEAD", "--", str(path),
    ]).decode("utf-8")


def import_additions(path):
    """Collect a pure addition of simple CE imports. Keep ambiguous edits in the build."""
    imports = set()
    inside = False
    for line in file_patch(path).splitlines():
        if line.startswith("@@ "):
            inside = True
        elif inside and line.startswith(("+", "-")) and line[1:].strip():
            match = re.fullmatch(r"\+import (CriticalEmbedding(?:\.\w+)+)\s*", line)
            if not match:
                return set()
            imports.add(match[1])
    return imports


def extraction_only(path, added):
    # A cache hint only. Require pure deletion plus new import lines, and
    # check that the removed names occur in the imported files.
    patch = file_patch(path)
    inside = False
    imports = set()
    removed = set()
    for line in patch.splitlines():
        if line.startswith("@@ "):
            inside = True
        elif inside and line.startswith("-") and line[1:].strip():
            if match := DECL.match(line[1:]):
                removed.add(match[1])
        elif inside and line.startswith("+") and line[1:].strip():
            if not line.startswith("+import "):
                return False
            imports.add(line[8:].strip().replace("«", "").replace("»", ""))
    if not removed or not imports or not imports <= added:
        return False
    moved = set()
    for mod in imports:
        src = Path(mod.replace(".", "/") + ".lean").read_text(encoding="utf-8")
        moved.update(match[1] for line in src.splitlines() if (match := DECL.match(line)))
    return removed <= moved


def names(src):
    return {match[1] for line in src.splitlines() if (match := DECL.match(line))}


def changed_seeds(path, files, added):
    """Find an import rewire or an extraction with edits to the remaining client.

    This is a scheduling hint for automatic cache pushes only. In particular a
    match of declaration names never verifies the declaration or its users.
    """
    inside = False
    removed, inserted, gone = set(), set(), set()
    wiring = True
    for line in file_patch(path).splitlines():
        if line.startswith("@@ "):
            inside = True
        elif inside and line.startswith(("+", "-")) and line[1:].strip():
            imp = re.fullmatch(r"[+-]import (CriticalEmbedding(?:\.\w+)+)\s*", line)
            if imp:
                (removed if line[0] == "-" else inserted).add(imp[1])
            else:
                wiring = False
                if line[0] == "-" and (decl := DECL.match(line[1:])):
                    gone.add(decl[1])
    if wiring and removed & files.keys():
        # A client can stop importing the edited module altogether.
        return inserted - removed
    candidates = (inserted - removed) & added
    if not candidates or not gone:
        return set()
    gone -= names(path.read_text(encoding="utf-8"))
    return {mod for mod in candidates if mod in files and gone and
            gone.intersection(names(files[mod].read_text(encoding="utf-8")))}


def choose(files, added, cached, extracted=extraction_only, linked=import_additions,
           reworked=None):
    """Keep the root, new modules and cached clients in every automatic build."""
    warm = []
    deferred = {}
    for mod, path in sorted(files.items()):
        if len(files) > 1 and mod != "CriticalEmbedding" and mod not in added and not cached(mod):
            # A restored proof may already exist as a file.
            seeds = added if added and extracted(path, added) else linked(path) & (files.keys() - {mod})
            if not seeds and reworked is not None:
                seeds = reworked(path, files, added) - {mod}
            if seeds:
                deps = parse_header(path.read_text(encoding="utf-8"))
                if deps and seeds.intersection(deps):
                    missing = sorted(d for d in set(deps) - files.keys() if not cached(d))
                    if missing:
                        deferred[mod] = missing
                        continue
        warm.append("+" + mod if mod == "CriticalEmbedding" else mod)
    return warm, deferred


def main():
    base = Path(".lake/build/lib/lean")
    warm, deferred = choose(
        changed("AM"), set(changed("A")),
        lambda mod: (base / (mod.replace(".", "/") + ".olean")).is_file(),
        reworked=changed_seeds,
    )
    for mod, missing in deferred.items():
        print(f"::warning::Cache only. {mod} still requires its own native build. "
              f"Missing cached inputs include {', '.join(missing[:4])}.", file=sys.stderr)
    print(*warm)


if __name__ == "__main__":
    main()
