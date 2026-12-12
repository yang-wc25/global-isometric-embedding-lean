"""Count same-run, path-identical local import cones. Read-only, Python 3.9+.

Run from the repository root with local origin/main and origin/colab-builds.
Trust the official worker and pinned external packages. This checks recorded
evidence, not a fresh build. Unknown import syntax never earns coverage.
"""
import argparse
import json
import re
import subprocess
from functools import cache

from lean_targets import lake_target

ROOT = "CriticalEmbedding"
CONFIG = ("lean-toolchain", "lakefile.lean", "lake-manifest.json")
LEAN = "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)"
LAKE = "Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)"
ALLOWED = {b"propext", b"Classical.choice", b"Quot.sound",
           b"Classical.choice.{u}", b"Quot.sound.{u}"}
GIT = ["git", "--no-lazy-fetch", "--no-replace-objects"]


def resolve(ref):
    return subprocess.check_output(GIT + ["rev-parse", "--verify", "--end-of-options",
                                         ref + "^{commit}"], text=True).strip()


class Objects:
    """Cache directories and imports, never large build logs."""
    def __init__(self, proc):
        self.proc = proc

    def read(self, oid, kind="blob"):
        self.proc.stdin.write((oid + "\n").encode())
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().split()
        if header[1:] == [b"missing"] and kind == "commit":
            return None
        if len(header) != 3 or header[1].decode() != kind:
            raise ValueError(f"Expected {kind} {oid}, got {header}")
        data = self.proc.stdout.read(int(header[2]))
        if self.proc.stdout.read(1) != b"\n":
            raise EOFError(oid)
        return data

    @cache
    def tree(self, oid):
        data = self.read(oid, "tree")
        result = {}
        i = 0
        while i < len(data):
            end = data.index(0, i)
            mode, name = data[i:end].split(b" ", 1)
            if mode in (b"40000", b"100644", b"100755"):
                result[name.decode()] = data[end+1:end+21].hex()
            i = end + 21
        return result

    @cache
    def root(self, sha):
        commit = self.read(sha, "commit")
        return self.tree(commit[5:45].decode()) if commit else None

    def lookup(self, root, module):
        *dirs, leaf = module.split(".")
        for part in dirs:
            if part not in root:
                return None
            root = self.tree(root[part])
        return root.get(leaf + ".lean")

    @cache
    def imports(self, oid):
        return parse_header(self.read(oid).decode("utf-8-sig"))


def parse_header(src):
    """Read ordinary Lean import headers, including nested comments."""
    token = re.compile(r"\s*(/-|--[^\n]*|(?:«[^»\s]+»|[^«\s/-])+|\S)")
    pos = 0
    imports = []
    expecting = False
    while match := token.match(src, pos):
        word = match[1]
        pos = match.end()
        if word == "/-":
            depth = 1
            for delimiter in re.compile(r"/-|-/").finditer(src, pos):
                depth += 1 if delimiter[0] == "/-" else -1
                if not depth:
                    pos = delimiter.end()
                    break
            else:
                return None
        elif word.startswith("--"):
            continue
        elif expecting:
            if word == "all":
                continue
            if pos < len(src) and src[pos] == "-" and not src.startswith("--", pos):
                return None
            if not re.fullmatch(r"\w+(?:\.(?:\w+|«[\w-]+»))*", word):
                return None
            word = word.replace("«", "").replace("»", "")
            base = word.split(".")[0]
            if base == ROOT:
                imports.append(word)
            elif base not in {"Mathlib", "GlobalEmbedding", "Lake", "Lean", "Std", "Init",
                              "Upgrade", "Initialization", "NormalPolar", "Probes", "Round2", "Smoothing"}:
                return None
            expecting = False
        elif word == "import":
            expecting = True
        elif word not in {"module", "prelude", "public", "private", "meta"}:
            break
    return None if expecting else imports


def clean_log(r, log):
    """Match each recorded step to its own raw output and check all axiom lists."""
    queries = r["axioms_queried"]
    steps = r["steps"]
    if not isinstance(queries, list) or len(steps) != 1 + bool(queries):
        return False
    if steps[0]["cmd"] != "lake build " + " ".join(map(lake_target, r["targets"])):
        return False
    if queries and not re.fullmatch(r"lake env lean (?:/content/axiom_query|/tmp/gh_axiom_query)\.lean", steps[1]["cmd"]):
        return False
    offset = 0
    for i, step in enumerate(steps):
        header = f"$ {step['cmd']}\n[exit=0 duration={step['duration_sec']}s]\n".encode()
        if i:
            header = b"\n\n" + header
        size = step["output_bytes"]
        if type(step["exit_code"]) is not int or step["exit_code"] != 0 or size < 0 or not log.startswith(header, offset):
            return False
        offset += len(header)
        output = log[offset:offset+size]
        offset += size
        if i == 0 and not re.search(rb"(?m)^Build completed successfully\b", output):
            return False
    if offset != len(log) or any(x in log for x in (b"sorryAx", b"uses 'sorry'", b"uses `sorry`")):
        return False
    rows = re.findall(rb"depends on axioms:\s*\[([^\]]*)\]", log)
    if len(rows) != log.count(b"depends on axioms:"):
        return False
    if any(a.strip() not in ALLOWED for row in set(rows) for a in row.split(b",")):
        return False
    return all(f"'{q}' depends on axioms:".encode() in output or
               f"'{q}' does not depend on any axioms".encode() in output for q in queries)


def eligible(r, current, old):
    if (r["schema"] != "colab.lean.build.receipt.v3" or r["overall_ok"] is not True
            or r["sorry_or_axiom_scan"] != [] or r["files"] != [] or r["overlays"] != []
            or r["lean_version"] != LEAN or r["lake_version"] != LAKE or not r["targets"]):
        return False
    provenance = r["lake_config_provenance"]
    if any(old.get(k) != current[k] or k not in provenance for k in CONFIG):
        return False
    if any(k not in old or v["git_blob_sha"] != old[k] for k, v in provenance.items()):
        return False
    return all(re.fullmatch(r"\+?(CriticalEmbedding|GlobalEmbedding)(\.[\w-]+)*", t) for t in r["targets"])


def walk(db, root, targets, current):
    """Visit historical children even under a changed parent. Reset per run."""
    valid = {}
    def visit(m):
        if m not in valid:
            valid[m] = False  # cycles fail closed
            oid = db.lookup(root, m)
            deps = db.imports(oid) if oid else None
            if deps is not None:
                children = [visit(d) for d in deps]
                valid[m] = oid == current.get(m) and all(children)
        return valid[m]
    for target in targets:
        visit(target)
    return valid


def verify(db, main, builds, explain):
    current = db.root(main)
    if db.read(current["lean-toolchain"]).strip() != b"leanprover/lean4:v4.35.0":
        raise ValueError("Unsupported toolchain")
    files = subprocess.check_output(GIT + ["ls-tree", "-rz", main, ROOT, ROOT + ".lean"])
    blobs = {}
    for line in files.split(b"\0"):
        if line.endswith(b".lean"):
            info, path = line.decode().split("\t", 1)
            m = path[:-5].replace("/", ".")
            if path != m.replace(".", "/") + ".lean" or info.startswith("120000"):
                raise ValueError(path)
            blobs[m] = info.split()[2]
    root = walk(db, current, [ROOT], blobs)
    if not root[ROOT]:
        raise ValueError("Unresolved or cyclic main import: " + str([m for m in root if not root[m]][-5:]))
    good, missing = {}, set()
    for rid, folder in sorted(db.tree(db.root(builds)["runs"]).items(), reverse=True):
        run = db.tree(folder)
        if "receipt.json" not in run or "build.log" not in run:
            continue
        try:
            r = json.loads(db.read(run["receipt.json"]))
            sha = r["commit_sha"]
            if r["overall_ok"] is not True or not re.fullmatch("[0-9a-f]{40}", sha):
                continue
            old = db.root(sha)
            if old is None:
                missing.add(sha)
                continue
            if not eligible(r, current, old):
                continue
            targets = [t.lstrip("+") for t in r["targets"] if t.lstrip("+").split(".")[0] == ROOT]
            if not targets or any(not db.lookup(old, m) or db.lookup(old, m) !=
                    r["compiled_inputs"][m.replace(".", "/") + ".lean"]["git_blob_sha"] for m in targets):
                continue
            if not clean_log(r, db.read(run["build.log"])):
                continue
        except (KeyError, TypeError, IndexError, json.JSONDecodeError):
            continue
        for m, ok in walk(db, old, targets, blobs).items():
            if ok:
                good.setdefault(m, (rid, sha, targets))
    print("main", main, "colab-builds", builds)
    if missing:
        print(f"Lower bounds only ({len(missing)} missing PASS commits)")
    for label, group in (("root", root), ("all", blobs)):
        pending = group.keys() - good.keys()
        frontier = sorted(m for m in pending if (deps := db.imports(blobs[m])) is not None
                          and all(d in good for d in deps))
        print(f"{label} {len(group)-len(pending)}/{len(group)} frontier {len(frontier)}")
        if label == "root":
            print(*frontier, sep="\n")
    if explain:
        if explain not in good:
            raise SystemExit(f"{explain}: no verified witness")
        rid, sha, targets = good[explain]
        print(explain, blobs[explain], "runs/" + rid, sha, *targets)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--main", default="origin/main")
    parser.add_argument("--builds", default="origin/colab-builds")
    parser.add_argument("--explain", metavar="Module")
    args = parser.parse_args()
    main = resolve(args.main)
    if subprocess.call(GIT + ["merge-base", "--is-ancestor", main, "origin/main"]):
        parser.error("--main must be on origin/main or in its history")
    with subprocess.Popen(GIT + ["cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        verify(Objects(proc), main, resolve(args.builds), args.explain)
