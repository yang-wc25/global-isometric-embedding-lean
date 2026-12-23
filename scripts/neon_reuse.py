"""Read-only: check a Neon work branch before scheduling a duplicate build.

In a full cloud clone with the receipt history and relevant branches fetched:
  python3 scripts/neon_reuse.py origin/neon2/s05-unified-closure \
    CriticalEmbedding.Coefficients.NativePurchasedPolarCore
Add --query FULL_NAME for each specific declaration you need.
Exit 0 means an official single-target receipt matches every tracked input.
Exit 1 means review a possible source transplant or run a new check.
A target-only difference is never accepted. No files or Git refs are modified.
This is for triage. It does not replace the project root or final axiom checks.
"""
import argparse
import json
import re
import subprocess
import sys

import strict_cones as strict

GIT = ["git", "--no-replace-objects"]


def resolve(name):
    return subprocess.check_output(
        GIT + ["rev-parse", "--verify", "--end-of-options", name + "^{commit}"],
        text=True,
    ).strip()


def inputs(db, tree, target):
    """Read the successful revision's complete local dependency graph."""
    found = {}
    active = set()

    def visit(module):
        if module in found:
            return
        oid = db.lookup(tree, module)
        deps = db.imports(oid) if oid else None
        if deps is None or module in active:
            raise ValueError("unresolved dependency: " + module)
        active.add(module)
        for child in deps:
            visit(child)
        active.remove(module)
        found[module] = oid

    visit(target)
    return found


def match(db, revision, archive, target, queries):
    current = db.root(revision)
    if db.read(current["lean-toolchain"]).strip() != b"leanprover/lean4:v4.35.0":
        raise ValueError("unsupported Lean version")
    runs = db.tree(db.root(archive)["runs"])
    path = target.replace(".", "/") + ".lean"
    present = db.lookup(current, target)
    report = dict(revision=revision, archive=archive, target=target,
                  current_blob=present, status="NO_MATCH", requested=queries)
    alternative = None
    for rid, folder in sorted(runs.items(), reverse=True):
        files = db.tree(folder)
        if not {"receipt.json", "build.log"} <= files.keys():
            continue
        try:
            r = json.loads(db.read(files["receipt.json"]))
            if r["targets"] not in ([target], ["+" + target]) or r["overall_ok"] is not True:
                continue
            if not r["axioms_queried"] or not set(queries).issubset(r["axioms_queried"]):
                continue
            sha = r["commit_sha"]
            if not re.fullmatch("[0-9a-f]{40}", sha):
                continue
            old = db.root(sha)
            if not old or not strict.eligible(r, current, old):
                continue
            blob = db.lookup(old, target)
            if not blob or blob != r["compiled_inputs"][path]["git_blob_sha"]:
                continue
            if alternative and present != blob:
                continue
            source = inputs(db, old, target)
            if any(db.lookup(current, m) != oid for m, oid in source.items() if m != target):
                continue
            if not strict.clean_log(r, db.read(files["build.log"])):
                continue
            evidence = dict(receipt="runs/" + rid, verified_commit=sha,
                            verified_blob=blob, lean_modules=len(source),
                            config=list(strict.CONFIG), queries=r["axioms_queried"])
            if present == blob:
                return dict(report, **evidence, status="EXACT")
            alternative = dict(report, **evidence, status="TARGET_ONLY_DIFF")
        except (ValueError, KeyError, TypeError, IndexError):
            continue
    return alternative or report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("revision")
    cli.add_argument("module")
    cli.add_argument("--builds", default="origin/colab-builds")
    cli.add_argument("--query", action="append", default=[])
    args = cli.parse_args()
    if not re.fullmatch(r"CriticalEmbedding(?:\.[\w-]+)+", args.module):
        cli.error("expected a fully-qualified CriticalEmbedding module")
    if subprocess.run(GIT + ["config", "--get-regexp", r"remote\..*\.promisor"],
                      stdout=subprocess.DEVNULL).returncode == 0:
        cli.error("use a full clone")
    rev, archive = resolve(args.revision), resolve(args.builds)
    with subprocess.Popen(GIT + ["cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        result = match(strict.Objects(proc), rev, archive, args.module, args.query)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0 if result["status"] == "EXACT" else 1


if __name__ == "__main__":
    sys.exit(main())
