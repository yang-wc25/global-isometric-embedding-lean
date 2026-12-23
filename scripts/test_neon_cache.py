"""Offline regression tests for Neon deltas. Run 'python3 scripts/test_neon_cache.py'."""
import io
import json
import os
import subprocess
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

import neon_bundle as b
import neon_restore as r

PARENT = "CriticalEmbedding.Part.A"
LEAF = "CriticalEmbedding.Part.B"
STEM = "lib/lean/" + PARENT.replace(".", "/")


def spec(sha, **options):
    req = dict(targets=[LEAF], files=[], overlays=[], allow_top=False)
    req.update(options)
    return dict(commit_sha=sha, req=req)


class CacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        env = patch.dict(os.environ, GITHUB_EVENT_NAME="workflow_dispatch",
                         GITHUB_REPOSITORY="test/lean", GITHUB_OUTPUT="output")
        env.start()
        self.addCleanup(env.stop)
        ctx = patch.multiple(b, WORK=Path("state"), PACK=Path("state/out"),
                             STATE=Path("state/before.json"))
        ctx.start()
        self.addCleanup(ctx.stop)
        b.ROOT.mkdir(parents=True)

    def git(self, *args):
        return subprocess.check_output(["git", *args], text=True).strip()

    def revision(self, file, contents):
        p = Path(file)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(contents)
        self.git("add", file)
        tree = self.git("write-tree")
        return self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                        "commit-tree", tree, "-m", "temporary fixture")

    def test_input_keys(self):
        self.git("init", "-q")
        for p in b.cones.CONFIG:
            self.revision(p, p)
        module = PARENT.replace(".", "/") + ".lean"
        self.revision(module, "-- A\n")
        sha = self.revision(LEAF.replace(".", "/") + ".lean", "import " + PARENT + "\n")
        original = b.plan(spec(sha))
        self.assertEqual(set(original), {LEAF, PARENT})
        unrelated = self.revision("ignored.md", "unrelated")
        self.assertEqual(b.plan(spec(unrelated)), original)
        changed = self.revision(module, "-- A changed\n")
        revised = b.plan(spec(changed))
        self.assertNotEqual(original[PARENT], revised[PARENT])
        self.assertNotEqual(original[LEAF], revised[LEAF])
        latest = self.revision("lean-toolchain", "different")
        self.assertNotEqual(b.plan(spec(latest))[PARENT], revised[PARENT])
        self.assertEqual(b.plan(spec(changed)), {})

    def test_exclusions(self):
        for kw in (dict(files=["scratch"]), dict(overlays=["x"]), dict(allow_top=True),
                   dict(targets=["CriticalEmbedding"]), dict(targets=[LEAF, PARENT])):
            self.assertFalse(b.plan(spec("f"*40, **kw)))
        for kind in ("issues", "pull_request", "push"):
            with patch.dict(os.environ, GITHUB_EVENT_NAME=kind):
                self.assertFalse(b.plan(spec("f"*40)))

    def archive(self):
        b.save_state(spec("a"*40), {PARENT: "one", LEAF: "two"})
        for suffix in ("olean", "olean.hash", "trace"):
            dst = b.ROOT / (STEM + "." + suffix)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(b"new")
        b.pack()
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w") as z:
            for p in b.PACK.rglob("*"):
                if p.is_file():
                    z.write(p, p.relative_to(b.PACK))
        return buf.getvalue()

    def test_changed_only(self):
        self.archive()
        manifest = json.loads((b.PACK / "manifest.json").read_text())
        self.assertEqual(list(manifest["modules"]), [PARENT])
        self.assertNotIn(LEAF, manifest["modules"])

    def test_install_and_miss(self):
        raw = self.archive()
        dst = b.ROOT / (STEM + ".olean")
        dst.write_bytes(b"old")
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            self.assertFalse(r.install(z, {PARENT: "other"}))
            self.assertEqual(dst.read_bytes(), b"old")
            self.assertEqual(r.install(z, {PARENT: "one"}), [PARENT])
            self.assertEqual(dst.read_bytes(), b"new")

    def test_corruption_does_not_replace_prior(self):
        raw = self.archive().replace(b"new", b"bad")
        dst = b.ROOT / (STEM + ".olean")
        dst.write_bytes(b"prior")
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            with self.assertRaises(zipfile.BadZipFile):
                r.install(z, {PARENT: "one"})
        self.assertEqual(dst.read_bytes(), b"prior")

    def test_traversal(self):
        with zipfile.ZipFile(io.BytesIO(), "w") as z:
            z.writestr("manifest.json", json.dumps(dict(source="b"*40, schema=b.PREFIX,
                         modules={PARENT:["one", ["lib/lean/../../payload"]]})))
            with self.assertRaises(ValueError):
                r.install(z, {PARENT: "one"})

    def test_reject_fork_and_failed_run(self):
        repo = dict(full_name="test/lean")
        run = dict(head_repository=repo, repository=repo, event="workflow_dispatch",
                   conclusion="success", path=r.VERIFY, head_branch="main")
        self.assertTrue(r.trusted(run, "main"))
        for edit in (dict(head_repository=dict(full_name="other/lean")), dict(event="issues"),
                     dict(head_branch="other"), dict(conclusion="failure"), dict(path="other")):
            self.assertFalse(r.trusted({**run, **edit}, "main"))


if __name__ == "__main__":
    unittest.main()
