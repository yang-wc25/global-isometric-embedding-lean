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


    def test_exclude_leaf_and_bad_digest(self):
        raw = self.archive()
        path = b.ROOT / (STEM + ".olean")
        path.write_bytes(b"old")
        repo = dict(full_name="test/lean")
        run = dict(id=9, head_sha="e"*40, head_repository=repo, repository=repo, event="workflow_dispatch",
                   conclusion="success", path=r.VERIFY, head_branch="main")
        meta = dict(id=8, name=b.PREFIX+"9-1", size_in_bytes=len(raw),
                    workflow_run=dict(id=9, head_sha="e"*40), digest="sha256:wrong")
        def api(path):
            return run if path=="runs/9" else {"artifacts":[meta]}
        keys = {PARENT:"one", LEAF:"two"}
        with patch.dict(os.environ, GITHUB_REF_NAME="main"), patch.object(r, "api", api), \
                patch.object(r, "request", lambda path: io.BytesIO(raw)):
            r.restore(keys, LEAF)
            self.assertEqual(path.read_bytes(), b"old")
            meta["digest"] = "sha256:" + r.hashlib.sha256(raw).hexdigest()
            r.restore(keys, PARENT)
            self.assertEqual(path.read_bytes(), b"old")
            r.restore(keys, LEAF)
            self.assertEqual(path.read_bytes(), b"new")

    def test_hints_allow_shared_parent(self):
        art = dict(id=71, name=b.PREFIX+"17-1-aaaabbbbcc", workflow_run=dict(id=17))
        self.assertFalse(list(r.select([art], {PARENT:"ccccaaaaaa"})))
        self.assertEqual(list(r.select([art], {PARENT:"aaaabbbbccdddd"})), [art])
        self.assertEqual(list(r.select([dict(art, name=b.PREFIX+"17-1-all")],
                                       {PARENT:"ccccaaaaaa"}))[0]["id"], 71)

    def test_history_dedup_and_page_failure(self):
        def api(path):
            n = int(path.split("page=")[-1])
            if n == 2:
                raise TimeoutError()
            return {"artifacts": [{"id": 9}, {"id": n}]}
        with patch.object(r, "api", api):
            self.assertEqual(sorted(a["id"] for a in r.artifact_pages()), [1, 3, 9])

    def test_prioritize_matching_dependencies_and_skip_repeats(self):
        def art(n, hints):
            return dict(id=n, name=b.PREFIX+str(n)+"-1-"+hints, workflow_run=dict(id=n))
        entries = [art(20, "all"), art(19, "aaaaaaaaaa"),
                   art(15, "bbbbbbbbbb-aaaaaaaaaa"), art(12, "cccccccccc")]
        wanted = {PARENT: "a"*40, "B": "b"*40, "C": "c"*40}
        iterator = r.select(entries, wanted)
        self.assertEqual(next(iterator)["id"], 15)
        del wanted[PARENT], wanted["B"]
        self.assertEqual([a["id"] for a in iterator], [12, 20])

    def test_concurrent_fetch_reserves_bytes_and_excludes_leaf(self):
        entries = [dict(id=n, name=b.PREFIX+str(n)+"-1-all", size_in_bytes=20,
                        workflow_run=dict(id=n)) for n in range(1, 21)]
        calls = []
        def miss(item):
            calls.append(item[0]["id"])
            return False
        with patch.dict(os.environ, GITHUB_REF_NAME="main"), patch.object(r, "artifact_pages", return_value=entries), \
                patch.object(r, "MAX_DOWNLOAD", 65), patch.object(r, "fetch_delta", miss):
            r.restore({PARENT:"one", LEAF:"two"}, LEAF)
            self.assertEqual(sorted(calls), [18, 19, 20])
            r.restore({LEAF:"two"}, LEAF)
            self.assertEqual(len(calls), 3)

    def test_bounded_suffix_is_only_a_hint(self):
        class Stream(io.BytesIO):
            status = 206
        raw=io.BytesIO()
        with zipfile.ZipFile(raw,'w') as z:
            z.writestr("other",b"a"*(r.TAIL_BYTES+123))
            z.writestr("manifest.json",json.dumps(dict(schema=b.PREFIX,source="a"*40,
                modules={PARENT:["c"*40,[]]})))
        size=len(raw.getvalue())
        art=dict(id=4,size_in_bytes=size)
        def fetch(path,span):
            self.assertEqual(path,"artifacts/4/zip")
            self.assertEqual(span,(size-r.TAIL_BYTES,size-1))
            reply=Stream(raw.getvalue()[-r.TAIL_BYTES:])
            reply.headers={"Content-Range":f"bytes {span[0]}-{span[1]}/{size}"}
            return reply
        with patch.object(r,"request",fetch):
            self.assertEqual(r.tail_keys(art),{"c"*10})
            with patch.object(Stream,'status',200):
                with self.assertRaises(ValueError):r.tail_keys(art)
        # A hint cannot pass the existing full-file and key checks.
        with zipfile.ZipFile(raw)as z:
            with self.assertRaises(ValueError):r.validate(z,{PARENT:"c"*40})

    def test_tail_range_and_truncation_rejected(self):
        class Fake(io.BytesIO):
            status=206
            headers={"Content-Range":"bytes 0-4/6"}
        art=dict(id=4,size_in_bytes=5)
        with patch.object(r,'request',lambda *a:Fake(b"12345")):
            with self.assertRaisesRegex(ValueError,"byte range"):r.tail_keys(art)
        with patch.object(Fake,"headers",{"Content-Range":"bytes 0-4/5"}), \
                patch.object(r,"request",lambda *a:Fake(b"1234")):
            with self.assertRaisesRegex(ValueError,"short ZIP"):r.tail_keys(art)

    def test_no_tail_on_foreign_or_failed_runs(self):
        data=dict(id=5,name=b.PREFIX+"17-1-all",size_in_bytes=r.TAIL_BYTES+1,
                  workflow_run=dict(id=17,head_sha='b'*40,head_branch="main"))
        repo=dict(full_name="test/lean")
        run=dict(head_repository=repo,repository=repo,event='workflow_dispatch',
                 conclusion='failure',path=r.VERIFY,head_branch='main',head_sha='b'*40)
        with patch.object(r,'api',return_value=run),patch.object(r,'tail_keys',return_value=set())as peek:
            self.assertEqual(r.index_large([data],"main",float("inf"))[0],{})
            run.update(conclusion='success',head_repository=dict(full_name="some/fork"))
            self.assertEqual(r.index_large([data],"main",float("inf"))[0],{})
            peek.assert_not_called()
            run.update(head_repository=repo)
            self.assertEqual(r.index_large([data],"main",float("inf"))[0],{5:set()})
            peek.assert_called_once()

    def test_large_rank_and_batch_overlap(self):
        arts=[dict(id=n,workflow_run=dict(id=n),name=b.PREFIX+str(n)+"-1-"+h,size_in_bytes=n)
              for n,h in [(1,"all"),(2,"all"),(3,"abcdeabcde"),(4,"0000000000")]]
        hints={1:{"abcdeabcde","1234512345"},2:{"abcdeabcde","1234512345"}}
        keys={PARENT:"abcdeabcde",LEAF:"1234512345","C":"0000000000"}
        busy=set()
        order=r.select(arts,keys,index=hints,reserved=busy)
        self.assertEqual(next(order)['id'],1)
        busy.update(hints[1])
        self.assertEqual([v['id']for v in order],[4])
        self.assertEqual(next(r.select(arts[1:],keys,index=hints))['id'],2)
        self.assertFalse(list(r.select(arts[:2],{"X":"decafdecaf"},index=hints)))

    def test_failed_choice_releases_reservations(self):
        entries=[dict(id=n,name=b.PREFIX+str(n)+"-1-aaaaaaaaaa",size_in_bytes=n,
                      workflow_run=dict(id=n)) for n in [1,2,3]]
        order=[]
        def fetch(arg):
            order.append(arg[0]["id"])
            return False
        with patch.dict(os.environ,GITHUB_REF_NAME="main"),patch.object(r,"artifact_pages",return_value=entries), \
                patch.object(r,"fetch_delta",fetch):
            r.restore({PARENT:"a"*40,LEAF:"b"*40},LEAF)
            self.assertEqual(order,[1,2,3])

    def test_split_dependencies_can_exceed_ten_matching_deltas(self):
        keys = {"CriticalEmbedding.Part.P" + str(n): f"{n:010x}" + "0" * 30
                for n in range(1, 27)}
        entries = [dict(id=n, name=b.PREFIX+str(n)+"-1-"+k[:10],
                        size_in_bytes=100, workflow_run=dict(id=n))
                   for n, k in enumerate(keys.values(), 1)]
        fetched = []

        def record(item):
            fetched.append(item[0]["id"])
            return False

        with patch.dict(os.environ, GITHUB_REF_NAME="main"), \
                patch.object(r, "artifact_pages", return_value=entries), \
                patch.object(r, "fetch_delta", record):
            r.restore(keys, LEAF)
        self.assertEqual(len(set(fetched)), r.MAX_ARCHIVES)
        self.assertGreater(len(fetched), 10)
        self.assertLessEqual(len(fetched), 20)

    def test_extra_fetches_require_unreserved_target_hints(self):
        # Only the first ten of these small, unindexed archives are eligible.
        entries = [dict(id=n, name=b.PREFIX+str(n)+"-1-all", size_in_bytes=60,
                        workflow_run=dict(id=n)) for n in range(1, 31)]
        entries.extend([
            dict(id=35, name=b.PREFIX+"35-1-"+"f"*10,
                 size_in_bytes=60, workflow_run=dict(id=35)),
            dict(id=36, name=b.PREFIX+"36-1-"+"b"*10,
                 size_in_bytes=60, workflow_run=dict(id=36))])
        fetched = []

        def record(item):
            fetched.append(item[0]["id"])
            return False

        with patch.dict(os.environ, GITHUB_REF_NAME="main"), \
                patch.object(r, "artifact_pages", return_value=entries), \
                patch.object(r, "fetch_delta", record):
            r.restore({PARENT: "a"*40, LEAF: "b"*40}, LEAF)
        self.assertEqual(len(fetched), 10)
        self.assertTrue(all(n <= 30 for n in fetched))

    def test_backup_restored_if_file_move_fails(self):
        raw = self.archive()
        dest = b.ROOT / (STEM+".olean")
        dest.write_bytes(b"old")
        original = Path.replace
        def fail_after_first(path, target):
            if str(target).endswith(".olean.hash") and "previous" not in str(path) and "previous" not in str(target):
                raise PermissionError("test rollback")
            return original(path, target)
        with zipfile.ZipFile(io.BytesIO(raw)) as z, patch.object(Path, "replace", fail_after_first):
            with self.assertRaises(PermissionError):
                r.install(z, {PARENT:"one"})
        self.assertEqual(dest.read_bytes(), b"old")


if __name__ == "__main__":
    unittest.main()
