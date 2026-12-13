from pathlib import Path
import unittest
from unittest.mock import Mock, patch

from cache_warm_targets import changed_seeds, choose, extraction_only, import_additions


class CacheSeedTests(unittest.TestCase):
    def setUp(self):
        self.fresh = "CriticalEmbedding.Extracted"
        self.old = "CriticalEmbedding.History"
        self.gap = "CriticalEmbedding.Pending"
        self.client = Mock(spec=Path)
        self.client.read_text.return_value = f"import {self.fresh}\nimport {self.gap}\n"
        self.files = {self.old: self.client, self.fresh: Path("Extracted.lean")}

    def plan(self, cached=(), extracted=True):
        return choose(self.files, {self.fresh}, set(cached).__contains__, lambda *_: extracted,
                      linked=lambda _: set())

    def test_only_uncached_extraction_with_missing_input_is_deferred(self):
        self.assertEqual(self.plan(), ([self.fresh], {self.old: [self.gap]}))
        for cached in [[self.old], [self.gap]]:
            self.assertEqual(self.plan(cached), ([self.fresh, self.old], {}))
        self.assertEqual(self.plan(extracted=False), ([self.fresh, self.old], {}))

    def test_keep_uncertain_and_unrelated_clients(self):
        for header in ["import /-", "import CriticalEmbedding.Pending",
                       "import CriticalEmbedding.Extracted"]:
            self.client.read_text.return_value = header
            self.assertEqual(self.plan(), ([self.fresh, self.old], {}))

    def test_single_module_and_root(self):
        self.assertEqual(choose({self.old: self.client}, set(), lambda m: False),
                         ([self.old], {}))
        self.assertEqual(choose({"CriticalEmbedding": Path("CriticalEmbedding.lean")},
                                set(), lambda m: False), (["+CriticalEmbedding"], {}))

    def test_link_to_edited_proof_with_pending_input(self):
        def plan(cached=(), additions=()):
            return choose(self.files, set(), set(cached).__contains__,
                          linked=lambda path: set(additions) if path == self.client else set())

        self.assertEqual(plan(additions=[self.fresh, self.gap]),
                         ([self.fresh], {self.old: [self.gap]}))
        for kept in ([self.old], [self.gap]):
            self.assertEqual(plan(kept, [self.fresh]), ([self.fresh, self.old], {}))
        for unrelated in ([], [self.gap], [self.old]):
            self.assertEqual(plan(additions=unrelated), ([self.fresh, self.old], {}))

    @patch("cache_warm_targets.subprocess.check_output")
    def test_only_added_imports(self, run):
        start = b"--- a/x\n+++ b/x\n@@ -0,0 +1 @@\n+import CriticalEmbedding.Extracted\n"
        run.return_value = start + b"+import CriticalEmbedding.Pending\n+\n"
        self.assertEqual(import_additions(self.client), {self.fresh, self.gap})
        for edit in (b"-import CriticalEmbedding.Previous", b"+theorem t := w",
                     b"-  exact old", b"+import Mathlib", b"+import CriticalEmbedding.X -- note"):
            run.return_value = start + edit
            self.assertFalse(import_additions(self.client))

    @patch("cache_warm_targets.file_patch")
    def test_replacing_an_edited_import_does_not_force_a_cold_client(self, patch_text):
        prior = "CriticalEmbedding.Schedule"
        files = {self.old: self.client, prior: Path("Schedule.lean")}
        header = f"@@ -1 +1 @@\n-import {prior}\n+import {self.fresh}\n+import {self.gap}\n"

        def plan(edit="", cached=()):
            patch_text.side_effect = lambda path: header + edit if path == self.client else ""
            return choose(files, set(), set(cached).__contains__, linked=lambda _: set(),
                          reworked=changed_seeds)

        self.assertEqual(plan(cached=[self.fresh]), ([prior], {self.old: [self.gap]}))
        for keep in ([self.old], [self.gap, self.fresh]):
            self.assertEqual(plan(cached=keep), ([self.old, prior], {}))
        for edit in ("+theorem a := b", "-import Mathlib", "+import Bad.Peer"):
            self.assertEqual(plan(edit), ([self.old, prior], {}))
        header = header.replace(prior, "CriticalEmbedding.NotEdited")
        self.assertEqual(plan(), ([self.old, prior], {}))

    @patch("cache_warm_targets.file_patch")
    def test_move_with_adapter_edits_requires_a_new_import_and_an_actual_move(self, patch_text):
        peer = Mock(spec=Path)
        files = {self.old: self.client, self.fresh: peer}
        patch_text.return_value = (f"@@ -1,3 +1,2 @@\n+import {self.fresh}\n"
                                   "-theorem moved : True := trivial\n+def adapter := moved\n")

        def plan(cached=(), added=True):
            return choose(files, {self.fresh} if added else set(), set(cached).__contains__,
                          extracted=lambda *_: False, linked=lambda _: set(),
                          reworked=changed_seeds)

        peer.read_text.return_value = "theorem moved : True := trivial"
        self.assertEqual(plan(), ([self.fresh], {self.old: [self.gap]}))
        keep = ([self.fresh, self.old], {})
        self.assertEqual(plan(added=False), keep)
        self.assertEqual(plan([self.gap]), keep)
        self.assertEqual(plan([self.old]), keep)
        peer.read_text.return_value = "theorem unrelated : True := trivial"
        self.assertEqual(plan(), keep)
        peer.read_text.return_value = "theorem moved : True := trivial"
        self.client.read_text.return_value += "theorem moved : True := by trivial"
        self.assertEqual(plan(), keep)
        self.client.read_text.return_value = f"import {self.gap}\n"
        self.assertEqual(plan(), keep)

    @patch("cache_warm_targets.file_patch")
    def test_existing_theorem_delegating_to_new_proof(self, patch_text):
        peer = Mock(spec=Path)
        peer.read_text.return_value = "theorem general_case : True := trivial"
        files = {self.old: self.client, self.fresh: peer}
        self.client.read_text.return_value += "theorem original : True := by\n  exact general_case\n"
        diff = f"@@ -1,3 +1,4 @@\n+import {self.fresh}\n-  exact h\n"

        def plan(line):
            patch_text.return_value = diff + line
            return choose(files, {self.fresh}, lambda _: False, reworked=changed_seeds)

        for line in ["+  exact general_case", "+  refine general_case _", "+  apply general_case"]:
            self.assertEqual(plan(line), ([self.fresh], {self.old: [self.gap]}))
        for line in ["+  exact unrelated", "+  -- exact general_case", "-  exact general_case"]:
            self.assertEqual(plan(line), ([self.fresh, self.old], {}))

    def test_multi_hop_compatibility_imports_do_not_restart_a_deferred_proof(self):
        def source(dep):
            path = Mock(spec=Path)
            path.read_text.return_value = f"import {dep}\n"
            return path

        first, second = "CriticalEmbedding.Adapter", "CriticalEmbedding.Bridge"
        third = "CriticalEmbedding.Unrelated"
        files = {**self.files, first: source(second), second: source(self.old),
                 third: source(self.fresh), "CriticalEmbedding": source(first)}

        def plan(cached=()):
            return choose(files, {self.fresh}, set(cached).__contains__,
                          extracted=lambda p, _: p is self.client, linked=lambda _: set())

        self.assertEqual(plan(), (["+CriticalEmbedding", self.fresh, third],
                                  {self.old: [self.gap], second: [self.old], first: [second]}))
        self.assertEqual(plan([second]), (["+CriticalEmbedding", first, second, self.fresh, third],
                                          {self.old: [self.gap]}))
        self.assertFalse(plan([self.gap])[1])
        files[second].read_text.return_value = "import /-"
        self.assertEqual(plan()[1], {self.old: [self.gap]})

    def test_root_wiring_always_builds(self):
        files = {"CriticalEmbedding": self.client, self.fresh: Path("Extracted.lean")}
        self.assertEqual(choose(files, {self.fresh}, lambda _: False,
                                linked=lambda _: {self.fresh}),
                         (["+CriticalEmbedding", self.fresh], {}))

    @patch("cache_warm_targets.subprocess.check_output")
    @patch.object(Path, "read_text", return_value="theorem t := u")
    def test_proof_edits_always_build(self, read, run):
        patch_text = b"--- a/x\n+++ b/x\n@@ -0,0 +1 @@\n+import CriticalEmbedding.Extracted\n"
        for rest, result in [(b"", False), (b"-theorem gone := z\n", False), (b"-theorem t := v\n", True),
                             (b"-theorem t := v\n+theorem t := w\n", False),
                             (b"-theorem t := v\n+import CriticalEmbedding.Other\n", False)]:
            run.return_value = patch_text + rest
            self.assertEqual(extraction_only(self.client, {self.fresh}), result)


if __name__ == "__main__":
    unittest.main()
