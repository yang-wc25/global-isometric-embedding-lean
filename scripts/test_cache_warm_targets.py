from pathlib import Path
import unittest
from unittest.mock import Mock, patch

from cache_warm_targets import choose, extraction_only


class CacheSeedTests(unittest.TestCase):
    def setUp(self):
        self.fresh = "CriticalEmbedding.Extracted"
        self.old = "CriticalEmbedding.History"
        self.gap = "CriticalEmbedding.Pending"
        self.client = Mock(spec=Path)
        self.client.read_text.return_value = f"import {self.fresh}\nimport {self.gap}\n"
        self.files = {self.old: self.client, self.fresh: Path("Extracted.lean")}

    def plan(self, cached=(), extracted=True):
        return choose(self.files, {self.fresh}, set(cached).__contains__, lambda *_: extracted)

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
