"""Run with python3 scripts/test_gh_lean_worker.py in the repository root."""
import shutil
import subprocess
import unittest
from unittest.mock import patch

import gh_lean_worker as worker


class RotationTests(unittest.TestCase):
    def setUp(self):
        self.old = dict(name="cache", id=11, size=30, state="uploaded")
        self.backup = dict(self.old, name="cache.previous-9", id=9)
        self.pending = dict(self.old, name="cache.pending-abc", id=12, size=40)

    @patch.object(worker, "gh_api")
    def test_incomplete_upload_never_moves_old_cache(self, api):
        with self.assertRaises(RuntimeError):
            worker.rotate_cache([self.old], "cache", self.pending, self.pending["name"], 41)
        api.assert_not_called()

    @patch.object(worker, "gh_api")
    def test_rollback(self, api):
        api.side_effect = [{}, RuntimeError("interrupted"), {}]
        with self.assertRaises(RuntimeError):
            worker.rotate_cache([self.backup, self.old], "cache", self.pending, self.pending["name"], 40)
        self.assertEqual([c.args[0] for c in api.call_args_list], ["PATCH"] * 3)
        self.assertEqual(api.call_args.args[2], {"name": "cache"})
        self.assertTrue(api.call_args.args[1].endswith("/11"))
        self.assertEqual(worker.cache_asset([self.backup, self.pending], "cache"), self.backup)

    @patch.object(worker, "gh_api")
    def test_keep_last_good_after_promotion(self, api):
        api.side_effect = [{}, dict(self.pending, name="cache"), {}]
        worker.rotate_cache([self.old, self.backup], "cache", self.pending, self.pending["name"], 40)
        actions = [(c.args[0], c.args[1].split("/")[-1]) for c in api.call_args_list]
        self.assertEqual(actions, [("PATCH", "11"), ("PATCH", "12"), ("DELETE", "9")])
        self.assertEqual(api.call_args_list[0].args[2], {"name": "cache.previous-11"})


class ReceiptTests(unittest.TestCase):
    def test_final_request(self):
        base = dict(targets=["CriticalEmbedding"], allow_top=True)
        for axioms in ([], [worker.FINAL_TARGET], ["A", "B"], ["A#"]):
            self.assertTrue(worker.check_build_policy(dict(base, axioms=axioms)))
        req = dict(base, axioms=["CriticalEmbedding.finalProof"])
        self.assertIsNone(worker.check_build_policy(req))
        self.assertTrue(worker.check_build_policy(dict(req, overlays=[{}])))
        self.assertTrue(worker.check_build_policy(dict(req, allow_top=False)))

    def test_multiline_reports(self):
        decl = "CriticalEmbedding.law₀_finite"
        self.assertIsNone(worker.check_build_policy(dict(axioms=[decl])))
        log = f"'{decl}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
        self.assertIsNone(worker.verify_output([dict(output=log)], [decl]))
        explicit = log.replace("choice", "choice.{u}").replace("sound", "sound.{u}")
        self.assertIsNone(worker.verify_output([dict(output=explicit)], [decl]))
        self.assertTrue(worker.verify_output([dict(output=explicit.replace("choice", "newAxiom"))], [decl]))
        for bad in ("sorryAx", "Unknown.extra"):
            self.assertTrue(worker.verify_output([dict(output=log.replace("propext", bad))], [decl]))
        self.assertTrue(worker.verify_output([dict(output=log[:-1])], [decl]))
        self.assertTrue(worker.verify_output([dict(output=log)], ["Other"]))
        self.assertTrue(worker.verify_output([dict(output=log), dict(output="")], [decl]))
        self.assertTrue(worker.verify_output([dict(output=log)], [decl], final=True))

    def test_scan(self):
        source = ('/-! Charts admit /- nested sorry -/ an axiom -/\n'
                  '#print axioms exampleName\n'
                  'def description := "sorry" -- admit\n'
                  'private axiom bad : True\n'
                  'theorem bad2 : True := by /- explanation -/ sorry\n'
                  'theorem bad3 : True := by admit\n')
        self.assertEqual([h.split(":")[1] for h in worker.scan_source("X", source)],
                         ["4", "5", "6"])

    @unittest.skipUnless(shutil.which("lean"), "native Lean required")
    def test_kernel_gate(self):
        # Standalone fixture with one universe and exactly the three standard axioms.
        src = """import Lean
universe u
def CriticalEmbedding.PrescribedMetricTarget : Prop := ∀ A : Type u, ∀ _ : Nonempty A, True = (∃ a : A, Quot.mk (fun _ _ : A => True) a = Quot.mk (fun _ _ : A => True) a)
theorem CriticalEmbedding.finalProof : CriticalEmbedding.PrescribedMetricTarget.{u} := by
  intro A ha
  exact propext ⟨fun _ => ⟨Classical.choice ha, Quot.sound trivial⟩, fun _ => trivial⟩
#print axioms CriticalEmbedding.finalProof
def CriticalEmbedding.aliasProof : CriticalEmbedding.PrescribedMetricTarget.{u} :=
  CriticalEmbedding.finalProof
theorem CriticalEmbedding.conditional (h : CriticalEmbedding.PrescribedMetricTarget.{u}) :
    CriticalEmbedding.PrescribedMetricTarget.{u} := h
theorem CriticalEmbedding.specialized : CriticalEmbedding.PrescribedMetricTarget.{0} :=
  CriticalEmbedding.finalProof
"""
        for decl, expected in [
            ("finalProof", "verified unconditional PrescribedMetricTarget"),
            ("aliasProof", "expected a theorem"),
            ("PrescribedMetricTarget", "expected a theorem"),
            ("conditional", "expected an unconditional proof"),
            ("specialized", "expected one arbitrary manifold universe"),
        ]:
            with self.subTest(decl=decl):
                query = worker.final_query("CriticalEmbedding." + decl)
                run = subprocess.run(["lean", "--stdin"], input=src + query, timeout=180,
                                     text=True, encoding="utf-8", capture_output=True)
                log = run.stdout + run.stderr
                self.assertIn(expected, log)
                self.assertEqual(run.returncode == 0, decl == "finalProof", log)


if __name__ == "__main__":
    unittest.main()
