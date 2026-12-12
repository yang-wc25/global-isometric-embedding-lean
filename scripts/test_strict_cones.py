from strict_cones import parse_header, walk, clean_log
from lean_targets import lake_target
import unittest

class DB:
    lookup = staticmethod(dict.get)
    imports = staticmethod({"t":["A","B"], "a":["C"], "b":[], "c":[], "c1":[], "cycle":["A"]}.get)

class StrictCones(unittest.TestCase):
    def test_header(self):
        self.assertEqual(parse_header("/- -- /- a -/ -/ module public meta import all\nCriticalEmbedding.D -- comment\nimport Mathlib\nopen X"),["CriticalEmbedding.D"])
        self.assertIsNone(parse_header("import Unknown.A"))
        self.assertEqual(parse_header("import CriticalEmbedding.«a-b».C"), ["CriticalEmbedding.a-b.C"])
        self.assertIsNone(parse_header("import CriticalEmbedding.a-b.C"))
        self.assertIsNone(parse_header("import /-"))
    def test_target(self):
        self.assertEqual(lake_target("CriticalEmbedding"), "CriticalEmbedding")
        self.assertEqual(lake_target("+CriticalEmbedding"), "+CriticalEmbedding")
        for p in ["", "+"]:
            self.assertEqual(lake_target(p + "CriticalEmbedding.a-b.C"), "+CriticalEmbedding.«a-b».C")
    def test_graph(self):
        current = dict(T="t",A="a",B="b",C="c")
        for oid in ("cycle", "c1", "unknown", None):
            old = dict(current,C=oid)
            self.assertEqual(walk(DB, old, ["T"], current),dict(T=False,A=False,B=True,C=False))
        self.assertTrue(all(walk(DB,current,["T"],current).values()))
    def test_log(self):
        for body, expected in [("'q' depends on axioms: [Quot.sound]",True), ("'q' depends on axioms: [sorryAx]",False), ("'q' depends on axioms: [custom]",False), ("'q' depends on axioms: [propext",False), ("'other' depends on axioms: [propext]",False)]:
            steps=[]
            outputs=[]
            for cmd,out in [("lake build X","Build completed successfully"),("lake env lean /content/axiom_query.lean",body)]:
                steps.append(dict(cmd=cmd,exit_code=0,duration_sec=1,output_bytes=len(out)))
                outputs.append(f"$ {cmd}\n[exit=0 duration=1s]\n{out}")
            r=dict(targets=["X"],steps=steps,axioms_queried=["q"])
            raw="\n\n".join(outputs).encode()
            self.assertEqual(clean_log(r,raw),expected)
            self.assertFalse(clean_log(r,raw[:-1]))
            self.assertFalse(clean_log(r,raw.replace(b"exit=0",b"exit=1")))
            steps[1]["exit_code"]=1
            self.assertFalse(clean_log(r,raw))

if __name__ == "__main__":
    unittest.main()
