# Explicit complex Borel input

The body-free 1,271-byte head adds Mathlib.MeasureTheory.Constructions.BorelSpace.Complex after the two ordinary project imports. At Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 the 726-byte module (Git 0c1ee39dfc2a78f966b2549d90738c4fcc2bf753) declares Complex.measurableSpace at line 24 and Complex.borelSpace at line 27. These instances interpret entrywise measurability in the header itself. Y and the finite row type use separate Type* binders. The explicit import was selected during source review. No candidate was run in Lean.
