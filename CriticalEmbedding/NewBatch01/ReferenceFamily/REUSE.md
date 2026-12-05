# Reused implicit-function and germ results

The chart theorem starts from a specified ordinary equation `R(p,x)`, a
marked analytic reference chart `σ₀`, and its fixed analytic coordinate
readout `Ψ`. Their two germ identities give `dR ∘ dσ₀ = 0` and
`dΨ ∘ dσ₀ = id`. For a prescribed pair `(f,z)`, angular surjectivity
provides `u` with `dR u = f`. Adding `dσ₀ (z − dΨ u)` supplies the correct
second coordinate while preserving the first. Equal finite dimensions
then give a linear isomorphism. [Chart proof](Chart.lean)

| Reused declaration | Role in the proof |
|---|---|
| Mathlib `LinearMap.injective_iff_surjective_of_finrank_eq_finrank` and `LinearEquiv.ofBijective` | Convert the proved surjectivity of the paired angular derivative into a continuous linear equivalence. |
| Mathlib `ContDiffAt.implicitFunction`, `implicitFunction_apply_self`, `contDiffAt_implicitFunction` and `eventually_apply_implicitFunction` | Select a single local solution for the completed equation `(R(p,x), Ψ(x) − z) = 0` and identify its value at the marked point. |
| Mathlib `ContDiffAt.eventually_apply_eq_iff_implicitFunction` | Give local uniqueness for the same implicit solution and identify its entire reference slice with `σ₀` after shrinking. |
| Original P04 `CriticalEmbedding.SignedPencils.P04.smoothNear_implicit_branch` | Extend the chosen branch's smoothness at its center to one common open neighborhood. |
| Mathlib `mem_nhds_prod_iff'` and `AnalyticAt.congr` | Select actual open product neighborhoods, retain `U ×ˢ X ⊆ O`, and transfer reference analyticity to the chosen slice. |
| B01 `exists_reference_preserving_submersion_family` | The quadratic theorem calls the chart producer once, intersects its angular neighborhood with the given reference detection region, and transfers the original readings by eventual equality. |

The imported P04 source has Git blob
`42fd25dbab1d5256eb4ace5631d6d6dde971b628`. Its source SHA256 is
`58d56d8318d77806ccfc9365721ab9f9d74fd1b970bf1df886f0dc2382c7f1f2`
and the imported object SHA256 is
`296d0b5ef1f2ae8c1506de62d1b55195394b0141d1cf3faa3356f85ac88ad9ae`.
The existing producer built that object and printed the three standard
axioms for its two public theorems. Its Lake log records a module-system
advisory for the existing P04 source. [P04 source](../../SignedPencils/P04/SmoothImplicitPatch.lean) ·
[Producer log](../../NewBatch06/logs/20261205T180646.744872Z-physical-compatibility-continuation/physical-continuation-lake.log) ·
[Import receipt](Logs/original-implicit-receipt.json)

The separate P04 `exists_smooth_schur_family_lift` solves a fixed Schur
equation with a varying target. Here the material parameter enters the
equation itself, and the original angular chart is prescribed along the
reference fiber. The geometric caller supplies the actual equation, its
angular submersivity, the dimension equality, and the reference data. For
the quadratic conclusion the caller additionally supplies original
nonvanishing germs on an open reference region. [P04 fixed-equation theorem](../../SignedPencils/P04/SchurFamilyLift.lean) ·
[Quadratic transport](Quadratic.lean)
