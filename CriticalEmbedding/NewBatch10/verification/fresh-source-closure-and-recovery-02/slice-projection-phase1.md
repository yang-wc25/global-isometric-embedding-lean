# T26 private cancellation statement, phase one

The head and direct-import proposal are separate text files. They contain no proof body. The four spaces P, X, K and F have independent universes and real normed additive and module structures. The statement uses continuous linear maps throughout. Its caller supplies L.comp T = 0, surjectivity of L and nonsurjectivity of L.comp inr. There is no requirement that T be injective, that its range equal ker L, or that the spaces be finite dimensional or complete.

## Intermediate types to check at the fixed pin

Write π = LinearMap.fst ℝ P X, i = LinearMap.inr ℝ P X, t = T.toLinearMap and l = L.toLinearMap. Put A = LinearMap.range t and V = LinearMap.ker π, both submodules of P × X.

1. Transport hzero through the projection from K →L[ℝ] F to K →ₗ[ℝ] F. The required equality is l.comp t = 0. The two coercion identities are rfl in ContinuousLinearMap.Basic:338–340 and 469–472. LinearMap.range_le_ker_iff, in the direction from the composition equality, gives A ≤ LinearMap.ker l.
2. Under the contradiction assumption Function.Surjective (π.comp t), LinearMap.range_eq_top and LinearMap.range_comp t π give A.map π = ⊤ in Submodule ℝ P. Take hπ : LinearMap.range π = ⊤. LinearMap.map_eq_top_iff hπ in the forward direction gives A ⊔ V = ⊤ in Submodule ℝ (P × X).
3. Supremum monotonicity, the first inclusion and commutativity of supremum give V ⊔ LinearMap.ker l = ⊤. Rewrite V as LinearMap.range i using LinearMap.range_inr ℝ P X, oriented from the range to the kernel in its source.
4. The caller's surjectivity gives hl : LinearMap.range l = ⊤. LinearMap.map_eq_top_iff hl in the reverse direction now gives (LinearMap.range i).map l = ⊤ in Submodule ℝ F. LinearMap.range_comp i l and LinearMap.range_eq_top give Function.Surjective (l.comp i). Its pointwise application is the actual map x ↦ L (0,x) tested by hbad.

T26 lines 73–80 first establish the three actual derivative identities from a level germ and the fixed parameter slice. Its equidimensional public theorem is unchanged. This proposed one-file private statement isolates only the algebra used in lines 81–102.

## Source evidence

Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The following files were read at that revision.

- Mathlib/Algebra/Module/Submodule/Range.lean:82–92,195–198. LinearMap.range_comp takes the inner map first. LinearMap.range_eq_top converts range = top to Function.Surjective. LinearMap.range_le_ker_iff is oriented range f ≤ ker g ↔ g.comp f = 0.
- Mathlib/LinearAlgebra/Span/Basic.lean:741–743. LinearMap.map_eq_top_iff takes the explicit argument hf : LinearMap.range f = ⊤ and gives p.map f = ⊤ ↔ p ⊔ LinearMap.ker f = ⊤.
- Mathlib/LinearAlgebra/Prod.lean:64,89,137,152–159,546. These supply fst, fst_surjective, inr, range_inr and range_fst. Line 10 publicly imports Mathlib.LinearAlgebra.Span.Basic.
- Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:338–340,469–472. Both toLinearMap_zero and toLinearMap_comp are definitional equalities.
- Mathlib/Analysis/Normed/Operator/Prod.lean:8–9, Mathlib/Topology/Algebra/Module/Equiv/Prod.lean:8 and Mathlib/Topology/Algebra/Module/Equiv/Basic.lean:9 give the public chain to ContinuousLinearMap.PiProd. The PiProd body was not successfully fetched in this pass. Elaboration of the one-import proposal, instances and projection/inclusion coercions remains untested.

The four Issue #1 comment bodies recorded in this directory are a targeted ownership check. Comment 7454517185 bounds T26 to the equal-dimensional model; 7464889078, 7465563191 and 7468912345 retain general positive-rank Sard, geometric chart work and original Reference applications with their respective owners. This is a private source-handoff proposal. There was no new claim, source body, public declaration, Lean/Lake command or acceptance.
