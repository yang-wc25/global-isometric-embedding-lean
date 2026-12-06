# Weighted readings on already selected independent labels

Status on 2026-12-06. Phase-one proposal only. Neither Lean elaboration nor a build has been executed for these signatures. Public file proposed for Issue #1 registration: `CriticalEmbedding/ThirdBatch06/CubicWitness.lean`. Work uses the current main `22fcd03a065211a384c9747eb23875d787b5e384`, source TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, lines 1605–1615, and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

### Candidate Lean headers

Proof bodies are intentionally absent from these design signatures. The target namespace is `CriticalEmbedding.ThirdBatch06`.

```lean
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace CriticalEmbedding.ThirdBatch06

variable {K V ι ρ J : Type*} [Field K] [AddCommGroup V] [Module K V]

def weightedReadings (q : ι → Module.Dual K V)
    (w : ι → Module.Dual K (ρ → K)) : (ρ → V) →ₗ[K] (ι → K) :=
  LinearMap.pi fun i =>
    (w i).comp (LinearMap.pi fun a => (q i).comp (LinearMap.proj a))

theorem weightedReadings_surjective [Fintype ι]
    (q : ι → Module.Dual K V) (w : ι → Module.Dual K (ρ → K))
    (hq : LinearIndependent K q) (hw : ∀ i, w i ≠ 0) :
    Function.Surjective (weightedReadings q w)

theorem weightedReadings_rank_fibers [Fintype ι] [Fintype ρ] [Fintype J]
    [FiniteDimensional K V]
    (q : J → Module.Dual K V) (w : J → Module.Dual K (ρ → K))
    (e : ι ↪ J) (hq : LinearIndependent K (fun i => q (e i)))
    (hw : ∀ i, w (e i) ≠ 0) :
    let T := weightedReadings q w
    Fintype.card ι ≤ Module.finrank K T.range ∧
      Module.finrank K T.ker + Fintype.card ι ≤ Module.finrank K (ρ → V) ∧
      ∀ x₀ : ρ → V,
        T ⁻¹' {T x₀} =
          (fun z : ρ → V => x₀ + z) '' (T.ker : Set (ρ → V))

end CriticalEmbedding.ThirdBatch06
```

The first theorem only requires finite labels. The row type and the input space may be infinite. The dimension counts use finite rows and input dimension in the second theorem. Empty labels and empty row spaces are included. Each witness is a real/complex row covector in the application, even though neither theorem needs the characteristic or topology.

### Proof

Let E(x)(i)=qᵢ(x). Coercion of linear forms into functions is an injective linear map. Thus the qᵢ are linearly independent as functions. The pinned Mathlib lemma `span_flip_eq_top_iff_linearIndependent` in `Mathlib/LinearAlgebra/Dual/Lemmas.lean` identifies this with the fact that the range of E spans K^ι. This range is a linear subspace, hence E is onto, including for infinite-dimensional V. For each label choose tᵢ in K^ρ with wᵢ(tᵢ)=1 by rescaling a vector with nonzero evaluation. To interpolate y, for each row a choose xₐ with qᵢ(xₐ)=yᵢtᵢ(a) for all i by the same E. Then T(x)(i)=wᵢ(yᵢtᵢ)=yᵢ. This uses no common nonzero direction across different weights and works over finite fields as well.

For the full label family let π be evaluation at the labels e(i). Then π∘T is definitionally the operator on the selected readings and is onto. The restriction of π to T.range is onto K^ι. Use finrank monotonicity under surjection and `Module.finrank_fintype_fun_eq_card`; rank–nullity gives the kernel estimate. The displayed fiber equality follows by subtracting x₀ and applying additivity in each direction. Thus for an affine system with fixed constant term the fiber is either empty or a translate of precisely this kernel.

### Application, ownership, and source review

In the original producer's chart, take V=V₀, ρ=Fin r and J the applicable label set. For its selected labels, put qᵢ(δQ)=δQ(βᵢ,βᵢ) and wᵢ(y)=Σₐ(Λvᵢ)ₐ yₐ. If the original chart uses masked scores, put mᵢ in qᵢ instead. On the active set the equations have the same rank either way. This is exactly the derivative in the already frozen row-difference directions since all coordinates of vᵢ are fixed there. A selection of dim V₀ independent qᵢ with nonzero wᵢ gives rank(T)≥dim V₀. We do not produce those selected labels. The full P01.04.b, including the p−1 erasure and score spanning, remains with original #6. The four-direction and witness-parameter charges belong to its P01.04.c and also remain there. No change to the existing project DAG, hypotheses, or P01 ownership follows from this adapter.

Read original `SignedPencils/PROOF_BLUEPRINT.md`, `CONTINUATION_BATCH_3.md`, `NewBatch06/README.md`, all 12,115 file paths and 601 registration/report bodies as available at baseline. The first already states the whole geometric step as a proof obligation. Its published linear kernels, weak readings and Hardy/Koszul modules do not give this universal rank payment. Coefficients `AncillaryIncidenceNull` concerns vertical chart codimension and a parameter lift, `NullChartProjection` takes a lower-dimensional chart cover, and Stress `ReferenceSeedAvoidance` gives one parameter of a linear marked family. B06's physical Gram and spectral packages work downstream. The Mathlib `Module.Dual.exists_forall_ne_zero_of_forall_exists` requires an infinite field and a common testing vector; its proof cannot replace the finite-field interpolation here. The proposed leaf reuses the existing independence/flip span and dimension results. No mathematical failure of the original line 1615 follows from this check.

A simple independent check case is V=K², two coordinate scores, two rows, and weights given by the first and second coordinate separately. Then T reads two independently chosen entries of a two-by-two table. Over F₂ a stronger test uses three independent coordinate scores on V=F₂³, and weights x, y, x+y on F₂². All weights are nonzero but there is no single two-vector on which all three are nonzero; the theorem still gives surjectivity. With a zero selected weight, any output nonzero in that label cannot be attained.
