# C02-NT proposed quantitative normal-offset chord leaf

Inspected project main `22fcd03a065211a384c9747eb23875d787b5e384`, manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d` (TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`). New owner scope is `CriticalEmbedding/ThirdBatch02/NormalTube/`. Proposed producer file `OffsetChord.lean`. One public declaration. This phase-one note precedes source creation and native compilation.

## Frozen proposed interface

```lean
namespace CriticalEmbedding.ThirdBatch02

open scoped Topology

theorem exists_local_normal_offset_chord_lower {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 2 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∃ U ∈ 𝓝 a,
      ∀ x ∈ U, ∀ y ∈ U, ∀ v w : F,
        v ∈ (LinearMap.range (fderiv ℝ f x).toLinearMap)ᗮ →
        w ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ →
        ‖v‖ ≤ r → c * ‖x - y‖ ≤ ‖(f x + v) - (f y + w)‖

end CriticalEmbedding.ThirdBatch02
```

Dependencies for the frozen producer are `CriticalEmbedding.NewBatch10.LocalImmersionCoercivity` and `Mathlib.Analysis.InnerProductSpace.Orthogonal`. The B10 import publicly reexports `Mathlib.Analysis.Calculus.ContDiff.RCLike`, `Mathlib.Analysis.Calculus.ContDiff.Comp` and inner product basics. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. GlobalEmbedding pin `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` supplies no implementation to this leaf. No new dependency or axiom.

## Mathematical proof

1. Apply `CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity` to the very same `f` with its derived C¹ hypothesis. It supplies `k>0` and `U₀∈𝓝 a` with `k‖x−y‖²≤⟨f(x)−f(y), Df(y)(x−y)⟩`.
2. `ContDiffAt.fderiv_right` (Comp, line 724) and `ContDiffAt.exists_lipschitzOnWith` (RCLike, line 130) applied to `Df` give `L:ℝ≥0` and `U₁∈𝓝 a` with `‖Df(y)−Df(x)‖≤L‖x−y‖` on `U₁`. Continuity of the norm of `Df` gives `U₂∈𝓝 a` with `‖Df(y)‖≤B=‖Df(a)‖+1`. All constants are chosen on the intersection `U=U₀∩U₁∩U₂` before both points and offsets. If desired, use only the open subneighborhood contained in this intersection.
3. Let `h=x−y`, `t=Df(y)h`, and `z=(f(x)+v)−(f(y)+w)`. Orthogonality gives `⟨w,t⟩=0` and `⟨v,Df(x)h⟩=0` by `LinearMap.mem_range_self` and `Submodule.inner_left_of_mem_orthogonal`. Hence `⟨v,t⟩=⟨v,(Df(y)−Df(x))h⟩`. Cauchy–Schwarz, the operator norm inequality and the preceding Lipschitz estimate give `|⟨v,t⟩|≤‖v‖ L ‖h‖²`.
4. Choose `r=k/(2(L+1))>0`, so `rL≤k/2`. Thus `(k/2)‖h‖²≤⟨z,t⟩≤‖z‖B‖h‖`. Take `c=k/(2B)>0`. The case `h=0` follows from nonnegativity; divide by the positive norm only when `h≠0`. No bound on `w` enters the estimate. In particular equality of the two offset points forces equality of their base points and then equality of their offsets. This gives quantitative local identification on a normal tube of any smooth immersion in a chosen sheet chart. It does not claim surjectivity onto a full ambient neighborhood, a global tube, or an endpoint isometric embedding.

## Overlap and position in the manuscript

TeX 111–120 invokes the normal tube of the same sheet of the transversal immersion, and TeX 223–231, 327–336 uses local chords of the actual height. The subleaf gives a uniform local inequality for two moving normal fibers, stable under arbitrary normal displacement at the far endpoint. The global push-off equation, its simple zeros, diagonal charts and compactness in L19–L21 remain with Reference owner `7415607827`. The C² hypotheses hold for the smooth immersion in TeX 111–120. They need separate verification for other proposed consumers using only the intermediate C¹ horizontal realization at TeX 291.

B10 T17 in `NewBatch10/LocalImmersionCoercivity.lean` (blob `65f72476ddbd37e08817ea56ee6c7a6e7000b873`) proves the single scalar unperturbed inequality in step 1. Its complete anonymous observer (blob `acec152c5ba4108f40d085863691974a83a88efb`) proves that an unperturbed chord in the normal fiber at its second endpoint forces `x=y`. Claim `7447871540`, publication `7448165353`, and B01's fixed handoff (blob `d9766884771c623f42144266b28248283f53eed1`, comment `7453710252`) confirm that interface and the original owner's subsequent obligations. B02 works with independent normal sections/cancellation and the tangent monomorphism; these are different hypotheses and outputs. Reference HeightCharts, HeightPathControl and HeightStability treat the original chord and arbitrary positional perturbations controlled by a difference Lipschitz norm. They would require regularity of a field of offsets and do not imply this theorem for independent normal vectors. Installation PolarGap and H1FixedCoverTransport control projectors of neighboring differential fields at one point. Their outputs are not displaced two-point estimates.

Duplication audit used the full pinned project tree, 601 Issue comments, both T17 files, its plan, Reference's complete 70-leaf table, the B01 handoff and pinned source. A supplemental targeted corpus of 141 Lean files includes all non-log Reference/NewBatch02/NewBatch10 Lean sources and relevant separation/height/normal/transport modules in Endpoint, Stress, Installation and NewBatch09. The checked complete fixed Mathlib and GlobalEmbedding source directories yielded no literal tubular/normal-disc/normal-offset theorem under those keywords. This is a targeted semantic audit, not a claim that all vendored mathematics was formally searched for equivalent propositions.

A C¹-only counterexample to the proposed *two-offset* conclusion is `f(t)=(t,|t|^(3/2))`. At `t=±s`, with `s>0`, the normals meet at `(0,s^(3/2)+2√s/3)`; the length of each offset tends to zero. The paper uses a smooth immersion here and this example gives no obstruction to its Theorem 1.

## Independent review of the H2 contraction at TeX 295–315

Suppose the same smoothed map has error `|Γ(f̂)(v,v)−g′(v,v)|≤B t g′(v,v)`, the selected debit satisfies `|H(v,v)|≤L t g′(v,v)`, and `t=A²`. For `K=B+L+1` choose the threshold first so `K t≤1/2`. Then `θ=1−Kt∈[1/2,1]` and `(1−θ²)/t=2K−K²t∈[3K/2,2K]`. For the actual contracted map `u₀=θ f̂`, the deficit is `(1−θ²)g′−H−θ²(Γ(f̂)−g′)`, by bilinearity of the Gram of its actual differential. Hence `(3K/2−L−B)t g′≤g′−H−Γ(u₀)≤(2K+L+B)t g′`, with positive lower coefficient independent of the requested final accuracy. If additionally `Bt≤1/2`, then `Γ(u₀)≥g′/8`; this uses the same map. A primitive presmoothing bound `‖d(f̂−f)v‖≤t√g′(v,v)` plus `Γ(f)=g′` implies `B=3` by expanding the square at `t≤1`. If the starting bound is measured in a chart C¹ norm, the fixed chart-to-metric comparison must be included. The separate C⁰ displacement estimate after scaling uses `sup‖f‖<∞` on the compact source. These estimates do not themselves construct a smoothing or pay the remaining deficit via H1. No counterexample to these steps was identified. The local argument here neither changes the absolute dimension threshold nor chooses a different endpoint map.

## Verification plan

Following separate coordination authorization, compile the producer in the pinned native toolchain, check its full type and `#print axioms`, then independently elaborate a consumer showing injectivity of the normal addition map on two small fibers. Preserve source fingerprints, actual command outputs, warnings and exit codes. At the time of this phase-one note no new Lean source or native check has been produced.
