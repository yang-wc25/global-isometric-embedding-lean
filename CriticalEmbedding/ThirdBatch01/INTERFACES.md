# Fixed first-packet interfaces

Namespace: `CriticalEmbedding.ThirdBatch01`. This is an interface reference, not an additional Lean module or a proof by assumption. The original local stage-one boundaries are in README.md and Issue #1 comment 7460519624. These are the public heads verified by the first packet; each theorem requires its actual producer body and dependencies.

## MovingRegisterRestriction.lean

```lean
variable {K M N : Type*} [Field K] [Fintype M] [Fintype N]

def registerFormPullback (A : Matrix M N K) : Matrix M M K →ₗ[K] Matrix N N K :=
  (mulRightLinearMap N K A).comp (mulLeftLinearMap M K A.transpose)

/-- All restrictions and rank tests use the same selected columns of the register. -/
def RegisterRestrictionAt (A : Matrix M N K) {r : ℕ} (i : Fin r ↪ M) (j : Fin r ↪ N) : Prop :=
  let P := A.submatrix i j
  let C := A.submatrix id j
  let B := P⁻¹ * A.submatrix i id
  ∃ (L : Matrix (Fin r) M K) (R : Matrix N (Fin r) K),
    A = C * B ∧ L * C = 1 ∧ B * R = 1 ∧
    (∀ Q : Matrix M M K,
      registerFormPullback C Q = (registerFormPullback A Q).submatrix j j ∧
      (registerFormPullback A Q).rank = (registerFormPullback C Q).rank) ∧
    (∀ D : Matrix (Fin r) (Fin r) K, registerFormPullback C (registerFormPullback L D) = D) ∧
    (∀ D : Matrix (Fin r) (Fin r) K, D.IsSymm → (registerFormPullback L D).IsSymm) ∧
    (∀ k : ℕ, registerFormPullback C ''
        {Q : Matrix M M K | Q.IsSymm ∧ (registerFormPullback A Q).rank ≤ k} =
      {D : Matrix (Fin r) (Fin r) K | D.IsSymm ∧ D.rank ≤ k})
```

```lean
theorem registerRestrictionAtPivot (A : Matrix M N K) {r : ℕ} (i : Fin r ↪ M)
    (j : Fin r ↪ N) (hpiv : (A.submatrix i j).det ≠ 0) (hr : A.rank ≤ r) :
    RegisterRestrictionAt A i j
```

```lean
theorem existsRegisterRestriction (A : Matrix M N K) :
    ∃ (i : Fin A.rank ↪ M) (j : Fin A.rank ↪ N),
      (A.submatrix i j).det ≠ 0 ∧ RegisterRestrictionAt A i j
```

## ParametricRootSeparation.lean

```lean
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
```

```lean
theorem exists_uniform_vertical_chord_lower (f : P × E → F) (p : P) (x : E)
    (hf : ContDiffAt ℝ 1 f (p, x))
    (hi : Function.Injective (fderiv ℝ (fun y : E ↦ f (p, y)) x)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 x,
      ∀ a ∈ U, ∀ y ∈ V, ∀ z ∈ V, c * ‖y - z‖ ≤ ‖f (a, y) - f (a, z)‖
```

```lean
theorem not_injective_vertical_fderiv_of_coalescing_collisions
    {ι : Type*} {l : Filter ι} [l.NeBot]
    (f : P × E → F) (p : P) (x : E) (hf : ContDiffAt ℝ 1 f (p, x))
    (a : ι → P) (y z : ι → E) (ha : Tendsto a l (𝓝 p))
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hsep : ∀ᶠ i in l, y i ≠ z i)
    (heq : ∀ᶠ i in l, f (a i, y i) = f (a i, z i)) :
    ¬ Function.Injective (fderiv ℝ (fun v : E ↦ f (p, v)) x)
```

## Analytic pivot chart and import paths

`CriticalEmbedding.ThirdBatch01.registerRestrictionAnalyticPivotChart` constructs one chart for the named pivot over an `RCLike` field. Its forward map is analytic everywhere and its inverse is analytic on the open target. The chart uses the fixed kernel of the ordinary-transpose pullback by `E`, restricted to symmetric forms. On the stratum `rank A = r`, the same chart carries the actual pullback rank test to the selected-coordinate rank test for every `k`. [Producer](MovingRegisterAnalyticPivot.lean)

The complex checks cover the empty pivot and the sign of `[I]ᵀ Q [I]`. The accepted anonymous real consumer retains the same complex chart, kernel, forward and inverse formulas, and all rank cylinders. It exhibits global real `C∞` regularity of the forward map and real `C∞` regularity of the inverse on `e.target`. Real-locus dimension bounds and the common numerical and raw parameter election remain obligations of the original Coefficients nodes. [Complex checks](AnalyticPivotChecks.lean) · [Real check](AnalyticPivotRealChecks.lean)

`ThirdBatch01.All` adds the public R6 import and thereby exposes R4 alongside R1–R3 and C1–C2. R5 is available by the legacy `ThirdBatch01.MovingRegisterKernelDimension` import, with `ThirdBatch01.KernelChecks` as its native consumer while G4 retains the legacy module format. The R6, aggregate and consumer records are indexed in the packet. [Release manifest](verification/analytic-pivot-release-manifest.json) · [Native records](verification/analytic-pivot-native-records.json)

## R6.F: a smooth family on an open parameter host (phase one)

Issue #1 comment 7465702482 registers one anonymous consumer of the accepted R6
chart, with complete declaration and local dependency steps in
[AnalyticPivotFamilyCheckPlan.md](AnalyticPivotFamilyCheckPlan.md). For an arbitrary
real normed parameter space P, an open O and a matrix family A smooth only on O,
the intended chart keeps p itself as its first coordinate. Its forward map is
smooth on O times the symmetric-form space; its inverse is smooth on the actual
pivot target. Both all-k rank sets retain rank(A(p)) = r. The concrete family A,
the held/raw equations and downstream dimension estimates remain obligations of
the original Coefficients host. This is not a new generic pullback theorem and
does not change the public namespace. At this phase-one publication the future
consumer and its private audit query have no proof body or native result.

## Accepted anonymous R6.F consumer

`AnalyticPivotFamilyChecks.lean` consumes `registerRestrictionAnalyticPivotChart` for an arbitrary real normed host P, an open O and only `ContDiffOn ℝ ∞ A O`. Its 1863-byte published header is unchanged. The resulting open partial homeomorphism has source/target defined using the same p in O and the same nonzero selected minor of A(p). It is smooth forward on O × univ and smooth backward on its target; both coordinate directions literally preserve p. The same fixed complement Z and the rank-set image equality for every k are retained with rank A(p)=r on both sides. There is no injectivity, submersion, finite-dimensionality or completeness assumption on P or A.

The canonical module contains one anonymous example, no new public name. Its targeted Lake build and its reversibly renamed private query both actually exited 0. The latter checks the exact type and proof body and prints only the three standard axioms. [Identity and hashes](verification/analytic-family-query-identity.json) and [native acceptance](verification/analytic-family-release-manifest.json) specify the checked source. This interface supplies smooth coordinate transport; it does not supply a dimension theorem or the paper's actual raw-parameter election.

## A1: fixed affine point in a constructible spectral image (phase one)

The registered planned public name is `CriticalEmbedding.ThirdBatch01.pointToPoint_mem_comap_rename_image_iff`. Its complete header is frozen in [AffinePointProjectionPlan.md](AffinePointProjectionPlan.md), with the exact text also in [the header record](verification/affine-point-projection-head.lean.txt). For independent finite coordinate types I,J and one algebraically closed field K, it identifies pointToPoint(x) in comap(rename Sum.inl) applied to S with existence of y in the same K such that pointToPoint(Sum.elim x y) belongs to S. S is constructible; x is fixed throughout. This is a statement to prove, with no canonical implementation or native acceptance at phase one. The final theorem's original scopes and quantifiers remain unchanged.

## A1 candidate checkpoint — no accepted interface change

The frozen `pointToPoint_mem_comap_rename_image_iff` contract now has a 4160-byte proof candidate and a 411-byte proposed importing type/axiom query, both archived as text under `verification/affine-point-candidate-01/`. Its 960-byte complete head is unchanged. The single actual A1 lock opportunity returned wrapper 75 before any native command; no successful build or axiom output is claimed. The 1276-byte anonymous Chevalley consumer adds `Mathlib.RingTheory.Spectrum.Prime.Chevalley` only to that uncompiled consumer, not to the frozen producer or its validation closure. The NI1 specialization and existing owners' remaining moving-data obligations are documented in [the consumer handoff](AffinePointProjectionConsumerHandoff.md). No public declaration, accepted hypothesis or aggregate import changes in this checkpoint.

## SR1: parameter direction in the actual normal spray (phase one)

[NormalSprayParameterCheckPlan.md](NormalSprayParameterCheckPlan.md) freezes
one anonymous consumer with the exact upstream pointwise radius, cutoff and
radial hypotheses. At a specified y and normal-valued K it chooses one ambient
a and proves, for every u, the derivative at s = 0 of the original
`referenceNormalSphereSpray ... (s • a) 1 y u` is K u. The point, initial
coefficient and radius are unchanged; the raw parameter is varied at time 1.
A local scaling equality transports the existing fixed-a time derivative.

No public symbol, family of differently indexed choices, or complete
P01.01.e implementation is introduced. This phase contains the declaration
and reviews only; proof and native acceptance are pending. A1, previously
accepted R1–R6/C1–C2 components, upstream source files and `All.lean` are
unchanged.
