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

## TB01.SR1.L: actual normal path at fixed time one

Scope: one anonymous application in the planned `NormalSprayLineChecks.lean`, under the existing SR1 plan and registration [7470554057](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7470554057). The exact head below is 1155 UTF-8 bytes including its final LF; Git blob `391a0fa003f6617b94af6e13acbc5fde912a0039`, SHA-256 `ebc197de6a62891c8c506e84e9f5a06c248ff2845be919182fb9db7e78ac0655`. No public theorem or proof body is introduced by this interface record.

```lean
import CriticalEmbedding.Stress.ReferenceNormalSphereSpray

open Manifold GlobalEmbedding.Paper CriticalEmbedding.Stress

universe u v w z

example {E : Type u} {H : Type v} {M : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M)
    (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : Y) (hc : χ y = 1)
    (hA : ∀ u, A y u ∈ normalSpace (I := I) f (π y))
    (K : EuclideanSpace ℝ (Fin 4) →L[ℝ] normalSpace (I := I) f (π y))
    (hK : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ)
      ((A y).codRestrict (normalSpace (I := I) f (π y)) hA).toLinearMap K.toLinearMap = 0) :
    ∀ (s : ℝ) (u : EuclideanSpace ℝ (Fin 4)),
      referenceNormalSphereSpray (I := I) f π R χ A
          (s • ((normalSpace (I := I) f (π y)).subtypeL.comp K)) 1 y u =
        ↑(coefficientSpherePath (R y)
          ((A y).codRestrict (normalSpace (I := I) f (π y)) hA).toLinearMap K.toLinearMap s u)
```

The actual raw direction is prescribed before both quantifiers. The normal-space restriction uses the stated `hA`; all radial and norm calculations use its inherited structure. Radius positivity is unnecessary for this equality, which makes no initial-value, derivative, energy-level or rank claim. The complete family obligations remain in the original owner's graph.

## TB01.SR1.R: the existing rotation sends the original columns to the actual path

The planned `NormalSprayRotationChecks.lean` is one anonymous application under [7471539713](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7471539713) and the existing SR1 plan. Its frozen head is 735 UTF-8 bytes including the final LF, Git `11444dfab110e2b9fdfd674bf668e80cb9a3c9f1`, SHA-256 `b5c2fde69c6407ddf14803173b51321f5ac4fc6618b7568c380376d14080cf14`. The head is not a new public declaration or a proof.

```lean
import CriticalEmbedding.Stress.NonpolarHeights
import CriticalEmbedding.Stress.SphereHemisphereChart
import CriticalEmbedding.Installation.PulseRotation

open CriticalEmbedding.Stress CriticalEmbedding.Installation
open scoped BigOperators

universe u

example {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (hR : 0 < R) (A H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (hA : (∑ i : Fin 4, ‖A (EuclideanSpace.single i 1)‖ ^ 2) = R ^ 2)
    (hH : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) A H = 0) :
    ∀ t : ℝ,
      let a := fourEnergyColumns A
      let P := fourEnergyColumns (coefficientSpherePath R A H t)
      PulseRotation.rotation (R⁻¹ • a) (R⁻¹ • P) a = P
```

Here P is defined from the original A, H and t. The positive radius and physical energy equation are explicit. The path-to-hemisphere identity and the existing rotation's unit/denominator premises are obligations inside the future proof body. No finite dimension, completeness, rank, orientation, frame or nonzero tangent is assumed. The same existing rotation can be identified with `lineRotation` once its unit and denominator hypotheses are proved; the displayed interface states its action on a. This local check does not implement the original owner's entire slow family.

## TB01.SR1.O: joint smoothness of the same ambient four-column operator

The anonymous consumer planned in `NormalSprayOperatorChecks.lean` is registered under [7472356765](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7472356765). The frozen complete head below is 1669 UTF-8 bytes including its final LF, Git `18f1e5b6a8800f76cf07b63cadf13cca947823f2`, SHA256 `ed08d0515cd4e03c70f0f896502d386d8da28f74a47862e7ab8842be3baa7646`. There is no body at this stage.

```lean
import CriticalEmbedding.Stress.ReferenceNormalSphereSpray
import GlobalEmbedding.Paper.ManifoldFiniteOperatorSmoothness

open Manifold CriticalEmbedding.Stress
open scoped ContDiff

universe u v w u' v' w'

example {E : Type u} {H : Type v} {M : Type w} {EY : Type u'} {HY : Type v'} {Y : Type w'}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
    {N : ℕ} (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : Y → ℝ)
    (A : Y → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x))
    (hπ : ContMDiff IY I ∞ π) (hR : ∀ y, 0 < R y)
    (hRs : ContMDiff IY 𝓘(ℝ) ∞ R) (hχ : ContMDiff IY 𝓘(ℝ) ∞ χ)
    (hAs : ContMDiff IY
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ A) :
    ContMDiff ((𝓘(ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))).prod IY)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞
      (fun z : (ℝ × (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N))) × Y ↦
        LinearMap.toContinuousLinearMap
          (referenceNormalSphereSpray (I := I) f π R χ A z.1.2 z.1.1 z.2))
```

The exact same z supplies raw a, real t and slow y to every vector evaluation. Finite-dimensionality of the operator input is automatic from Fin 4. No finite-dimensional or boundaryless assumption is imposed on Y. The target is the fixed ambient CLM space, so a smooth varying normal-bundle morphism remains a separate original obligation. The proof is a direct application of the existing per-vector joint theorem and the existing finite-domain operator iff; no public producer is added.
