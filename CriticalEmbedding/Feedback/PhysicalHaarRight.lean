import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings
import CriticalEmbedding.Feedback.PhysicalRightTransport

/-! Use the original registered columns on the product sheet. The
successor arity and the point of its projection are shared with the
radial Gaussian readings used to price the actual polynomial marks. -/
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04 Convergence.Smoothing
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped NativeRadialOperators

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}

local notation "Model" => CriticalEmbedding.E n

/-- Identical ambient readings from an original registered cell and
an elected sheet force equality of the physical right columns. -/
theorem MaterialHaarField.original_right {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {B₀ : Set (NativeMarkSource 96 k)} {O : Set Model} {radius : ℝ}
    {mark : Model → B₀ → MeanAngularMark n} {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    (sheet : MaterialHaarField N eb k B₀ O radius mark) (z : Model) (hz : z ∈ N.domain)
    {t : NativeMarkSource 96 k} (inside : (z,sheet.offset z + t) ∈ sheet.angular.guard)
    {ξ : StrongDual ℝ Model} {β : Fin 2 → StrongDual ℝ Model} (nz : ξ ≠ 0)
    (null : ∀ l, mixedStressPencil N.stress (N.row z) ξ (β l) = 0)
    {damping chirp : ChartForm Model}
    (same : sheet.gaussianParameters z t = (ξ,damping,chirp,
      N.groundVector z ξ (β 0),N.groundVector z ξ (β 1))) :
    let p := (z,sheet.offset z+t)
    sheet.frequency p = ξ ∧ sheet.angular.right p = β := by
  intro p
  have freq : sheet.frequency p = ξ := congrArg (fun a : RadialGaussianTuple n => a.1) same
  refine ⟨freq,?_⟩
  funext l
  have equal : N.groundVector z (sheet.frequency p) (sheet.angular.right p l) =
      N.groundVector z ξ (β l) := by
    fin_cases l
    · exact congrArg (fun a : RadialGaussianTuple n => a.2.2.2.1) same
    · exact congrArg (fun a : RadialGaussianTuple n => a.2.2.2.2) same
  have fresh : mixedStressPencil N.stress (N.row z) (sheet.frequency p)
      (sheet.angular.right p l) = 0 := (sheet.angular.physical p inside).1 l
  simpa only [div_one,one_smul] using
    N.recover_scaled_right N hz hz nz (null l) fresh (g:=1) zero_lt_one
      (freq.trans (one_smul ℝ ξ).symm) (equal.trans (one_smul ℝ _).symm)

#print axioms MaterialHaarField.original_right

variable {H : Type*} {μ : H → ∀ k,Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k,Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}

/-- The price is for both actual right columns on the whole physical
window, with no dependence on a sampled lattice point. -/
def MaterialHaarRoom.registeredRight (P : MaterialHaarRoom μ body N y) (B : ℝ) : Prop :=
  ∀ z ∈ P.window, ∀ l : Fin P.count, ∀ θ : body (P.sheet l) (P.arity l),
    let field := P.original l
    let p := (z,field.offset z + P.samplingRadius • θ.val)
    field.frequency p ≠ 0 ∧ ∀ j, ‖field.angular.right p j‖ ≤ B

/-- Transfer at the same angle on the successor sheet. Project the
body once, then use the two real vector components of the same
Gaussian identity. Neither component is reconstructed by choice. -/
theorem MaterialHaarRoom.RadialGaussianReadings.registered_right
    {P : MaterialHaarRoom μ body N y} {y' : Model} {N' : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
    {P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y'}
    {labels : Fin P.count ≃ Fin P'.count} (same : P.RadialGaussianReadings P' labels)
    (window : P'.window = P.window) (radius : P'.samplingRadius = P.samplingRadius)
    {r B : ℝ} (cap : P.samplingRadius ≤ r) (paid : P.registeredRight B) :
    P'.registeredRight ((1+r)^n * B) := by
  intro z hz label
  obtain ⟨l,rfl⟩ := labels.surjective label
  intro θ fresh q
  obtain ⟨change,bodyMap,reading⟩ := same.gaussian l
  let split := nativeRadialSourceSplit (P.arity l) (change.symm θ.val)
  let t : body (P.sheet l) (P.arity l) := ⟨split.1,(bodyMap θ).1⟩
  let a := 1 + P.samplingRadius/2 + P.samplingRadius*split.2
  have radial : -(1/2:ℝ) ≤ split.2 ∧ split.2 ≤ 1/2 := (bodyMap θ).2
  have lo := mul_le_mul_of_nonneg_left radial.1 P.radius_pos.le
  have hi := mul_le_mul_of_nonneg_left radial.2 P.radius_pos.le
  have span : a ∈ Icc 1 (1+r) := by
    refine ⟨?_,?_⟩ <;> dsimp only [a] <;> linarith only [lo,hi,cap]
  have pos := zero_lt_one.trans_le span.1
  have original : z ∈ P.window := by rwa [←window]
  obtain ⟨nz,bound⟩ := paid z original l t
  let old := P.original l
  let p := (z,old.offset z + P.samplingRadius • t.val)
  have equal : fresh.gaussianParameters z (P'.samplingRadius • θ.val) =
      radialGaussianParameters n a (old.gaussianParameters z (P.samplingRadius • t.val)) := by
    refine (congrArg (fun x : ℝ => fresh.gaussianParameters z (x • θ.val)) radius).trans ?_
    have gate : 0 < 1 + P.samplingRadius/2 +
        (nativeRadialSourceSplit (P.arity l) (change.symm (P.samplingRadius • θ.val))).2 := by
      simpa only [a,split,map_smul,Prod.smul_snd,smul_eq_mul] using pos
    simpa only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
      reading z (P.samplingRadius • θ.val) gate
  have freq : fresh.frequency q = a • old.frequency p :=
    congrArg (fun x : RadialGaussianTuple n => x.1) equal
  have vectors (i : Fin 2) : fresh.angular.realGround i q =
      radialGroundGain n a • old.angular.realGround i p := by
    fin_cases i
    · exact congrArg (fun x : RadialGaussianTuple n => x.2.2.2.1) equal
    · exact congrArg (fun x : RadialGaussianTuple n => x.2.2.2.2) equal
  exact N.prepaid_radial_right N' (P.inDomain original) (P'.inDomain hz) nz
    (old.angular.physical p (old.inside z original t)).1
    (fresh.angular.physical q (fresh.inside z hz θ)).1 span freq vectors bound

#print axioms MaterialHaarRoom.RadialGaussianReadings.registered_right
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
