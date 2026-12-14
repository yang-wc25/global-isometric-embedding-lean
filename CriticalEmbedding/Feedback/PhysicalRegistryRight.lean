import CriticalEmbedding.Feedback.PhysicalTemplateRight
import CriticalEmbedding.Feedback.PhysicalHaarRight

/-! The compact cell price is converted to one uniform bound over
a finite registry before any actual normal field or Haar menu is
given. Matching only requires the original Gaussian readings. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress Bundle Manifold Set Function Module Filter Topology GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 GlobalEmbedding.Upgrade NewBatch01 NewBatch06
open scoped Classical ContDiff BigOperators TensorProduct InnerProductSpace Matrix.Norms.Elementwise
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev registryMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev registryMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev registryMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] registryMapNorm registryMapSeminorm registryMapSpace

private abbrev registryMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev registryMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := registryMapNorm A B
  infer_instance

attribute [local instance 2300] registryMapOpNorm registryMapTopology

variable {n h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "Model" => CriticalEmbedding.E n
open MeasureTheory Metric SignedPencils.P04
variable {A₁ : Type*} [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [FiniteDimensional ℝ A₁]
  {ambient paid : ℕ} {embed : M→CriticalEmbedding.E ambient}
  {B₁ : Set A₁} {material : A₁→M}
  {names₁ : Fin h ≃ Fin paid ⊕ (Unit ⊕ Fin (ambient-n))}
local notation "Out₁" => CriticalEmbedding.E h
local notation "Full₁" => (CriticalEmbedding.E (paid+1) × CriticalEmbedding.E ambient)
local notation "Stem₁" => (A₁ × (Out₁ →L[ℝ] Out₁))
local notation "Raw₁" => (Stem₁ × ((Fibre →L[ℝ] Out₁) × (Model →L[ℝ] Fibre →L[ℝ] Out₁)))
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
open scoped NativeRadialOperators

/-- A common positive radius and the two column prices for every
original and radial draw of the given finite templates. The ambient
ground vectors determine the covectors, even when two normal frames
or two solution bases were used for the matched Gaussian read. -/
theorem ReferenceOutputRoom.SamplingTemplate.charge_haar_reading
    {slots : Type*} [Fintype slots]
    {tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model} {metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre}
    {basis : Basis (Fin n) ℝ Model}
    {packet : A₁ → Fibre →L[ℝ] Full₁} {angular : A₁ → Model →L[ℝ] Fibre →L[ℝ] Full₁}
    {stress : A₁ → Fibre} {sign : A₁ → ℝ} {r₀ : ℝ} (pos : 0 < r₀)
    {law : B₁ → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : B₁ → ∀ d, Set (NativeMarkSource 96 d)}
    (rooms : slots → ReferenceOutputRoom embed B₁ material names₁)
    (T : ∀ s, ReferenceOutputRoom.SamplingTemplate (rooms s) tensor metric basis packet angular
      stress sign law body r₀)
    (cp : ContinuousOn packet B₁) (ca : ContinuousOn angular B₁)
    (compact : ∀ x d, IsCompact (body x d)) {prior : ℝ} (priorPos : 0 < prior) :
    let δ := min prior (r₀/2)
    let anchors := fun s => (rooms s).core ×ˢ orthogonalOutputActions Out₁
    let nominal := fun s (z : Stem₁) =>
      (z,(outputOrbitShape ((rooms s).shape packet) z,outputOrbitJet ((rooms s).jet angular) z))
    0 < δ ∧ δ ≤ prior ∧ ∃ B > (0:ℝ),
    ∀ {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
      {N : NormalMeanChart Fibre h F e σ} {y : Model} (P : MaterialHaarRoom law body N y),
    N.stress = tensor → P.samplingRadius ≤ r₀ →
    (∀ z ∈ P.window, ∀ j : Fin P.count, ∀ θ : body (P.sheet j) (P.arity j),
      ∃ s, ∃ k : (T s).centers, ∃ l : anchors s, l ∈ (T s).window k ∧
        ∃ stem : Stem₁,
        let w := (stem,N.row z,fderiv ℝ N.row z)
        dist w (nominal s l.val) ≤ δ ∧
        ∃ t ∈ body ⟨k.val.val.1,(rooms s).subset k.val.property.1⟩ ((T s).cell k).d,
          let c := (T s).cell k
          let p := (w,c.sectionPoint w + P.samplingRadius • t)
          let ξ := ((T s).source k.val).chart (1,c.angle p)
          let coord := EuclideanSpace.equiv (Fin n) ℝ
          (P.original j).gaussianParameters z (P.samplingRadius • θ.val) =
            (ξ,markHessianForm (c.hessian p) coord Complex.imCLM,
              markHessianForm (c.hessian p) coord Complex.reCLM,
              N.groundVector z ξ (c.right p 0),N.groundVector z ξ (c.right p 1))) →
    P.registeredRight B ∧
    ∀ {N' : NormalMeanChart Fibre h F e σ} {y' : Model}
      (P' : MaterialHaarRoom (nativeRadialLaws law) (nativeRadialBodies body) N' y')
      (labels : Fin P.count ≃ Fin P'.count),
    P.RadialGaussianReadings P' labels → P'.window = P.window →
    P'.samplingRadius = P.samplingRadius → P'.registeredRight ((1+r₀)^n * B) := by
  classical
  intro δ anchors nominal
  choose B bp charge using fun s => (T s).registered_right_price cp ca compact
  let total := 1 + ∑ s, B s
  have good : 0 < total :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun s _ => (bp s).le)
  refine ⟨lt_min priorPos (half_pos pos),min_le_left _ _,total,good,?_⟩
  intro F e σ N y P stressEq cap reading
  have paidAll : P.registeredRight total := by
    intro z hz j θ field point
    obtain ⟨s,k,l,hl,stem,close,t,ht,equal⟩ := reading z hz j θ
    let w := (stem,N.row z,fderiv ℝ N.row z)
    let c := (T s).cell k
    let p := (w,c.sectionPoint w + P.samplingRadius • t)
    let ξ := ((T s).source k.val).chart (1,c.angle p)
    obtain ⟨_,nz,bound,physical⟩ := charge s k l hl w (close.trans (min_le_right _ _))
      P.samplingRadius ⟨P.radius_pos.le,cap⟩ t ht
    have kernel (i : Fin 2) : mixedStressPencil N.stress (N.row z) ξ (c.right p i) = 0 := by
      rw [stressEq]
      exact physical.1 i
    obtain ⟨freq,pair⟩ := field.original_right z (P.inDomain hz) (field.inside z hz θ)
      nz kernel equal
    refine ⟨fun h₀ => nz (freq.symm.trans h₀),?_⟩
    intro j₀
    rw [pair]
    exact (bound j₀).trans ((Finset.single_le_sum (f:=B) (fun i _ => (bp i).le)
      (Finset.mem_univ s)).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨paidAll,?_⟩
  intro N₁ y₁ P₁ labels same dom radius
  exact same.registered_right dom radius cap paidAll

#print axioms ReferenceOutputRoom.SamplingTemplate.charge_haar_reading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
