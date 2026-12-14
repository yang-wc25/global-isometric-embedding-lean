import CriticalEmbedding.Feedback.PhysicalMovingProjection
import CriticalEmbedding.Feedback.MovingTaylorRemainder

/-!
# Taylor estimates for the live material projection

The derivative here acts on the translated polynomial in the original
coordinates. The two tests therefore price one error and its actual
derivative along the same segment. Only the derivative loses the extra
factor of the purchased width.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Smoothing NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
private abbrev materialTaylorMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialTaylorMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialTaylorMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] materialTaylorMapNorm materialTaylorMapSeminorm materialTaylorMapSpace

private abbrev materialTaylorMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev materialTaylorMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := materialTaylorMapNorm A B
  infer_instance

attribute [local instance 2300] materialTaylorMapOpNorm materialTaylorMapTopology


variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

private theorem translated_projection_differential
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Model → V} {O : Set Model} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ f O)
    (p : ℕ) (z : Model) (hz : z ∈ O) :
    EqOn (fderiv ℝ (fun y ↦ f y - frechetTaylor f (p+1) z (y-z)))
      (fun y ↦ fderiv ℝ f y - frechetTaylor (fderiv ℝ f) p z (y-z)) O := by
  intro y hy
  have gradient : HasFDerivAt (fun w ↦ frechetTaylor f (p+1) z (w-z))
      (frechetTaylor (fderiv ℝ f) p z (y-z)) y := by
    have shift : HasFDerivAt (fun w ↦ w-z) (ContinuousLinearMap.id ℝ Model) y :=
      (hasFDerivAt_id y).sub_const z
    exact (primaryTaylor_hasFDerivAt op smooth hz p (y-z)).comp y shift
  exact (((smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.sub
    gradient).fderiv

/-- A common finite order is enough even if the observing order
exceeds the degree of the frozen polynomial. -/
theorem moving_taylor_differential_jet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : Model → V} {O : Set Model} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ f O)
    (J p : ℕ) (z v : Model) (t d δ : Pos) (observe : (δ:ℝ) ≤ d) (fit : (d:ℝ) ≤ t)
    (C : ℝ) (hC : 0 ≤ C) :
    let x := z+(d:ℝ) • v
    let path := segment ℝ z x
    let err := fun y ↦ f y - frechetTaylor f (p+1) z (y-z)
    path ⊆ O →
    (∀ k, 1 ≤ k → k ≤ max J (p+1)+1 → ∀ y ∈ path,
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k f y‖ ≤ C) →
    ForcingJet (J+1) δ O {x} err
      (C*(t:ℝ)*((d:ℝ)/t)^(p+2)*(max 1 ‖v‖)^(p+2)) ∧
    ForcingJet J δ O {x} (fderiv ℝ err)
      (C*((d:ℝ)/t)^(p+1)*(max 1 ‖v‖)^(p+1)) := by
  intro x path err inside paid
  have regular : ContDiffOn ℝ ∞ (fderiv ℝ f) O := smooth.fderiv_of_isOpen op (by simp)
  have priced (k : ℕ) (hk : 1 ≤ k) (bound : k ≤ max J (p+1))
      (y : Model) (hy : y ∈ path) :
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ f) y‖ ≤ C/(t:ℝ) := by
    apply (le_div_iff₀ t.property).mpr
    rw [norm_iteratedFDeriv_fderiv,mul_right_comm,← pow_succ,Nat.sub_add_cancel hk]
    exact paid (k+1) (Nat.succ_pos k) (Nat.succ_le_succ bound) y hy
  have ds := moving_taylor_remainder_jet op regular J p z v t d δ observe fit
    (C/(t:ℝ)) (div_nonneg hC t.property.le) inside priced
  rw [div_mul_cancel₀ _ t.property.ne'] at ds
  have last : ({x} : Set Model) ⊆ O := singleton_subset_iff.mpr (inside (right_mem_segment ℝ z x))
  refine ⟨?_,ForcingJet.congr op last ds (translated_projection_differential op smooth p z
    (inside (left_mem_segment ℝ z x)))⟩
  apply moving_taylor_remainder_jet op smooth (J+1) (p+1) z v t d δ observe fit C hC inside
  exact fun k hk bound ↦ paid k hk (by omega)

/-- The price is fixed from the row constants and the two finite
orders. No field, frame, observation point or installation width enters
the choice. The inverse is only charged along the actual segment. -/
theorem exists_physical_projection_taylor_price (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J p : ℕ) (R₀ R_B : ℝ) :
    ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ (N : ℕ), max J (p+1)+1 ≤ N → ∀ (b : ℝ) (t : Pos), (t:ℝ) ≤ b → (t:ℝ) ≤ 1 →
    ∀ (Ω Z : Set Model) (μ cG G₀ F₀ E₀ : ℝ)
      (G : Model → Target) (frame : Model → Column →L[ℝ] Target)
      (strength : Model → Column →L[ℝ] Column),
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
    ∀ O : Set Model, IsOpen O → O ⊆ Ω →
      ∀ (z v : Model) (d δ : Pos), (δ:ℝ) ≤ d → (d:ℝ) ≤ t →
      let x := z+(d:ℝ) • v
      let path := segment ℝ z x
      let row := physicalMaterialShapeRow j μ G frame strength
      let P := fun y ↦ metricKernelProjection met (row y)
      let err := fun y ↦ P y - frechetTaylor P (p+1) z (y-z)
      path ⊆ O → path ⊆ Z →
      ForcingJet (J+1) δ O {x} err
        (fee*(t:ℝ)*((d:ℝ)/t)^(p+2)*(max 1 ‖v‖)^(p+2)) ∧
      ForcingJet J δ O {x} (fderiv ℝ err)
        (fee*((d:ℝ)/t)^(p+1)*(max 1 ‖v‖)^(p+1)) := by
  obtain ⟨fee,nonneg,buy⟩ := exists_physical_moving_projection_price (q:=q) j met positive
    (max J (p+1)) R₀ R_B
  refine ⟨fee,nonneg,?_⟩
  intro N high b t small unit Ω Z μ cG G₀ F₀ E₀ G frame strength geo O op domain
    z v d δ observe fit x path row P err inside samples
  have slopes := buy N high b t small unit Ω Z μ cG G₀ F₀ E₀ G frame strength geo
    O path op domain inside samples
  have smooth : ContDiffOn ℝ ∞ P O :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const (geo.rowSmooth.mono domain)
      (fun _ _ ↦ positive) (fun y hy ↦ geo.onto y (domain hy))
  exact moving_taylor_differential_jet op smooth J p z v t d δ observe fit fee nonneg
    inside slopes.2.1

#print axioms moving_taylor_differential_jet
#print axioms exists_physical_projection_taylor_price
end CriticalEmbedding.Convergence
end
