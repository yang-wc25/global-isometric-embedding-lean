import CriticalEmbedding.Feedback.PhysicalMovingProjection
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-!
# One physical source pays all three offset coefficients

The constant part of the moving stress is needed only by the
connection. The phase and derivative coefficients use its positive
orders at the sharper width. The inverse bound is taken directly
from the source, with no estimates on the derivatives of an inverse.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Smoothing NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
private abbrev liveTransportMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev liveTransportMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev liveTransportMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] liveTransportMapNorm liveTransportMapSeminorm liveTransportMapSpace

private abbrev liveTransportMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev liveTransportMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := liveTransportMapNorm A B
  infer_instance

attribute [local instance 2300] liveTransportMapOpNorm liveTransportMapTopology

private abbrev liveTransportDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2450] liveTransportDualSeminorm

private abbrev liveTransportFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev liveTransportFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2450] liveTransportFormNorm liveTransportFormSeminorm

private abbrev liveTransportFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2450] liveTransportFormSpace

private abbrev liveTransportReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2450] liveTransportReaderNorm

variable {n q : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Column" => CriticalEmbedding.E q
local notation "Pos" => {t : ℝ // 0 < t}

open Endpoint Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation

private theorem transport_divided_connection {a r g t b : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hg : 0 ≤ g) (positive : 0 < t) (fit : t ≤ b) :
    a*(r*(g/b)) ≤ (a*(r*g))/t := by
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg ha (mul_nonneg hr hg)) positive fit

/-- The same physical row controls the projection and the connection
throughout the charged set. The projection can use any fixed positive
metric. The witness for its right inverse is the Riesz one supplied by
the actual source. Neither the scale nor the point enters the prices. -/
theorem exists_physical_transport_projection (j : S ≃ₗ[ℝ] SymmetricSquare Model)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (J : ℕ) (R₀ R_B cG G₀ : ℝ) (hc : 0 < cG) (hg : 0 ≤ G₀) :
    ∃ cost : ℝ, 0 ≤ cost ∧ ∃ fee : ℝ, 0 ≤ fee ∧
    ∀ (b t : Pos), (t:ℝ) ≤ b → (t:ℝ) ≤ 1 →
    ∀ (Ω Z : Set Model), IsOpen Ω → Z ⊆ Ω →
    ∀ (μ F₀ E₀ : ℝ) (G : Model → Target)
      (frame : Model → Column →L[ℝ] Target) (strength : Model → Column →L[ℝ] Column),
    PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (J+1) cG G₀ R₀ R_B F₀ E₀ →
    let row := physicalMaterialShapeRow j μ G frame strength
    let P := fun x ↦ metricKernelProjection met (row x)
    ForcingJet J t Ω Z P fee ∧
    (∀ L : (S →L[ℝ] S) →L[ℝ] ℂ, ∀ k, 1 ≤ k → k ≤ J+1 → ∀ x ∈ Z,
      (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k (L ∘ P) x‖ ≤ ‖L‖*fee) ∧
    ∀ a : Model, ForcingJet J t Ω Z
      (homogeneousStress j G (fun _ ↦ a)) ((cost/(t:ℝ))*‖a‖) := by
  obtain ⟨Mrow,_,rows⟩ := exists_physical_material_slope_price (q:=q) j R₀
  obtain ⟨v,hv,full⟩ := exists_metricKernelProjection_field_jet_price
    (n:=n) (W:=Column) met positive R_B Mrow J
  obtain ⟨p,_,slope⟩ := exists_physical_moving_projection_price (q:=q) j met positive J R₀ R_B
  let R := (2:ℝ)^J*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^J*G₀^2) J
  have hr : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) _)
  have stressNonneg : 0 ≤ ‖integerFeedbackStressRead j‖ :=
    (integerFeedbackStressRead j).opNorm_nonneg
  let cost := ‖integerFeedbackStressRead j‖*((2:ℝ)^J*R*G₀)
  have front : 0 ≤ (2:ℝ)^J*R := mul_nonneg (by positivity) hr
  refine ⟨cost,mul_nonneg stressNonneg (mul_nonneg front hg),max v p,
    hv.trans (le_max_left _ _),?_⟩
  intro b t fit unit Ω Z op inside μ F₀ E₀ G frame strength geo row P
  have paid : ForcingJet J t Ω Z P v := by
    apply full t Ω Z row op inside geo.onto geo.rowSmooth
    · have derivative := rows J (J+1) le_rfl b t fit Ω Z μ cG G₀ R_B F₀ E₀
        G frame strength geo Ω Z op (Subset.refl _) inside (Subset.refl _)
      intro d hd hi x hx
      cases d with
      | zero => omega
      | succ k =>
        have price := derivative.budget.2.2 k (by omega) x hx
        rw [norm_iteratedFDeriv_fderiv] at price
        rw [pow_succ',mul_assoc]
        exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg t.property.le _) (norm_nonneg _))
          unit).trans price
    · intro x hx
      let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
      have pos (a : S) (ha : a ≠ 0) : 0 < riesz a a := real_inner_self_pos.mpr ha
      refine ⟨metricRowRightInverse riesz (row x),?_,geo.inverse x hx⟩
      apply ContinuousLinearMap.ext
      exact metricRowRightInverse_rightInverse riesz pos (row x) (geo.onto x (inside hx))
  refine ⟨paid.increase (le_max_left _ _),?_,?_⟩
  · have rates := (slope (J+1) le_rfl b t fit unit Ω Z μ cG G₀ F₀ E₀
      G frame strength geo Ω Z op (Subset.refl _) inside (Subset.refl _)).2.1
    intro L k hk hi x hx
    have reg : ContDiffAt ℝ k P x :=
      (paid.smooth.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
    rw [L.iteratedFDeriv_comp_left reg le_rfl]
    calc
      _ ≤ (t:ℝ)^(k-1)*(‖L‖*‖iteratedFDeriv ℝ k P x‖) :=
        mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _)
          (pow_nonneg t.property.le _)
      _ = ‖L‖*((t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k P x‖) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((rates k hk hi x hx).trans (le_max_right _ _)) (norm_nonneg _)
  · intro a
    exact (geo.harmonic_connection (b:=b) (w:=t) op inside hc hg fit a).increase
      (mul_le_mul_of_nonneg_right
        (transport_divided_connection stressNonneg
          front hg t.property fit) (norm_nonneg _))

#print axioms exists_physical_transport_projection
end CriticalEmbedding.Convergence
end
