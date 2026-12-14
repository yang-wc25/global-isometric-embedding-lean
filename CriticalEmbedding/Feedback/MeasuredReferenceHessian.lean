import CriticalEmbedding.Convergence.PhysicalCarrierGeometry

/-!
# Reference Hessians at the measured amplitudes

The positive rows of the selected graph supply the first two stages
without changing either threshold. A centered Hessian row of order k
uses installation row k + 1. Later orders use compactness of that same
reference on the original observations and are paid before the trace.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Smoothing

private abbrev paidReferenceMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev paidReferenceMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev paidReferenceMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] paidReferenceMapNorm paidReferenceMapSeminorm paidReferenceMapSpace

private abbrev paidReferenceMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev paidReferenceMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := paidReferenceMapNorm A B
  infer_instance

attribute [local instance 2300] paidReferenceMapOpNorm paidReferenceMapTopology

private abbrev paidReferenceLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2450] paidReferenceLinearSeminorm

private abbrev paidReferenceSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] paidReferenceSecondSeminorm

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {x : ℝ // 0 < x}

/-- Retain the actual early prices and refine only the later orders.
No state, packet or width enters the choice of the returned prices. -/
theorem exists_measured_reference_hessian (A : BufferedScalarAtlas idx n M)
    (c : idx → Model) (s : Pos) (blocks : ℕ → TransferBlock) (orders : ℕ → ℕ)
    (F : M → Target) (smooth : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ F)
    (G : ℕ) (high : max 2 (max (orders 0) (orders 1) + 1) ≤ G)
    (rows : ∀ i : idx, ∀ z ∈ A.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (F ∘ ((A.chart i).symm : Model → M)) (c i) s) z‖ ≤ 1/2)
    (entry : ℕ → ℝ) (live : ∀ r, 0 < entry r) :
    NativeReferenceSecondThird A c s (1/2) F ∧
    ∃ cap : ℕ → ℝ, (∀ r, 0 < cap r ∧ cap r ≤ entry r) ∧
      (∀ r, r ≤ 1 → cap r = entry r) ∧
      ∀ r (p : PhysicalIterationState (n:=n) (M:=M)), p.amplitude ≤ cap r →
      ∀ i : idx, ∀ k ≤ orders r, ∀ z ∈ A.observationSet c s i,
        (p.width*p.amplitude^(blocks r).ε)^(k-1)*
          ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
            (nativePosition (F ∘ ((A.chart i).symm : Model → M)) (c i) s)) z‖ ≤ 1 := by
  have low : NativeReferenceSecondThird A c s (1/2) F := by
    intro i z hz
    exact ⟨rows i z hz 1 le_rfl (by omega),rows i z hz 2 (by omega) (by omega)⟩
  choose late positive read using fun r : ℕ ↦
    exists_later_carrier_reference_hessian A c s F smooth (1/2) low (orders r) (blocks r).ε_pos
  let cap := fun r : ℕ ↦ if r ≤ 1 then entry r else min (entry r) (late r)
  refine ⟨low,cap,?_,fun _ hr ↦ if_pos hr,?_⟩
  · intro r
    by_cases first : r ≤ 1
    · rw [show cap r = entry r from if_pos first]
      exact ⟨live r,le_rfl⟩
    · rw [show cap r = min (entry r) (late r) from if_neg first]
      exact ⟨lt_min (live r) (positive r),min_le_left _ _⟩
  intro r p paid i k hk z hz
  by_cases first : r ≤ 1
  · have order : k+1 ≤ G := by
      rcases (show r = 0 ∨ r = 1 by omega) with eq | eq
      · rw [eq] at hk
        omega
      · rw [eq] at hk
        omega
    let f := nativePosition (F ∘ ((A.chart i).symm : Model → M)) (c i) s
    let b := p.width*p.amplitude^(blocks r).ε
    have pos : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
    have unit : b ≤ 1 :=
      (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
        (Real.rpow_le_one p.positive.le p.small.le (blocks r).ε_pos.le)
    change b^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ f)) z‖ ≤ 1
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    have row := rows i z hz (k+1) (by omega) order
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ pos.le unit)).trans
      (row.trans (by norm_num))
  · have within : p.amplitude ≤ late r := paid.trans
      ((show cap r = min (entry r) (late r) from if_neg first).le.trans (min_le_right _ _))
    exact (read r p.amplitude p.width p.positive within p.width_pos p.width_le_one i z hz k hk).trans
      (max_le (by norm_num) le_rfl)

#print axioms exists_measured_reference_hessian
end CriticalEmbedding.Convergence
end
