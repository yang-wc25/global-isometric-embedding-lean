import CriticalEmbedding.Feedback.MeasuredTerminalRows

/-!
# All later orders of the same material frame

The chosen compact sample set and actual frame are fixed before any
state. The installation pays the unweighted entries up to its booked
order. At later stages the positive width power pays all extra entries
for the frame, held strength, normalized rows and unnormalized columns.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.PolarGap Correction.Phase1 Correction.IntegerCarriers NewBatch09
open CriticalEmbedding.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n q : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Q" => CriticalEmbedding.E q
local notation "Form" => Model →L[ℝ] Model →L[ℝ] ℝ
set_option backward.isDefEq.respectTransparency false
private abbrev frameLevelsMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev frameLevelsMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
private abbrev frameLevelsMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)
private abbrev frameLevelsMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)
attribute [local instance 2300] frameLevelsMapNorm frameLevelsMapSeminorm frameLevelsMapSpace frameLevelsMapOpNorm
@[reducible] private local instance frameLevelsDualNorm : NormedAddCommGroup (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance frameLevelsDualSpace : NormedSpace ℝ (Model →L[ℝ] ℝ) := inferInstance
@[reducible] private local instance frameLevelsFormNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance frameLevelsFormSpace : NormedSpace ℝ Form := inferInstance
@[reducible] private local instance frameLevelsSynthNorm : NormedAddCommGroup (Q →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance frameLevelsSynthSpace : NormedSpace ℝ (Q →L[ℝ] Form) := inferInstance

open Installation.FirstJetClass Installation.NativeAccelerationJets


private theorem fixed_material_levels {P I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype I] {O Z : Set Model} (opened : IsOpen O) (compact : IsCompact Z) (sample : Z ⊆ O)
    (table : I → Model → P) (smooth : ∀ i, ContDiffOn ℝ ∞ (table i) O)
    (J : ℕ) (first : 1 ≤ J) (price : ℝ)
    (paid : ∀ i k, k ≤ J → ∀ x ∈ Z, ‖iteratedFDeriv ℝ k (table i) x‖ ≤ price)
    (N : ℕ) {ε : ℝ} (rate : 0 < ε) :
    ∃ limit : ℝ, 0 < limit ∧
    ∀ (h u : ℝ), 0 < h → h ≤ 1 → (J < N → h ≤ limit) → 0 < u → u ≤ 1 →
      ∀ i k, k ≤ N → ∀ x ∈ Z,
      (u*h^ε)^(k-1)*‖iteratedFDeriv ℝ k (table i) x‖ ≤ max 1 price := by
  obtain ⟨cost,_,book⟩ := exists_fixed_source_weighted_table (fun _ : I ↦ Z)
    (fun _ ↦ compact) table (fun i _ hx ↦ (smooth i).contDiffAt (opened.mem_nhds (sample hx))) 0 N
  have bound := book ε 1 rate zero_lt_one
  refine ⟨fixedSourceThreshold cost ε 1,bound.1,?_⟩
  intro h u hh unit allowed hu small i k hk x hx
  by_cases early : k ≤ J
  · have hb := mul_pos hu (Real.rpow_pos_of_pos hh ε)
    have hb₁ := (mul_le_of_le_one_left (Real.rpow_nonneg hh.le ε) small).trans
      (Real.rpow_le_one hh.le unit rate.le)
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb.le hb₁)).trans
      ((paid i k early x hx).trans (le_max_right _ _))
  · exact (bound.2.2 h u hh (allowed (by omega)) hu small 1 i k (by omega) hk x hx).trans
      (le_max_left _ _)

variable {O Z : Set (CriticalEmbedding.E n)} {μ R α F₀ E₀ V Rold : ℝ} {J : ℕ}
  {f : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)}
  {frame : CriticalEmbedding.E n → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E (criticalDim n)}
  {strength : CriticalEmbedding.E n → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q}

/-- A single late cutoff pays all four original tables on the same
sample. It is used only if the order exceeds the installed order. -/
theorem MeasuredFrameSamples.exists_material_level
    (base : MeasuredFrameSamples (n:=n) (q:=q) μ f frame strength O Z R α)
    (opened : IsOpen O) (compact : IsCompact Z) (sample : Z ⊆ O)
    (regular : ContDiffOn ℝ ∞ f O) (first : 1 ≤ J)
    (jets : MeasuredFrameJets 1 μ f frame strength Z J F₀ E₀ V Rold)
    (N : ℕ) {ε : ℝ} (rate : 0 < ε) :
    ∃ limit : ℝ, 0 < limit ∧
    ∀ (h u : ℝ), 0 < h → h ≤ 1 → (J < N → h ≤ limit) → 0 < u → u ≤ 1 →
      MeasuredFrameJets (u*h^ε) μ f frame strength Z N
        (max 1 F₀) (max 1 E₀) (max 1 V) (max 1 Rold) := by
  let ν := physicalShapeColumns frame strength
  have cols (i : Fin q) : ContDiffOn ℝ ∞ (ν i) O :=
    base.smooth.clm_apply (base.held.clm_apply contDiffOn_const)
  have rows := terminalSource_components opened μ f frame strength regular base.smooth base.held
    (fun x hx v ↦ base.normal x hx _)
  obtain ⟨bf,pf,rf⟩ := fixed_material_levels opened compact sample (fun _ : Unit ↦ frame)
    (fun _ ↦ base.smooth) J first F₀ (fun _ k hk x hx ↦ by
      simpa only [one_pow,one_mul] using (jets.1 k hk x hx).1) N rate
  obtain ⟨be,pe,re⟩ := fixed_material_levels opened compact sample (fun _ : Unit ↦ strength)
    (fun _ ↦ base.held) J first E₀ (fun _ k hk x hx ↦ by
      simpa only [one_pow,one_mul] using (jets.1 k hk x hx).2) N rate
  obtain ⟨bv,pv,rv⟩ := fixed_material_levels opened compact sample ν cols J first V
    (fun i k hk x hx ↦ by simpa only [one_pow,one_mul] using (jets.2 i k hk x hx).1) N rate
  obtain ⟨br,pr,rr⟩ := fixed_material_levels opened compact sample
    (fun i : Fin q ↦ normalizedNormalShapeRow μ f (ν i)) rows J first Rold
    (fun i k hk x hx ↦ by simpa only [one_pow,one_mul] using (jets.2 i k hk x hx).2) N rate
  refine ⟨min (min bf be) (min bv br),lt_min (lt_min pf pe) (lt_min pv pr),?_⟩
  intro h u hh unit paid hu small
  have left (late : J < N) : h ≤ min bf be := (paid late).trans (min_le_left _ _)
  have right (late : J < N) : h ≤ min bv br := (paid late).trans (min_le_right _ _)
  exact ⟨fun k hk x hx ↦
      ⟨rf h u hh unit (fun late ↦ (left late).trans (min_le_left _ _)) hu small () k hk x hx,
       re h u hh unit (fun late ↦ (left late).trans (min_le_right _ _)) hu small () k hk x hx⟩,
    fun i k hk x hx ↦
      ⟨rv h u hh unit (fun late ↦ (right late).trans (min_le_left _ _)) hu small i k hk x hx,
       rr h u hh unit (fun late ↦ (right late).trans (min_le_right _ _)) hu small i k hk x hx⟩⟩

/-- Refine the given price list before the failure search. In particular,
the installed first two entries remain unchanged. -/
theorem MeasuredFrameSamples.exists_material_grid
    (base : MeasuredFrameSamples (n:=n) (q:=q) μ f frame strength O Z R α)
    (opened : IsOpen O) (compact : IsCompact Z) (sample : Z ⊆ O)
    (regular : ContDiffOn ℝ ∞ f O) (first : 1 ≤ J)
    (jets : MeasuredFrameJets 1 μ f frame strength Z J F₀ E₀ V Rold)
    (blocks : ℕ → TransferBlock) (orders : ℕ → ℕ)
    (booked : ∀ r, r ≤ 1 → orders r ≤ J)
    (entry : ℕ → ℝ) (live : ∀ r, 0 < entry r) :
    ∃ cap : ℕ → ℝ, (∀ r, 0 < cap r ∧ cap r ≤ entry r) ∧
      (∀ r, orders r ≤ J → cap r = entry r) ∧ (∀ r, r ≤ 1 → cap r = entry r) ∧
      ∀ r (h u : ℝ), 0 < h → h ≤ 1 → h ≤ cap r → 0 < u → u ≤ 1 →
        MeasuredFrameJets (u*h^(blocks r).ε) μ f frame strength Z (orders r)
          (max 1 F₀) (max 1 E₀) (max 1 V) (max 1 Rold) := by
  choose limit positive read using fun r : ℕ ↦
    base.exists_material_level opened compact sample regular first jets (orders r) (blocks r).ε_pos
  let cap := fun r ↦ if orders r ≤ J then entry r else min (entry r) (limit r)
  have fixed (r : ℕ) (hr : orders r ≤ J) : cap r = entry r := ite_eq_left hr
  have later (r : ℕ) (hr : J < orders r) : cap r = min (entry r) (limit r) :=
    ite_eq_right (not_le.mpr hr)
  refine ⟨cap,?_,fixed,fun r hr ↦ fixed r (booked r hr),?_⟩
  · intro r
    rcases le_or_gt (orders r) J with early|late
    · rw [fixed r early]
      exact ⟨live r,le_rfl⟩
    · rw [later r late]
      exact ⟨lt_min (live r) (positive r),min_le_left _ _⟩
  intro r h u hh unit paid hu small
  exact read r h u hh unit (fun hr ↦ paid.trans ((later r hr).le.trans (min_le_right _ _))) hu small

#print axioms MeasuredFrameSamples.exists_material_level
#print axioms MeasuredFrameSamples.exists_material_grid
end CriticalEmbedding.Convergence
end
