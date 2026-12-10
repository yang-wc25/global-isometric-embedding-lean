import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! # The complete reader after the paid ordinary and pulse history

The weighted weak entries in the ordinary inventory suffice even when
their material weights vanish. They give the geometry used by the pulse
estimate, with the same post-state that supplies its fitted shape error.
-/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators Classical InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.DonorGramJets Installation.NativeAccelerationJets Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Convergence Convergence.Smoothing

variable {n p m k q J : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E p
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

variable (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
  (e : OpenPartialHomeomorph M X)
set_option Elab.async false in
/-- Cancel a nonzero weight only in the active summand. The ordinary
inner products and the true original unit conditions then give exactly
the bounds and the full normality of the current pulse acceleration. -/
theorem paid_pulse_seed_geometry (valid : bank.Valid (n:=n) data F)
    {Ω : ℕ → Set X} {base : FiniteInstallationFamily.Scale} {width : Fin m→FiniteInstallationFamily.Scale} {slope B a err C : ℝ}
    (old : FiniteInstallationFamily.OrdinaryPrefixBound J m (data.inChart e) (bank.inChart e) (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x) (F ∘ (e.symm : X → M)) Ω base width slope B a err C) :
    let st := FiniteInstallationFamily.ordinaryPrefix (n:=n) (data.inChart e) (bank.inChart e) (F ∘ (e.symm : X → M)) width (fun i => slope*(width i:ℝ)) m
    let spare := st.read (bank.inChart e).spare
    let weak := fun j : Fin k => st.read ((bank.inChart e).weak j)
    ∀ x∈Ω m, (inner ℝ (spare x) (spare x)=1 ∧ (∀ i,|(data.inChart e).weight i x|≤1) ∧
      ∀ i,(data.inChart e).weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) ∧
      ∀ θ : ℝ, FiniteInstallationFamily.pulseK (data.inChart e) (bank.inChart e) st (x,θ)∈firstJetNormal (fderiv ℝ st.F x) := by
  intro st spare weak x hx
  let inventory := ordinaryInventory (bank.inChart e) (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x)
  let s₀ : Fin m ⊕ (Unit ⊕ Fin k) := .inr (.inl ())
  let z₀ := fun i : Fin k => (.inr (.inr i) : Fin m ⊕ (Unit ⊕ Fin k))
  let H := firstJetNormal (fderiv ℝ st.F x)
  have pair (j) (i : Fin k) (nz : (data.inChart e).weight i x≠0) :
      inner ℝ (st.read (inventory j) x) (weak i x)=inner ℝ (inventory j x) ((bank.inChart e).weak i x) := by
    have h := old.inner j (z₀ i) x hx
    have paid : st.read (inventory (z₀ i)) x = (data.inChart e).weight i x • weak i x := map_smul (st.G x) _ _
    rw [paid] at h
    change inner ℝ (st.read (inventory j) x) ((data.inChart e).weight i x • weak i x)=
      inner ℝ (inventory j x) ((data.inChart e).weight i x • (bank.inChart e).weak i x) at h
    simp only [real_inner_smul_right] at h
    exact mul_left_cancel₀ nz h
  have readWeak (i : Fin k) : st.read (inventory (z₀ i)) x=(data.inChart e).weight i x • weak i x := map_smul (st.G x) _ _
  have sp : spare x∈H := (old.materials s₀).2.2 x hx
  have wk (i : Fin k) (h : (data.inChart e).weight i x≠0) : weak i x∈H := by
    have mem := (old.materials (z₀ i)).2.2 x hx
    rw [readWeak] at mem
    simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using H.smul_mem ((data.inChart e).weight i x)⁻¹ mem
  constructor
  · refine ⟨(old.inner s₀ s₀ x hx).trans (valid.spare_inner (e.symm x)),fun i => valid.weight_abs i (e.symm x),?_⟩
    intro i nz
    have h := pair (z₀ i) i nz
    rw [readWeak] at h
    change inner ℝ ((data.inChart e).weight i x • weak i x) (weak i x)=
      inner ℝ ((data.inChart e).weight i x • (bank.inChart e).weak i x) ((bank.inChart e).weak i x) at h
    simp only [real_inner_smul_left] at h
    exact ⟨(pair s₀ i nz).trans (valid.spare_weak i (e.symm x) nz),
      (mul_left_cancel₀ nz h).trans (valid.weak_inner i (e.symm x) nz)⟩
  · intro θ
    change PulseWindowAcceleration.acceleration (spare x) (fun i => (data.inChart e).weight i x) (fun i => weak i x) θ∈H
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply H.add_mem sp
    apply Submodule.sum_mem
    intro i _
    apply H.add_mem (H.smul_mem _ sp)
    apply H.smul_mem
    by_cases h : (data.inChart e).weight i x=0
    · simp [h]
    · exact H.smul_mem _ (wk i h)

#print axioms paid_pulse_seed_geometry
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
