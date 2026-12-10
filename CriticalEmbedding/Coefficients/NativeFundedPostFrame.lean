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
local notation "inv" => (e.symm : X→M)
local notation "dᵉ" => data.inChart e
local notation "bᵉ" => bank.inChart e
local notation "Fᵉ" => F ∘ inv

/-- Cancel a nonzero weight only in the active summand. The ordinary
inner products and the true original unit conditions then give exactly
the bounds and the full normality of the current pulse acceleration. -/
theorem paid_pulse_seed_geometry (valid : bank.Valid (n:=n) data F)
    {Ω : ℕ → Set X} {base : FiniteInstallationFamily.Scale} {width : Fin m→FiniteInstallationFamily.Scale} {slope B a err C : ℝ}
    (old : OrdinaryPrefixBound J m dᵉ bᵉ (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x) Fᵉ Ω base width slope B a err C) :
    let st := ordinaryPrefix (n:=n) dᵉ bᵉ Fᵉ width (fun i => slope*(width i:ℝ)) m
    let spare := st.read (bᵉ).spare
    let weak := fun j => st.read ((bᵉ).weak j)
    ∀ x∈Ω m, (inner ℝ (spare x) (spare x)=1 ∧ (∀ i,|(dᵉ).weight i x|≤1) ∧
      ∀ i,(dᵉ).weight i x≠0 → inner ℝ (spare x) (weak i x)=0 ∧ inner ℝ (weak i x) (weak i x)=1) ∧
      ∀ θ,pulseK dᵉ bᵉ st (x,θ)∈firstJetNormal (fderiv ℝ st.F x) := by
  intro st spare weak x hx
  let I := ordinaryInventory bᵉ (fun (i : Fin k) x => (data.inChart e).weight i x • (bank.inChart e).weak i x)
  let s₀ : Fin m ⊕ (Unit ⊕ Fin k) := .inr (.inl ())
  let z₀ := fun i : Fin k => (.inr (.inr i) : Fin m ⊕ (Unit ⊕ Fin k))
  let H := firstJetNormal (fderiv ℝ st.F x)
  have pair (j) (i : Fin k) (nz : (dᵉ).weight i x≠0) :
      inner ℝ (st.read (I j) x) (weak i x)=inner ℝ (I j x) ((bᵉ).weak i x) := by
    have h := old.inner j (z₀ i) x hx
    have paid : st.read (I (z₀ i)) x = (dᵉ).weight i x • weak i x := map_smul (st.G x) _ _
    rw [paid] at h
    change inner ℝ (st.read (I j) x) ((dᵉ).weight i x • weak i x)=
      inner ℝ (I j x) ((dᵉ).weight i x • (bᵉ).weak i x) at h
    simp only [real_inner_smul_right] at h
    exact mul_left_cancel₀ nz h
  have readWeak (i : Fin k) : st.read (I (z₀ i)) x=(dᵉ).weight i x • weak i x := map_smul (st.G x) _ _
  have sp : spare x∈H := (old.materials s₀).2.2 x hx
  have wk (i : Fin k) (h : (dᵉ).weight i x≠0) : weak i x∈H := by
    have mem := (old.materials (z₀ i)).2.2 x hx
    rw [readWeak] at mem
    simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using H.smul_mem ((dᵉ).weight i x)⁻¹ mem
  constructor
  · refine ⟨(old.inner s₀ s₀ x hx).trans (valid.spare_inner (inv x)),fun i => valid.weight_abs i (inv x),?_⟩
    intro i nz
    have h := pair (z₀ i) i nz
    rw [readWeak] at h
    change inner ℝ ((dᵉ).weight i x • weak i x) (weak i x)=
      inner ℝ ((dᵉ).weight i x • (bᵉ).weak i x) ((bᵉ).weak i x) at h
    simp only [real_inner_smul_left] at h
    exact ⟨(pair s₀ i nz).trans (valid.spare_weak i (inv x) nz),
      (mul_left_cancel₀ nz h).trans (valid.weak_inner i (inv x) nz)⟩
  · intro θ
    change PulseWindowAcceleration.acceleration (spare x) (fun i => (dᵉ).weight i x) (fun i => weak i x) θ∈H
    rw [← PulseRotationBudget.modelAcceleration_actual]
    apply H.add_mem sp
    apply Submodule.sum_mem
    intro i _
    apply H.add_mem (H.smul_mem _ sp)
    apply H.smul_mem
    by_cases h : (dᵉ).weight i x=0
    · simp [h]
    · exact H.smul_mem _ (wk i h)

#print axioms paid_pulse_seed_geometry
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
