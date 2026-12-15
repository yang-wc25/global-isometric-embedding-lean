import CriticalEmbedding.Feedback.FourthAffinePrimary
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows

/-! Return *physical* velocities from the same three paid demodulated
observation windows.  Neither the 1/40 relaxation nor a replacement
choice of angular masses is used. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeFourthDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeFourthChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}

def trigCost (N : ℕ) (P : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range (N+1), (k.factorial:ℝ)*(1+(P:ℝ))^k

private theorem angle_jet (N : ℕ) (v : Pos) {O : Set X} {z : X} (openO : IsOpen O) (mem : z ∈ O)
    {θ : X → ℝ} (P : ℝ≥0) (ht : ContDiffOn ℝ ∞ θ O)
    (hp : ∀ k : ℕ, 1 ≤ k → k ≤ N → (v:ℝ)^k * ‖iteratedFDeriv ℝ k θ z‖ ≤ P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (bound : ∀ k x, |iteratedDeriv k f x| ≤ 1) :
    ForcingJet N v O {z} (f ∘ θ) (trigCost N P) := by
  have reg := hf.comp_contDiffOn ht
  have pos : 0 < (v:ℝ) := v.property
  have fee : 0 ≤ trigCost N P := by
    unfold trigCost
    exact Finset.sum_nonneg (fun _ _ ↦ by positivity)
  refine ⟨reg,reg.of_le (by simp),fee,?_⟩
  intro k hk y hy
  have eq : y = z := Set.mem_singleton_iff.mp hy
  subst y
  have comp := norm_iteratedFDerivWithin_comp_le
    (hf.contDiffOn : ContDiffOn ℝ ∞ f (Set.univ : Set ℝ)) ht (n := k)
    (by simp) isOpen_univ.uniqueDiffOn openO.uniqueDiffOn (show MapsTo θ O Set.univ from fun _ _ ↦ Set.mem_univ _) mem
    (C:=1) («D»:=(1+(P:ℝ))/(v:ℝ))
    (fun p _ ↦ by
      rw [iteratedFDerivWithin_of_isOpen p isOpen_univ (mem_univ _),
        norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      exact bound _ _)
    (fun p h1 hp' ↦ by
      rw [iteratedFDerivWithin_of_isOpen p openO mem, div_pow]
      apply (le_div_iff₀ (pow_pos pos p)).mpr
      rw [mul_comm]
      exact (hp p h1 (hp'.trans hk)).trans
        ((le_add_of_nonneg_left zero_le_one).trans
          (le_self_pow₀ (le_add_of_nonneg_right P.property) (by omega))))
  have entry : (k.factorial:ℝ)*(1+(P:ℝ))^k ≤ trigCost N P :=
    Finset.single_le_sum (f:=fun j : ℕ ↦ (j.factorial:ℝ)*(1+(P:ℝ))^j)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  rw [iteratedFDerivWithin_of_isOpen k openO mem] at comp
  refine (mul_le_mul_of_nonneg_left comp (pow_nonneg pos.le k)).trans ?_
  rw [div_pow]
  exact (show (v:ℝ)^k*((k.factorial:ℝ)*1*((1+(P:ℝ))^k/(v:ℝ)^k)) =
      (k.factorial:ℝ)*(1+(P:ℝ))^k by field_simp <;> ring).le.trans entry

def remodulationPrice (N : ℕ) (P : ℝ≥0) : ℝ :=
  2 * 2^N * trigCost N P

section Table
variable (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M) (o : «ι»)

/-- Only the active germs pay carrier derivatives; no phase outside
an owner chart, and no unscaled phase value, is required. -/
def active_angles (N : ℕ) (P : ℝ≥0) (z : X) : Prop :=
  ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ∀ i : (Option (Fin W.weight.count)),
    let a : X → ℝ := fun y : X ↦ (W.carriers (L.phase o) (L.wavelength o)).angle y ((W.carriers (L.phase o) (L.wavelength o)).slotLabel i)
    (∀ y ∈ O, ∀ u, weightChartVelocity (L.chart o) (weightRealSlot W.weight i) y u = 0) ∨
    (ContDiffOn ℝ ∞ a O ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ N → L.δ^k * ‖iteratedFDeriv ℝ k a z‖ ≤ P)

/-- This reduction uses only one-atom phase derivatives on active
words. In particular, an occurrence of a letter on the other sign does
not require a second choice of phase-extension germ. -/
theorem active_angles_of_letters (N : ℕ) (P : ℝ≥0) (z : X)
    (O : Set X) (op : IsOpen O) (mem : z ∈ O)
    (words : ∀ i : (Option (Fin W.weight.count)),
      let m : κ →₀ ℤ := (W.carriers (L.phase o) (L.wavelength o)).slotLabel i
      (∀ y ∈ O, ∀ u, weightChartVelocity (L.chart o) (weightRealSlot W.weight i) y u = 0) ∨
      ((∑ l ∈ m.support, |(m l:ℝ)|) ≤ 4 ∧
       ∀ l ∈ m.support, L.δ ≤ L.wavelength o l ∧
         ContDiffOn ℝ ∞ (L.phase o l) O ∧
         ForcingJet N (observedWidth L) O {z} (fderiv ℝ (L.phase o l)) P)) :
    active_angles L W o N (4*P) z := by
  refine ⟨O,op,mem,?_⟩
  intro i
  let m : κ →₀ ℤ := (W.carriers (L.phase o) (L.wavelength o)).slotLabel i
  let φ := L.phase o
  let wav := L.wavelength o
  let w := fun l ↦ (m l:ℝ)/wav l
  rcases words i with off | ⟨mass,paid⟩
  · exact Or.inl off
  right
  have eqn : (fun y : X ↦ (W.carriers (L.phase o) (L.wavelength o)).angle y ((W.carriers (L.phase o) (L.wavelength o)).slotLabel i)) =
      fun y ↦ ∑ l ∈ m.support, w l • φ l y := by
    funext y
    change ∑ l ∈ m.support, (m l:ℝ)*φ l y/wav l = _
    refine Finset.sum_congr rfl (fun l _ ↦ ?_)
    simp only [smul_eq_mul,w]
    ring
  rw [eqn]
  have reg (l) (hl : l ∈ m.support) : ContDiffOn ℝ ∞ (φ l) O := (paid l hl).2.1
  refine ⟨ContDiffOn.sum (fun l hl ↦ (reg l hl).const_smul (w l)),?_⟩
  intro k h1 hk
  cases k with
  | zero => omega
  | succ k =>
    have smooth (l) (hl : l ∈ m.support) : ContDiffAt ℝ (k+1:ℕ) (φ l) z :=
      ((reg l hl).contDiffAt (op.mem_nhds mem)).of_le (by simp)
    have hp : 0 < L.δ := ((observedWidth L)).property
    rw [iteratedFDeriv_fun_sum_apply (fun l hl ↦ (smooth l hl).const_smul (w l))]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hp.le _)).trans ?_
    rw [Finset.mul_sum]
    push_cast
    refine le_trans (b:=∑ l ∈ m.support, |(m l:ℝ)*(L.δ/wav l)| * (P:ℝ))
      (Finset.sum_le_sum (fun l hl ↦ ?_)) (forcingSeed_phase_sum m wav hp P.2 (fun l hl ↦ (paid l hl).1) mass)
    have small := (paid l hl).2.2.budget.2.2 k (by omega) z rfl
    rw [norm_iteratedFDeriv_fderiv] at small
    have split : |(m l:ℝ)*(L.δ/wav l)| = L.δ*|w l| := by
      rw [show (m l:ℝ)*(L.δ/wav l) = L.δ*w l from by unfold w; ring,abs_mul,abs_of_pos hp]
    rw [iteratedFDeriv_const_smul_apply' (smooth l hl),norm_smul,Real.norm_eq_abs,split]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left small (mul_nonneg hp.le (abs_nonneg (w l))))
    change _ = L.δ * |w l| * (L.δ^k*‖iteratedFDeriv ℝ (k+1) (φ l) z‖)
    ring

theorem paid_remodulation {N J : ℕ} {z : X} {w : Pos} {rate : ForcingSeedRate} {τ : ℝ}
    {i : ℕ} (grade : N ≤ J) (shrink : L.δ ≤ (w:ℝ)) (P : ℝ≥0)
    (data : L.observedVelocityWindow W o J w rate τ i z)
    (angles : active_angles L W o N P z) :
    ∀ t ≤ N, L.δ^t * ‖iteratedFDeriv ℝ t (fderiv ℝ (W.weight.field ∘ ((L.chart o).symm : X → M) : X → Y)) z‖ ≤
      remodulationPrice N P * rate.value L.amplitude L.δ τ i := by
  classical
  obtain ⟨U,fees,uo,uz,ut,paid,charge⟩ := data
  obtain ⟨O,op,mem,ha⟩ := angles
  let V₀ := U ∩ O
  have ov : IsOpen V₀ := uo.inter op
  have on : ({z}:Set X) ⊆ V₀ := Set.singleton_subset_iff.mpr ⟨uz,mem⟩
  have ge : 0 ≤ remodulationPrice N P := by
    unfold remodulationPrice trigCost
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ by positivity))
  let W₀ := fun (a : (Option (Fin W.weight.count))) (x : X) ↦
    (actualVelocity (I:=IM) (weightRealSlot W.weight a) (((L.chart o)).symm x)).comp (inverseChartTangent (L.chart o) x)
  have pay (a : (Option (Fin W.weight.count))) : ForcingJet N (observedWidth L) V₀ {z} (W₀ a) (remodulationPrice N P * fees a) := by
    have good := (paid a).1.budget.2.1
    rcases ha a with dead | ⟨smooth,bound⟩
    · apply ForcingJet.congr ov on
        ((ForcingJet.zero (V:=X →L[ℝ] Y)).increase (mul_nonneg ge good))
      intro y hy
      exact ContinuousLinearMap.ext (fun u ↦ dead y hy.2 u)
    let angle : X → ℝ := fun y ↦ (W.carriers (L.phase o) (L.wavelength o)).angle y ((W.carriers (L.phase o) (L.wavelength o)).slotLabel a)
    have shrink' : max 1 (((observedWidth L) : ℝ)/(w:ℝ)) = 1 :=
      max_eq_left ((div_le_one w.property).mpr shrink)
    have low := (paid a).1.change_width (v:=(observedWidth L)) grade (show V₀ ⊆ U from inter_subset_left) Subset.rfl
    have high := (paid a).2.change_width (v:=(observedWidth L)) grade (show V₀ ⊆ U from inter_subset_left) Subset.rfl
    simp only [shrink', one_pow, one_mul] at low high
    have jets := angle_jet N (observedWidth L) ov (z:=z) ⟨uz,mem⟩ P (smooth.mono inter_subset_right) bound
    have a₁ := ForcingJet.product ov on (jets Real.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one) low
    have a₂ := ForcingJet.product ov on (jets Real.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one) high
    apply ForcingJet.congr ov on ((ForcingJet.add ov on a₁ a₂).increase
      (show _ ≤ remodulationPrice N P * fees a from le_of_eq (by unfold remodulationPrice; ring)))
    intro y hy
    apply ContinuousLinearMap.ext
    intro u
    have eqn := (W.carriers (L.phase o) (L.wavelength o)).realizes_slot (L.chart o) y u a
    rw [← fullIntegerVelocityOperators_apply (WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o))] at eqn
    exact eqn.symm
  have sum := ForcingJet.sum ov on Finset.univ W₀
    (fun a ↦ remodulationPrice N P * fees a) (fun a _ ↦ pay a)
  have he : (L.chart o) ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (L.atlas.smoothChart o) _ _
  have reg : ContMDiff IM IY ∞ W.weight.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W.weight)).field_smooth 0
  have eqv : EqOn (fderiv ℝ (W.weight.field ∘ ((L.chart o).symm : X → M) : X → Y))
      (fun y ↦ ∑ a, W₀ a y) V₀ := by
    intro y hy
    apply ContinuousLinearMap.ext
    intro u
    rw [fderiv_chart_repr_apply W.weight.field (L.chart o) he (ut hy.1)
      (reg.contMDiffAt.mdifferentiableAt (by simp)) u]
    change weightChartVelocity (L.chart o) W.weight.field y u = (∑ a, W₀ a y) u
    rw [weightChartVelocity_slot_sum, ContinuousLinearMap.sum_apply]
    all_goals rfl
  simp only [← Finset.mul_sum] at sum
  exact fun t ht ↦ ((ForcingJet.congr ov on sum eqv).increase
    (mul_le_mul_of_nonneg_left charge.bound ge)).budget.2.2 t ht z rfl

/-- Pointwise receipts assemble over the entire measured support of the
exact same physical weight. The extension uses only the smoothness of
the assembled position, not a global smooth phase chart. -/
theorem velocity_of_receipt {N J : ℕ} {w : Pos} {rate : ForcingSeedRate} {τ : ℝ}
    {i : ℕ} (grade : N ≤ J) (shrink : L.δ ≤ (w:ℝ)) (P : ℝ≥0)
    {Ω Z : Set X} (opened : IsOpen Ω) (target : Ω ⊆ ((L.chart o)).target)
    (data : ∀ z ∈ Z, L.observedVelocityWindow W o J w rate τ i z)
    (angles : ∀ z ∈ Z, active_angles L W o N P z) :
    ForcingJet N (observedWidth L) Ω Z (fderiv ℝ (W.weight.field ∘ ((L.chart o).symm : X → M) : X → Y))
      (remodulationPrice N P * rate.value L.amplitude L.δ τ i) := by
  have he : (L.chart o) ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (L.atlas.smoothChart o) _ _
  have reg : ContMDiff IM IY ∞ W.weight.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ W.weight)).field_smooth 0
  have smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen opened).mp
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.mono target)).2
  have pos : 0 ≤ remodulationPrice N P := by
    unfold remodulationPrice trigCost
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ ↦ by positivity))
  exact ⟨smooth,smooth.of_le (by simp),mul_nonneg pos
    (rate.value_nonneg L.positive.le (Real.rpow_nonneg L.positive.le _) _ _),
    fun t ht z hz ↦ paid_remodulation L W o grade shrink P (data z hz) (angles z hz) t ht⟩

end Table

section Primary
local notation "Key" => (ℕ ⊕ ℕ)
variable (site : MixedPhysicalSite Key «ι» n M)

/-- The letter in the already installed carrier register agrees on
the open physical germ, so the transition budget controls every paid
phase derivative. There is no estimate for a globally chosen extension
away from the actual body. -/
theorem measured_letter (B : FixedGaussianMaterial site) (N : ℕ)
    (o : «ι») (z : X) (hz : z ∈ site.obs o) (Q : ℝ≥0) (bound : ‖B.frequency‖ ≤ Q)
    (hit : (site.chart o).symm z ∈ B.chart.symm '' B.body) :
    let ob := site.chart o
    let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
    let f := B.extension.phase ∘ (ob.symm : X → M)
    ContDiffOn ℝ ∞ f ob.target ∧
    ForcingJet N (observedWidth site) ob.target {z} (fderiv ℝ f) ((Q:ℝ)*(T:ℝ)^(N+1)) := by
  intro ob T f
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have smooth : ContDiffOn ℝ ∞ f ob.target := by
    intro x hx
    exact (B.extension.smooth.contMDiffAt.comp x
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas
        (site.atlas.smoothChart o) (site.center o) site.scale) hx)).contDiffAt.contDiffWithinAt
  have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  have ht : 1 ≤ (T:ℝ) := by exact_mod_cast tr.1
  have active := B.window hit
  obtain ⟨x,hx,same⟩ := hit
  have hs : ob.symm z ∈ B.chart.source := same ▸ B.chart.map_target (B.target hx)
  let R := (B.chart : M → X) ∘ (ob.symm : X → M)
  have body : R z ∈ B.body := by
    change B.chart (ob.symm z) ∈ _
    rw [← same,B.chart.right_inv (B.target hx)]
    exact hx
  let U := ob.target ∩ (ob.symm : X → M) ⁻¹' B.chart.source
  have opU : IsOpen U := ob.isOpen_inter_preimage_symm B.chart.open_source
  have reg : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart B.source) _ _)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)
  have loc : f =ᶠ[𝓝 z] (B.frequency ∘ R) - (fun _ ↦ B.frequency B.center) := by
    filter_upwards [B.extension.observed_germ ob target hs body] with y hy
    change B.extension.phase (ob.symm y) = B.frequency (R y)-B.frequency B.center
    rw [← map_sub]; exact hy.symm
  refine ⟨smooth,ForcingJet.derivative ob.open_target smooth (by positivity) ?_⟩
  intro k hk y hy
  have eq : y = z := Set.mem_singleton_iff.mp hy
  subst y
  have hr : ContDiffAt ℝ (k+1:ℕ) R z := (reg.contDiffAt (opU.mem_nhds ⟨target,hs⟩)).of_le (by simp)
  have hq : ContDiffAt ℝ (k+1:ℕ) (B.frequency ∘ R) z := B.frequency.contDiff.contDiffAt.comp z hr
  rw [(loc.iteratedFDeriv ℝ (k+1)).eq_of_nhds,iteratedFDeriv_sub_apply hq contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (B.frequency B.center),Pi.zero_apply,sub_zero,
    B.frequency.iteratedFDeriv_comp_left hr le_rfl]
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have price : ‖iteratedFDeriv ℝ (k+1) R z‖ ≤ (T:ℝ)^(N+1) :=
    (tr.2 site.center site.scale site.smallScale B.source o z hz active (k+1) (by omega) (by omega)).trans
      (pow_le_pow_right₀ ht (by omega))
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (observedWidth site).property.le small)).trans
    ((B.frequency.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul bound price (norm_nonneg _) Q.property))

section PaidMarks
open MeasureTheory
variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V} {R₀ : ℕ}
variable (G : Θ → FixedGaussianMaterial site) (R : PositiveMomentRule μ φ R₀)
  (other : Key → M → ℝ) (wOther : Key → ℝ)
local notation "src" => (fun i : Fin R₀ ↦ G (R.node i))
local notation "Φ₀" => fixedGaussianMaterial_phases site G R other
local notation "waveReg₀" => fixedGaussianMaterial_waves site G R wOther
local notation "L₀" => site.withMaterialPhases Φ₀ waveReg₀
local notation "Lw" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

/-- Exact common physical support, not just existence of the label
somewhere in a cell.  Only material letters that occur in the slot
are tested. -/
def on_measured_bodies (W : Lw) (x : M) : Prop :=
  ∀ i, x ∈ tsupport (W.weight.realField i) →
    (∑ l ∈ (W.label i).support, |(W.label i l:ℝ)|) ≤ 4 ∧
    ∀ l ∈ (W.label i).support, ∃ a : Fin R₀,
      l = Sum.inl a.val ∧ x ∈ (src a).chart.symm '' (src a).body

/-- The physical register pays every active primary letter using
the very same selected index and common intensity, even when the
selected weight is zero. -/
theorem sampled_material_support (intensity : Θ → ℝ) (x : M) :
    let U : Lw := ⟨R.weightField
      ((FixedGaussianMaterial.family (n:=n) (site:=site) G).reweight intensity)
      (fun i : Fin R₀ ↦ ((src i).width:ℝ)^2),sampledPrimaryLabel⟩
    on_measured_bodies site G R U x := by
  intro U i hx
  let a : Fin R₀ := i
  let l : Key := .inl a.val
  let m : Key →₀ ℤ := Finsupp.single l 1
  have singleton : m.support = {l} := by simp [m]
  constructor
  · change (∑ j ∈ m.support, |(m j:ℝ)|) ≤ (4:ℝ)
    rw [singleton,Finset.sum_singleton]
    norm_num [m]
  · intro j hj
    change j ∈ m.support at hj
    rw [singleton,Finset.mem_singleton] at hj
    refine ⟨a,hj,(src a).real_spec.2.1 ?_⟩
    by_contra outside
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have near₀ := notMem_tsupport_iff_eventuallyEq.mp outside
    change (R.weightField
      ((FixedGaussianMaterial.family (n:=n) (site:=site) G).reweight intensity)
      (fun i : Fin R₀ ↦ ((src i).width:ℝ)^2)).realField a =ᶠ[𝓝 x] _
    rw [R.realField]
    filter_upwards [near₀] with w hw
    change Real.sqrt (R.weight a) • (Real.sqrt (intensity (R.node a)) •
      (src a).onManifold (src a).nativeReal w) = (0:Y)
    rw [show (src a).onManifold (src a).nativeReal w = 0 from hw,smul_zero,smul_zero]

theorem observed_material_angles (W : Lw) (N : ℕ) (Q : ℝ≥0)
    (band : ∀ i : Fin R₀, site.δ ≤ ((src i).width:ℝ)^2 ∧ ‖(src i).frequency‖ ≤ Q)
    (o : «ι») (z : X) (hz : z ∈ site.obs o)
    (slots : on_measured_bodies site G R W ((site.chart o).symm z)) :
    let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
    active_angles L₀ W o N (4*(Q*T^(N+1))) z := by
  intro T
  let e := site.chart o
  have he : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  let position := fun i : Fin W.weight.count ↦ W.weight.realField i
  have nearby (i : Fin W.weight.count) :
      ∀ᶠ y in 𝓝 z, e.symm z ∉ tsupport (position i) → position i (e.symm y) = 0 := by
    by_cases off : e.symm z ∉ tsupport (position i)
    · have loc := (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds target))
      filter_upwards [loc] with y hy
      exact fun _ ↦ hy
    · exact Eventually.of_forall fun _ h ↦ (off h).elim
  have allgerms := (show ∀ᶠ y in 𝓝 z, y ∈ e.target from e.open_target.mem_nhds target).and (Filter.eventually_all.mpr nearby)
  obtain ⟨O,incl,op,mem⟩ := mem_nhds_iff.mp allgerms
  have inside : O ⊆ e.target := fun _ hy ↦ (incl hy).1
  apply active_angles_of_letters L₀ W o N (Q*T^(N+1)) z O op mem
  intro i
  cases i with
  | none =>
    right
    constructor
    · change (∑ l ∈ (0:Key →₀ ℤ).support, |((0:Key →₀ ℤ) l:ℝ)|) ≤ 4
      simp
    · intro l hl
      change l ∈ (0:Key →₀ ℤ).support at hl
      simp at hl
  | some i =>
    by_cases hit : e.symm z ∈ tsupport (position i)
    · right
      have body := slots i hit
      refine ⟨body.1,?_⟩
      intro l hl
      obtain ⟨a,rfl,ha⟩ := body.2 l hl
      have jets := measured_letter site (src a) N o z hz Q (band a).2 ha
      have q₀ : (L₀).phase o (.inl a.val) = (src a).extension.phase ∘ (e.symm : X → M) :=
        congrArg (fun f : M → ℝ ↦ f ∘ (e.symm : X → M)) (fixedGaussianMaterial_phase_node site G R other a)
      have q₁ : (L₀).wavelength o (.inl a.val) = ((src a).width:ℝ)^2 :=
        fixedGaussianMaterial_wave_node site G R wOther a
      rw [q₀,q₁]
      refine ⟨(band a).1,jets.1.mono inside,?_⟩
      have smooth := jets.2.smooth.mono inside
      have scalar : ((Q*T^(N+1):ℝ≥0):ℝ) = (Q:ℝ)*(T:ℝ)^(N+1) := by norm_cast
      rw [scalar]
      exact ⟨smooth,smooth.of_le (by simp),jets.2.budget.2⟩
    · left
      intro y hy u
      have germ : position i ∘ (e.symm : X → M) =ᶠ[𝓝 y] fun _ : X ↦ (0:Y) := by
        filter_upwards [op.mem_nhds hy] with w hw
        exact (incl hw).2 i hit
      change weightChartVelocity e (position i) y u = _
      refine Eq.trans (fderiv_chart_repr_apply (position i) e he (inside hy)
        ((W.weight.realSmooth i).contMDiffAt.mdifferentiableAt (by simp)) u).symm ?_
      rw [germ.fderiv_eq]
      simp

end PaidMarks

end Primary

section Rate
open scoped Classical
variable [DecidableEq «ι»] [CompactSpace M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)

private theorem paired_losses
    (N : Fin 3 → ℕ) (T : Fin 3 → ℝ≥0)
    (mask : Fin 3 → ForcingSeedRate) (primary primaryCount : ForcingSeedRate)
    (cuts word mean : Fin 2 → ForcingSeedRate) (chart : Fin 2 → ℝ≥0) :
    let B := quarticSuccessiveSeedRates j N T mask primary primaryCount cuts word mean chart
    (B.2 0).loss + (B.2 2).loss ≤ (B.1 2).loss ∧
    (B.2 1).loss + (B.2 1).loss ≤ (B.1 2).loss := by
  intro B
  let X₀ := B.2 0
  let X₁ := B.2 1
  let X₂ := B.2 2
  let Q := quarticGramSeedRate (N 2) X₀ X₁ X₂ 2
  have controls : Q.loss ≤ (B.1 2).loss := by
    refine le_trans (le_max_left Q.loss Q.loss) ?_
    exact le_add_of_nonneg_left bot_le
  have cover (a b : ForcingSeedRate) :
      a.loss + b.loss ≤ (seedGramRate (N 2) a b).loss :=
    add_le_add (le_add_of_nonneg_left bot_le) le_rfl
  exact ⟨(cover X₀ X₂).trans ((le_max_left _ _).trans ((le_max_left _ _).trans controls)),
    (cover X₁ X₁).trans ((le_max_right _ _).trans controls)⟩

variable (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
local notation "depth" => nativeGridFeedbackDepth n r
local notation "count" => nativeGridCountRate «ι» n
local notation "book" => prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j dual basis m depth rates K count
local notation "par" => nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
  j dual basis r m rates K count
local notation "τ₀" => ((par).β+(par).η)

/-- The split-price updates may increase the two individual *coefficients*.
Only the loss inequalities from registered_split_exit_prices are used;
not even the 1/160 loss is purchased twice. -/
theorem paid_fourth_losses (fee : Fin 2 → ForcingSeedRate)
    (loss : ∀ t, (fee t).loss ≤ ((book).2 t.succ).loss) :
    (par).β ≤ blockExponent r/8192 ∧
    ((((book).2 0).loss:ℝ) + ((fee 1).loss:ℝ))*τ₀ ≤ blockExponent r/160 ∧
    (((fee 0).loss:ℝ)+((fee 0).loss:ℝ))*τ₀ ≤ blockExponent r/160 := by
  let inventory := nativeGridParameterLoss (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j dual basis r m rates K count
  let total := feedbackLossTotal Finset.univ inventory
  have tt : 0 ≤ total := feedbackLossTotal_nonneg _ _
  have small := (physicalSamplingParameters_separated n r total tt).le.trans
    (feedbackSamplingEta_spec n r tt).2.1
  have pos : 0 ≤ τ₀ := add_nonneg (par).beta_pos.le (par).eta_pos.le
  let word := fun i : Fin 2 ↦ (prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j dual basis (rates i.castSucc) (quarticFeedbackBase m depth i.castSucc)
    depth (K.det i.castSucc)).2
  have paid := paired_losses j (quarticFeedbackSourceOrder m depth) (fun _ ↦ 1) K.mask
    K.primary K.primaryCount (fun _ ↦ ForcingSeedRate.fixed count) word K.mean K.chart
  have cond (a : ℝ≥0) (ha : a ≤ ((book).1 2).loss) : (a:ℝ)*τ₀ ≤ blockExponent r/160 := by
    have base : (a:ℝ) ≤ inventory 2 := by
      change _ ≤ ((2+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ) + (((book).1 2).loss:ℝ)
      exact (show (a:ℝ) ≤ (((book).1 2).loss:ℝ) by exact_mod_cast ha).trans
        (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul_of_nonneg_right (base.trans
      (feedbackLossTotal_term Finset.univ inventory (Finset.mem_univ _))) pos).trans
      (physicalSamplingParameters_stage_total_fee n r total tt)
  exact ⟨small,cond _ ((add_le_add le_rfl (loss 1)).trans paid.1),
    cond _ ((add_le_add (loss 0) (loss 0)).trans paid.2)⟩

end Rate

def signedGain (e h : ℝ) : ℝ := (h^e)^(-3:ℝ)*h^(-(e/32))

private theorem physical_pair_price (x y : ForcingSeedRate)
    (i j : ℕ) (order : i+j=2) {h δ τ e b M : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (width : δ = h^(e+2*b)) (loss : ((x.loss:ℝ)+(y.loss:ℝ))*τ ≤ e/160) :
    M * x.value h δ τ i * (M * y.value h δ τ j) ≤
      (M*x.coefficient)*(M*y.coefficient)*(h^(e/40-6*b) * signedGain e h) := by
  have K : 0 ≤ (M*x.coefficient)*(M*y.coefficient) := by
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg x.coefficient.2 y.coefficient.2)
  have ij : (i:ℝ)+(j:ℝ) = 2 := by exact_mod_cast order
  have hd : 0 < δ := by rw [width]; exact Real.rpow_pos_of_pos hp _
  calc
    _ = (M*x.coefficient)*(M*y.coefficient)*
        ((h^(-(x.loss:ℝ)*τ)*h^(-(y.loss:ℝ)*τ))*(δ^(-3*(i:ℝ)/2)*δ^(-3*(j:ℝ)/2))) := by
          unfold ForcingSeedRate.value
          ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ K
      unfold signedGain
      rw [← Real.rpow_add hp, ← Real.rpow_add hd,
        show (-3*(i:ℝ)/2 + -3*(j:ℝ)/2) = -3 by linarith only [ij],width,
        ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le,
        ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_ge hp small
      linarith only [loss]

def windowCost (j : ℕ) (P : ℝ≥0) (M t : ℝ) (a b c : ForcingSeedRate) : ℝ :=
  let q := remodulationPrice j P
  let A := q*a.coefficient
  let B := q*b.coefficient
  let C := q*c.coefficient
  2^j*t*(M*(2^j*A*C+2^j*C*A+2^j*B*B))

section Full
variable [CompactSpace M]
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {k : ℕ}

/-- All harmonics, with the original phases put back *before*
multiplication. One income is spent on the entire signed fourth force. -/
theorem physical_fourth_at_gain (L : Site) (o : «ι»)
    (R : NormalMeanChart T k L.G (L.chart o) L.slope)
    (U V Z : Weight) (A B C : ForcingSeedRate) (N H : ℕ)
    (w : Pos) (P : ℝ≥0) (e b τ t : ℝ) (cut : X → ℝ)
    (grade : N ≤ H) (narrow : L.δ ≤ (w:ℝ)) (width : L.δ = L.amplitude^(e+2*b))
    (ac : ((A.loss:ℝ)+(C.loss:ℝ))*τ ≤ e/160)
    (bb : ((B.loss:ℝ)+(B.loss:ℝ))*τ ≤ e/160)
    (mask : ForcingJet N (observedWidth L) R.domain R.support cut t)
    (U₀ : ∀ z ∈ R.support, L.observedVelocityWindow U o H w A τ 0 z)
    (V₁ : ∀ z ∈ R.support, L.observedVelocityWindow V o H w B τ 1 z)
    (Z₂ : ∀ z ∈ R.support, L.observedVelocityWindow Z o H w C τ 2 z)
    (angU : ∀ z ∈ R.support, active_angles L U o N P z)
    (angV : ∀ z ∈ R.support, active_angles L V o N P z)
    (angZ : ∀ z ∈ R.support, active_angles L Z o N P z) :
    let h := L.amplitude
    let K := windowCost N P ‖integerFeedbackStressRead R.stress‖ t A B C
    ForcingJet N (observedWidth L) R.domain R.support
      ((signedGain e h)⁻¹ • fun y ↦ cut y • fourthForce R U.weight V.weight Z.weight y)
      (K*h^(e/40-6*b)) := by
  intro h K
  let M₀ := remodulationPrice N P
  have hu := velocity_of_receipt L U o grade narrow P R.openDomain R.inside U₀ angU
  have hv := velocity_of_receipt L V o grade narrow P R.openDomain R.inside V₁ angV
  have hz := velocity_of_receipt L Z o grade narrow P R.openDomain R.inside Z₂ angZ
  have raw := fourth_cost R (A:=U.weight) (B:=V.weight) (C:=Z.weight) mask hu hv hz
  have pp := physical_pair_price (M:=M₀) (τ:=τ) A C 0 2 rfl L.positive L.small width ac
  have qq := physical_pair_price (M:=M₀) (τ:=τ) C A 2 0 rfl L.positive L.small width
    (by rw [add_comm]; exact ac)
  have rr := physical_pair_price (M:=M₀) (τ:=τ) B B 1 1 rfl L.positive L.small width bb
  let k₀ := (2:ℝ)^N
  have kp : 0 ≤ k₀ := by unfold k₀; positivity
  have source := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left pp kp) (mul_le_mul_of_nonneg_left qq kp))
      (mul_le_mul_of_nonneg_left rr kp)) (norm_nonneg (integerFeedbackStressRead R.stress)))
    (mul_nonneg kp mask.budget.2.1)
  have gpos : 0 < signedGain e h := by
    have : 0 < h := L.positive
    unfold signedGain
    positivity
  apply (ForcingJet.scale R.openDomain R.buffered (signedGain e h)⁻¹ raw).increase
  rw [abs_of_pos (inv_pos.mpr gpos),inv_mul_le_iff₀ gpos]
  unfold fourthCost
  refine le_trans (le_of_eq ?_) (source.trans_eq ?_)
  · dsimp only [M₀,k₀]; ring
  · dsimp only [K,windowCost,M₀,k₀,h]; ring
end Full

/-- An early cap for the actual row and cutoff constants.  Crucially
bill is chosen before the failed state. The response can be taken
simultaneously for every choice of later angular data satisfying the
same bound, not independently after seeing the reached height. -/
theorem full_prestate_cap (bill : ℕ → ℝ) :
    ∃ old : ℕ → Pos, ∀ r : ℕ, ∀ h b C : ℝ,
      b ≤ blockExponent r/8192 → 0 < h → h ≤ 1 → h ≤ (old r:ℝ) →
      C ≤ bill r → C*h^(blockExponent r/40-6*b) ≤ 1 := by
  let g := fun r ↦ blockExponent r/64
  have pos (r : ℕ) : 0 < g r := div_pos (blockExponent_pos _) (by norm_num)
  have pp (r : ℕ) : 0 < (1+|bill r|)⁻¹ := by positivity
  refine ⟨fun r ↦ ⟨((1+|bill r|)⁻¹)^((g r)⁻¹),Real.rpow_pos_of_pos (pp r) _⟩, ?_⟩
  intro r h b C hb hp small cap bound
  have gap : g r ≤ blockExponent r/40-6*b := by
    unfold g
    linarith only [hb,blockExponent_pos r]
  calc
    _ ≤ (1+|bill r|)*(((1+|bill r|)⁻¹)^((g r)⁻¹))^(g r) :=
      mul_le_mul (bound.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))
        ((Real.rpow_le_rpow_of_exponent_ge hp small gap).trans
          (Real.rpow_le_rpow hp.le cap (pos r).le))
        (Real.rpow_nonneg hp.le _) (by positivity)
    _ = 1 := by
      rw [← Real.rpow_mul (pp r).le,inv_mul_cancel₀ (pos r).ne',Real.rpow_one,
        mul_inv_cancel₀ (by positivity)]

#print axioms sampled_material_support
#print axioms observed_material_angles
#print axioms paid_fourth_losses
#print axioms physical_fourth_at_gain
#print axioms full_prestate_cap
end CriticalEmbedding.Convergence.FourthPolarization
