import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2LetterAttenuation
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry

/-!
# Local-Germ Phase Unification & Carrier/Window Transport (`Neon2PhaseAndCarrierGlue`)

Ultra-lightweight zero-`Coefficients/` glue module unifying the global `MaterialPhaseCollar.affine`
phase register (`rim.affine`) across ALL four consumers with zero edits to upstream modules:

1. **`rim_affine_contDiffOn_chart`** & **`rim_affine_germ_eq_extendMaterialPhase`**:
   - `(rim.affine site.center site.scale a ξ (-ξ c₀)).phase ∘ (site.chart o).symm` is `ContDiffOn ℝ ∞`
     on every `Ω ⊆ (site.chart o).target`.
   - At every `z ∈ (site.chart o).target` with `(site.chart o).symm z ∈ rim.body a`, it agrees
     locally (`=ᶠ[𝓝 z]`) with `(extendMaterialPhase P).phase ∘ (site.chart o).symm` for ANY
     `LocalMaterialPhase` `P` on `site.chart a` whose local phase is `fun y ↦ ξ (y - c₀)`
     (covering BOTH Band-0 `(src₀ u).extension` AND Band-1 `twoPartitionWideBand1Phase`!),
     while ALSO satisfying W3's `Set.EqOn` hypothesis on `closedBall c (w / 2)` by `rfl`!
2. **`materialGridCarrierSource_congr_germ`**:
   - Transports any `MaterialGridCarrierSource` across two phase/wavelength registers that agree
     on `label.support` wavelengths and locally (`=ᶠ[𝓝 z]`) on `closedBall center r`!
3. **`letterAttenuatedVelocityWindow_congr_phase_germ`**:
   - Transports any `LetterAttenuatedVelocityWindow` across two phase/wavelength registers that
     agree locally (`=ᶠ[𝓝 z]`) on every active mode (`(site.chart o).symm z ∈ tsupport real ∪ tsupport imag`),
     handling inactive modes automatically via open zero-neighborhoods!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.Neon2LetterAttenuation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section PhaseGermGlue

variable {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))

omit [Fintype «ι»] [T2Space M] [CompactSpace M] in
/-- Any `ContMDiff IM 𝓘(ℝ, ℝ) ∞` global scalar on `M` pulls back to a `ContDiffOn ℝ ∞` map on
any subset of `(site.chart o).target`. -/
theorem contMDiff_comp_chart_symm_contDiffOn
    (site : MixedPhysicalSite Reg «ι» n M) {f : M → ℝ}
    (hf : ContMDiff IM 𝓘(ℝ, ℝ) ∞ f) (o : «ι») {Ω : Set X} (hΩ : Ω ⊆ (site.chart o).target) :
    ContDiffOn ℝ ∞ (f ∘ ((site.chart o).symm : X → M)) Ω := by
  have hchart : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  exact ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hchart)).contDiffOn).mono hΩ

/-- `(rim.affine site.center site.scale a ξ offset).phase` pulls back smoothly (`ContDiffOn ℝ ∞`)
in every observation chart `site.chart o`. -/
theorem rim_affine_contDiffOn_chart
    (site : MixedPhysicalSite Reg «ι» n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (a o : «ι») (ξ : StrongDual ℝ X) (offset : ℝ)
    {Ω : Set X} (hΩ : Ω ⊆ (site.chart o).target) :
    ContDiffOn ℝ ∞ ((rim.affine site.center site.scale a ξ offset).phase ∘ ((site.chart o).symm : X → M)) Ω :=
  contMDiff_comp_chart_symm_contDiffOn site (rim.affine site.center site.scale a ξ offset).smooth o hΩ

/-- At every point `z ∈ (site.chart o).target` whose manifold image lies in `rim.body a` AND
inside `P.body` for a `LocalMaterialPhase` `P` with chart `site.chart a` and affine phase
`fun y ↦ ξ (y - c₀)`, the collar extension `rim.affine` and `extendMaterialPhase P` share the
exact same germ (`=ᶠ[𝓝 z]`) in chart `o`! -/
theorem rim_affine_germ_eq_extendMaterialPhase
    (site : MixedPhysicalSite Reg «ι» n M)
    (rim : MaterialPhaseCollar site.atlas site.window)
    (a o : «ι») (ξ : StrongDual ℝ X) (c₀ : X)
    (P : LocalMaterialPhase n M)
    (hchart : P.chart = site.chart a)
    (hphase : P.phase = fun y ↦ ξ (y - c₀))
    {z : X} (hz : z ∈ (site.chart o).target)
    (hbody : (site.chart o).symm z ∈ rim.body a)
    (hPbody : P.chart ((site.chart o).symm z) ∈ P.body) :
    (rim.affine site.center site.scale a ξ (-ξ c₀)).phase ∘ ((site.chart o).symm : X → M) =ᶠ[𝓝 z]
      (extendMaterialPhase P).phase ∘ ((site.chart o).symm : X → M) := by
  have h1 := ((rim.affine site.center site.scale a ξ (-ξ c₀)).observed_germ (site.chart o) hz
    (rim.inChart a hbody) ⟨_, hbody, rfl⟩).symm
  have h2 := (extendMaterialPhase P).observed_germ (site.chart o) hz
    (hchart ▸ rim.inChart a hbody) hPbody
  have hmid :
      (fun y : X ↦ (rim.localAffine site.center site.scale a ξ (-ξ c₀)).phase
        ((rim.localAffine site.center site.scale a ξ (-ξ c₀)).chart ((site.chart o).symm y))) =
      (fun y : X ↦ P.phase (P.chart ((site.chart o).symm y))) := by
    funext y
    change ξ (site.chart a ((site.chart o).symm y)) + -ξ c₀ = P.phase (P.chart ((site.chart o).symm y))
    rw [hchart, hphase]
    dsimp only
    rw [map_sub, sub_eq_add_neg]
  exact h1.trans (hmid ▸ h2)

end PhaseGermGlue

section CarrierGermTransport

variable {κ «ι» M J : Type*} {S F : Type} {n q : ℕ}
  [DecidableEq κ] [Fintype «ι»] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n

/-- **Local-Germ Transport of `MaterialGridCarrierSource`**:
Replaces the site's phase/wavelength register `(φ₁, w₁)` by `(φ₂, w₂)` on any
`MaterialGridCarrierSource` whenever `w₂ = w₁` on `label.support`, each `φ₂ l` is smooth on
`S.domain`, and `φ₂ l ∘ (site.chart i).symm =ᶠ[𝓝 z] φ₁ l ∘ (site.chart i).symm` at every
`z ∈ closedBall center r`! -/
def materialGridCarrierSource_congr_germ
    (site : MixedPhysicalSite κ «ι» n M)
    (φ₁ φ₂ : κ → M → ℝ) (w₁ w₂ : κ → ℝ)
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {u : Module.Basis J ℝ F}
    {R : MixedInverseRates} {C : MaterialGridKernelCosts} {N : ℕ}
    {i : «ι»} {label : κ →₀ ℤ} {center : X} {r exp Δ : ℝ} (hr : 0 ≤ r)
    (S : MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₁ w₁) j β u R C N i label center r exp Δ)
    (hw : ∀ l ∈ label.support, w₂ l = w₁ l)
    (hsmooth : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (φ₂ l ∘ ((site.chart i).symm : X → M)) S.domain)
    (hgerm : ∀ z ∈ closedBall center r, ∀ l ∈ label.support,
      (φ₂ l ∘ ((site.chart i).symm : X → M)) =ᶠ[𝓝 z] (φ₁ l ∘ ((site.chart i).symm : X → M))) :
    MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₂ w₂) j β u R C N i label center r exp Δ where
  domain := S.domain
  openDomain := S.openDomain
  readingDomain := S.readingDomain
  frame := S.frame
  strength := S.strength
  referenceBasis := S.referenceBasis
  nominal := S.nominal
  angleBound := S.angleBound
  centerCost := by
    have haEq :
        (fun y : X ↦ Complex.exp (Complex.I * ((∑ v ∈ label.support, (label v : ℝ) *
          (site.withMaterialPhases φ₂ w₂).phase i v y / (site.withMaterialPhases φ₂ w₂).wavelength i v : ℝ) : ℂ))) =ᶠ[𝓝 center]
        (fun y : X ↦ Complex.exp (Complex.I * ((∑ v ∈ label.support, (label v : ℝ) *
          (site.withMaterialPhases φ₁ w₁).phase i v y / (site.withMaterialPhases φ₁ w₁).wavelength i v : ℝ) : ℂ))) := by
      have hsum : ∀ᶠ y in 𝓝 center, ∀ v ∈ label.support,
          (site.withMaterialPhases φ₂ w₂).phase i v y = (site.withMaterialPhases φ₁ w₁).phase i v y :=
        (Filter.eventually_all_finset label.support).mpr
          fun v hv ↦ hgerm center (Metric.mem_closedBall_self hr) v hv
      filter_upwards [hsum] with y hy
      congr 3
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hy v hv]
      change (label v : ℝ) * (φ₁ v ((site.chart i).symm y)) / w₂ v =
        (label v : ℝ) * (φ₁ v ((site.chart i).symm y)) / w₁ v
      rw [hw v hv]
    have hcarEq :
        materialGridCenterCarrier (site.withMaterialPhases φ₂ w₂) i label exp center =
        materialGridCenterCarrier (site.withMaterialPhases φ₁ w₁) i label exp center := by
      unfold materialGridCenterCarrier
      dsimp only
      rw [haEq.eq_of_nhds, haEq.fderiv_eq]
      rfl
    rw [hcarEq]
    exact S.centerCost
  spectrum := S.spectrum
  fastest := fun l hl ↦ by
    change site.amplitude ^ exp ≤ w₂ l
    rw [hw l hl]
    exact S.fastest l hl
  phaseSmooth := hsmooth
  phaseFirst := fun z hz l hl ↦ by
    change ‖fderiv ℝ (φ₂ l ∘ ((site.chart i).symm : X → M)) z‖ ≤ R.phase
    rw [(hgerm z hz l hl).fderiv_eq]
    exact S.phaseFirst z hz l hl
  hessian := fun z hz l hl ↦ by
    change ‖iteratedFDeriv ℝ 2 (φ₂ l ∘ ((site.chart i).symm : X → M)) z‖ ≤ C.hessian
    rw [((hgerm z hz l hl).iteratedFDeriv ℝ 2).eq_of_nhds]
    exact S.hessian z hz l hl
  phaseJets := fun k hk1 hkN z hz l hl ↦ by
    change (Real.sqrt (site.amplitude ^ exp)) ^ k *
        ‖iteratedFDeriv ℝ (k + 1) (φ₂ l ∘ ((site.chart i).symm : X → M)) z‖ ≤ (R.phaseJet : ℝ) * Δ
    rw [((hgerm z hz l hl).iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
    exact S.phaseJets k hk1 hkN z hz l hl
  rowSlope := S.rowSlope
  material := S.material

end CarrierGermTransport

section VelocityWindowGermTransport

variable {«ι» M : Type*} {n : ℕ} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))

omit [IsManifold 𝓘(ℝ, X) ∞ M] in
private lemma actualVelocity_eq_zero_of_notMem_tsupport
    {f : M → E (criticalDim n)} {p : M} (hp : p ∉ tsupport f) :
    actualVelocity (I := IM) f p = 0 := by
  have hzero : f =ᶠ[𝓝 p] (fun _ : M ↦ (0 : E (criticalDim n))) :=
    notMem_tsupport_iff_eventuallyEq.mp hp
  change mfderiv IM IY f p = 0
  rw [hzero.mfderiv_eq]
  exact mfderiv_const (I := IM) (I' := IY) (c := (0 : E (criticalDim n))) (x := p)

omit [Fintype «ι»] in
/-- **Local-Germ Transport of `LetterAttenuatedVelocityWindow`**:
Replaces the site's phase/wavelength register `(φ₁, w₁)` by `(φ₂, w₂)` on any
`LetterAttenuatedVelocityWindow` whenever `(φ₂, w₂)` agrees with `(φ₁, w₁)` locally (`=ᶠ[𝓝 z]`)
on every active mode at `(site.chart o).symm z`. Inactive modes vanish on an open neighborhood of
`z` and require zero phase comparison! -/
theorem letterAttenuatedVelocityWindow_congr_phase_germ
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ₁ φ₂ : Reg → M → ℝ) (w₁ w₂ : Reg → ℝ)
    (W : MixedPhysicalWeight Reg n M)
    (o : «ι») (N P : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (key : Reg) (C_att : ℝ) (z : X)
    (hgerm : ∀ a : Fin W.weight.count,
      (site.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
      ∀ l ∈ (W.label a).support,
        (φ₂ l ∘ ((site.chart o).symm : X → M) =ᶠ[𝓝 z] φ₁ l ∘ ((site.chart o).symm : X → M)) ∧
          w₂ l = w₁ l)
    (h : LetterAttenuatedVelocityWindow (site.withMaterialPhases φ₁ w₁) W o N P ell rate τ prior
      keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow (site.withMaterialPhases φ₂ w₂) W o N P ell rate τ prior
      keyOwner keyCenter keyScale key C_att z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ := h
  let L₁ := site.withMaterialPhases φ₁ w₁
  let L₂ := site.withMaterialPhases φ₂ w₂
  let e := site.chart o
  let T₁ := WeightCarrierTable.integer W.weight W.label (L₁.phase o) (L₁.wavelength o)
  let T₂ := WeightCarrierTable.integer W.weight W.label (L₂.phase o) (L₂.wavelength o)
  have hmodeNbhd : ∀ a : Fin W.weight.count,
      ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧
        ∀ y ∈ U, fullIntegerVelocityOperators T₂ e y (some a) =
          fullIntegerVelocityOperators T₁ e y (some a) := by
    intro a
    by_cases hact : e.symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)
    · have hEv : ∀ᶠ y in 𝓝 z, ∀ l ∈ (W.label a).support,
          φ₂ l (e.symm y) = φ₁ l (e.symm y) :=
        (Filter.eventually_all_finset (W.label a).support).mpr
          fun l hl ↦ (hgerm a hact l hl).1
      obtain ⟨U, hUsub, hUop, hzU⟩ := _root_.mem_nhds_iff.mp hEv
      refine ⟨O ∩ U, hO.inter hUop, ⟨hz, hzU⟩, inter_subset_left, fun y hy ↦ ?_⟩
      have hphaseEq : weightPhaseSlot T₂.phase (some a) y = weightPhaseSlot T₁.phase (some a) y := by
        change materialIntegerPhase (W.label a) (L₂.phase o) (L₂.wavelength o) y =
          materialIntegerPhase (W.label a) (L₁.phase o) (L₁.wavelength o) y
        unfold materialIntegerPhase
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        change Complex.exp (Complex.I * ((φ₂ l (e.symm y) / w₂ l : ℝ) : ℂ)) ^ (W.label a l) =
          Complex.exp (Complex.I * ((φ₁ l (e.symm y) / w₁ l : ℝ) : ℂ)) ^ (W.label a l)
        rw [hUsub hy.2 l hl, (hgerm a hact l hl).2]
      unfold fullIntegerVelocityOperators
      rw [hphaseEq]
    · let S_c : Set M := (tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a))ᶜ
      have hSc_op : IsOpen S_c := ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl
      let U : Set X := O ∩ (e.target ∩ (e.symm ⁻¹' S_c))
      have hUop : IsOpen U := hO.inter (e.isOpen_inter_preimage_symm hSc_op)
      refine ⟨U, hUop, ⟨hz, hsub hz, hact⟩, inter_subset_left, fun y hy ↦ ?_⟩
      have hyNot : e.symm y ∉ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) := hy.2.2
      have hre0 : actualVelocity (I := IM) (weightRealSlot W.weight (some a)) (e.symm y) = 0 :=
        actualVelocity_eq_zero_of_notMem_tsupport (fun h ↦ hyNot (Or.inl h))
      have him0 : actualVelocity (I := IM) (weightImagSlot W.weight (some a)) (e.symm y) = 0 :=
        actualVelocity_eq_zero_of_notMem_tsupport (fun h ↦ hyNot (Or.inr h))
      unfold fullIntegerVelocityOperators
      dsimp only
      rw [hre0, him0, ContinuousLinearMap.zero_comp]
      apply Prod.ext <;> (ext v; simp)
  choose U hUop hzU hUsub hUeq using hmodeNbhd
  let O' : Set X := O ∩ ⋂ a : Fin W.weight.count, U a
  have hO'op : IsOpen O' := hO.inter (isOpen_iInter_of_finite hUop)
  have hzO' : z ∈ O' := ⟨hz, Set.mem_iInter.mpr hzU⟩
  have hO'subO : O' ⊆ O := inter_subset_left
  have hEqOn : ∀ i : Option (Fin W.weight.count), ∀ y ∈ O',
      fullIntegerVelocityOperators T₂ e y i = fullIntegerVelocityOperators T₁ e y i := by
    intro i y hy
    cases i with
    | none => rfl
    | some a => exact hUeq a y (Set.mem_iInter.mp hy.2 a)
  refine ⟨O', fees, hO'op, hzO', hO'subO.trans hsub, fun i ↦ ?_, hpays, hatt⟩
  have h1 := (htab i).1.change_width (v := ell) le_rfl hO'subO Subset.rfl
  have h2 := (htab i).2.change_width (v := ell) le_rfl hO'subO Subset.rfl
  simp only [div_self ell.property.ne', max_self, one_pow, one_mul] at h1 h2
  have hEv1 : (fun y ↦ (fullIntegerVelocityOperators T₂ e y i).1) =ᶠ[𝓝 z]
      (fun y ↦ (fullIntegerVelocityOperators T₁ e y i).1) :=
    Filter.eventually_of_mem (hO'op.mem_nhds hzO') fun y hy ↦ congrArg Prod.fst (hEqOn i y hy)
  have hEv2 : (fun y ↦ (fullIntegerVelocityOperators T₂ e y i).2) =ᶠ[𝓝 z]
      (fun y ↦ (fullIntegerVelocityOperators T₁ e y i).2) :=
    Filter.eventually_of_mem (hO'op.mem_nhds hzO') fun y hy ↦ congrArg Prod.snd (hEqOn i y hy)
  constructor
  · refine ⟨h1.smooth.congr fun y hy ↦ congrArg Prod.fst (hEqOn i y hy),
      h1.budget.1.congr fun y hy ↦ congrArg Prod.fst (hEqOn i y hy),
      h1.budget.2.1, fun k hk x hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]
    change (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ (fullIntegerVelocityOperators T₂ e y i).1) z‖ ≤ fees i
    rw [(hEv1.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h1.budget.2.2 k hk z (mem_singleton z)
  · refine ⟨h2.smooth.congr fun y hy ↦ congrArg Prod.snd (hEqOn i y hy),
      h2.budget.1.congr fun y hy ↦ congrArg Prod.snd (hEqOn i y hy),
      h2.budget.2.1, fun k hk x hx ↦ ?_⟩
    rw [mem_singleton_iff.mp hx]
    change (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ (fullIntegerVelocityOperators T₂ e y i).2) z‖ ≤ fees i
    rw [(hEv2.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h2.budget.2.2 k hk z (mem_singleton z)

/-- Promote any `observedVelocityWindow` of a primary weight `W` (e.g. Band-0 `U` or Band-1 `P₀`)
whose active letters are supported in `(L.chart (keyOwner key)).symm '' (closedBall (keyCenter key)
(R_rad * keyScale key) ∩ target)` to a `LetterAttenuatedVelocityWindow` of arbitrary moment `P : ℕ`
with pure constant `C_att = (1 + R_rad) ^ P` and ZERO extra loss. -/
theorem letterAttenuatedVelocityWindow_of_observed_and_keySupport
    (L : MixedPhysicalSite Reg «ι» n M)
    (W : MixedPhysicalWeight Reg n M)
    (o : «ι») (N P : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (R_rad : ℝ) (hR : 0 ≤ R_rad)
    (hsupp : ∀ a : Fin W.weight.count, ∀ key ∈ (W.label a).support,
      tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
        (L.chart (keyOwner key)).symm ''
          (Metric.closedBall (keyCenter key) (R_rad * (keyScale key : ℝ)) ∩
            (L.chart (keyOwner key)).target))
    (key : Reg) (z : X)
    (h : L.observedVelocityWindow W o N ell rate τ prior z) :
    LetterAttenuatedVelocityWindow L W o N P ell rate τ prior
      keyOwner keyCenter keyScale key ((1 + R_rad) ^ P) z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays⟩ := h
  let e := L.chart o
  let T := WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
  let active : Fin W.weight.count → Prop := fun a ↦
    e.symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)
  let fees' : Option (Fin W.weight.count) → ℝ := fun i ↦
    match i with
    | none => fees none
    | some a => if active a then fees (some a) else 0
  have hfeesNN : ∀ i, 0 ≤ fees i := fun i ↦ (htab i).1.budget.2.1
  have hfees'NN : ∀ i, 0 ≤ fees' i := fun i ↦ by
    cases i with
    | none => exact hfeesNN none
    | some a =>
      dsimp only [fees']
      split_ifs
      · exact hfeesNN (some a)
      · exact le_rfl
  have hfees'Le : ∀ i, fees' i ≤ fees i := fun i ↦ by
    cases i with
    | none => exact le_rfl
    | some a =>
      dsimp only [fees']
      split_ifs
      · exact le_rfl
      · exact hfeesNN (some a)
  have hmodeNbhd : ∀ a : Fin W.weight.count,
      ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧
        (¬ active a → ∀ y ∈ U, fullIntegerVelocityOperators T e y (some a) = (0, 0)) := by
    intro a
    by_cases hact : active a
    · exact ⟨O, hO, hz, Subset.rfl, fun hna ↦ (hna hact).elim⟩
    · let S_c : Set M := (tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a))ᶜ
      have hSc_op : IsOpen S_c := ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl
      let U : Set X := O ∩ (e.target ∩ (e.symm ⁻¹' S_c))
      have hUop : IsOpen U := hO.inter (e.isOpen_inter_preimage_symm hSc_op)
      refine ⟨U, hUop, ⟨hz, hsub hz, hact⟩, inter_subset_left, fun _ y hy ↦ ?_⟩
      have hyNot : e.symm y ∉ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) := hy.2.2
      have hre0 : actualVelocity (I := IM) (weightRealSlot W.weight (some a)) (e.symm y) = 0 :=
        actualVelocity_eq_zero_of_notMem_tsupport (fun h ↦ hyNot (Or.inl h))
      have him0 : actualVelocity (I := IM) (weightImagSlot W.weight (some a)) (e.symm y) = 0 :=
        actualVelocity_eq_zero_of_notMem_tsupport (fun h ↦ hyNot (Or.inr h))
      unfold fullIntegerVelocityOperators
      dsimp only
      rw [hre0, him0, ContinuousLinearMap.zero_comp]
      apply Prod.ext <;> (ext v; simp)
  choose U hUop hzU hUsub hUzero using hmodeNbhd
  let O' : Set X := O ∩ ⋂ a : Fin W.weight.count, U a
  have hO'op : IsOpen O' := hO.inter (isOpen_iInter_of_finite hUop)
  have hzO' : z ∈ O' := ⟨hz, Set.mem_iInter.mpr hzU⟩
  have hO'subO : O' ⊆ O := inter_subset_left
  refine ⟨O', fees', hO'op, hzO', hO'subO.trans hsub, fun i ↦ ?_,
    ⟨Finset.sum_nonneg fun i _ ↦ hfees'NN i,
      (Finset.sum_le_sum fun i _ ↦ hfees'Le i).trans hpays.2⟩, ?_⟩
  · have h1 := (htab i).1.change_width (v := ell) le_rfl hO'subO Subset.rfl
    have h2 := (htab i).2.change_width (v := ell) le_rfl hO'subO Subset.rfl
    simp only [div_self ell.property.ne', max_self, one_pow, one_mul] at h1 h2
    cases i with
    | none => exact ⟨h1, h2⟩
    | some a =>
      by_cases hact : active a
      · simpa only [fees', hact, ite_true] using And.intro h1 h2
      · have hZeroOn : ∀ y ∈ O', fullIntegerVelocityOperators T e y (some a) = (0, 0) :=
          fun y hy ↦ hUzero a hact y (Set.mem_iInter.mp hy.2 a)
        have hEv1 : (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).1) =ᶠ[𝓝 z] (fun _ ↦ 0) :=
          Filter.eventually_of_mem (hO'op.mem_nhds hzO') fun y hy ↦ congrArg Prod.fst (hZeroOn y hy)
        have hEv2 : (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).2) =ᶠ[𝓝 z] (fun _ ↦ 0) :=
          Filter.eventually_of_mem (hO'op.mem_nhds hzO') fun y hy ↦ congrArg Prod.snd (hZeroOn y hy)
        simp only [fees', hact, ite_false]
        constructor
        · refine ⟨h1.smooth, h1.budget.1, le_rfl, fun k _ x hx ↦ ?_⟩
          rw [mem_singleton_iff.mp hx]
          change (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).1) z‖ ≤ 0
          rw [(hEv1.iteratedFDeriv ℝ k).eq_of_nhds]
          cases k with
          | zero => simp [iteratedFDeriv_zero_apply]
          | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
        · refine ⟨h2.smooth, h2.budget.1, le_rfl, fun k _ x hx ↦ ?_⟩
          rw [mem_singleton_iff.mp hx]
          change (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun y ↦ (fullIntegerVelocityOperators T e y (some a)).2) z‖ ≤ 0
          rw [(hEv2.iteratedFDeriv ℝ k).eq_of_nhds]
          cases k with
          | zero => simp [iteratedFDeriv_zero_apply]
          | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  · let w := keyAttenWeight L keyOwner keyCenter keyScale key (e.symm z)
    have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin W.weight.count ↦ key ∈ (W.label a).support),
        w ^ P * fees' (some a) ≤ (1 + R_rad) ^ P * fees' (some a) := by
      intro a ha
      have hkeyMem : key ∈ (W.label a).support := (Finset.mem_filter.mp ha).2
      by_cases hact : active a
      · obtain ⟨u, ⟨huBall, huTgt⟩, huEq⟩ := hsupp a key hkeyMem hact
        have hwLe : w ≤ 1 + R_rad := by
          dsimp only [w]
          rw [← huEq, keyAttenWeight_self L keyOwner keyCenter keyScale key huTgt]
          have hdist : dist u (keyCenter key) ≤ R_rad * (keyScale key : ℝ) := Metric.mem_closedBall.mp huBall
          have hdiv : dist u (keyCenter key) / (keyScale key : ℝ) ≤ R_rad :=
            (div_le_iff₀ (keyScale key).property).mpr hdist
          linarith only [hdiv]
        have hpowLe : w ^ P ≤ (1 + R_rad) ^ P :=
          pow_le_pow_left₀ (keyAttenWeight_pos L keyOwner keyCenter keyScale key _).le hwLe P
        exact mul_le_mul_of_nonneg_right hpowLe (hfees'NN (some a))
      · simp only [fees', hact, ite_false, mul_zero, le_rfl]
    calc
      w ^ P * (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count ↦ key ∈ (W.label a).support),
          fees' (some a))
        = ∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count ↦ key ∈ (W.label a).support),
            w ^ P * fees' (some a) := Finset.mul_sum _ _ _
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count ↦ key ∈ (W.label a).support),
            (1 + R_rad) ^ P * fees' (some a) := Finset.sum_le_sum hterm
      _ = (1 + R_rad) ^ P * (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count ↦ key ∈ (W.label a).support),
            fees' (some a)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + R_rad) ^ P * (∑ a : Fin W.weight.count, fees' (some a)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun a ↦ hfees'NN (some a))
            (pow_nonneg (by linarith only [hR]) P)
      _ ≤ (1 + R_rad) ^ P * (∑ i : Option (Fin W.weight.count), fees' i) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith only [hR]) P)
          rw [Fintype.sum_option]
          linarith only [hfees'NN none]
      _ ≤ (1 + R_rad) ^ P * rate.value L.amplitude L.δ τ prior :=
          mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun i _ ↦ hfees'Le i).trans hpays.2)
            (pow_nonneg (by linarith only [hR]) P)

end VelocityWindowGermTransport

#print axioms contMDiff_comp_chart_symm_contDiffOn
#print axioms rim_affine_contDiffOn_chart
#print axioms rim_affine_germ_eq_extendMaterialPhase
#print axioms materialGridCarrierSource_congr_germ
#print axioms letterAttenuatedVelocityWindow_congr_phase_germ
#print axioms letterAttenuatedVelocityWindow_of_observed_and_keySupport

end CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue
