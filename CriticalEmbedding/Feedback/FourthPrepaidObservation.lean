import CriticalEmbedding.Feedback.FourthRemodulation

/-! Localize the support of actual physical returns without changing the mass, phase or registered position. -/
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


section LocalReturn
variable (base : MixedPhysicalSite κ «ι» n M) (U V Z : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover base U)
local notation "Row₁" => (κ →₀ ℤ)

/-- A physical return is observed on *every* open patch, not merely on
the full owner cell. Hence a nonzero active label is supported on the
literal palette of the observation point. -/
private theorem active_return_word
    {m : ℕ} (W : Weight) (b : «ι») (z : X) (O : Set X) (hz : z ∈ O)
    (D₁ : X → X → X → (Row₁ →₀ ℝ) × (Row₁ →₀ ℝ))
    (P : Finset κ)
    (uses : PhysicalReturnUsesSource (W.carriers (base.phase b) (base.wavelength b))
      (base.chart b) O D₁)
    (support : ∀ y ∈ O, ∀ u v, IntegerTableOn P m (D₁ u v y))
    (j : Fin W.weight.count)
    (present : (base.chart b).symm z ∈ tsupport (W.weight.realField j)) :
    W.label j ∈ integerPrimaryWords P m := by
  rcases uses z hz j (Or.inl present) with zero | ⟨w,hw,a,c,amp⟩
  · change W.label j = 0 at zero
    rw [zero]
    exact integerPrimaryWords_zero_mem _ _
  · by_contra outside
    have opp : -W.label j ∉ integerPrimaryWords P m :=
      fun yes ↦ outside (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p,q⟩ := support w hw a c _ outside
    obtain ⟨p',q'⟩ := support w hw a c _ opp
    change (D₁ a c w).1 (W.label j) + (D₁ a c w).1 (-W.label j) ≠ 0 ∨
      (D₁ a c w).2 (W.label j) - (D₁ a c w).2 (-W.label j) ≠ 0 at amp
    simp [p,q,p',q'] at amp

theorem local_return_letters
    (second : base.uses V (base.forcing U U U 0))
    (third : base.uses Z (base.forcing U V U 1))
    (b : «ι») (z : X) (hz : z ∈ base.obs b) :
    let P := integerObservedPrimaries base.chart cover.source cover.body cover.primary b z
    (∀ j, (base.chart b).symm z ∈ tsupport (V.weight.realField j) →
      V.label j ∈ integerPrimaryWords P 2) ∧
    (∀ j, (base.chart b).symm z ∈ tsupport (Z.weight.realField j) →
      Z.label j ∈ integerPrimaryWords P 3) := by
  intro P
  have ht : z ∈ (base.chart b).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff b) _ _ hz
  obtain ⟨U₀,opened,center,carry⟩ :=
    exists_primary_patch_at_observation base.chart cover.source cover.body cover.closed b z ht
  let O := U₀ ∩ (base.chart b).target
  have op : IsOpen O := opened.inter (base.chart b).open_target
  have zo : z ∈ O := ⟨center,ht⟩
  let ka := U.carriers (base.phase b) (base.wavelength b)
  let kb := V.carriers (base.phase b) (base.wavelength b)
  let kc := Z.carriers (base.phase b) (base.wavelength b)
  have usesV := second b O op Set.inter_subset_right
  have usesZ := third b O op Set.inter_subset_right
  have supply := quartic_velocity_words_of_physical_returns ka kb kc base.chart cover.source
    cover.body cover.primary b z O (fun w hw ↦ carry w hw.1)
    cover.realBody cover.imagBody cover.label usesV usesZ
  refine ⟨active_return_word base V b z O zo _ P usesV ?_,
    active_return_word base Z b z O zo _ P usesZ ?_⟩
  · intro w hw a d
    exact (physicalGram_integerTableOn ka ka P 1 1 _ w a d
      (supply.1 w hw a) (supply.1 w hw d)).neg
  · intro w hw a d
    exact ((physicalGram_integerTableOn ka kb P 1 2 _ w a d
      (supply.1 w hw a) (supply.2.1 w hw d)).add
      (physicalGram_integerTableOn kb ka P 2 1 _ w a d
        (supply.2.1 w hw a) (supply.1 w hw d))).neg
end LocalReturn

section Installed
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Wave" => MixedPhysicalWeight Key n M
variable (site : MixedPhysicalSite Key «ι» n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
local notation "base₁" => site.withMaterialPhases phase wave
variable (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (src : Fin U.weight.count → FixedGaussianMaterial site)
local notation "bill" => (fun o z ↦
  integerObservedPrimaries (base₁).chart cover.source cover.body cover.primary o z)

private theorem active_of_bill
    (W : Wave) (N : ℕ) (Q : ℝ≥0)
    (layout : ∀ a : Fin U.weight.count, (src a).source = cover.source a ∧ cover.body a ⊆ (src a).body)
    (mark : ∀ a, phase (cover.primary a) = (src a).extension.phase ∧ site.δ ≤ wave (cover.primary a))
    (band : ∀ a, ‖(src a).frequency‖ ≤ Q)
    (o : «ι») (z : X) (hz : z ∈ site.obs o)
    (support : ∀ i, (site.chart o).symm z ∈ tsupport (W.weight.realField i) →
      (W.label i).support ⊆ bill o z ∧
        (∑ l ∈ (W.label i).support, |(W.label i l:ℝ)|) ≤ 4) :
    let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
    active_angles base₁ W o N (4*(Q*T^(N+1))) z := by

  classical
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
  apply active_angles_of_letters base₁ W o N (Q*T^(N+1)) z O op mem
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
      have body := support i hit
      refine ⟨body.2,?_⟩
      intro l hl
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (body.1 hl)
      have located : e.symm z ∈ (src a).chart.symm '' (src a).body := by
        obtain ⟨p,hp,eq⟩ := (Finset.mem_filter.mp ha).2
        refine ⟨p,(layout a).2 hp,?_⟩
        change (site.chart (src a).source).symm p = e.symm z
        rw [(layout a).1]
        exact eq
      have jets := measured_letter site (src a) N o z hz Q (band a) located
      have q₀ : (base₁).phase o (cover.primary a) = (src a).extension.phase ∘ (e.symm : X → M) :=
        congrArg (fun f : M → ℝ ↦ f ∘ (e.symm : X → M)) (mark a).1
      rw [q₀]
      refine ⟨(mark a).2,jets.1.mono inside,?_⟩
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


theorem paid_physical_letters
    (V Z : Wave)
    (second : (base₁).uses V ((base₁).forcing U U U 0))
    (third : (base₁).uses Z ((base₁).forcing U V U 1))
    (N : ℕ) (Q : ℝ≥0)
    (layout : ∀ a : Fin U.weight.count, (src a).source = cover.source a ∧ cover.body a ⊆ (src a).body)
    (mark : ∀ a, phase (cover.primary a) = (src a).extension.phase ∧ site.δ ≤ wave (cover.primary a))
    (band : ∀ a, ‖(src a).frequency‖ ≤ Q)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
    let P := 4*(Q*T^(N+1))
    active_angles base₁ U b N P z ∧ active_angles base₁ V b N P z ∧ active_angles base₁ Z b N P z := by
  classical
  intro T P
  have hit := local_return_letters base₁ U V Z cover second third b z hz
  let P₀ := bill b z
  have pay (W : Wave) (k : ℕ) (small : k ≤ 4)
      (seen : ∀ i, (site.chart b).symm z ∈ tsupport (W.weight.realField i) →
        W.label i ∈ integerPrimaryWords P₀ k) :
      active_angles base₁ W b N P z := by
    apply active_of_bill site phase wave U cover src W N Q layout mark band b z hz
    intro i hi
    have occ := integerPrimaryWords_support_mass (seen i hi)
    exact ⟨occ.1,occ.2.trans (by exact_mod_cast small)⟩
  refine ⟨pay U 1 (by decide) ?_,pay V 2 (by decide) hit.1,pay Z 3 (by decide) hit.2⟩
  intro i hi
  have mem : i ∈ activeIntegerPacketModes (base₁).chart cover.source cover.body b z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,cover.realBody i hi⟩
  exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters P₀ _).2 (Or.inr
    ⟨cover.primary i,Finset.mem_image.mpr ⟨i,mem,rfl⟩,cover.label i⟩))

end Installed

section Selection
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key «ι» n M
local notation "Weight₀" => MixedPhysicalWeight Key n M
variable (s : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
local notation "live" => s.withMaterialPhases phase wave
variable (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (cover : MixedPrimaryCover (s.withMaterialPhases phase wave) U)
    (src : Fin U.weight.count → FixedGaussianMaterial s)

theorem charged_register_letters
    (second : (live).uses V ((live).forcing U U U 0))
    (third : (live).uses Z ((live).forcing U V U 1))
    (N : ℕ) (Q : ℝ≥0)
    (named : ∀ a : Fin U.weight.count, U.label a = Finsupp.single (Sum.inl a.val : ℕ⊕ℕ) 1)
    (layout : ∀ a : Fin U.weight.count, (src a).source = cover.source a ∧ cover.body a ⊆ (src a).body)
    (atLetter : ∀ a : Fin U.weight.count, phase (Sum.inl a.val) = (src a).extension.phase ∧ wave (Sum.inl a.val) = ((src a).width:ℝ)^2)
    (bound : ∀ a : Fin U.weight.count, ‖(src a).frequency‖ ≤ Q ∧ s.δ ≤ ((src a).width:ℝ)^2)
    (b : «ι») (z : X) (hz : z ∈ s.obs b) :
    let T := s.atlas.returnedVelocityTransition s.window s.closed s.inside N
    let P := 4*(Q*T^(N+1))
    active_angles live U b N P z ∧ active_angles live V b N P z ∧ active_angles live Z b N P z := by
  have alphabet : ∀ a : Fin U.weight.count, cover.primary a = Sum.inl a.val := by
    intro a
    by_contra different
    rcases cover.label a with pos | neg
    · have eqn := congrArg (fun f : Key →₀ ℤ ↦ f (Sum.inl a.val)) ((named a).symm.trans pos)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
    · have eqn := congrArg (fun f : Key →₀ ℤ ↦ f (Sum.inl a.val)) ((named a).symm.trans neg)
      simp [Finsupp.single_apply,different,Ne.symm different] at eqn
  apply paid_physical_letters s phase wave U cover src V Z second third N Q layout _
    (fun i ↦ (bound i).1) b z hz
  intro i
  rw [alphabet i,(atLetter i).2]
  exact ⟨(atLetter i).1,(bound i).2⟩

end Selection

section Early
open scoped Classical
variable [CompactSpace M] [DecidableEq «ι»]
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (j : T ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (q₀ : ℕ)
    (atlas : BufferedScalarAtlas «ι» n M) (geometry : MixedPriceGeometry atlas)
    (m : ℕ → ℕ) (N : ℕ → ℕ)
    (rates : ℕ → Fin 3 → MixedInverseRates) (raw : ℕ → NativeGridSeedCosts)
    (Q : ℕ → ℝ≥0) (fee : ℕ → Fin 2 → ForcingSeedRate)
local notation "Site₂" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Weight₂" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "baseline" => (fun r ↦ prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q₀) (M:=M)
  j dual basis (m r) (nativeGridFeedbackDepth n r) (rates r) (raw r) (nativeGridCountRate «ι» n))
local notation "par₀" => (fun r ↦ nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q₀) (M:=M)
  j dual basis r (m r) (rates r) (raw r) (nativeGridCountRate «ι» n))
local notation "transition₀" => (fun r ↦ atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside (N r))
local notation "maskRate" => (fun r ↦ (carrierObservationCutoffPrice atlas (N r):ℝ))
local notation "cone" => (fun r ↦ 4 * (Q r * (transition₀ r)^(N r + 1)))

private theorem transition_eq (a a₀ : BufferedScalarAtlas «ι» n M) (w w₀ : «ι» → Set M)
    (hc : ∀ i, IsClosed (w i)) (hc₀ : ∀ i, IsClosed (w₀ i))
    (hi : ∀ i, w i ⊆ (a.chart i).source) (hi₀ : ∀ i, w₀ i ⊆ (a₀.chart i).source)
    (k : ℕ) (ha : a = a₀) (hw : w = w₀) :
    a.returnedVelocityTransition w hc hi k = a₀.returnedVelocityTransition w₀ hc₀ hi₀ k := by
  subst a₀; subst w₀; rfl

/-- Choose old before the reached seed, the height, actual spectra and
the three positions.  The two adjusted coefficients may be arbitrary
fixed bills; only their *loss* must be no larger than the prepaid loss.
The read is the full physical fourth forcing, not merely its zero mode. -/
theorem actual_fourth_early :
    ∃ old : ℕ → Pos, ∀ (r : ℕ) (s : Site₂) (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ),
    let P : PhysicalFeedbackParameters n r := par₀ r
    let L := s.withMaterialPhases phase wave
    let h := s.amplitude
    let e := blockExponent r
    let H := quarticFeedbackSourceOrder (m r) (nativeGridFeedbackDepth n r) 2
    let w : Pos := ⟨Real.sqrt (h^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos s.positive _)⟩
    let A : ForcingSeedRate := (baseline r).2 0
    let τ := P.β + P.η
    s.atlas = atlas → s.window = geometry.window → s.δ = h^(e+2*P.β) →
    h ≤ (old r:ℝ) → N r ≤ H → (∀ i, (fee r i).loss ≤ ((baseline r).2 i.succ).loss) →
    ∀ (U V Z : Weight₂) (cover : MixedPrimaryCover L U) (src : Fin U.weight.count → FixedGaussianMaterial s),
    L.uses V (L.forcing U U U 0) → L.uses Z (L.forcing U V U 1) →
    (∀ a, (src a).source = cover.source a ∧ cover.body a ⊆ (src a).body) →
    (∀ a, phase (cover.primary a) = (src a).extension.phase ∧ s.δ ≤ wave (cover.primary a)) →
    (∀ a, ‖(src a).frequency‖ ≤ Q r) →
    ∀ (o : «ι») (k : ℕ) (R : NormalMeanChart T k L.G (L.chart o) L.slope)
      (centers : «ι» → X) (mesh : Pos) (number : Fin n → ℤ),
    let χ := physicalGridMask s.atlas s.center s.scale centers mesh o number ∘ ((s.chart o).symm : X → M)
    R.stress = j → R.support ⊆ s.obs o →
    (mesh:ℝ) ≤ 1 → s.δ ≤ (mesh:ℝ) →
    (∀ z ∈ s.obs o, L.observedVelocityWindow U o H w A τ 0 z) →
    (∀ z ∈ s.obs o, L.observedVelocityWindow V o H w (fee r 0) τ 1 z) →
    (∀ z ∈ s.obs o, L.observedVelocityWindow Z o H w (fee r 1) τ 2 z) →
    ForcingJet (N r) (observedWidth L) R.domain R.support
      ((signedGain e h)⁻¹ • fun y ↦ χ y • fourthForce R U.weight V.weight Z.weight y) 1 := by
  let bill₀ := fun r ↦ windowCost (N r) (cone r) ‖integerFeedbackStressRead j‖ (maskRate r)
    ((baseline r).2 0) (fee r 0) (fee r 1)
  obtain ⟨old,early⟩ := full_prestate_cap bill₀
  refine ⟨old, ?_⟩
  intro r s phase wave P L h e H w A τ atlasEq windowsEq width cheap grade loss
    U V Z cover src second third layout mark band o k R centers mesh number χ direct measured smallMesh fits first readV readZ
  have small := paid_fourth_losses (κ:=ℕ⊕ℕ) («ι»:=«ι») (q:=q₀) (M:=M)
    j dual basis r (m r) (rates r) (raw r) (fee r) loss
  have narrow : s.δ ≤ (w:ℝ) := by
    rw [width]
    exact (Real.rpow_le_rpow_of_exponent_ge s.positive s.small
      (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.beta_pos.le))).trans
        (Real.le_sqrt_of_sq_le (by
          nlinarith [Real.rpow_nonneg s.positive.le e,
            Real.rpow_le_one s.positive.le s.small (blockExponent_pos r).le]))
  have T₀ : s.atlas.returnedVelocityTransition s.window s.closed s.inside (N r) = transition₀ r := by
    exact transition_eq _ _ _ _ _ _ _ _ _ atlasEq windowsEq
  have angles (z : X) (hz : z ∈ R.support) :=
    paid_physical_letters s phase wave U cover src V Z second third (N r) (Q r)
      layout mark band o z (measured hz)
  have active (z : X) (hz : z ∈ R.support) :
      active_angles L U o (N r) (cone r) z ∧ active_angles L V o (N r) (cone r) z ∧
      active_angles L Z o (N r) (cone r) z := by
    have a := angles z hz
    dsimp only at a
    rw [T₀] at a
    exact a
  have mask : ForcingJet (N r) (observedWidth L) R.domain R.support χ (maskRate r) := by
    have price := (exists_physicalGridMask_prices s.atlas (N r)).choose_spec
      s.center s.scale s.smallScale centers mesh smallMesh (observedWidth L) o number
      R.domain R.support R.openDomain R.inside R.buffered measured
    have same : carrierObservationCutoffPrice atlas (N r) = carrierObservationCutoffPrice s.atlas (N r) :=
      congrArg (fun a ↦ carrierObservationCutoffPrice a (N r)) atlasEq.symm
    have flat : max 1 (((observedWidth L):ℝ)/(mesh:ℝ)) = 1 := max_eq_left ((div_le_one mesh.property).mpr fits)
    rw [flat,one_pow,one_mul] at price
    change ForcingJet (N r) (observedWidth L) R.domain R.support χ (carrierObservationCutoffPrice atlas (N r):ℝ)
    rw [same]
    exact price
  have got := physical_fourth_at_gain L o R U V Z A (fee r 0) (fee r 1) (N r) H w (cone r)
    e P.β τ (maskRate r) χ grade narrow width small.2.1 small.2.2 mask
    (fun z hz ↦ first z (measured hz)) (fun z hz ↦ readV z (measured hz))
    (fun z hz ↦ readZ z (measured hz)) (fun z hz ↦ (active z hz).1)
    (fun z hz ↦ (active z hz).2.1) (fun z hz ↦ (active z hz).2.2)
  apply got.increase
  exact early r h P.β _ small.1 s.positive s.small cheap (by rw [direct])

end Early
#print axioms local_return_letters
#print axioms paid_physical_letters
#print axioms charged_register_letters
#print axioms actual_fourth_early
end CriticalEmbedding.Convergence.FourthPolarization
