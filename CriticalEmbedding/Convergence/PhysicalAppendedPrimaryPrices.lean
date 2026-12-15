import CriticalEmbedding.Convergence.PhysicalAppendedExitPrices
import CriticalEmbedding.Convergence.PhysicalAppendedRoomCount
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

/-! Primary prices for a single shared secondary registration. The observation
clock is the fresh square. A zero aperture deletes no address and no charge
is assessed on an inactive body. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister

open MeasureTheory
open scoped ComplexConjugate
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200
set_option Elab.async false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Pos" => {d : ℝ // 0 < d}
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation

private theorem appended_zero_native (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp,?_⟩
  intro j _
  change δ^j*‖iteratedFDerivWithin ℝ (j+1) (fun _ : X ↦ (0:Y)) e.target z‖ ≤ 0
  simp [iteratedFDerivWithin_const_of_ne (by omega : j+1 ≠ 0)]

private theorem appended_zero_strain (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (σ : ℝ) :
    linearStrain (I:=IM) σ F (0 : M → Y) = 0 := by
  funext x
  ext u v
  change σ⁻¹*metricCrossTerm (I:=IM) F (fun _ : M ↦ (0 : Y)) x u v = 0
  rw [←deriv_actual_metric_path F _ smooth contMDiff_const]
  simp

private theorem appended_zero_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X ↦ (0:ℝ)) z k δ 0) := by
  refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

/-- Transfer the actual local source jet: its h² factor already includes
the strain normalization, not the coefficient on the sampled position. -/
private theorem appended_projection_jet {site : Site} (B : FixedGaussianMaterial site)
    (m : ℕ) (E₀ : ℝ≥0)
    (jets : ∀ x ∈ B.body, ∀ u v, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
        (B.spatialSite.sourceProjection site.reference site.σ u v)
        (site.amplitude^(2:ℝ)*((E₀:ℝ)*‖u‖*‖v‖)))
    (b : L) (z : X) (hz : z ∈ site.obs b) (k : ℕ) (hk : k ≤ m) (u v : X) :
    let price := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀*site.amplitude^(2:ℝ)
    let charge := if (site.chart b).symm z ∈ B.chart.symm '' B.body then price else 0
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference (B.onManifold B.nativeReal)) y) z k site.δ (charge*(‖u‖*‖v‖))) := by
  classical
  intro price charge
  let F := B.spatialSite
  let T := gaussianProjectionTransition site.atlas site.window site.closed site.inside m
  let A := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
  have early := gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m
  have tpos : 0 ≤ T := zero_le_one.trans early.1
  have apos : 0 ≤ A := early.2.1
  have hob := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have zt := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have pn : 0 ≤ price := mul_nonneg (mul_nonneg apos E₀.2) (Real.rpow_nonneg site.positive.le _)
  have pay : 0 ≤ charge*(‖u‖*‖v‖) := by
    apply mul_nonneg _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    dsimp only [charge]
    split_ifs <;> first | exact pn | exact le_rfl
  apply F.linearStrain_jet_on_support (site.chart b) hob site.reference site.σ u v z zt k site.δ _ pay
  intro hit
  have active : (site.chart b).symm z ∈ B.chart.symm '' B.body := hit
  have xmem : B.chart ((site.chart b).symm z) ∈ B.body := by
    obtain ⟨x,hx,eq⟩ := active
    rw [← eq,B.chart.right_inv (B.target hx)]
    exact hx
  let unit := (E₀:ℝ)*site.amplitude^(2:ℝ)
  have unit0 : 0 ≤ unit := mul_nonneg E₀.2 (Real.rpow_nonneg site.positive.le _)
  have read (q : ℕ) (hq : q ≤ k) (a d : X) :
      site.δ^q*‖iteratedFDeriv ℝ q (F.sourceProjection site.reference site.σ a d)
        (B.chart ((site.chart b).symm z))‖ ≤ unit*‖a‖*‖d‖ := by
    let x := B.chart ((site.chart b).symm z)
    obtain ⟨O,op,mem,jet⟩ := jets x xmem a d
    have h := jet.budget.2.2 q (hq.trans hk) x (mem_singleton x)
    refine h.trans ?_
    dsimp only [unit]
    exact le_of_eq (by ring)
  have trans := early.2.2.2 site.center site.scale site.smallScale B.source b z hz (B.window active)
  obtain ⟨p⟩ := F.observed_projection_bound (site.chart b) hob site.reference site.smooth site.σ z zt hit k site.δ T unit
    (Real.rpow_pos_of_pos site.positive _) (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg)
    tpos unit0 (fun j hj hq ↦ trans j hj (by omega)) read u v
  refine ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans ?_⟩⟩
  rw [show charge = A*unit by simp only [charge,if_pos active,price,A,unit]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (early.2.2.1 k hk) unit0)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem appended_direct_primary (site : Site) (N m : ℕ)
    (realPart imagPart : Fin N → M → Y) (regular : ∀ a, ContMDiff IM IY ∞ (realPart a))
    (wave : Fin N → ℝ) (wave_ne : ∀ a, wave a ≠ 0)
    (K fee : ℝ) (value error : L → X → Fin N → ℝ)
    (native : ∀ b z, z ∈ site.obs b → ∀ a,
      NativePacketBound (site.chart b) z (m+2) site.δ (realPart a) (value b z a))
    (homogeneous : ∀ b z, z ∈ site.obs b → ∀ a k, k ≤ m → ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=IM) site.σ site.reference (realPart a)) y)
        z k site.δ (error b z a*(‖u‖*‖v‖))))
    (movement : ∀ b z, z ∈ site.obs b → |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a, value b z a) ≤
      K*(site.amplitude^(((0:ℝ)+1)/2-1/40)*site.δ^(-3*(0:ℝ)/2)))
    (comparison : ∀ b z, z ∈ site.obs b → |Real.sqrt site.amplitude|^(1:ℕ)*(∑ a, error b z a) ≤
      fee*site.amplitude^(2+1/8:ℝ)) :
    let raw : QuarticWeight n M := ⟨N,0,realPart,imagPart,contMDiff_const,regular,wave⟩
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 raw
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ K fee) := by
  intro raw
  let mode (a : Fin N) : QuarticModeField n M := ⟨realPart a,imagPart a,regular a⟩
  let zeroMean : QuarticMeanField n M := ⟨0,contMDiff_const⟩
  let «D» : QuarticComponentData n L N :=
    { wavelength := wave, carrier := fun b a ↦ materialIntegerPhase (sampledPrimaryLabel a) (site.phase b) (site.wavelength b),
      principal := fun _ _ _ _ _ ↦ 0, meanValue := fun _ _ ↦ 0, packetValue := value,
      meanError := fun _ _ _ ↦ 0, packetError := fun b z _ => error b z }
  have paid : ∃ P : PrimaryFeedbackComponents site m K fee, P.selected.weight = raw := by
    refine ⟨⟨N,«D»,zeroMean,mode,sampledPrimaryLabel,?_,?_,?_,?_⟩,rfl⟩
    · intro b z hz
      refine ⟨appended_zero_native _ _ _ _,?_⟩
      intro k hk u v
      have eq : (fun y ↦ quarticPacketComponent (site.chart b) u v (0:TensorSection (I:=IM) (M:=M)) y -
          quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ site.reference zeroMean.field) y -
          ∑ a, («D».carrier b a y*«D».principal b a u v y).re) = fun _ : X ↦ (0:ℝ) := by
        funext y
        simp [zeroMean,«D»,appended_zero_strain site.reference site.smooth site.σ,quarticPacketComponent,chartBilinCoefficient]
      rw [eq]
      simpa only [«D»,zero_mul] using appended_zero_jet z k site.δ
    · intro a b z hz
      refine ⟨native b z hz a,?_⟩
      intro k hk u v
      exact primaryModeGerm_of_homogeneous_strain (mode a) site.reference site.smooth (site.chart b) u v z k
        site.σ site.δ (wave a) _ (mul_ne_zero site.scale.property.ne' site.slope_ne) (wave_ne a) («D».carrier b a)
        (fun y ↦ norm_ne_zero_iff.mp (by rw [show ‖«D».carrier b a y‖ = 1 from materialIntegerPhase_unit _ _ _ _]; norm_num))
        (homogeneous b z hz a k hk u v).some
    · intro b z hz
      simpa only [«D»,zero_add] using movement b z hz
    · intro b z hz k hk
      simpa only [«D»,zero_add] using comparison b z hz
 
  obtain ⟨P,placed⟩ := paid
  obtain ⟨selected,hs,cost⟩ := QuarticComponentSolve.exists_weight P.componentSolve
  have eq : selected = raw := (show selected = P.selected.weight from hs).trans placed
  rw [← eq]
  exact cost

/-- Local data from the actual placement.  No uniformity across
independently chosen histories is implicit in this predicate. -/
def FreshSlotPaid {site : Site} (m : ℕ) (freq shape E₀ : ℝ≥0) (B : FixedGaussianMaterial site)
    (ell : Pos) : Prop :=
    (∃ raw : SampledGaussianMaterial B.chart B.body
        (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
        (B.extension.phase ∘ (B.chart.symm : X → M)) (ell:ℝ) (m+2),
        (raw.spatial:ℝ) ≤ 1 ∧ raw.profile ≤ shape ∧ ‖raw.frequency‖ ≤ freq) ∧
      ∀ x ∈ B.body, ∀ u v, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ell O {x}
          (B.spatialSite.sourceProjection site.reference site.σ u v)
          (site.amplitude^(2:ℝ)*((E₀:ℝ)*‖u‖*‖v‖))

private theorem appended_register_price (site : Site) (N m : ℕ)
    (realPart imagPart : Fin N → M → Y) (regular : ∀ a, ContMDiff IM IY ∞ (realPart a))
    (B : Fin N → FixedGaussianMaterial site) (coef : Fin N → ℝ)
    (c0 : ∀ a, 0 ≤ coef a)
    (positions : ∀ a, realPart a = coef a • (B a).onManifold (B a).nativeReal)
    (freq shape E₀ : ℝ≥0) (A loss : ℝ) (ha : 0 ≤ A) (reserve : loss ≤ 1/40)
    (localCharge : ∀ b z, z ∈ site.obs b →
      ∑ a ∈ activeIntegerPacketModes site.chart (fun a => (B a).source) (fun a => (B a).body) b z,
        coef a ≤ A*site.amplitude^(-loss))
    (live : ∀ a, coef a ≠ 0 →
      FreshSlotPaid m freq shape E₀ (B a) ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩) :
    let g := m+2
    let P := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀
    let raw : QuarticWeight n M := ⟨N,0,realPart,imagPart,contMDiff_const,regular,fun _ => site.δ⟩
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 raw
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ (A*P) (A*Q)) := by
  intro g P Q raw
  let h := site.amplitude
  let occ := activeIntegerPacketModes site.chart (fun a => (B a).source) (fun a => (B a).body)
  let charge := fun (C : ℝ) (b : L) (z : X) (a : Fin N) => coef a * (if a ∈ occ b z then C else 0)
  have tr0 : 0 ≤ packetTransitionPrice (site.transition g) g := by
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g
    have hT : 0 ≤ site.transition g := zero_le_one.trans tr.1
    unfold packetTransitionPrice
    positivity
  have ep0 := (gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m).2.1
  have Q0 : 0 ≤ Q := mul_nonneg ep0 E₀.2
  have P0 : 0 ≤ P := mul_nonneg tr0 (by unfold spatialPrimaryNativePrice; positivity)
  have paid (b : L) (z : X) (hz : z ∈ site.obs b) (C : ℝ) (cn : 0 ≤ C) :
      ∑ a, charge C b z a ≤ A*C*h^(-loss) := by
    have total : (∑ a, charge C b z a) = (∑ a ∈ occ b z, coef a)*C := by
      simp only [charge,mul_ite,mul_zero,ite_mul,zero_mul,Finset.sum_mul,occ,activeIntegerPacketModes,Finset.sum_filter,
        Finset.mem_filter,Finset.mem_univ,true_and]
    rw [total]
    exact (mul_le_mul_of_nonneg_right (localCharge b z hz) cn).trans_eq (by dsimp only [h]; ring)
  have paid' (b : L) (z : X) (hz : z ∈ site.obs b) :=
    spatialPrimary_two_charges site.positive site.small ha P0 Q0 reserve
      (paid b z hz P P0) (paid b z hz (Q*h^(2:ℝ))
        (mul_nonneg Q0 (Real.rpow_nonneg site.positive.le _)))
  refine appended_direct_primary site N m realPart imagPart regular (fun _ => site.δ)
    (fun _ => (Real.rpow_pos_of_pos site.positive _).ne') (A*P) (A*Q) (charge P)
    (charge (Q*h^(2:ℝ))) ?_ ?_ ?_ ?_
  · intro b z hz a
    rw [positions a]
    by_cases az : coef a = 0
    · simpa only [charge,az,zero_mul,zero_smul] using appended_zero_native (site.chart b) z g site.δ
    obtain ⟨entry,small,profilePaid,freqPaid⟩ := (live a az).1
    have obs := spatialPrimary_observed_native site (B a) entry small le_rfl b z hz
    have cap : spatialPrimaryNativePrice g ‖entry.frequency‖ entry.profile ≤ spatialPrimaryNativePrice g freq shape := by
      have f := pow_le_pow_left₀ (show 0 ≤ max 1 ‖entry.frequency‖ by positivity)
        (max_le_max_left 1 freqPaid) (g+1)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left f (by positivity)) (by exact_mod_cast profilePaid)
        entry.profile.2 (by positivity)
    have cost :
        (if (site.chart b).symm z ∈ (B a).chart.symm '' (B a).body then
          packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g ‖entry.frequency‖ entry.profile else 0) ≤
        (if a ∈ occ b z then P else 0) := by
      simp only [occ,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs <;> first | exact mul_le_mul_of_nonneg_left cap tr0 | exact le_rfl
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have ht := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    have widen {f : M → Y} {v w : ℝ} (h : NativePacketBound (site.chart b) z g site.δ f v) (hw : v ≤ w) :
        NativePacketBound (site.chart b) z g site.δ f w := ⟨h.1.trans hw,fun q hq ↦ (h.2 q hq).trans hw⟩

    exact nativePacketBound_nonnegative_smul (B a).real_spec.1 he ht (c0 a) (widen obs.1 cost)
  · intro b z hz a k hk u v
    rw [positions a]
    by_cases az : coef a = 0
    · simp only [az,charge,zero_smul,zero_mul,appended_zero_strain site.reference site.smooth site.σ]
      simpa [quarticPacketComponent,chartBilinCoefficient,materialTensorComponent] using appended_zero_jet z k site.δ
    obtain ⟨p⟩ := appended_projection_jet (B a) m E₀ (live a az).2 b z hz k hk u v
    let f := fun y ↦ quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=IM) site.σ site.reference ((B a).onManifold (B a).nativeReal)) y
    have actual : (fun y ↦ quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM) site.σ
        site.reference (coef a • (B a).onManifold (B a).nativeReal)) y) = coef a • f :=
      funext fun y ↦ primary_strain_smul site.reference _ (B a).real_spec.1 site.σ (coef a) _ _ _ y
    rw [actual]
    have weight := primary_jet_nonnegative_smul (c0 a) p
    simp only [charge,occ,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and,Q,h,mul_assoc] at weight ⊢
    exact weight
  · intro b z hz
    simp only [pow_one,zero_add,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (paid' b z hz).1
  · intro b z hz
    simp only [pow_one]
    exact (paid' b z hz).2

/-- Adapter for the actual three-derivative headroom supplied by the
live two-phase placement. Neither phase nor spatial width is replaced. -/
theorem FreshSlotPaid.of_live {site : Site} (m : ℕ) (freq shape E₀ : ℝ≥0)
    (B : FixedGaussianMaterial site) (d : Pos) (ds : (d:ℝ) ≤ 1)
    (sample : ∀ g : ℕ, g+1=m+3 →
      ∃ raw : SampledGaussianMaterial B.chart B.body
        (B.onManifold B.nativeReal) (B.onManifold B.nativeImag)
        (B.extension.phase ∘ (B.chart.symm : X → M)) ((d:ℝ)^2) g,
        raw.profile = shape ∧ ‖raw.frequency‖ ≤ freq ∧ raw.spatial = d)
    (jet : ∀ v : Pos, (v:ℝ) ≤ (d:ℝ)^2 → ∀ x ∈ B.body, ∀ u f, ∃ O : Set X,
      IsOpen O ∧ x ∈ O ∧ ForcingJet (m+3+1) v O {x}
        (B.spatialSite.sourceProjection site.reference site.σ u f)
        (site.amplitude^(2:ℝ)*((E₀:ℝ)*‖u‖*‖f‖))) :
    FreshSlotPaid m freq shape E₀ B ⟨(d:ℝ)^2,pow_pos d.property _⟩ := by
  obtain ⟨raw,profile,freqPaid,spatial⟩ := sample (m+2) rfl
  refine ⟨⟨raw,?_,profile.le,freqPaid⟩,?_⟩
  · rw [spatial]
    exact ds
  · intro x hx u f
    obtain ⟨O,op,mem,fee⟩ := jet ⟨(d:ℝ)^2,pow_pos d.property _⟩ le_rfl x hx u f
    refine ⟨O,op,mem,fee.smooth,?_,fee.budget.2.1,?_⟩
    · exact fee.smooth.of_le (by simp)
    · intro k hk
      exact fee.budget.2.2 k (by omega)
#print axioms FreshSlotPaid.of_live

/-- The atomic cloud pays before the extra gain.  Keeping the square root
of the spatial Jacobian cancels half the mesh-count exponent. -/
theorem selected_atom_root {N : ℕ} (h : ℝ) (hp : 0 < h)
    (height loss exponent cap cloud : ℝ) (cp : 0 ≤ cap) (cn : 0 ≤ cloud)
    (weight bill : Fin N → ℝ) (wp : ∀ j, 0 ≤ weight j) (bp : ∀ j, 0 ≤ bill j)
    (gate : ℝ) (mask : gate^2 ≤ cap^2) (j : Fin N) :
    let gain := (h^height)^(-3:ℝ)*h^(-(height/32))
    let jac := h^exponent
    let e := (exponent-loss-(3+1/32)*height)/2
    (∑ l, |weight l*(jac*bill l)|) ≤ jac*(h^(-loss)*cloud) →
    Real.sqrt (weight j) * Real.sqrt (jac*(gate^2*(gain*bill j))) ≤
      cap*Real.sqrt cloud*h^e := by
  intro gain jac e total
  have jn : 0 ≤ jac := Real.rpow_nonneg hp.le _
  have gp : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _)
    (Real.rpow_nonneg hp.le _)
  have term : weight j * (jac * bill j) ≤ jac * (h^(-loss)*cloud) := by
    refine (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i => |weight i*(jac*bill i)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans total)
  have power : (h^e)^2 = gain * jac * h^(-loss) := by
    dsimp only [gain,jac,e]
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (wp j),Real.sq_sqrt (mul_nonneg jn
    (mul_nonneg (sq_nonneg _) (mul_nonneg gp (bp j)))),mul_pow,mul_pow,
    Real.sq_sqrt cn,power]
  calc
    _ = gate^2 * (gain * (weight j*(jac*bill j))) := by ring
    _ ≤ cap^2 * (gain * (jac*(h^(-loss)*cloud))) :=
      mul_le_mul mask (mul_le_mul_of_nonneg_left term gp)
        (mul_nonneg gp (mul_nonneg (wp j) (mul_nonneg jn (bp j)))) (sq_nonneg _)
    _ = _ := by ring
#print axioms selected_atom_root

/-- The reserve for any real angular loss up to 1/40. Height is the
literal block exponent. Mesh and room fees can be bought together. -/
theorem selected_root_reserve (stage : ℕ) {loss grid nκ : ℝ}
    (lp : loss ≤ 1/40) (paid : grid - nκ/2 ≤ 1/160) :
    grid - (nκ-loss-(3+1/32)*blockExponent stage)/2 ≤ 1/40 := by
  linarith only [lp,paid,blockExponent_le stage]
#print axioms selected_root_reserve

private def freshObserved (site : Site) (stage : ℕ) (B : FixedGaussianMaterial site) :
    FixedGaussianMaterial (site.fourthExit stage) :=
  ⟨B.source,B.center,B.width,B.frequency,B.cutoff,B.regular,B.compact,B.cosine,B.sine,
    B.cosine_regular,B.sine_regular,B.target,B.window⟩

/-- Both old and fresh invoices use the same geometry.  The positive
slack is fixed before the choice of a center or a moment rule. -/
theorem selected_root_slack (stage : ℕ) {loss grid nκ : ℝ}
    (lp : loss ≤ 1/40) (paid : grid - nκ/2 ≤ 1/160) :
    grid - (nκ-loss-(3+1/32)*blockExponent stage)/2 + 1/200 ≤ 1/40 := by
  linarith only [lp,paid,blockExponent_le stage]
#print axioms selected_root_slack

/-- A single threshold for all later charges at most budget.  This
does not assume that the supplied upper bound holds for every state. -/
def selectedRootThreshold (K budget : ℝ) (hk : 5 < K) : Pos :=
  ⟨((K-5)/(1+|budget|))^((1/200:ℝ)⁻¹),
    Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hk) (by positivity)) _⟩

theorem selected_root_threshold (K budget : ℝ) (hk : 5 < K)
    (h : ℝ) (pos : 0 < h) (small : h ≤ selectedRootThreshold K budget hk)
    (A P : ℝ) (paid : A*P ≤ budget) : (A*h^(1/200:ℝ))*P ≤ K-5 := by
  have num : 0 < 1+|budget| := by positivity
  have frac := div_pos (sub_pos.mpr hk) num
  have tiny : h^(1/200:ℝ) ≤ (K-5)/(1+|budget|) := by
    refine (Real.rpow_le_rpow pos.le small (by norm_num : (0:ℝ) ≤ 1/200)).trans_eq ?_
    change (((K-5)/(1+|budget|))^((1/200:ℝ)⁻¹))^(1/200:ℝ) = _
    rw [← Real.rpow_mul frac.le,inv_mul_cancel₀ (by norm_num : (1/200:ℝ) ≠ 0),Real.rpow_one]
  calc
    _ = h^(1/200:ℝ)*(A*P) := by ring
    _ ≤ h^(1/200:ℝ)*(1+|budget|) := mul_le_mul_of_nonneg_left
      (paid.trans (by linarith only [le_abs_self budget])) (Real.rpow_nonneg pos.le _)
    _ ≤ _ := (le_div_iff₀ num).mp tiny
#print axioms selected_root_threshold

/-- Price the actual registered W required by selected_exit_packet, at
the fresh square d², not at the old observation clock.  The two caps on
K−5 keep the geometric and the source-projection invoices separate. -/
private theorem selected_appended_primary_prices_scaled (share : ℝ) (saving : share ≤ 1/200) (site : Site) (stage m : ℕ)
    (freq shape E₀ : ℝ≥0) (K cap cloud loss κ : ℝ)
    (cp : 0 ≤ cap) (cn : 0 ≤ cloud) (lp : loss ≤ 1/40)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (α : ∀ i, Fin (count i) → ℝ) (intensity : ∀ i, Fin (count i) → angle i → ℝ)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (step : Pos) :
    let h := site.amplitude
    let height := blockExponent stage
    let d := Real.sqrt (h^(height + 2*fourthExitSlope stage))
    let ell : Pos := ⟨d^2,pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) _⟩
    let jac := ((step:ℝ)/d)^n
    let gain := (h^height)^(-3:ℝ)*h^(-(height/32))
    let bill := fun i t θ => gain * intensity i t θ
    let total := fun i t k => (atoms i t).weight k * (jac*intensity i t ((atoms i t).point k))
    let B := selectedSiteMaterial atoms Z α
    let pack := selectedSiteRegister atoms Z (fun _ _ => jac) α bill d
    let W := secondary pack
    let g := m+2
    let P := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀
    ∀ cover : MixedPrimaryCover (site.withMaterialPhases (phase ∘ Sum.swap) (wave ∘ Sum.swap)) pack,
    let A := (cover.countRate:ℝ)*(cap*Real.sqrt cloud)
    (∀ a, cover.source a = (B a).source ∧ cover.body a = (B a).body) →
    (step:ℝ) = d*h^κ → (cover.loss:ℝ)-(n:ℝ)*κ/2 ≤ 1/160 →
    (∀ i t, (α i t)^2 ≤ cap^2) → (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i t θ, α i t ≠ 0 → FreshSlotPaid m freq shape E₀ (Z i t θ) ell) →
    5 ≤ K → (A*h^share)*P ≤ K-5 → (A*h^share)*Q ≤ K-5 →
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
        (d^2) (K-5) (K-5)) := by
  intro h height d ell jac gain bill total B pack W g P Q cover A same gap mesh mask nonneg
    joint material _enough speed residual b z hz
  let entered := site.fourthExit stage
  let node := (Fintype.equivFin (selectedSiteLayout atoms)).symm
  let e := ((n:ℝ)*κ-loss-(3+1/32)*height)/2
  let coef (a : Fin pack.weight.count) :=
    let i := (node a).1.1
    let t := (node a).1.2
    let j := (node a).2.2
    Real.sqrt ((atoms i t).weight j) * Real.sqrt (jac*((α i t)^2 * bill i t ((atoms i t).point j)))
  have c0 (a) : 0 ≤ coef a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp : 0 < h := site.positive
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have clock : entered.δ = d^2 := (Real.sq_sqrt (Real.rpow_nonneg hp.le _)).symm
  have tick : (⟨entered.δ,Real.rpow_pos_of_pos entered.positive _⟩ : Pos) = ell :=
    Subtype.ext clock
  have jacobian : jac = h^((n:ℝ)*κ) := by
    dsimp only [jac]
    rw [gap,mul_div_cancel_left₀ _ dp.ne',← Real.rpow_natCast,← Real.rpow_mul hp.le,mul_comm κ]
  have nodePrice (a : Fin pack.weight.count) : coef a ≤ cap * Real.sqrt cloud * h^e := by
    let i := (node a).1.1
    let t := (node a).1.2
    let j := (node a).2.2
    let atom := atoms i t
    have row := selected_atom_root h hp height loss ((n:ℝ)*κ) cap cloud cp cn
      atom.weight (fun k => intensity i t (atom.point k)) (fun k => (atom.positive k).le)
      (fun k => nonneg i t (atom.point k)) (α i t) (mask i t) j
    have supply := joint i t
    dsimp only [total] at supply
    rw [jacobian] at supply
    dsimp only [coef,bill]
    rw [jacobian]
    exact row supply
  let room := fun a => freshObserved site stage (B a)
  have positions (a : Fin pack.weight.count) :
      pack.weight.realField a = coef a • (room a).onManifold (room a).nativeReal := by
    dsimp only [coef]
    rw [mul_smul]
    rfl
  have active : ∀ a : Fin pack.weight.count, coef a ≠ 0 →
      FreshSlotPaid m freq shape E₀ (room a)
        ⟨entered.δ,Real.rpow_pos_of_pos entered.positive _⟩ := by
    intro a charged
    rw [tick]
    let i := (node a).1.1
    let t := (node a).1.2
    let θ := (atoms i t).point (node a).2.2
    have live : α i t ≠ 0 := by
      intro off
      apply charged
      change Real.sqrt ((atoms i t).weight (node a).2.2) *
        Real.sqrt (jac*((α i t)^2 * bill i t θ)) = 0
      simp [off]
    have hit : B a = Z i t θ := if_neg live
    dsimp only [room]
    rw [hit]
    exact material i t θ live
  have volumeFee (b : L) (z : X) (hz : z ∈ entered.obs b) :
      ∑ a ∈ activeIntegerPacketModes entered.chart (fun a => (room a).source)
        (fun a => (room a).body) b z, coef a ≤ A*entered.amplitude^(-((cover.loss:ℝ)-e)) := by
    have paid := cover.count b z hz
    have src : cover.source = fun a => (room a).source := funext fun a => (same a).1
    have bod : cover.body = fun a => (room a).body := funext fun a => (same a).2
    rw [src,bod] at paid
    let S₀ := activeIntegerPacketModes entered.chart (fun a => (room a).source)
      (fun a => (room a).body) b z
    calc
      _ ≤ ∑ _a ∈ S₀, cap*Real.sqrt cloud*h^e := Finset.sum_le_sum fun a _ => nodePrice a
      _ = (S₀.card:ℝ)*(cap*Real.sqrt cloud*h^e) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ((cover.countRate:ℝ)*h^(-(cover.loss:ℝ)))*(cap*Real.sqrt cloud*h^e) :=
        mul_le_mul_of_nonneg_right paid (by positivity)
      _ = A*h^(-((cover.loss:ℝ)-e)) := by
        rw [show -((cover.loss:ℝ)-e) = -(cover.loss:ℝ)+e by ring,Real.rpow_add hp]
        dsimp only [A]
        ring
  have roomFee : 0 ≤ A := mul_nonneg cover.countRate.property (mul_nonneg cp (Real.sqrt_nonneg _))
  have scaled : 0 ≤ A*h^share := mul_nonneg roomFee (Real.rpow_nonneg hp.le _)
  have invoice : (cover.loss:ℝ)-e + share ≤ 1/40 := by
    have slack : (cover.loss:ℝ)-e + 1/200 ≤ 1/40 := selected_root_slack stage lp mesh
    linarith only [slack,saving]
  have cost := appended_register_price entered pack.weight.count m pack.weight.realField
    pack.weight.imagField pack.weight.realSmooth room coef c0 positions freq shape E₀ (A*h^share)
    ((cover.loss:ℝ)-e+share) scaled invoice (by
      intro obs x hx
      refine (volumeFee obs x hx).trans_eq ?_
      change A*h^(-((cover.loss:ℝ)-e)) = A*h^share*h^(-((cover.loss:ℝ)-e+share))
      rw [mul_assoc A (h^share) (h^(-((cover.loss:ℝ)-e+share))),
        ← Real.rpow_add hp,show share + -((cover.loss:ℝ)-e+share) =
        -((cover.loss:ℝ)-e) by ring]) active b z hz
  obtain ⟨q⟩ := cost
  have wide := q.enlarge entered.positive.le (Real.rpow_pos_of_pos entered.positive _).le speed residual
  have final : Nonempty (QuarticWeightPrices 0 0
      (⟨pack.weight.count,0,pack.weight.realField,pack.weight.imagField,contMDiff_const,
        pack.weight.realSmooth,fun _ => entered.δ⟩ : QuarticWeight n M)
      site.reference (site.chart b) z m (Real.sqrt h) site.σ h entered.δ (K-5) (K-5)) := ⟨wide⟩
  rw [clock] at final
  exact final

theorem selected_appended_primary_prices (site : Site) (stage m : ℕ)
    (freq shape E₀ : ℝ≥0) (K cap cloud loss κ : ℝ)
    (cp : 0 ≤ cap) (cn : 0 ≤ cloud) (lp : loss ≤ 1/40)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (α : ∀ i, Fin (count i) → ℝ) (intensity : ∀ i, Fin (count i) → angle i → ℝ)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (step : Pos) :
    let h := site.amplitude
    let height := blockExponent stage
    let d := Real.sqrt (h^(height + 2*fourthExitSlope stage))
    let ell : Pos := ⟨d^2,pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)) _⟩
    let jac := ((step:ℝ)/d)^n
    let gain := (h^height)^(-3:ℝ)*h^(-(height/32))
    let bill := fun i t θ => gain * intensity i t θ
    let total := fun i t k => (atoms i t).weight k * (jac*intensity i t ((atoms i t).point k))
    let B := selectedSiteMaterial atoms Z α
    let pack := selectedSiteRegister atoms Z (fun _ _ => jac) α bill d
    let W := secondary pack
    let g := m+2
    let P := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀
    ∀ cover : MixedPrimaryCover (site.withMaterialPhases (phase ∘ Sum.swap) (wave ∘ Sum.swap)) pack,
    let A := (cover.countRate:ℝ)*(cap*Real.sqrt cloud)
    (∀ a, cover.source a = (B a).source ∧ cover.body a = (B a).body) →
    (step:ℝ) = d*h^κ → (cover.loss:ℝ)-(n:ℝ)*κ/2 ≤ 1/160 →
    (∀ i t, (α i t)^2 ≤ cap^2) → (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i t θ, α i t ≠ 0 → FreshSlotPaid m freq shape E₀ (Z i t θ) ell) →
    5 ≤ K → A*P ≤ K-5 → A*Q ≤ K-5 →
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
        (d^2) (K-5) (K-5)) := by
  intro h height d ell jac gain bill total B pack W g P Q cover A same gap mesh mask nonneg
    joint material enough speed residual
  refine selected_appended_primary_prices_scaled 0 (by norm_num) site stage m freq shape E₀
    K cap cloud loss κ cp cn lp atoms Z α intensity phase wave step cover same gap mesh mask
    nonneg joint material enough ?_ ?_
  · rw [Real.rpow_zero,mul_one]
    exact speed
  · rw [Real.rpow_zero,mul_one]
    exact residual
#print axioms selected_appended_primary_prices

section Lattice
variable [BoundarylessManifold 𝓘(ℝ,E n) M] [CompactSpace M]

/-- The actual spacing is d * h^β. The early cover price pays
n (β+β/2), but the root of the same spatial Jacobian refunds nβ/2.
No other mesh exponent or angular cloud is selected here. -/
private theorem selected_lattice_primary_scaled (share : ℝ) (saving : share ≤ 1/200) (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (m : ℕ)
    (freq shape E₀ : ℝ≥0) (K cap cloud loss : ℝ)
    (cp : 0 ≤ cap) (cn : 0 ≤ cloud) (lp : loss ≤ 1/40)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (window : I → Set X) (cw : ∀ i, IsCompact (window i))
    (step : Pos) (r : ℕ) (sheets : I → ℕ) (upper : ∀ i, sheets i ≤ r)
    (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
    (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (Z i t θ).chart = e i)
    (bound : ℕ) (overlap : ∀ p : M, (Finset.univ.filter
      (fun i : I => p ∈ tsupport (mask i))).card ≤ bound)
    (intensity : ∀ i, Fin (count i) → angle i → ℝ)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (J : ℕ) (w : Pos) :
    let h := site.amplitude
    let height := blockExponent stage
    let d : Pos := ⟨Real.sqrt (h^(height + 2*fourthExitSlope stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let rad := (d:ℝ)*(2/(2*Real.sqrt (h^par.β)))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (c i t) rad
    let jac := ((step:ℝ)/(d:ℝ))^n
    let gain := (h^height)^(-3:ℝ)*h^(-(height/32))
    let bill := fun i t θ => gain * intensity i t θ
    let total := fun i t k => (atoms i t).weight k * (jac*intensity i t ((atoms i t).point k))
    let W := secondary (selectedSiteRegister atoms Z (fun _ _ => jac) α bill d)
    let g := m+2
    let P := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀
    let A := (((bound:ℝ≥0)*r*rank*3^n:ℝ≥0):ℝ)*(cap*Real.sqrt cloud)
    (step:ℝ) = (d:ℝ)*h^par.β →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    (∀ i, ForcingJet J w univ univ (part i) cap) →
    (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i t θ, α i t ≠ 0 → FreshSlotPaid m freq shape E₀ (Z i t θ) ell) →
    5 ≤ K → (A*h^share)*P ≤ K-5 → (A*h^share)*Q ≤ K-5 →
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
        ((d:ℝ)^2) (K-5) (K-5)) := by
  intro h height d ell rad c part α jac gain bill total W g P Q A gap safe fees pos joint
    materials enough velocity errorFee
  let β : ℝ≥0 := ⟨par.β,par.beta_pos.le⟩
  obtain ⟨cover,rate,lossEq,same⟩ := selected_live_cover atoms window cw step r sheets idx Z
    upper rank angular e mask inside names bound overlap β β d site.small gap
    (fun _ _ => jac) bill phase wave safe
  have mesh : (cover.loss:ℝ)-(n:ℝ)*par.β/2 ≤ 1/160 := by
    rw [lossEq]
    simp only [NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,NNReal.coe_div,NNReal.coe_ofNat]
    have charged := par.determinant_loss
    unfold physicalFeedbackMargin at charged
    change (n:ℝ)*(par.β+par.β/2)-(n:ℝ)*par.β/2 ≤ _
    linarith only [charged,par.eta_pos,blockExponent_le stage]
  have peak (i) (t) : (α i t)^2 ≤ cap^2 := by
    have nn : 0 ≤ rad := mul_nonneg d.property.le
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    have paid := (freshRadialCenter_loss (fees i) nn (c i t)).1
    have measured : |part i (c i t)| ≤ cap := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (fees i).budget.2.2 0 (Nat.zero_le _) (c i t) (mem_univ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (paid.trans measured) _
  refine selected_appended_primary_prices_scaled share saving site stage m freq shape E₀ K cap cloud loss
    par.β cp cn lp atoms Z α intensity phase wave step cover same gap mesh peak pos
    joint materials enough ?_ ?_
  · rw [rate]
    exact velocity
  · rw [rate]
    exact errorFee

theorem selected_lattice_primary (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (m : ℕ)
    (freq shape E₀ : ℝ≥0) (K cap cloud loss : ℝ)
    (cp : 0 ≤ cap) (cn : 0 ≤ cloud) (lp : loss ≤ 1/40)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (window : I → Set X) (cw : ∀ i, IsCompact (window i))
    (step : Pos) (r : ℕ) (sheets : I → ℕ) (upper : ∀ i, sheets i ≤ r)
    (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
    (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (Z i t θ).chart = e i)
    (bound : ℕ) (overlap : ∀ p : M, (Finset.univ.filter
      (fun i : I => p ∈ tsupport (mask i))).card ≤ bound)
    (intensity : ∀ i, Fin (count i) → angle i → ℝ)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (J : ℕ) (w : Pos) :
    let h := site.amplitude
    let height := blockExponent stage
    let d : Pos := ⟨Real.sqrt (h^(height + 2*fourthExitSlope stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let rad := (d:ℝ)*(2/(2*Real.sqrt (h^par.β)))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (c i t) rad
    let jac := ((step:ℝ)/(d:ℝ))^n
    let gain := (h^height)^(-3:ℝ)*h^(-(height/32))
    let bill := fun i t θ => gain * intensity i t θ
    let total := fun i t k => (atoms i t).weight k * (jac*intensity i t ((atoms i t).point k))
    let W := secondary (selectedSiteRegister atoms Z (fun _ _ => jac) α bill d)
    let g := m+2
    let P := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀
    let A := (((bound:ℝ≥0)*r*rank*3^n:ℝ≥0):ℝ)*(cap*Real.sqrt cloud)
    (step:ℝ) = (d:ℝ)*h^par.β →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    (∀ i, ForcingJet J w univ univ (part i) cap) →
    (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i t θ, α i t ≠ 0 → FreshSlotPaid m freq shape E₀ (Z i t θ) ell) →
    5 ≤ K → A*P ≤ K-5 → A*Q ≤ K-5 →
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
        ((d:ℝ)^2) (K-5) (K-5)) := by
  intro h height d ell rad c part α jac gain bill total W g P Q A gap safe fees pos joint
    materials enough velocity errorFee
  refine selected_lattice_primary_scaled 0 (by norm_num) site par m freq shape E₀ K cap cloud loss
    cp cn lp atoms Z window cw step r sheets upper idx rank angular e mask inside names bound
    overlap intensity phase wave J w gap safe fees pos joint materials enough ?_ ?_
  · rw [Real.rpow_zero,mul_one]
    exact velocity
  · rw [Real.rpow_zero,mul_one]
    exact errorFee
#print axioms selected_lattice_primary

/-- K and the common velocity/projection budget are chosen before the
site.  A uniform budget still has to cover the physical shape, frequency,
atlas transition and source projection at the actual orders. -/
theorem selected_lattice_prepriced (K budget : ℝ) (hk : 5 < K) (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (m : ℕ)
    (freq shape E₀ : ℝ≥0) (cap cloud loss : ℝ)
    (cp : 0 ≤ cap) (cn : 0 ≤ cloud) (lp : loss ≤ 1/40)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {count : I → ℕ}
    (atoms : ∀ i, Fin (count i) → OriginalAngularAtoms (law i))
    (Z : ∀ i, Fin (count i) → angle i → FixedGaussianMaterial site)
    (window : I → Set X) (cw : ∀ i, IsCompact (window i))
    (step : Pos) (r : ℕ) (sheets : I → ℕ) (upper : ∀ i, sheets i ≤ r)
    (idx : ∀ i, Fin (count i) ≃ Fin (sheets i) × ↥(physicalLatticeSites (window i) (cw i) step))
    (rank : ℕ) (angular : ∀ i t, (atoms i t).count ≤ rank)
    (e : I → OpenPartialHomeomorph M X) (mask : I → M → ℝ)
    (inside : ∀ i, tsupport (mask i) ⊆ (e i).source)
    (names : ∀ i t θ, (Z i t θ).chart = e i)
    (bound : ℕ) (overlap : ∀ p : M, (Finset.univ.filter
      (fun i : I => p ∈ tsupport (mask i))).card ≤ bound)
    (intensity : ∀ i, Fin (count i) → angle i → ℝ)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (J : ℕ) (w : Pos) :
    let h := site.amplitude
    let height := blockExponent stage
    let d : Pos := ⟨Real.sqrt (h^(height + 2*fourthExitSlope stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let rad := (d:ℝ)*(2/(2*Real.sqrt (h^par.β)))
    let c := fun i t => physicalLatticeSite (step:ℝ) (idx i t).2.val
    let part := fun i => materialChartPart (e i) (mask i)
    let α := fun i t => freshRadialCenter (part i) (c i t) rad
    let jac := ((step:ℝ)/(d:ℝ))^n
    let gain := (h^height)^(-3:ℝ)*h^(-(height/32))
    let bill := fun i t θ => gain * intensity i t θ
    let total := fun i t k => (atoms i t).weight k * (jac*intensity i t ((atoms i t).point k))
    let W := secondary (selectedSiteRegister atoms Z (fun _ _ => jac) α bill d)
    let g := m+2
    let P := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    let Q := gaussianProjectionFactor site.atlas site.window site.closed site.inside m*E₀
    let A := (((bound:ℝ≥0)*r*rank*3^n:ℝ≥0):ℝ)*(cap*Real.sqrt cloud)
    (step:ℝ) = (d:ℝ)*h^par.β →
    (∀ i t θ, (Z i t θ).body ⊆ Metric.closedBall (c i t) rad) →
    (∀ i, ForcingJet J w univ univ (part i) cap) →
    (∀ i t θ, 0 ≤ intensity i t θ) →
    (∀ i t, (∑ k, |total i t k|) ≤ jac*(h^(-loss)*cloud)) →
    (∀ i t θ, α i t ≠ 0 → FreshSlotPaid m freq shape E₀ (Z i t θ) ell) →
    h ≤ selectedRootThreshold K budget hk → A*P ≤ budget → A*Q ≤ budget →
    ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude
        ((d:ℝ)^2) (K-5) (K-5)) := by
  intro h height d ell rad c part α jac gain bill total W g P Q A gap safe fees pos joint
    materials enough velocity errorFee
  refine selected_lattice_primary_scaled (1/200) le_rfl site par m freq shape E₀ K cap cloud loss
    cp cn lp atoms Z window cw step r sheets upper idx rank angular e mask inside names bound
    overlap intensity phase wave J w gap safe fees pos joint materials hk.le ?_ ?_
  · exact selected_root_threshold K budget hk h site.positive enough A P velocity
  · exact selected_root_threshold K budget hk h site.positive enough A Q errorFee
#print axioms selected_lattice_prepriced

end Lattice

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
