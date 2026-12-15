import CriticalEmbedding.Feedback.FourthSignedMotion
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary

/-! The actual (not carrier-stripped) primary at the fourth forcing.
The spatial envelope costs d², exactly one physical wavelength.  We
differentiate the two quadratures at that wavelength *before* passing
to the common δ ≤ d². This avoids charging the coarse movement loss. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing CriticalEmbedding.Phase1
namespace FourthPolarization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n N : ℕ} {M «ι» Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key «ι» n M
local notation "Pos" => {d : ℝ // 0 < d}
local notation "oneWidth" => (⟨1,one_pos⟩ : Pos)

private theorem affine_pair (ξ : StrongDual ℝ X) (c : X) (v : Pos) (N : ℕ)
    (U Z : Set X) :
    let φ := fun x ↦ GaussianPrimary.phase ξ c x / (v:ℝ)
    ForcingJet N v U Z (fun x ↦ Real.cos (φ x)) ((1+‖ξ‖)^N) ∧
    ForcingJet N v U Z (fun x ↦ Real.sin (φ x)) ((1+‖ξ‖)^N) := by
  intro φ
  let C := fun x ↦ Real.cos (φ x)
  let S := fun x ↦ Real.sin (φ x)
  let «D» := (v:ℝ)⁻¹ • ξ
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight «D»
  have smooth : ContDiff ℝ ∞ φ := (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have hc : ContDiff ℝ ∞ C := Real.contDiff_cos.comp smooth
  have hs : ContDiff ℝ ∞ S := Real.contDiff_sin.comp smooth
  have diff (x : X) : HasFDerivAt φ «D» x := by
    have h : HasFDerivAt (GaussianPrimary.phase ξ c) (ξ.comp (ContinuousLinearMap.id ℝ X)) x :=
      ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
    rw [ContinuousLinearMap.comp_id] at h
    change HasFDerivAt (fun y ↦ GaussianPrimary.phase ξ c y / (v:ℝ)) _ _
    simp only [div_eq_inv_mul]
    exact h.const_smul (v:ℝ)⁻¹
  have dC : fderiv ℝ C = (-T) ∘ S := by
    funext x
    rw [show fderiv ℝ C x = -S x • «D» from (diff x).cos.fderiv]
    exact neg_smul (S x) «D»
  have dS : fderiv ℝ S = T ∘ C := by
    funext x
    rw [show fderiv ℝ S x = C x • «D» from (diff x).sin.fderiv] <;> rfl
  have cost : (v:ℝ)*‖T‖ ≤ 1+‖ξ‖ := by
    have bound : ‖T‖ ≤ ‖«D»‖ := by
      refine T.opNorm_le_bound (norm_nonneg _) (fun x ↦ ?_)
      change ‖x • «D»‖ ≤ _
      rw [norm_smul, mul_comm]
    refine (mul_le_mul_of_nonneg_left bound v.property.le).trans ?_
    rw [show ‖«D»‖ = (v:ℝ)⁻¹*‖ξ‖ from by
      simp only [«D»,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr v.property)],
      ← mul_assoc,mul_inv_cancel₀ v.property.ne',one_mul]
    exact le_add_of_nonneg_left zero_le_one
  have step (f g : X → ℝ) (L : ℝ →L[ℝ] StrongDual ℝ X)
      (hL : (v:ℝ)*‖L‖ ≤ 1+‖ξ‖) (hg : ContDiff ℝ ∞ g)
      (eqn : fderiv ℝ f = L ∘ g) (k : ℕ) (z : X)
      (ih : (v:ℝ)^k*‖iteratedFDeriv ℝ k g z‖ ≤ (1+‖ξ‖)^k) :
      (v:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f z‖ ≤ (1+‖ξ‖)^(k+1) := by
    have reg : ContDiffAt ℝ k g z := hg.contDiffAt.of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv,eqn,L.iteratedFDeriv_comp_left reg le_rfl]
    refine (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _)
      (pow_nonneg v.property.le _)).trans ?_
    calc
      _ = ((v:ℝ)*‖L‖)*((v:ℝ)^k*‖iteratedFDeriv ℝ k g z‖) := by ring
      _ ≤ (1+‖ξ‖)*(1+‖ξ‖)^k := mul_le_mul hL ih
        (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have pair (z : X) (k : ℕ) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k C z‖ ≤ (1+‖ξ‖)^k ∧
      (v:ℝ)^k*‖iteratedFDeriv ℝ k S z‖ ≤ (1+‖ξ‖)^k := by
    induction k with
    | zero =>
      simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
      exact ⟨Real.abs_cos_le_one _, Real.abs_sin_le_one _⟩
    | succ k ih =>
      exact ⟨step C S (-T) ((mul_le_mul_of_nonneg_left (norm_neg T).le v.property.le).trans cost) hs dC k z ih.2,
        step S C T cost hc dS k z ih.1⟩
  have one : 1 ≤ 1+‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨⟨hc.contDiffOn,(hc.of_le (by simp)).contDiffOn,by positivity,
    fun k hk z _ ↦ (pair z k).1.trans (pow_le_pow_right₀ one hk)⟩,
    ⟨hs.contDiffOn,(hs.of_le (by simp)).contDiffOn,by positivity,
    fun k hk z _ ↦ (pair z k).2.trans (pow_le_pow_right₀ one hk)⟩⟩

/-- Uniform cost, independent of placement scale, count and selected
site. Frequency and normalized profile remain genuine inputs. -/
def affineFee (order : ℕ) (q p : ℝ≥0) : ℝ :=
  2*(2^(order+1)*(1+(q:ℝ))^(order+1)*(p:ℝ))

theorem affine_velocity (L : Site) (B : FixedGaussianMaterial L)
    (order : ℕ) (v : Pos) (fine : (v:ℝ) ≤ (B.width:ℝ)^2)
    (small : (B.width:ℝ) ≤ 1) (q p : ℝ≥0) (freq : ‖B.frequency‖ ≤ q)
    (re : ForcingJet (order+1) oneWidth univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y ↦ GaussianPrimary.envelope y • B.realShape y) p)
    (im : ForcingJet (order+1) oneWidth univ (GaussianPrimary.offset B.center B.width '' B.body)
      (fun y ↦ GaussianPrimary.envelope y • B.imagShape y) p) :
    ForcingJet order v univ B.body (fderiv ℝ B.nativeReal) (affineFee order q p) := by
  let d := B.width
  let w : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  let A := GaussianPrimary.positionAmplitude B.realShape B.center d
  let AmpI := GaussianPrimary.positionAmplitude B.imagShape B.center d
  let φ := fun x ↦ GaussianPrimary.phase B.frequency B.center x / (w:ℝ)
  have mask (a : X → Y) (ha : ForcingJet (order+1) oneWidth univ
        (GaussianPrimary.offset B.center d '' B.body) (fun y ↦ GaussianPrimary.envelope y • a y) p) :
      ForcingJet (order+1) w univ B.body (GaussianPrimary.positionAmplitude a B.center d)
        ((w:ℝ)*(p:ℝ)) := by
    have glob := gaussianPrimary_positionAmplitude_slow (order+1) d B.center a univ univ
      B.body isOpen_univ (fun _ _ ↦ mem_univ _) (subset_univ _) p ha
    have wide : (w:ℝ) ≤ (d:ℝ) := by
      change (d:ℝ)^2 ≤ d
      simpa only [pow_two] using (mul_le_of_le_one_right d.property.le small)
    simpa only [max_eq_left ((div_le_one d.property).mpr wide),one_pow,one_mul] using!
      (glob.change_width (v:=w) le_rfl Subset.rfl Subset.rfl)
  have pair := affine_pair B.frequency B.center w (order+1) univ B.body
  have cg := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+‖B.frequency‖)
    (show 1+‖B.frequency‖ ≤ 1 + (q:ℝ) by exact add_le_add le_rfl freq) (order+1)
  have low := ForcingJet.product isOpen_univ (subset_univ _) (pair.1.increase cg) (mask _ re)
  have high := ForcingJet.product isOpen_univ (subset_univ _) (pair.2.increase cg) (mask _ im)
  have eqn : B.nativeReal = fun x ↦ Real.cos (φ x) • A x - Real.sin (φ x) • AmpI x := by
    funext x; ext i
    change (Complex.exp (((φ x:ℝ):ℂ)*Complex.I)*((A x i:ℂ)+Complex.I*(AmpI x i:ℂ))).re =
      Real.cos (φ x)*A x i-Real.sin (φ x)*AmpI x i
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  have both : ForcingJet (order+1) w univ B.body B.nativeReal ((w:ℝ)*affineFee order q p) := by
    rw [eqn]
    refine (ForcingJet.sub isOpen_univ (subset_univ _) low high).increase ?_
    unfold affineFee
    exact le_of_eq (by ring)
  have raw : ForcingJet order w univ B.body (fderiv ℝ B.nativeReal) (affineFee order q p) := by
    refine ForcingJet.derivative isOpen_univ both.smooth (by unfold affineFee; positivity) ?_
    intro j hj z hz
    have h := both.budget.2.2 (j+1) (by omega) z hz
    apply le_of_mul_le_mul_left _ w.property
    rw [← mul_assoc,← pow_succ']
    exact h
  simpa only [max_eq_left ((div_le_one w.property).mpr fine),one_pow,one_mul] using!
    raw.change_width (v:=v) le_rfl Subset.rfl Subset.rfl

theorem observed_primary_velocity (L : Site) (B : FixedGaussianMaterial L)
    (J : ℕ) (v : Pos) (hv : (v:ℝ) ≤ 1) (fee : ℝ)
    (native : ForcingJet J v univ B.body (fderiv ℝ B.nativeReal) fee)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) (t : ℕ) (ht : t ≤ J) :
    (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1)
      (B.onManifold B.nativeReal ∘ ((L.chart b).symm : X → M)) z‖ ≤
      (normalMeanChartPrice L J:ℝ)*fee := by
  let e := B.chart
  let ob := L.chart b
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
  by_cases hit : ob.symm z ∈ e.symm '' B.body
  · obtain ⟨x,hx,same⟩ := hit
    have xt := B.target hx
    have hs : ob.symm z ∈ e.source := same ▸ e.map_target xt
    let R := (e : M → X) ∘ (ob.symm : X → M)
    have rx : R z = x := by change e (ob.symm z) = x; rw [← same]; exact e.right_inv xt
    let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
    have opU : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have reg : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart B.source) _ _)
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
    have mem : z ∈ U := ⟨target,hs⟩
    let T := L.atlas.returnedVelocityTransition L.window L.closed L.inside J
    have tr := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside J
    have transported := native.velocity_pullback hv opU isOpen_univ mem R reg
      (fun _ _ ↦ mem_univ _) (rx.symm ▸ hx) T (by exact_mod_cast tr.1)
      (fun k hk hk' ↦ tr.2 L.center L.scale L.smallScale B.source b z hz (B.window ⟨x,hx,same⟩) k hk (by omega))
    have deriv : EqOn (fderiv ℝ (B.onManifold B.nativeReal ∘ (ob.symm : X → M)))
        (fun y ↦ (fderiv ℝ B.nativeReal (R y)).comp (fderiv ℝ R y)) U := by
      intro y hy
      have loc : B.onManifold B.nativeReal ∘ (ob.symm : X → M) =ᶠ[𝓝 y] B.nativeReal ∘ R := by
        filter_upwards [opU.mem_nhds hy] with u hu
        change B.chart.source.indicator (B.nativeReal ∘ (B.chart : M → X)) (ob.symm u) = _
        rw [Set.indicator_of_mem (show ob.symm u ∈ B.chart.source from hu.2)] <;> rfl
      exact loc.fderiv_eq.trans (fderiv_comp y (B.native_regular.1.contDiffAt.differentiableAt (by simp))
        ((reg.contDiffAt (opU.mem_nhds hy)).differentiableAt (by simp)))
    have bound := (transported.congr opU (Set.singleton_subset_iff.2 mem) deriv).budget.2.2 t ht z (by simp)
    rw [norm_iteratedFDeriv_fderiv] at bound
    exact bound
  · let P : QuarticMeanField n M := ⟨B.onManifold B.nativeReal,B.real_spec.1⟩
    have off : ob.symm z ∉ tsupport P.field := fun h ↦ hit (B.real_spec.2.1 h)
    change (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (P.field ∘ (ob.symm : X → M)) z‖ ≤ _
    have zero : P.field ∘ (ob.symm : X → M) =ᶠ[𝓝 z] fun _ : X ↦ (0:Y) :=
      (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto
        (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target))
    rw [(zero.iteratedFDeriv ℝ (t+1)).eq_of_nhds,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero t) (0:Y),Pi.zero_apply,norm_zero,mul_zero]
    exact mul_nonneg (normalMeanChartPrice L J).2 native.budget.2.1

variable {V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {μ : Measure Θ} {φ : Θ → V}

/-- Payment before the amplitudes are relaxed to the movement card.
One and the same material intensity is used on every occurrence of its
node, in every observer and at every order. The price has no h-power
if the stated geometric data and the number of marks are uniformly paid. -/
theorem affine_primary_velocity (site : Site) (G : Θ → FixedGaussianMaterial site)
    (R : PositiveMomentRule μ φ N) (wave : Fin N → ℝ)
    (intensity : Θ → ℝ) (bill q cut shape : ℝ≥0) (order : ℕ)
    (mass : ∀ i, intensity (R.node i) ≤ (bill:ℝ)^2)
    (waveband : ∀ i, let B := G (R.node i)
      site.δ ≤ (B.width:ℝ)^2 ∧ (B.width:ℝ) ≤ 1 ∧ ‖B.frequency‖ ≤ q)
    (profile : ∀ i, let B := G (R.node i)
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (order+1) oneWidth univ Z B.cutoff cut ∧
      ForcingJet (order+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape ∧
      ForcingJet (order+1) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape)
    (b : «ι») (Ω Z : Set X) (opened : IsOpen Ω) (target : Ω ⊆ (site.chart b).target)
    (samples : Z ⊆ site.obs b) :
    let A := R.weightField ((FixedGaussianMaterial.family G).reweight intensity) wave
    let rate := affineFee order q ((2:ℝ≥0)^(order+1)*cut*shape)
    ForcingJet order (observedWidth site) Ω Z (fderiv ℝ (A.field ∘ ((site.chart b).symm : X → M)))
      (Real.sqrt (N:ℝ)*((bill:ℝ)*((normalMeanChartPrice site order:ℝ)*rate))) := by
  intro A rate
  let e := site.chart b
  let val := fun i : Fin N ↦ G (R.node i)
  let f := fun i : Fin N ↦ (val i).onManifold (val i).nativeReal ∘ (e.symm : X → M)
  let a := fun i ↦ Real.sqrt (R.weight i)*Real.sqrt (intensity (R.node i))
  let K := (normalMeanChartPrice site order:ℝ)*rate
  have fee : 0 ≤ K := by unfold K rate affineFee; positivity
  have he : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) _ _
  have reg : ContMDiff IM IY ∞ A.field :=
    (QuarticPacketFamily.ofWeights (fun _ ↦ A)).field_smooth 0
  have smooth := ((contDiffOn_infty_iff_fderiv_of_isOpen opened).mp
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.mono target)).2
  have whole : A.field ∘ (e.symm : X → M) = fun y ↦ ∑ i : Fin N, a i • f i y := by
    funext y
    simp only [Function.comp_apply,QuarticWeight.field,Pi.add_apply,Finset.sum_apply]
    change (0:Y) + ∑ i : Fin N, (R.weightField
      ((FixedGaussianMaterial.family G).reweight intensity) wave).realField i (e.symm y) = _
    rw [zero_add]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [R.realField]
    change Real.sqrt (R.weight i) • (Real.sqrt (intensity (R.node i)) • f i y) = _
    rw [smul_smul] <;> rfl
  refine ⟨smooth,smooth.of_le (by simp),mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg bill.2 fee),?_⟩
  intro t ht z hz
  have see := samples hz
  have zt : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ see
  have regular (i : Fin N) : ContDiffAt ℝ (t+1:ℕ) (f i) z :=
    (((val i).real_spec.1.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas he zt)).contDiffAt).of_le
      (by simp)
  have hp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hs : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have piece (i : Fin N) : site.δ^t * ‖iteratedFDeriv ℝ (t+1) (f i) z‖ ≤ K := by
    let y := GaussianPrimary.offset (val i).center (val i).width '' (val i).body
    have jets := fixedGaussianMaterial_profile (site:=site) (B:=val i) y cut shape
      (profile i).1 (profile i).2.1 (profile i).2.2
    have raw := affine_velocity site (val i) order (observedWidth site) (waveband i).1
      (waveband i).2.1 q ((2:ℝ≥0)^(order+1)*cut*shape) (waveband i).2.2 jets.1 jets.2
    exact observed_primary_velocity site (val i) order (observedWidth site) hs rate raw b z see t ht
  rw [norm_iteratedFDeriv_fderiv,whole,iteratedFDeriv_fun_sum_apply
    (fun i _ ↦ (regular i).const_smul (a i))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hp.le _)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b:=∑ i : Fin N, Real.sqrt (R.weight i)*((bill:ℝ)*K))
    (Finset.sum_le_sum (fun i _ ↦ ?_)) (R.sqrt_weight_budget (mul_nonneg bill.2 fee) (fun _ ↦ le_rfl))
  have ha : 0 ≤ a i := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have smaller := (Real.sqrt_le_sqrt (mass i)).trans_eq (Real.sqrt_sq bill.2)
  rw [iteratedFDeriv_const_smul_apply' (regular i),norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (piece i) ha).trans ?_
  unfold a
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right smaller fee) (Real.sqrt_nonneg _)

/- The very same dA requested by patchPrice at J=m+2, for the
already selected primary. The home chart may be different at each
atom. Neither the old relaxed movement cap K nor its 1/40 loss occurs
in the answer. -/
section Selected
private local instance fourthFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])
/-- The actual primary of the fixed moment history after phase registration. -/
theorem selected_fourth_velocity
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (G : Θ → FixedGaussianMaterial site)
    (R : PositiveMomentRule μ φ N)
    (other : Key → M → ℝ) (wOther : Key → ℝ)
    {m l : ℕ} {K fee : ℝ}
    (cost : SampledPrimaryCosts (n:=n) (fixedLabelCells N) R.indexMass id
      ((FixedGaussianMaterial.family (n:=n) (site:=site) G).select R.node)
      (fun i : Fin N ↦ ((G (R.node i)).width:ℝ)^2)
      (site.withMaterialPhases (fixedGaussianMaterial_phases site G R other)
        (fixedGaussianMaterial_waves site G R wOther)) m l K fee)
    (q cut shape : ℝ≥0)
    (waveband : ∀ i, let B := G (R.node i)
      site.δ ≤ (B.width:ℝ)^2 ∧ (B.width:ℝ) ≤ 1 ∧ ‖B.frequency‖ ≤ q)
    (profile : ∀ i, let B := G (R.node i)
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (m+4) oneWidth univ Z B.cutoff cut ∧
      ForcingJet (m+4) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape ∧
      ForcingJet (m+4) oneWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape)
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {k : ℕ} (o : «ι») :
    let current := site.withMaterialPhases (fixedGaussianMaterial_phases site G R other)
      (fixedGaussianMaterial_waves site G R wOther)
    ∀ T : NormalMeanChart S k current.G (current.chart o) current.slope,
    T.support ⊆ current.obs o →
    let A := (cost.components (fixedLabelCells N) R.indexMass id
      ((FixedGaussianMaterial.family (n:=n) (site:=site) G).select R.node)
      (fun i : Fin N ↦ ((G (R.node i)).width:ℝ)^2)).selected.weight
    let rate := affineFee (m+3) q ((2:ℝ≥0)^(m+4)*cut*shape)
    ForcingJet (m+3) (observedWidth current) T.domain T.support
      (fderiv ℝ (A.field ∘ ((current.chart o).symm : X → M)))
      (Real.sqrt (N:ℝ)*((normalMeanChartPrice current (m+3):ℝ)*rate)) := by
  intro current T see
  have one (P : GlobalSamplingPrimary Θ n M) : P.reweight (fun _ ↦ 1) = P := by
    cases P
    simp [GlobalSamplingPrimary.reweight,Real.sqrt_one,one_smul]
  have raw := affine_primary_velocity site G R (fun i : Fin N ↦ ((G (R.node i)).width:ℝ)^2) (fun _ ↦ 1) 1 q cut shape (m+3)
    (fun _ ↦ by simp) waveband profile o T.domain T.support T.openDomain T.inside see
  simp only [one,NNReal.coe_one,one_mul] at raw
  exact raw

end Selected
#print axioms affine_primary_velocity
#print axioms selected_fourth_velocity

end FourthPolarization
end CriticalEmbedding.Convergence
