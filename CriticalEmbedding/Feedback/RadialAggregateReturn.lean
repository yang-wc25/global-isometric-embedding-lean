import CriticalEmbedding.Feedback.RadialActiveStrain
import CriticalEmbedding.Feedback.RegisteredRollResponse
import CriticalEmbedding.Feedback.RadialSignedTrial
import CriticalEmbedding.Feedback.SelectedStrain
import CriticalEmbedding.Feedback.BlockModes

/-! The response matrix is sampled at fixed spatial addresses. Its solution
and every finite trial are scalars on that index set. Keep the signed first
variation of the whole finite trial together. Estimate only the change
from this trial to the exact simultaneous solution by absolute values. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

section Register

variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}

private theorem radial_same_register {count : ℕ} (re im re' im' : Fin count → M → Y)
    (sr : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (re i)) (sr' : ∀ i, ContMDiff IM 𝓘(ℝ,Y) ∞ (re' i))
    (waves : Fin count → ℝ) (label : Fin count → Key →₀ ℤ)
    (same : ∀ i, re i = re' i ∧ im i = im' i) :
    (⟨⟨count,0,re,im,contMDiff_const,sr,waves⟩,label⟩ : Weight) =
      ⟨⟨count,0,re',im',contMDiff_const,sr',waves⟩,label⟩ := by
  have hr := funext fun i => (same i).1
  have hi := funext fun i => (same i).2
  subst re'
  subst im'
  rfl

/-- Reweight both columns without changing the actual angle, wave,
character, slot order or spatial key. The coefficients are constant
in the observation coordinate, including for repeated spatial keys. -/
theorem radial_secondary_reweight_eq
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (waves : (Σ q : (Σ i : I, Fin (points i)), Fin (atoms q.1 q.2).count) → ℝ)
    (u : (Σ i : I, Fin (points i)) → ℝ) :
    let W := secondarySiteLatticeWeight atoms prim waves
    let layout := Σ q : (Σ i : I, Fin (points i)), Fin 1 × Fin (atoms q.1 q.2).count
    let key := fun a : Fin W.weight.count => ((Fintype.equivFin layout).symm a).1
    let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
    secondarySiteLatticeWeight atoms fresh waves =
      W.rescaledModes (fun a => Real.sqrt (u (key a))) := by
  intro W layout key fresh
  apply radial_same_register
  intro a
  let loc := (Fintype.equivFin layout).symm a
  exact registered_joint_weight_positions (atoms loc.1.1 loc.1.2)
    (prim loc.1.1 loc.1.2) loc.2.2 (u loc.1)

/-- Read one whole signed sum on the actual chart. No differentiation
of a lattice coefficient is introduced. -/
theorem radial_rescaled_strain (site : Site) (W : Weight) (b : Fin W.weight.count → ℝ)
    (o : L) (u v y : X) :
    chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference (W.rescaledModes b).weight.field) y u v =
      ∑ i, b i * chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField i)) y u v := by
  let V := W.rescaledModes b
  let e := site.chart o
  let P := fun i : Fin W.weight.count =>
    (⟨V.weight.realField i,V.weight.realSmooth i⟩ : QuarticMeanField n M)
  have eq : V.weight.field = ∑ i, (P i).field := by
    change (0 : M → Y) + (∑ i, V.weight.realField i) = _
    rw [zero_add] <;> rfl
  rw [show (W.rescaledModes b).weight.field = ∑ i, (P i).field from eq]
  refine Eq.trans ((finite_normal_mean_strain Finset.univ P site.reference site.σ).2
    (e.symm y) (inverseChartTangent e y u) (inverseChartTangent e y v)) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  exact CriticalEmbedding.Endpoint.primary_strain_smul site.reference (W.weight.realField i)
    (W.weight.realSmooth i) site.σ (b i) e u v y

theorem radial_rescaled_strain_split (site : Site) (W : Weight) (b t : Fin W.weight.count → ℝ)
    (o : L) (u v : X) :
    let read := fun c y => chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference (W.rescaledModes c).weight.field) y u v
    read b = read t + read (b-t) := by
  intro read
  funext y
  simp only [read,Pi.add_apply,radial_rescaled_strain,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  abel

#print axioms radial_secondary_reweight_eq
#print axioms radial_rescaled_strain
#print axioms radial_rescaled_strain_split

end Register

/-- At an observer, take the norm only after adding the signed derivatives
of all active physical slots. The coefficient of each is the product of
the square roots from the position and from the response trial. The
active set is evaluated after differentiation, including its boundary. -/
theorem radial_trial_projection_jet (site : Site) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (ρ b : Fin W.weight.count → ℝ)
    (re : ∀ i, W.weight.realField i = ρ i • (src i).onManifold (src i).nativeReal)
    (o : L) (u v z : X) (hz : z ∈ site.obs o) (m : ℕ) {cap : ℝ} (nn : 0 ≤ cap) :
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let e := site.chart o
    let live := activeIntegerPacketModes site.chart (fun i => (src i).source)
      (fun i => (src i).body) o z
    let f := fun y => chartTensorField e (linearStrain (I:=IM) site.σ site.reference
      (W.rescaledModes b).weight.field) y u v
    ForcingJet m δ e.target {z} f cap ↔
      ∀ k ≤ m, site.δ^k * ‖∑ i ∈ live, (b i * ρ i) •
        iteratedFDeriv ℝ k (radialSlotRead (src i) o u v) z‖ ≤ cap := by
  have field (i : Fin W.weight.count) :
      (W.rescaledModes b).weight.realField i = (b i * ρ i) • (src i).onManifold (src i).nativeReal := by
    change b i • W.weight.realField i = _
    rw [re i,smul_smul]
  exact radial_active_projection_jet site (W.rescaledModes b) src
    (fun i => b i * ρ i) rfl field o u v z hz m nn

#print axioms radial_trial_projection_jet

section Trial

/-- This iteration depth is fixed before the amplitude or any live
register. It buys two powers of the actual amplitude at the secondary
width, including the shift by one in the native depth estimate. -/
def radialTrialDepth (n stage : ℕ) : ℕ := nativeGridFeedbackDepth n stage+1

theorem radial_trial_depth_price (n stage : ℕ) {a : ℝ} (hp : 0 < a) (small : a ≤ 1) :
    let d := Real.sqrt (secondaryAmplitude a^blockExponent stage)
    d^(radialTrialDepth n stage) ≤ a^(2:ℝ) := by
  intro d
  let p := radialTrialDepth n stage
  let x := (4097/4096:ℝ)*blockExponent stage*(1/2)
  have width : d = a^x := by
    dsimp only [d,x,secondaryAmplitude]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le]
  have depth : 4 < (p:ℝ)*physicalFeedbackMargin stage := (nativeGridFeedbackDepth_spec n stage).1
  have exponent : 2 ≤ x*(p:ℝ) := by
    unfold physicalFeedbackMargin at depth
    dsimp only [x]
    linarith only [depth]
  change d^p ≤ _
  rw [width,← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_ge hp small exponent

#print axioms radialTrialDepth
#print axioms radial_trial_depth_price

end Trial

section Price
variable [DecidableEq L]

/-- The comparison scale cancels against the physical slope. Both
orders of the metric cross term are paid at the observed width. -/
def radialNativeStrainFactor (m : ℕ) (μ L₀ : ℝ) : ℝ :=
  |μ⁻¹| * (2*2^m*L₀)

theorem radial_native_strain (site : Site) (W : Weight) (o : L) (z : X)
    (hz : z ∈ site.obs o) (m : ℕ) (scale : Pos) (μ L₀ : ℝ)
    (relation : site.σ = (scale:ℝ)*μ) :
    let e := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let G := (scale:ℝ)⁻¹ • (site.reference ∘ (e.symm : X → M))
    ForcingJet (m+1) δ e.target {z} (fderiv ℝ G) L₀ →
    ∀ j : Fin W.weight.count, ∀ u v : X,
      ForcingJet m δ e.target {z} (fun y => chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference (W.weight.realField j)) y u v)
        ((radialNativeStrainFactor m μ L₀*registeredPrimaryPositionPrice site W m o z j)*
          (‖u‖*‖v‖)) := by
  intro e δ G paid j u v
  let f := W.weight.realField j
  let F := site.reference ∘ (e.symm : X → M)
  let V := f ∘ (e.symm : X → M)
  let p := registeredPrimaryPositionPrice site W m o z j
  have bound : NativePacketBound e z (m+2) site.δ f p :=
    (registered_primary_position_price_le site W m o z j p).mp le_rfl
  have inside : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr inside
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have op := e.open_target
  have sf : ContDiffOn ℝ ∞ F e.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have sv : ContDiffOn ℝ ∞ V e.target :=
    ((W.weight.realSmooth j).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have vel : ForcingJet m δ e.target {z} (fderiv ℝ V) p := by
    apply ForcingJet.derivative op sv ((norm_nonneg _).trans bound.1)
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    have b := bound.2 k (by omega)
    rw [iteratedFDerivWithin_of_isOpen (k+1) op inside] at b
    exact b
  have ref : ForcingJet m δ e.target {z} (fderiv ℝ G) L₀ :=
    ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
      fun k hk => paid.budget.2.2 k (Nat.le_succ_of_le hk)⟩
  have first := ForcingJet.bilinear op sub registeredKRead registered_K_norm ref vel
  have second := ForcingJet.bilinear op sub registeredKRead registered_K_norm vel ref
  have both := ForcingJet.scale op sub μ⁻¹ (ForcingJet.add op sub first second)
  have priced := both.increase («D»:=radialNativeStrainFactor m μ L₀*p)
    (by unfold radialNativeStrainFactor; exact le_of_eq (by ring))
  apply ForcingJet.congr op sub (ForcingJet.bilinear_component op sub priced u v)
  intro y hy
  have df := (sf.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have dg : fderiv ℝ G y = (scale:ℝ)⁻¹ • fderiv ℝ F y :=
    (df.hasFDerivAt.const_smul _).fderiv
  have left (a : X) : weightChartVelocity e site.reference y a = fderiv ℝ F y a :=
    (fderiv_chart_repr_apply site.reference e he hy
      ((site.smooth _).mdifferentiableAt (by simp)) a).symm
  have right (a : X) : weightChartVelocity e f y a = fderiv ℝ V y a :=
    (fderiv_chart_repr_apply f e he hy
      ((W.weight.realSmooth j _).mdifferentiableAt (by simp)) a).symm
  change site.σ⁻¹ * (inner ℝ (weightChartVelocity e site.reference y u)
      (weightChartVelocity e f y v) + inner ℝ (weightChartVelocity e f y u)
        (weightChartVelocity e site.reference y v)) =
    μ⁻¹ * (inner ℝ (fderiv ℝ G y u) (fderiv ℝ V y v) +
      inner ℝ (fderiv ℝ V y u) (fderiv ℝ G y v))
  rw [relation,left u,right v,right u,left v,dg]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,mul_inv_rev]
  ring

#print axioms radialNativeStrainFactor
#print axioms radial_native_strain

/-- The entire unsigned native sum is used only for the difference of
two registers. No smallness of any individual original strain is needed. -/
theorem radial_net_tail (site : Site) (W : Weight) (o : L) (z : X)
    (hz : z ∈ site.obs o) (m : ℕ) (scale : Pos) (μ L₀ : ℝ)
    (relation : site.σ = (scale:ℝ)*μ) (ln : 0 ≤ L₀)
    (b : Fin W.weight.count → ℝ) {eps limit : ℝ} (nn : 0 ≤ eps)
    (diff : ∀ j, |b j| ≤ eps)
    (movement : (∑ j, registeredPrimaryPositionPrice site W m o z j) ≤ limit) :
    let e := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let G := (scale:ℝ)⁻¹ • (site.reference ∘ (e.symm : X → M))
    ForcingJet (m+1) δ e.target {z} (fderiv ℝ G) L₀ →
    ∀ u v : X, ForcingJet m δ e.target {z} (fun y => chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (W.rescaledModes b).weight.field) y u v)
      ((eps*radialNativeStrainFactor m μ L₀*limit)*(‖u‖*‖v‖)) := by
  intro e δ G ref u v
  let C := radialNativeStrainFactor m μ L₀
  have cn : 0 ≤ C := by dsimp only [C,radialNativeStrainFactor]; positivity
  have inside : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr inside
  let rate := fun j => eps*C*registeredPrimaryPositionPrice site W m o z j
  apply registered_strain_weight_field site (W.rescaledModes b) rfl m o z hz u v rate
  · dsimp only [rate]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left movement (mul_nonneg nn cn)
  intro j
  have old := radial_native_strain site W o z hz m scale μ L₀ relation ref j u v
  have paid := ForcingJet.scale e.open_target sub (b j) old
  apply ForcingJet.congr e.open_target sub (paid.increase («D»:=rate j*(‖u‖*‖v‖)) (by
    refine (mul_le_mul_of_nonneg_right (diff j) old.budget.2.1).trans_eq ?_
    dsimp only [rate,C]
    ring))
  intro y _
  exact CriticalEmbedding.Endpoint.primary_strain_smul site.reference (W.weight.realField j)
    (W.weight.realSmooth j) site.σ (b j) e u v y

#print axioms radial_net_tail

/-- Only the signed finite trial and the native movement of the original
positions remain to be evaluated. The second term is the complete error
from replacing this trial by the simultaneous solution. -/
theorem radial_net_trial (site : Site) (W : Weight) (m : ℕ)
    (scale : Pos) (μ L₀ : ℝ) (relation : site.σ = (scale:ℝ)*μ) (ln : 0 ≤ L₀)
    (b t : Fin W.weight.count → ℝ) {eps limit fee : ℝ} (nn : 0 ≤ eps)
    (diff : ∀ j, |b j-t j| ≤ eps) :
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let read := fun c o u v y => chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference (W.rescaledModes c).weight.field) y u v
    (∀ o z, z ∈ site.obs o →
      let e := site.chart o
      let G := (scale:ℝ)⁻¹ • (site.reference ∘ (e.symm : X → M))
      ForcingJet (m+1) δ e.target {z} (fderiv ℝ G) L₀) →
    (∀ o z, z ∈ site.obs o → (∑ j, registeredPrimaryPositionPrice site W m o z j) ≤ limit) →
    (∀ o z, z ∈ site.obs o → ∀ u v : X, ForcingJet m δ (site.chart o).target {z}
      (read t o u v) (fee*(‖u‖*‖v‖))) →
    ∀ o z, z ∈ site.obs o → ∀ u v : X, ForcingJet m δ (site.chart o).target {z}
      (read b o u v) ((fee + eps*radialNativeStrainFactor m μ L₀*limit)*(‖u‖*‖v‖)) := by
  intro δ read ref move trial o z hz u v
  have hit : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have tail := radial_net_tail site W o z hz m scale μ L₀ relation ln (b-t) nn diff
    (move o z hz) (ref o z hz) u v
  have split : read b o u v = read t o u v + read (b-t) o u v :=
    radial_rescaled_strain_split site W b t o u v
  rw [split,add_mul]
  exact ForcingJet.add (site.chart o).open_target (singleton_subset_iff.mpr hit) (trial o z hz u v) tail

/-- The trial depth is chosen before the state. The denominator of
the square root difference uses a common positive floor. At width d
the coefficient error is at most h². After paying the full movement
sum, the spare power relative to h^(13/8) is 7/20. -/
theorem radial_net_trial_gate (n stage m : ℕ) (μ L₀ K : ℝ) (ln : 0 ≤ L₀) (kn : 0 ≤ K) :
    let C := radialNativeStrainFactor m μ L₀
    ∃ gate : Pos, ∀ a : ℝ, 0 < a → a ≤ 1 → a ≤ (gate:ℝ) →
      let d := Real.sqrt (secondaryAmplitude a ^ blockExponent stage)
      d ≤ 1/4 ∧ d^(radialTrialDepth n stage)*C*(K*a^(-1/40:ℝ)) ≤ a^(13/8:ℝ) := by
  intro C
  have cn : 0 ≤ C := by dsimp only [C,radialNativeStrainFactor]; positivity
  have pos : 0 ≤ C*K := mul_nonneg cn kn
  have buy := fixedSourceThreshold_spec pos (by norm_num : (0:ℝ) < 7/20) one_pos
  let narrow := (registered_roll_threshold stage 2).choose
  refine ⟨⟨min (narrow:ℝ) (fixedSourceThreshold (C*K) (7/20) 1),lt_min narrow.property buy.1⟩,?_⟩
  intro a hp small entered d
  obtain ⟨left,right⟩ := le_min_iff.mp entered
  have dp : 0 < d := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _)
  have width : 1*(d^2*2) ≤ d*(1/2) :=
    ((registered_roll_threshold stage 2).choose_spec a hp left).2 1 (1/2) zero_le_one le_rfl
  have save : a^(7/20:ℝ)*(C*K) ≤ 1 := by
    simpa only [one_mul,pow_one] using buy.2.2 a 1 hp right one_pos le_rfl 1 le_rfl (C*K) pos le_rfl
  constructor
  · apply le_of_mul_le_mul_left _ dp
    linarith only [width]
  calc
    _ ≤ a^(2:ℝ)*C*(K*a^(-1/40:ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (radial_trial_depth_price n stage hp small) cn)
        (mul_nonneg kn (Real.rpow_nonneg hp.le _))
    _ = a^(13/8:ℝ)*(a^(7/20:ℝ)*(C*K)) := by
      calc
        _ = (a^(2:ℝ)*a^(-1/40:ℝ))*(C*K) := by ring
        _ = (a^(13/8:ℝ)*a^(7/20:ℝ))*(C*K) := by
          rw [← Real.rpow_add hp,← Real.rpow_add hp]
          norm_num
        _ = _ := by ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) save

#print axioms radial_net_trial
#print axioms radial_net_trial_gate

private theorem radial_restore_native_move (site : Site) (W : Weight) (m : ℕ)
    (b : Fin W.weight.count → ℝ) (floor : ∀ j, 1/2 ≤ b j) (o : L) (z : X)
    (hz : z ∈ site.obs o)
    (move : (∑ j, registeredPrimaryPositionPrice site (W.rescaledModes b) m o z j) ≤
      11*site.amplitude^(-1/40:ℝ)) :
    (∑ j, registeredPrimaryPositionPrice site W m o z j) ≤ 22*site.amplitude^(-1/40:ℝ) := by
  let V := W.rescaledModes b
  have atlas : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hit : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have lower (j : Fin W.weight.count) : registeredPrimaryPositionPrice site W m o z j ≤
      2 * registeredPrimaryPositionPrice site V m o z j := by
    have pos : 0 < b j := (by norm_num : (0:ℝ)<1/2).trans_le (floor j)
    have paid := (registered_primary_position_price_le site V m o z j _).mp le_rfl
    have back := nativePacketBound_nonnegative_smul (V.weight.realSmooth j) atlas hit
      (inv_nonneg.mpr pos.le) paid
    have same : V.weight.realField j = b j • W.weight.realField j := rfl
    rw [same,inv_smul_smul₀ pos.ne'] at back
    have upper : (b j)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀' pos).mpr (by linarith only [floor j])
    exact ((registered_primary_position_price_le site W m o z j _).mpr back).trans
      (mul_le_mul_of_nonneg_right upper ((norm_nonneg _).trans paid.1))
  calc
    _ ≤ ∑ j, 2 * registeredPrimaryPositionPrice site V m o z j :=
      Finset.sum_le_sum (fun j _ => lower j)
    _ ≤ 2*(11*site.amplitude^(-1/40:ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left move (by norm_num)
    _ = _ := by ring

/-- A finite signed test at the predetermined recurrence depth suffices
for the *same* solved weight. The position price here is precisely the
native sum required of this weight by the quartic consumer. -/
theorem radial_net_joint_prices {I : Type*} [Fintype I]
    (site : Site) (W : Weight) (key : Fin W.weight.count → I) (stage m : ℕ)
    (scale : Pos) (μ L₀ : ℝ) (relation : site.σ = (scale:ℝ)*μ) (ln : 0 ≤ L₀)
    (B : I → ℝ) (R : I → I → ℝ) (floor : ∀ i, 0 < B i) (u : I → ℝ) :
    let a := site.amplitude
    let d := Real.sqrt (secondaryAmplitude a ^ blockExponent stage)
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let t := registeredSignedTrial B R (radialTrialDepth n stage)
    let trial := W.rescaledModes (fun j => Real.sqrt (t (key j)))
    let final := W.rescaledModes (fun j => Real.sqrt (u (key j)))
    a ≤ ((radial_net_trial_gate n stage m μ L₀ 22 ln (by norm_num)).choose:ℝ) →
    (∀ i, ∑ j, |R i j| ≤ d*B i) →
    (∀ i, |u i-1| ≤ d/(1-d)) →
    (∀ i, u i * B i = B i - ∑ j, u j * R i j) →
    (∀ o z, z ∈ site.obs o →
      let e := site.chart o
      let G := (scale:ℝ)⁻¹ • (site.reference ∘ (e.symm : X → M))
      ForcingJet (m+1) δ e.target {z} (fderiv ℝ G) L₀) →
    (∀ o z, z ∈ site.obs o → (∑ j, registeredPrimaryPositionPrice site final m o z j) ≤
      11*a^(-1/40:ℝ)) →
    (∀ o z, z ∈ site.obs o → ∀ v w : X, ForcingJet m δ (site.chart o).target {z}
      (fun y => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference trial.weight.field) y v w)
      ((10*a^(13/8:ℝ))*(‖v‖*‖w‖))) →
    ∀ o z, z ∈ site.obs o → Nonempty (QuarticWeightPrices 0 0 final.weight site.reference
      (site.chart o) z m (Real.sqrt a) site.σ a site.δ 11 11) := by
  intro a d δ t trial final entry rows close solve ref move finite
  obtain ⟨narrow,save⟩ := (radial_net_trial_gate n stage m μ L₀ 22 ln (by norm_num)).choose_spec
    a site.positive site.small entry
  have dp : 0 < d := Real.sqrt_pos.mpr
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive _) _)
  have paid := radial_signed_trial_factor B R floor dp narrow rows u close solve (radialTrialDepth n stage)
  let b := fun j => Real.sqrt (u (key j))
  let r := fun j => Real.sqrt (t (key j))
  have lower (j) : 1/2 ≤ b j := by
    have hp := (paid (key j)).1
    have sq : (b j)^2 = u (key j) := Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/2).trans hp)
    nlinarith only [sq,hp,show 0 ≤ b j from Real.sqrt_nonneg _]
  have price := radial_net_trial site W m scale μ L₀ relation ln b r
    (pow_nonneg dp.le (radialTrialDepth n stage)) (fun j => (paid (key j)).2.2.2)
    (limit:=22*a^(-1/40:ℝ)) (fee:=10*a^(13/8:ℝ)) ref
    (fun o z hz => radial_restore_native_move site W m b lower o z hz (move o z hz)) finite
  let rate := 10*a^(13/8:ℝ) +
    d^(radialTrialDepth n stage)*radialNativeStrainFactor m μ L₀*(22*a^(-1/40:ℝ))
  have compare : rate ≤ 11*a^(13/8:ℝ) := by
    refine (add_le_add le_rfl save).trans_eq ?_
    ring
  have net : ∀ k ≤ m, ∀ o z, z ∈ site.obs o → ∀ v w : X,
      ForcingJet k δ (site.chart o).target {z} (fun y => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference final.weight.field) y v w)
        (rate*(‖v‖*‖w‖)) := by
    intro k hk o z hz v w
    have jet := price o z hz v w
    exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
      fun j hj => jet.budget.2.2 j (hj.trans hk)⟩
  obtain ⟨P,same,_⟩ := registered_primary_with_carrier_of_aggregate_strain site final rfl
    m 11 11 (fun _ => rate) net move (fun _ _ => compare)
  intro o z hz
  rw [← same]
  exact ⟨P.data.weightPricesOfComponents (i:=0) P.mean P.modes P.meanReady P.modeReady
    (fun l x hx => ⟨P.movement l x hx,P.comparison l x hx⟩) o z hz⟩

#print axioms radial_net_joint_prices
end Price

section Movement
variable [DecidableEq L]

/-- Count the native position cost of the actual columns without
projecting any of their strains. Only the observed closed bodies pay.
The raw profiles are the same ones used for the signed Gram response. -/
theorem radial_native_movement (site : Site) (W : Weight) {stage : ℕ}
    (P : PhysicalFeedbackParameters n stage) (tags m depth : ℕ)
    (radius freq shape : ℝ≥0) (src : Fin W.weight.count → FixedGaussianMaterial site)
    (t : Fin W.weight.count → ℝ)
    (width : ∀ a, ((src a).width:ℝ)^2 = site.δ)
    (intensity : ∀ a, t a ≤ (radius:ℝ)^2)
    (raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
      ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
      ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2)
      (quarticFeedbackOrder m depth))
    (profile : ∀ a, (raw a).profile ≤ shape) (frequency : ∀ a, ‖(raw a).frequency‖ ≤ freq)
    (re : ∀ a, W.weight.realField a =
      (Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)) •
        (src a).onManifold (src a).nativeReal) :
    let live := activeIntegerPacketModes site.chart (fun a => (src a).source) (fun a => (src a).body)
    let g := quarticFeedbackOrder m depth
    let A := spatialPrimaryTotalPrice n tags 1 2 radius
    let price := packetTransitionPrice (site.transition g) g*spatialPrimaryNativePrice g freq shape
    (∀ o z, z ∈ site.obs o → ((live o z).card:ℝ) ≤
      (tags:ℝ)*(2*((2:ℝ≥0):ℝ)*site.amplitude^(-(P.β+P.β))+5)^n) →
    A*price*site.amplitude^(3/160:ℝ) ≤ 11 →
    ∀ o z, z ∈ site.obs o → (∑ j, registeredPrimaryPositionPrice site W m o z j) ≤
      11*site.amplitude^(-1/40:ℝ) := by
  intro live g A price count paid o z hz
  let h := site.amplitude
  let mag := fun a => Real.sqrt (h^((n:ℝ)*P.β))*Real.sqrt (t a)
  have tr : 0 ≤ packetTransitionPrice (site.transition g) g := by
    have ht : 0 ≤ site.transition g := zero_le_one.trans
      (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g).1
    unfold packetTransitionPrice
    positivity
  have pn : 0 ≤ price := mul_nonneg tr (by unfold spatialPrimaryNativePrice; positivity)
  have an : 0 ≤ A := by dsimp only [A,spatialPrimaryTotalPrice]; positivity
  have reserve : spatialPrimaryLoss n P.β P.β ≤ 1/160 := by
    have loss := P.determinant_loss
    unfold physicalFeedbackMargin at loss
    unfold spatialPrimaryLoss
    linarith only [loss,P.eta_pos,blockExponent_le stage]
  have grid := spatialPrimary_counted_atom_sum (n:=n) (live o z) tags h P.β P.β site.positive
    site.small P.beta_pos.le P.beta_pos.le 2 radius t price pn intensity (count o z hz)
  have rank : m+2 ≤ g := by unfold g quarticFeedbackOrder; omega
  have atObs := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o)
    site.scale hz
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have cost (a : Fin W.weight.count) :
      registeredPrimaryPositionPrice site W m o z a ≤
        mag a * (if a ∈ live o z then price else 0) := by
    have sq : ((raw a).spatial:ℝ)^2 = site.δ := (raw a).width.symm.trans (width a)
    have sr : ((raw a).spatial:ℝ) ≤ 1 := by
      have ss : ((raw a).spatial:ℝ)^2 ≤ 1 := sq.trans_le
        (Real.rpow_le_one site.positive.le site.small site.exponent_nonneg)
      nlinarith only [ss,sq_nonneg (((raw a).spatial:ℝ)-1)]
    have native := (spatialPrimary_observed_native site (src a) (raw a) sr
      (width a).symm.le o z hz).1
    have cap : spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile ≤
        spatialPrimaryNativePrice g freq shape := by
      have f := pow_le_pow_left₀ (show 0 ≤ max 1 ‖(raw a).frequency‖ by positivity)
        (max_le_max_left 1 (frequency a)) (g+1)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left f (by positivity)) (by exact_mod_cast profile a)
        (raw a).profile.2 (by positivity)
    have bound :
        (if (site.chart o).symm z ∈ (src a).chart.symm '' (src a).body then
          packetTransitionPrice (site.transition g) g*
            spatialPrimaryNativePrice g ‖(raw a).frequency‖ (raw a).profile else 0) ≤
        (if a ∈ live o z then price else 0) := by
      simp only [live,activeIntegerPacketModes,Finset.mem_filter,Finset.mem_univ,true_and]
      split_ifs <;> first | exact mul_le_mul_of_nonneg_left cap tr | exact le_rfl
    apply (registered_primary_position_price_le site W m o z a _).mpr
    rw [re a]
    exact nativePacketBound_nonnegative_smul (src a).real_spec.1 he atObs
      (show 0 ≤ mag a by dsimp only [mag]; positivity)
      ⟨native.1.trans bound,fun k hk => (native.2 k (hk.trans rank)).trans bound⟩
  calc
    _ ≤ ∑ a, mag a * (if a ∈ live o z then price else 0) :=
      Finset.sum_le_sum (fun a _ => cost a)
    _ = ∑ a ∈ live o z, mag a * price := by
      simp only [mul_ite,mul_zero,live,activeIntegerPacketModes,Finset.sum_filter,
        Finset.mem_filter,Finset.mem_univ,true_and]
    _ ≤ A*price*h^(-spatialPrimaryLoss n P.β P.β) := grid
    _ ≤ A*price*h^((3/160:ℝ)+(-1/40:ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [reserve]))
        (mul_nonneg an pn)
    _ ≤ _ := by
      rw [Real.rpow_add site.positive,← mul_assoc]
      exact mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg site.positive.le _)

#print axioms radial_native_movement
end Movement

section Charged
variable [DecidableEq L]
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

/-- Charge the simultaneous solution against its actual density and
angular masses. Both polarization readings and the motion bound hold
even when a pointwise projection test has failed. -/
theorem ReachedGaussianPartition.radial_charged_movement
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (m depth : ℕ) (radius freq shape : ℝ≥0) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let W := secondarySiteLatticeWeight atoms prim (fun _ => site.δ)
    let room := E₀.chargedGridRoom R order step atoms
    let address := E₀.chargedGridPhaseData R order step d atoms
    let H₀ := quarticFeedbackOrder m depth
    let tags := registeredReturnCount n M L sheets*angles
    let A := spatialPrimaryTotalPrice n tags 1 2 radius
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (t : Fin W.weight.count → ℝ),
    (∀ a, (src a).width = d) →
    (∀ a, (src a).source = (address a).1 ∧
       (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a)) ∧
       ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
    (∀ a, (raw a).profile ≤ shape) → (∀ a, ‖(raw a).frequency‖ ≤ freq) →
    let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β))*Real.sqrt (t a)
    (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
    (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
    A*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    ∀ (b : ℝ), 0 ≤ b → (∀ a, t a ≤ b^2) → Real.sqrt 2 * b ≤ (radius:ℝ) →
    let grid := Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))
    let index := Σ j : grid, Fin 1 × Fin (atoms j.1 j.2).count
    let key := fun a : Fin W.weight.count => ((Fintype.equivFin index).symm a).1
    ∀ (gain : grid → ℝ), (∀ j, 0 ≤ gain j) → (∀ j, gain j ≤ 2) →
    let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
    let W₁ := secondarySiteLatticeWeight atoms fresh (fun _ => site.δ)
    let t₁ := fun a => gain (key a) * t a
    let ρ₁ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*P.β)) * Real.sqrt (t₁ a)
    (∀ a, W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal) ∧
    (∀ a, W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag) ∧
    ∀ o z, z ∈ site.obs o → (∑ j, registeredPrimaryPositionPrice site W₁ m o z j) ≤
      11*site.amplitude^(-1/40:ℝ) := by
  intro d W room address H₀ tags A src t width located raw profile frequency ρ re im
    paid b bn cap enlarged grid index key gain nn upper fresh W₁ t₁ ρ₁
  have count := E₀.registered_primary_charged_count R P sheets angles order w bumps sheetCap
    step spacing atoms angleCap src (fun a => (located a).1) (fun a => (located a).2.1)
    (fun a y hy j => by simpa only [NNReal.coe_ofNat] using (located a).2.2 y hy j)
  have sq (a) : ((src a).width:ℝ)^2 = site.δ := by
    rw [width a]
    exact Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)
  have intensity (a) : t₁ a ≤ (radius:ℝ)^2 :=
    registered_joint_weight_intensity (nn (key a)) (upper (key a)) bn (cap a) enlarged
  have moved (a : Fin W.weight.count) :
      W₁.weight.realField a = Real.sqrt (gain (key a)) • W.weight.realField a ∧
      W₁.weight.imagField a = Real.sqrt (gain (key a)) • W.weight.imagField a :=
    registered_joint_weight_positions (atoms (key a).1 (key a).2)
      (prim (key a).1 (key a).2) ((Fintype.equivFin index).symm a).2.2 (gain (key a))
  have scale (a : Fin W.weight.count) : Real.sqrt (gain (key a)) * ρ a = ρ₁ a := by
    dsimp only [ρ,ρ₁,t₁]
    rw [Real.sqrt_mul (nn (key a)),mul_left_comm (Real.sqrt (gain (key a)))]
  have realRead (a) : W₁.weight.realField a = ρ₁ a • (src a).onManifold (src a).nativeReal := by
    rw [(moved a).1,re a,smul_smul,scale a]
  have imagRead (a) : W₁.weight.imagField a = ρ₁ a • (src a).onManifold (src a).nativeImag := by
    rw [(moved a).2,im a,smul_smul,scale a]
  exact ⟨realRead,imagRead,radial_native_movement site W₁ P tags m depth radius freq shape
    src t₁ sq intensity raw profile frequency realRead count paid⟩

#print axioms ReachedGaussianPartition.radial_charged_movement
end Charged

section Failed
open Installation.PolarGap
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀

/-- Keep the original signed correction, both physical components and the
same lattice used by the fourth mean. No alternative corrected grid is
selected at the failed state. The remaining comparison reads one finite
trial's entire first variation, with the observed positions already summed. -/
theorem RegisteredFailedStage.radial_aggregate_joint_prices
    {weightL α : ℝ}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
      failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
        (nativeGridFeedbackDepth n failed.stage)) failed.state)
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (repaired : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (B : (Σ i : I, Fin (points i)) → ℝ)
    (R : (Σ i : I, Fin (points i)) → (Σ i : I, Fin (points i)) → ℝ)
    (floor : ∀ i, 0 < B i) (u : (Σ i : I, Fin (points i)) → ℝ) :
    let stage := failed.stage
    let m := (chosen.block (stage+1)).grade
    let site := roomSite
    let base := site.fourthExit stage
    let a := site.amplitude
    let d := Real.sqrt (secondaryAmplitude a ^ blockExponent stage)
    let δ : Pos := ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
    let atGain := fun t : (Σ i : I, Fin (points i)) → ℝ =>
      secondarySiteLatticeWeight atoms (fun i l => (repaired i l).reweight (fun _ => t ⟨i,l⟩))
        (fun _ => base.δ)
    let trial := atGain (registeredSignedTrial B R (radialTrialDepth n stage))
    let W := atGain u
    a ≤ ((radial_net_trial_gate n stage m μ (max 1 weightL) 22
      (zero_le_one.trans (le_max_left _ _)) (by norm_num)).choose:ℝ) →
    (∀ i, ∑ j, |R i j| ≤ d*B i) →
    (∀ i, |u i-1| ≤ d/(1-d)) →
    (∀ i, u i * B i = B i - ∑ j, u j * R i j) →
    (∀ o z, z ∈ site.obs o → (∑ j, registeredPrimaryPositionPrice base W m o z j) ≤
      11*a^(-1/40:ℝ)) →
    (∀ o z, z ∈ site.obs o → ∀ v w : X, ForcingJet m δ (site.chart o).target {z}
      (fun y => chartTensorField (site.chart o)
        (linearStrain (I:=IM) site.σ site.reference trial.weight.field) y v w)
      ((10*a^(13/8:ℝ))*(‖v‖*‖w‖))) →
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
    ∀ o z, z ∈ site.obs o → Nonempty (QuarticWeightPrices 0 0 W.weight site.reference
      (site.chart o) z m (Real.sqrt a) site.σ a base.δ 11 11) := by
  intro stage m site base a d δ atGain trial W entry rows close solve move finite
  refine ⟨rfl,rfl,?_⟩
  let W₀ := secondarySiteLatticeWeight atoms repaired (fun _ => base.δ)
  let layout := Σ q : (Σ i : I, Fin (points i)), Fin 1 × Fin (atoms q.1 q.2).count
  let key := fun j : Fin W₀.weight.count => ((Fintype.equivFin layout).symm j).1
  have eq (t) : atGain t = W₀.rescaledModes (fun j => Real.sqrt (t (key j))) :=
    radial_secondary_reweight_eq atoms repaired (fun _ => base.δ) t
  have ref (o : L) (z : X) (hz : z ∈ base.obs o) :
      let chart := base.chart o
      let G := (e:ℝ)⁻¹ • (base.reference ∘ (chart.symm : X → M))
      ForcingJet (m+1) δ chart.target {z} (fderiv ℝ G) (max 1 weightL) :=
    (RegisteredFailedStage.radial_comparison failed smooth hμ hμ₁ P geometry phase₀ wave₀
      exp source o z hz (site.chart o).target (site.chart o).open_target
      (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz)
      Subset.rfl).1
  have eq₀ : W = W₀.rescaledModes (fun j => Real.sqrt (u (key j))) := eq u
  have eq₁ : trial = W₀.rescaledModes
      (fun j => Real.sqrt (registeredSignedTrial B R (radialTrialDepth n stage) (key j))) :=
    eq (registeredSignedTrial B R (radialTrialDepth n stage))
  rw [eq₀] at move ⊢
  rw [eq₁] at finite
  exact radial_net_joint_prices base W₀ key stage m e μ (max 1 weightL) rfl
    (zero_le_one.trans (le_max_left _ _)) B R floor u entry rows close solve ref move finite

#print axioms RegisteredFailedStage.radial_aggregate_joint_prices
end Failed
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
