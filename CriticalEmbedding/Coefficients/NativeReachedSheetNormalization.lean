import CriticalEmbedding.Coefficients.NativeReachedDensityFeedback

/-!
# Reached Normalized Sheet Prices & Padded Positions

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

variable (H₁ : ReachedGaussianTarget R E₀)

/-- The signed density responds linearly to the actual target. Normalizing
a positive history degree therefore normalizes both its price and the
previous target by the same observation length. -/
theorem ReachedGaussianTarget.normalized_sheet_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (slow targetFee:ℝ) (oneSlow:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤ inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v (E₀.equation R i).domain ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v (E₀.equation R i).domain (fun z=>(v:ℝ)^j • H₁.chartRead i z) targetFee) :
    let O:=(E₀.equation R i).domain
    let coefficient:=2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v O
      (fun z=>(v:ℝ)^j • H₁.densityRead R E₀ order j C i a z)
      (coefficient*max ‖C‖ targetFee) := by
  intro O coefficient a
  let gain:=(v:ℝ)^j
  let lead:=if j=0 then C else 0
  have gp:0<gain:=pow_pos v.property _
  have gs:gain≤1:=pow_le_one₀ v.property.le one
  have non:0≤coefficient:=by
    have nonFee:0≤materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J:=
      Finset.sum_nonneg (fun k _=>(exists_material_sheet_jet_fee _ _ k _ _ positive J).choose_spec.1.le)
    have nonSlow:=zero_le_one.trans oneSlow
    dsimp only [coefficient]
    positivity
  have target:=unscale_material_source (E₀.equation R i).openDomain _ (H₁.smooth i).contDiffOn v j targetFee targetPrice
  have orig:=H₁.densityRead_paid R E₀ order j C i slots maxCount hm M₀ γ positive J v O
    Subset.rfl slow (targetFee/gain) oneSlow value margin rawPrice target a
  have scaled:=weighted_jet_fixed_scalar (H₁.densityRead R E₀ order j C i a)
    (E₀.equation R i).openDomain (H₁.densityRead_spec R E₀ order j C i a).1.contDiffOn Subset.rfl
    v J orig gain
  have left:‖lead‖≤‖C‖:=by by_cases he:j=0 <;> simp [lead,he]
  have bound:gain*max ‖lead‖ (targetFee/gain)≤max ‖C‖ targetFee:=by
    rw [mul_max_of_nonneg _ _ gp.le,show gain*(targetFee/gain)=targetFee by field_simp [gp.ne']]
    apply max_le _ (le_max_right _ _)
    exact ((mul_le_of_le_one_left (norm_nonneg _) gs).trans left).trans (le_max_left _ _)
  have fee:|gain| *(coefficient*max ‖lead‖ (targetFee/gain))≤coefficient*max ‖C‖ targetFee:=by
    rw [abs_of_pos gp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left bound non
  exact ⟨scaled.1.trans fee,fun l hl z hz=>(scaled.2 l hl z hz).trans fee⟩

/-- Numerical budget for the one actual solved sequence. The two
degree-dependent inputs are the first selected sheet price and the
transported coefficient of unit density. They are independent of the
reached widths and of the number of physical centers. -/
def materialFeedbackPrice (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth:ℕ) : ℕ→ℝ :=
  fun k=>Nat.strongRecOn k (fun index prior=>
    match index with
    | 0=>initial
    | j+1=>reader*∑b:Fin (j+1),
      let l:=(j+1)-(b.val+1)
      let paid:=prior l (by dsimp only [l]; have h:=b.isLt; omega)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ paid)))

private theorem materialFeedbackPrice_zero (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth:ℕ) :
    materialFeedbackPrice initial mass reader sheet slot C depth 0=initial:=by
  rw [materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl

private theorem materialFeedbackPrice_succ (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth j:ℕ) :
    let price:=materialFeedbackPrice initial mass reader sheet slot C depth
    price (j+1)=reader*∑b:Fin (j+1),
      let l:=(j+1)-(b.val+1)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ (price l))) := by
  intro price
  rw [show price (j+1)=materialFeedbackPrice initial mass reader sheet slot C depth (j+1) from rfl,
    materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl


/-- The finite source prices for all solved global targets and all their
actual signed sheet intensities. The derivative order drops by exactly
the consumed width degree. No price here depends on a reached point,
a stem, a choice of active subset, an observation length or a mesh. -/
theorem ReachedGaussianPartition.paid_shared_source_jets (order depth:ℕ) (C initial:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=E₀.sharedTargets R order C
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee C depth
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤ inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth v K joint) →
    (∀i,WeightedJetBound depth v (O i) ((stages 0).chartRead i) initial) →
    ∀k≤depth,∀i:↥E₀.labels,
      WeightedJetBound (depth-k) v (O i) (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k) ∧
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order k C i a z)
        (sheet (depth-k)*max ‖C‖ (price k)) := by
  classical
  intro O stages A ampFee sheet tensorFee reader price angular masses full hhull ordinary gaussian initialJet
  have size (i:↥E₀.labels):(R i.val).packet.count≤count:=by
    have eq:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have sNon (k:ℕ):0≤sheet k:=by
    have fee:0≤materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k:=
      Finset.sum_nonneg (fun b _=>(exists_material_sheet_jet_fee _ _ b _ _ hγ k).choose_spec.1.le)
    have sl:0≤slow:=zero_le_one.trans oneSlow
    dsimp only [sheet]
    positivity
  have getSheet (k:ℕ) (i:↥E₀.labels)
      (source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k)) :
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order k C i a z)
        (sheet (depth-k)*max ‖C‖ (price k)):=by
    have raw:WeightedJetBound (depth-k) v (O i) ((R i.val).packet.templateRaw (slots i)) slow:=
      ⟨(ordinary i).1,fun l hl=>(ordinary i).2 l (hl.trans (Nat.sub_le _ _))⟩
    exact (stages k).normalized_sheet_price R E₀ order k C i (slots i) count (number i) M₀ γ hγ
      (depth-k) v one slow (price k) oneSlow (full i) (hhull i) raw source
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro admissible i
    have source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k):=by
      cases k with
      | zero =>
        simpa only [Nat.sub_zero,pow_zero,one_smul,price,materialFeedbackPrice_zero] using initialJet i
      | succ j =>
        let J:=depth-(j+1)
        let prev:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
        let dens:=fun b:Fin (j+1)=>sheet (depth-prev b)*max ‖C‖ (price (prev b))
        have dn (b:Fin (j+1)):0≤dens b:=
          mul_nonneg (sNon _) ((norm_nonneg _).trans (le_max_left _ _))
        have total:J+(j+1)=depth:=Nat.sub_add_cancel admissible
        have earlier (b:Fin (j+1)):prev b<j+1:=by dsimp only [prev]; have h:=b.isLt; omega
        have exactOrder (b:Fin (j+1)):J+(b.val+1)=depth-prev b:=by
          dsimp only [J,prev]
          have h:=b.isLt
          omega
        have lower (b:Fin (j+1)) (l:↥E₀.labels) (a:Fin (R l.val).packet.count):
            WeightedJetBound (J+(b.val+1)) v (O l)
              (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order (prev b) C l a z) (dens b):=by
          rw [exactOrder]
          exact (ih (prev b) (earlier b) ((earlier b).le.trans admissible) l).2 a
        have g:∀(l:↥E₀.labels) K,K⊆(R l.val).packet.window →
            (R l.val).packet.JointCoefficientPrice (J+(j+1)) v K joint:=by
          simpa only [total] using gaussian
        have actual:=E₀.feedback_from_native_densities R order j J C w v within one bumps small count
          rate value mass joint positive mpos size cut damping dens dn angular masses lower g i
        have priceEq:price (j+1)=reader*∑b:Fin (j+1),tensorFee J (b.val+1)*(1+mass*dens b):=
          materialFeedbackPrice_succ initial mass reader sheet tensorFee C depth j
        rw [priceEq]
        let norm0:=‖integerFeedbackStressRead tensor‖
        let pack:ℝ:=physicalMaterialOverlap (n:=n) M L
        let tcost:=materialTensorPullbackPrice J (A J)
        let base:=fun b:Fin (j+1)=>nativeMaterialCoefficientPrice n count J (b.val+1) (ampFee J)
          mass joint rate value positive
        change WeightedJetBound J v (O i) _ (norm0*(pack*∑b:Fin (j+1),tcost*((1+mass*dens b)*base b))) at actual
        change WeightedJetBound J v (O i) _ ((norm0*pack)*∑b:Fin (j+1),(tcost*base b)*(1+mass*dens b))
        have eqn:(∑b:Fin (j+1),tcost*((1+mass*dens b)*base b))=∑b:Fin (j+1),(tcost*base b)*(1+mass*dens b):=
          Finset.sum_congr rfl (fun b _=>by ring)
        simpa only [eqn,mul_assoc] using actual
    exact ⟨source,getSheet k i source⟩

/-- The two columns of the early price are the actual tensor
and signed density. They depend on the fixed atlas and its original
compact geometry before centers, amplitudes and active labels are chosen. -/
def physicalSolvedSourcePrices {L₀:Type*} [Fintype L₀]
    (base:BufferedScalarAtlas L₀ n M) (geometry:MixedPriceGeometry base)
    (tensor₀:S≃ₗ[ℝ] SymmetricSquare Model) (depth count:ℕ)
    (initial mass joint rate value M₀ γ slow scalar:ℝ) (p:0<rate) (hg:0<γ) :
    ℕ→ℝ×ℝ :=
  let A:=fun k:ℕ=>(compact_material_native_transition_price base.chart base.smoothChart
    geometry.window (fun l=>(geometry.closed l).isCompact) geometry.inside (k+1)).choose
  let price:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hg k*slow^k)
  let row:=fun k b=>materialTensorPullbackPrice k (A k)*nativeMaterialCoefficientPrice n count k b
    (materialNativeAmplitudePrice base geometry (k+1)) mass joint rate value p
  let read:=‖integerFeedbackStressRead tensor₀‖*(physicalMaterialOverlap (n:=n) M L₀:ℝ)
  let fee:=materialFeedbackPrice initial mass read price row scalar depth
  fun k=>(fee k,price (depth-k)*max ‖scalar‖ (fee k))

/-- The two width tests needed by the original tensor estimate use
only the stage exponent, flight multiplier and fixed atlas radius. -/
def physicalObserverEntry (stage:ℕ) (b radius:ℝ) : ℝ :=
  min (fixedSourceThreshold (1+b) (blockExponent stage/1024) 1)
      (fixedSourceThreshold 2 (blockExponent stage/2048) radius)

theorem physicalObserverEntry_spec {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (b radius:ℝ) (bn:0≤b) (rp:0<radius) :
    0<physicalObserverEntry stage b radius ∧
    ∀h:ℝ,0<h → h≤1 → h≤physicalObserverEntry stage b radius →
    ∀ incoming e:ℝ,e=blockExponent stage/2048 → h^incoming≤1 →
      physicalFeedbackMargin stage<blockExponent stage/2-incoming-e →
    ((1+b)*h^(blockExponent stage/2-P.β-P.η))/128≤h^incoming*h^e ∧
      2*(h^incoming*h^e)≤radius := by
  have coarse:=blockExponent_pos stage
  have first:=fixedSourceThreshold_spec (by linarith:0≤1+b)
    (div_pos coarse (by norm_num:0<(1024:ℝ))) one_pos
  have second:=fixedSourceThreshold_spec (by norm_num:0≤(2:ℝ))
    (div_pos coarse (by norm_num:0<(2048:ℝ))) rp
  refine ⟨lt_min first.1 second.1,?_⟩
  intro h hp hs reached incoming e exp wi gap
  have cap₁:=first.2.2 h 1 hp (reached.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl (1+b)
    (by linarith) le_rfl
  have cap₂:=second.2.2 h 1 hp (reached.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl 2
    (by norm_num) le_rfl
  simp only [one_mul,mul_one,pow_one] at cap₁ cap₂
  have non:0≤2*(n:ℝ)*P.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) P.beta_pos.le
  have det:=P.determinant_loss
  unfold physicalFeedbackMargin at gap det
  have lower:incoming+e+blockExponent stage/1024≤blockExponent stage/2-P.β-P.η:=
    by linarith only [gap,det,non,P.fine_width,coarse]
  have shrink:=Real.rpow_le_rpow_of_exponent_ge hp hs lower
  rw [Real.rpow_add hp,Real.rpow_add hp] at shrink
  have base:0≤h^incoming*h^e:=mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have pay:(1+b)*h^(blockExponent stage/2-P.β-P.η)≤h^incoming*h^e:=by
    calc
      _≤(1+b)*(h^incoming*h^e*h^(blockExponent stage/1024)):=mul_le_mul_of_nonneg_left shrink (by linarith)
      _=(h^incoming*h^e)*(h^(blockExponent stage/1024)*(1+b)):=by ring
      _≤(h^incoming*h^e)*1:=mul_le_mul_of_nonneg_left cap₁ base
      _=_:=mul_one _
  refine ⟨by linarith only [pay,base],?_⟩
  have bounded:h^incoming*h^e≤h^e:=mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) wi
  exact (mul_le_mul_of_nonneg_left bounded (by norm_num:0≤(2:ℝ))).trans (by
    rw [exp,mul_comm]; exact cap₂)

/-- The common upper bound for every prefix of the signed density polynomial.
The coefficient of order zero is paid separately by the original mean table. -/
def physicalSharedTailPrice (J:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  1+∑p:Fin (J+1),∑s:Fin p.val,|(fee (s.val+1)).2|

theorem physicalSharedTailPrice_prefix (J:ℕ) (fee:ℕ→ℝ×ℝ) {p:ℕ} (hp:p≤J) :
    1+∑s:Fin p,|(fee (s.val+1)).2|≤physicalSharedTailPrice J fee := by
  let index:Fin (J+1):=⟨p,Nat.lt_succ_of_le hp⟩
  let tails:=fun j:Fin (J+1)=>∑s:Fin j.val,|(fee (s.val+1)).2|
  have nonneg (j:Fin (J+1)):0≤tails j:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  exact add_le_add le_rfl (Finset.single_le_sum (s:=Finset.univ) (f:=tails)
    (fun j _=>nonneg j) (Finset.mem_univ index))

/-- A single amplitude cap for the physical observer and both bandwidths
of every density polynomial of order at most `J`. -/
def physicalSharedDensityEntry {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (fee:ℕ→ℝ×ℝ) (J:ℕ) : ℝ :=
  min (physicalObserverEntry stage flight radius)
    (fixedSourceThreshold (128*physicalSharedTailPrice J fee) (P.β+P.η) (min 1 ((1:ℝ)/2)))

theorem physicalSharedDensityEntry_spec {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (fee:ℕ→ℝ×ℝ) (J:ℕ) (hf:0≤flight) (hr:0<radius) :
    0<physicalSharedDensityEntry P flight radius fee J ∧
    ∀h:ℝ,0<h→ h≤physicalSharedDensityEntry P flight radius fee J →
      h≤physicalObserverEntry stage flight radius ∧
      128*physicalSharedTailPrice J fee*h^(P.β+P.η)≤1/2 := by
  have one:1≤physicalSharedTailPrice J fee:=by
    simpa using physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _)
  have cap:0≤128*physicalSharedTailPrice J fee:=mul_nonneg (by norm_num) (zero_le_one.trans one)
  have paid:=fixedSourceThreshold_spec cap (add_pos P.beta_pos P.eta_pos)
    (lt_min one_pos (by norm_num:0<(1:ℝ)/2))
  refine ⟨lt_min (physicalObserverEntry_spec P flight radius hf hr).1 paid.1,?_⟩
  intro h hp he
  have spent:=paid.2.2 h 1 hp (he.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128*physicalSharedTailPrice J fee) cap le_rfl
  refine ⟨he.trans (min_le_left _ _),?_⟩
  have estimate:h^(P.β+P.η)*(128*physicalSharedTailPrice J fee)≤min 1 ((1:ℝ)/2):=by
    simpa only [one_mul,mul_one,pow_one] using spent
  rw [mul_comm (128*physicalSharedTailPrice J fee)]
  exact estimate.trans (min_le_right _ _)

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 in
/-- The smoothing kernel is fixed by the published grade of this stage.
Its tensor price therefore precedes the choice of an installed block. -/
def physicalDemandJetFee {I:Type*} [Fintype I] (base:BufferedScalarAtlas I n M) (stage J:ℕ) : ℝ :=
  (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ) base
    (Checks.outputGrade (blockExponent stage)) J).choose

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 in
theorem physicalDemandJetFee_at_entry {I:Type*} [Fintype I] (base:BufferedScalarAtlas I n M)
    (win:MixedPriceGeometry base) (center:I→Model) (s:{z:ℝ//0<z}) (small:(s:ℝ)≤1)
    (family:ℕ→TransferBlock) (metric₀:Reference.Draft.Metric n M) (F:M→CriticalEmbedding.E (criticalDim n))
    (regular:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ:ℝ) (μpos:0<μ) (μsmall:μ≤1) (stage J:ℕ) (P:PhysicalFeedbackParameters n stage)
    (flight:ℝ) (flightNN:0≤flight) (fee:ℕ→ℝ×ℝ) (state:PhysicalIterationState (n:=n) (M:=M))
    (phase:I→(ℕ⊕ℕ)→Model→ℝ) (wave:I→(ℕ⊕ℕ)→ℝ)
    (standard:PhysicalIterationStandard base center s small family metric₀ F ((s:ℝ)*μ) stage state)
    (grade:(family stage).grade=Checks.outputGrade (blockExponent stage))
    (exp:(family stage).ε=blockExponent stage/2048)
    (entry:state.amplitude≤physicalSharedDensityEntry P flight base.radius fee J)
    (v:{t:ℝ//0<t})
    (length:(v:ℝ)=(1+flight)*state.amplitude^(blockExponent stage/2-P.β-P.η)/128) :
    let site:=physicalMixedSite base win center s small (family stage) metric₀ F regular
      μ μpos μsmall stage P.β P.beta_pos.le P.fine_width state phase wave
    ∀i,ForcingJet J v (site.chart i).target (site.obs i)
      (chartTensorField (site.chart i) site.demand.val) (physicalDemandJetFee base stage J) := by
  intro site
  have paid:=(physicalSharedDensityEntry_spec P flight base.radius fee J flightNN base.radius_pos).2
    state.amplitude state.positive entry
  have width:=(physicalObserverEntry_spec P flight base.radius flightNN base.radius_pos).2
    state.amplitude state.positive state.small.le paid.1 state.incomingExponent
    (family stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have law:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
    base (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
  exact law win center s small (family stage) grade metric₀ F regular μ μpos μsmall stage
    P.β P.beta_pos.le P.fine_width state phase wave standard.1 width.2 v (length.trans_le width.1)

/-- The initial reader is the fixed stress-coordinate read of the
actual physical demand on every original selected room. -/
theorem ReachedGaussianPartition.initial_from_physical_demand (order J:ℕ) (C:ℝ)
    (v:{s:ℝ//0<s}) (fee:ℝ)
    (observed:∀i:↥E₀.labels,(E₀.equation R i).domain⊆site.obs (owner i.val))
    (tensorPaid:∀o:L,ForcingJet J v (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) fee) :
    ∀i:↥E₀.labels,WeightedJetBound J v (E₀.equation R i).domain
      ((E₀.sharedTargets R order C 0).chartRead i) (‖integerFeedbackStressRead tensor‖*fee) := by
  intro i
  let O:=(E₀.equation R i).domain
  let read:=integerFeedbackStressRead tensor
  let e:=site.chart (owner i.val)
  let T:=chartTensorField e site.demand.val
  have seen:=tensorPaid (owner i.val)
  have wj:WeightedJetBound J v O T fee:=
    ⟨seen.budget.2.1,fun l hl z hz=>seen.budget.2.2 l hl z (observed i hz)⟩
  have full:=weighted_jet_linear_image read T e.open_target seen.smooth
    (E₀.equation R i).inside v J le_rfl wj
  refine ⟨full.1,?_⟩
  intro l hl z hz
  have same:(E₀.sharedTargets R order C 0).chartRead i=ᶠ[𝓝 z] (read ∘ T):=by
    filter_upwards [(E₀.equation R i).openDomain.mem_nhds hz] with x hx
    rw [(E₀.sharedTargets R order C 0).same i hx,E₀.sharedTargets_zero R order C,
      (E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead]
    change integerFeedbackStressRead (R i.val).normal.stress (T x)=read (T x)
    rw [(R i.val).tensor_eq]
  rw [(same.iteratedFDeriv ℝ l).eq_of_nhds]
  exact full.2 l hl z hz


/-- Both physical bands fit the same prior observation length. The
coarser band costs the factor 128 h^(β+η), with the same early flight
constant and the same spatial bumps as the finer band. -/
theorem physical_band_density_ratio_of_width_le {stage:ℕ} (P:PhysicalFeedbackParameters n stage) (b:ℝ)
    (bnn:0≤b) (h₀:ℝ) (positive:0<h₀) (small:h₀≤1)
    (v:{s:ℝ//0<s}) (width:((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128≤(v:ℝ))
    {x d:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (dd:d≤Real.sqrt (h₀^x)) :
    d/(v:ℝ)≤128*h₀^(P.β+P.η) := by
  have e:blockExponent stage≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [P.beta_pos]
  have dcoarse:d≤h₀^(blockExponent stage/2):=by
    have eqn:Real.sqrt (h₀^x)=h₀^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul positive.le]
      congr 1
      ring
    rw [eqn] at dd
    exact dd.trans (Real.rpow_le_rpow_of_exponent_ge positive small (by linarith only [e]))
  apply (div_le_iff₀ v.property).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left width (by positivity))
  rw [show 128*h₀^(P.β+P.η)*(((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)=
      (1+b)*(h₀^(P.β+P.η)*h₀^(blockExponent stage/2-P.β-P.η)) by ring,
    ←Real.rpow_add positive,show P.β+P.η+(blockExponent stage/2-P.β-P.η)=blockExponent stage/2 by ring]
  exact dcoarse.trans (le_mul_of_one_le_left (Real.rpow_nonneg positive.le _) (by linarith))

theorem physical_band_density_ratio {stage:ℕ} (P:PhysicalFeedbackParameters n stage) (b:ℝ)
    (bnn:0≤b) (h₀:ℝ) (positive:0<h₀) (small:h₀≤1)
    (v:{s:ℝ//0<s}) (width:(v:ℝ)=((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)
    {x d:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (dd:d≤Real.sqrt (h₀^x)) :
    d/(v:ℝ)≤128*h₀^(P.β+P.η) := by
  exact physical_band_density_ratio_of_width_le P b bnn h₀ positive small v width.ge band dd

/-- Spend the original, fixed amplitude threshold on the solved
positive grades. The zeroth density is read from the very same table
and both band sums retain that same scalar, tuple and ground chart. -/
theorem ReachedGaussianPartition.fixed_positive_density_on_larger_scale (order p stage:ℕ) (C floor:ℝ)
    (fp:0<floor) (P:PhysicalFeedbackParameters n stage) (b:ℝ) (bnn:0≤b)
    (v:{s:ℝ//0<s}) (h₀:ℝ) (hp:0<h₀)
    (length:((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128≤(v:ℝ))
    (degree:Fin p→ℕ) (price:Fin p→ℝ) (tail:ℝ)
    (enough:1+∑s:Fin p,|price s|≤tail) :
    let G:=E₀.gaussian R order
    let H:=E₀.sharedTargets R order C
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    (∀i a (z:(E₀.equation R i).domain),floor≤(H 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀(s:Fin p)(i:↥E₀.labels) a,WeightedJetBound (degree s) v (O i)
      (fun z=>(v:ℝ)^(s.val+1) • (H (s.val+1)).densityRead R E₀ order (s.val+1) C i a z) (price s)) →
    h₀≤fixedSourceThreshold (128*tail) (P.β+P.η) (min 1 (floor/2)) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
      floor/2≤∑k:Fin (p+1),d^k.val*(H k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro G H O first rows entry x band d hd i a z
  have tailOne:1≤tail:=(le_add_of_nonneg_right (Finset.sum_nonneg (fun s _=>abs_nonneg (price s)))).trans enough
  have tnn:0≤tail:=zero_le_one.trans tailOne
  have exponent:0<P.β+P.η:=add_pos P.beta_pos P.eta_pos
  have cap:0≤128*tail:=by positivity
  have pre:=fixedSourceThreshold_spec cap exponent (lt_min one_pos (half_pos fp))
  have hs:h₀≤1:=entry.trans pre.2.1.le
  have cash:h₀^(P.β+P.η)*(128*tail)≤min 1 (floor/2):=by
    simpa only [one_mul,mul_one,pow_one] using pre.2.2 h₀ 1 hp entry one_pos le_rfl 1 le_rfl
      (128*tail) cap le_rfl
  let ratio:=d/(v:ℝ)
  have nonneg:0≤ratio:=div_nonneg hd.1 v.property.le
  have cost:ratio*tail≤min 1 (floor/2):=by
    have pr:=physical_band_density_ratio_of_width_le P b bnn h₀ hp hs v length band hd.2
    exact (mul_le_mul_of_nonneg_right pr tnn).trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using cash)
  have one:ratio≤1:=(le_mul_of_one_le_right nonneg tailOne).trans (cost.trans (min_le_left _ _))
  let q:=fun k:ℕ=>(H k).intensities R E₀ k C i z ((G i).labels z a).1 ((G i).labels z a).2
  have bound (s:Fin p):|d^(s.val+1)*q (s.val+1)|≤ratio*|price s|:=by
    have val:=((H (s.val+1)).densityRead_spec R E₀ order (s.val+1) C i a).2 z
    have norm:(v:ℝ)^(s.val+1)*|q (s.val+1)|≤price s:=by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (pow_nonneg v.property.le _),val,q] using
        (rows s i a).2 0 (Nat.zero_le _) z.val z.property
    have pow:ratio^(s.val+1)≤ratio:=by
      rw [pow_succ]
      exact mul_le_of_le_one_left nonneg (pow_le_one₀ nonneg one)
    calc
      |d^(s.val+1)*q (s.val+1)|=ratio^(s.val+1)*((v:ℝ)^(s.val+1)*|q (s.val+1)|):=by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd.1 _)]
        dsimp only [ratio]
        rw [div_pow]
        field_simp [pow_ne_zero _ v.property.ne']
      _≤ratio*|price s|:=mul_le_mul pow (norm.trans (le_abs_self _))
        (mul_nonneg (pow_nonneg v.property.le _) (abs_nonneg _)) nonneg
  have total:|∑s:Fin p,d^(s.val+1)*q (s.val+1)|≤floor/2:=by
    rw [←Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑s:Fin p,ratio*|price s|:=Finset.sum_le_sum (fun s _=>by simpa only [Real.norm_eq_abs] using bound s)
      _=ratio*(∑s:Fin p,|price s|):=(Finset.mul_sum ..).symm
      _≤ratio*tail:=mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans enough) nonneg
      _≤floor/2:=cost.trans (min_le_right _ _)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  change floor/2≤q 0+∑s:Fin p,d^(s.val+1)*q (s.val+1)
  linarith only [(abs_le.mp total).1,show floor≤q 0 from first i a z]


theorem ReachedGaussianPartition.fixed_positive_density_from_paid_jets (order p stage:ℕ) (C floor:ℝ)
    (fp:0<floor) (P:PhysicalFeedbackParameters n stage) (b:ℝ) (bnn:0≤b)
    (v:{s:ℝ//0<s}) (h₀:ℝ) (hp:0<h₀)
    (length:(v:ℝ)=((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)
    (degree:Fin p→ℕ) (price:Fin p→ℝ) (tail:ℝ)
    (enough:1+∑s:Fin p,|price s|≤tail) :
    let G:=E₀.gaussian R order
    let H:=E₀.sharedTargets R order C
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    (∀i a (z:(E₀.equation R i).domain),floor≤(H 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀(s:Fin p)(i:↥E₀.labels) a,WeightedJetBound (degree s) v (O i)
      (fun z=>(v:ℝ)^(s.val+1) • (H (s.val+1)).densityRead R E₀ order (s.val+1) C i a z) (price s)) →
    h₀≤fixedSourceThreshold (128*tail) (P.β+P.η) (min 1 (floor/2)) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
      floor/2≤∑k:Fin (p+1),d^k.val*(H k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact E₀.fixed_positive_density_on_larger_scale R order p stage C floor fp P b bnn v h₀ hp
    length.ge degree price tail enough

/-- Use the purchased room data on the first installed state at its prescribed
amplitude. The physical target, its selected density and its positive constant
term are taken from the same table in each room. -/
theorem ReachedGaussianPartition.shared_density_on_larger_scale (order stage J:ℕ)
    (P:PhysicalFeedbackParameters n stage) (flight:ℝ) (hf:0≤flight)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (one:(w:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1)
    (amplitude:ℝ) (hp:0<amplitude) (length:(1+flight)*amplitude^(blockExponent stage/2-P.β-P.η)/128≤(w:ℝ))
    (count:ℕ) (rate value mass joint bound γ slow scalar:ℝ)
    (ratePos:0<rate) (massOne:1≤mass) (marginPos:0<γ) (slowOne:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (size:∀i,m₀ i≤count) (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (angular:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (density:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass)
    (nativeWidth:{t:ℝ//0<t}) (unit:ℝ)
    (mtj:∀i:↥E₀.labels,(R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth scalar unit (keepFloor:=true)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let tensorPrice:=physicalDemandJetFee site.atlas stage J
    let fee:=physicalSolvedSourcePrices site.atlas ⟨site.window,site.closed,site.inside⟩ tensor
      J count (‖integerFeedbackStressRead tensor‖*tensorPrice) mass joint rate value bound
      (γ/2) slow scalar ratePos (half_pos marginPos)
    (∀i:↥E₀.labels,O i⊆site.obs (owner i.val)) →
    (∀i:↥E₀.labels,∀z∈O i,‖(R i.val).packet.templateRaw (slots i) z‖≤bound) →
    (∀i:↥E₀.labels,∀z∈O i,∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃j,γ/2≤ inner ℝ (p.2.1 (p.1 j)) u) →
    (∀i:↥E₀.labels,WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) Z,Z⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice J w Z joint) →
    (∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
    amplitude≤physicalSharedDensityEntry P flight site.atlas.radius fee J →
    let target:=E₀.sharedTargets R order scalar
    let G:=E₀.gaussian R order
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
      (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
    ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
      ∀d∈Icc (0:ℝ) (Real.sqrt (amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
        (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
          ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro O tensorPrice fee observed normed margin raw gaussian source entry target G
  have first:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have paid:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead tensor‖*tensorPrice)
    w w le_rfl one bumps siteSmall count rate value mass joint bound (γ/2) slow ratePos massOne
    (half_pos marginPos) slowOne m₀ slots size cut damping angular density normed margin raw gaussian first
  refine ⟨paid,?_⟩
  intro p hpJ
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(target 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J nativeWidth scalar unit (mtj i)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (target 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_on_larger_scale R order p stage scalar 1 one_pos P flight hf w amplitude hp
    length (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2) (physicalSharedTailPrice J fee)
    (physicalSharedTailPrice_prefix J fee hpJ) floorOne
    (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans hpJ) i).2 a)
    (entry.trans (min_le_right _ _))

theorem ReachedGaussianPartition.shared_density_at_prepaid_entry (order stage J:ℕ)
    (P:PhysicalFeedbackParameters n stage) (flight:ℝ) (hf:0≤flight)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (one:(w:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1)
    (amplitude:ℝ) (hp:0<amplitude) (length:(w:ℝ)=(1+flight)*amplitude^(blockExponent stage/2-P.β-P.η)/128)
    (count:ℕ) (rate value mass joint bound γ slow scalar:ℝ)
    (ratePos:0<rate) (massOne:1≤mass) (marginPos:0<γ) (slowOne:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (size:∀i,m₀ i≤count) (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (angular:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (density:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass)
    (nativeWidth:{t:ℝ//0<t}) (unit:ℝ)
    (mtj:∀i:↥E₀.labels,(R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth scalar unit (keepFloor:=true)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let tensorPrice:=physicalDemandJetFee site.atlas stage J
    let fee:=physicalSolvedSourcePrices site.atlas ⟨site.window,site.closed,site.inside⟩ tensor
      J count (‖integerFeedbackStressRead tensor‖*tensorPrice) mass joint rate value bound
      (γ/2) slow scalar ratePos (half_pos marginPos)
    (∀i:↥E₀.labels,O i⊆site.obs (owner i.val)) →
    (∀i:↥E₀.labels,∀z∈O i,‖(R i.val).packet.templateRaw (slots i) z‖≤bound) →
    (∀i:↥E₀.labels,∀z∈O i,∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃j,γ/2≤ inner ℝ (p.2.1 (p.1 j)) u) →
    (∀i:↥E₀.labels,WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) Z,Z⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice J w Z joint) →
    (∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
    amplitude≤physicalSharedDensityEntry P flight site.atlas.radius fee J →
    let target:=E₀.sharedTargets R order scalar
    let G:=E₀.gaussian R order
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
      (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
    ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
      ∀d∈Icc (0:ℝ) (Real.sqrt (amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
        (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
          ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact E₀.shared_density_on_larger_scale R order stage J P flight hf w bumps one siteSmall
    amplitude hp length.ge count rate value mass joint bound γ slow scalar ratePos massOne
    marginPos slowOne m₀ slots size cut damping angular density nativeWidth unit mtj

/-- Price of the joint width and space jets of the actual Taylor
intensity. The coefficient of degree k uses its purchased order J-k. -/
def physicalDensityPolynomialFee (p N:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  ∑ k:Fin (p+1),((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|

private theorem paid_half_density_sqrt (N:ℕ) (R:ℝ) :
    ∃ B>0,∀ x∈Icc (1/2:ℝ) R,∀ k≤N,‖iteratedFDeriv ℝ k Real.sqrt x‖≤B := by
  have smooth:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=fun x hx=>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  obtain ⟨B,hB,pay⟩:=Continuation.compactChartFiniteOrders N (fun _:Unit=>Real.sqrt)
    (fun _=>Icc (1/2:ℝ) R) (fun _=>Ioi (0:ℝ)) (fun _=>isCompact_Icc)
    (fun _=>isOpen_Ioi) (fun _ _ hx=>lt_of_lt_of_le (by norm_num) hx.1)
    (fun _=>smooth.of_le (by simp))
  exact ⟨B,hB,fun x hx k hk=>pay () k hk x hx⟩

def physicalDensitySqrtFee (p N:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  let R:=physicalDensityPolynomialFee p N fee
  (N.factorial:ℝ)*(paid_half_density_sqrt N R).choose*(1+((N:ℝ)+1)*R)^N

/-- The normalized width has unit first derivative at the spatial
scale, and every derivative of order at least two vanishes. -/
private theorem normalized_material_width_jets (w:{x:ℝ//0<x}) (K:Set (ℝ×Model))
    (fit:∀u∈K,|u.1|≤(w:ℝ)) (N:ℕ) :
    WeightedJetBound N w K (fun u:ℝ×Model=>u.1/(w:ℝ)) 1 := by
  let P:ℝ×Model→L[ℝ]ℝ:=(w:ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ Model
  have equal:(fun u:ℝ×Model=>u.1/(w:ℝ))=P:=by
    funext u
    simp [P,div_eq_mul_inv,mul_comm]
  have size:‖P‖≤(w:ℝ)⁻¹:=ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr w.property.le)
    (fun u=>by
      change ‖(w:ℝ)⁻¹ • u.1‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.property)]
      exact mul_le_mul_of_nonneg_left (le_max_left ‖u.1‖ ‖u.2‖) (inv_nonneg.mpr w.property.le))
  rw [equal]
  refine ⟨zero_le_one,?_⟩
  intro k _ u hu
  rcases k with _|k
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,←equal]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos w.property]
    exact (div_le_one w.property).mpr (fit u hu)
  rcases k with _|k
  · rw [pow_one,norm_iteratedFDeriv_one,P.fderiv]
    simpa only [mul_inv_cancel₀ w.property.ne'] using mul_le_mul_of_nonneg_left size w.property.le
  · have derivative:fderiv ℝ (P:ℝ×Model→ℝ)=(fun _=>P):=funext fun x=>P.fderiv
    rw [←norm_iteratedFDeriv_fderiv,derivative,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]
    exact zero_le_one

private theorem normalized_width_power_jets (w:{x:ℝ//0<x}) (K:Set (ℝ×Model))
    (fit:∀u∈K,|u.1|≤(w:ℝ)) (N k:ℕ) :
    WeightedJetBound N w K (fun u:ℝ×Model=>(u.1/(w:ℝ))^k) (((2:ℝ)^N)^k) := by
  have smooth:ContDiff ℝ ∞ (fun u:ℝ×Model=>u.1/(w:ℝ)):=contDiff_fst.div_const _
  induction k with
  | zero => simpa using weighted_jet_constant (1:ℝ) K w N
  | succ k ih =>
    have product:=weighted_jet_scalar_product (fun u:ℝ×Model=>u.1/(w:ℝ))
      (fun u:ℝ×Model=>(u.1/(w:ℝ))^k) isOpen_univ smooth.contDiffOn (smooth.pow k).contDiffOn
      (subset_univ K) w N (normalized_material_width_jets w K fit N) ih
    simpa only [smul_eq_mul,pow_succ,mul_one,one_mul,mul_comm] using product

/-- Uniform joint width and space prices of the positive square root
on the two actual bands. The price depends on the paid finite source
fees and their orders only. It requires no width derivatives of an
independent density extension. -/
theorem ReachedGaussianPartition.actualStrength_sqrt_jet (order p N J:ℕ) (orderFit:N+p≤J)
    (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (w:{x:ℝ//0<x}) (fee:ℕ→ℝ×ℝ) (Iset:Set ℝ)
    (fit:∀d∈Iset,|d|≤(w:ℝ))
    (source:∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀d∈Iset,∀z:(E₀.equation R i).domain,
      (1/2:ℝ)≤E₀.actualStrength R order p C i a d z.val) :
    let O:=(E₀.equation R i).domain
    let K:=Iset ×ˢ O
    let rho:=fun u:ℝ×Model=>E₀.actualStrength R order p C i a u.1 u.2
    ContDiff ℝ ∞ rho ∧ (∀x∈K,ContDiffAt ℝ ∞ (Real.sqrt ∘ rho) x) ∧
    WeightedJetBound N w K rho (physicalDensityPolynomialFee p N fee) ∧
    WeightedJetBound N w K (Real.sqrt ∘ rho) (physicalDensitySqrtFee p N fee) := by
  classical
  intro O K rho
  let f:=fun (k:Fin (p+1))=>(E₀.sharedTargets R order C k.val).densityRead R E₀ order k.val C i a
  let proj:=ContinuousLinearMap.snd ℝ ℝ Model
  let term:=fun (k:Fin (p+1)) (u:ℝ×Model)=>(u.1/(w:ℝ))^k.val*((w:ℝ)^k.val*f k u.2)
  have reg (k:Fin (p+1)):ContDiff ℝ ∞ (f k):=
    ((E₀.sharedTargets R order C k.val).densityRead_spec R E₀ order k.val C i a).1
  have smoothTerm (k:Fin (p+1)):ContDiff ℝ ∞ (term k):=
    ((contDiff_fst.div_const _).pow k.val).mul (contDiff_const.mul ((reg k).comp contDiff_snd))
  have eqn:rho=fun u=>∑k:Fin (p+1),term k u:=by
    funext u
    apply Finset.sum_congr rfl
    intro k _
    change u.1^k.val*f k u.2=(u.1/(w:ℝ))^k.val*((w:ℝ)^k.val*f k u.2)
    rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
  have regRho:ContDiff ℝ ∞ rho:=by
    rw [eqn]
    exact ContDiff.sum (s:=Finset.univ) (fun k _=>smoothTerm k)
  have pnorm:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u=>by rw [one_mul,Prod.norm_def]; change ‖u.2‖ ≤ _; exact le_max_right _ _)
  have paid (k:Fin (p+1)):
      WeightedJetBound N w K (term k) (((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|) := by
    have hk:k.val≤p:=Nat.le_of_lt_succ k.isLt
    have orig:=source k.val hk
    have truncated:WeightedJetBound N w O (fun z=>(w:ℝ)^k.val • f k z) (fee k.val).2:=
      ⟨orig.1,fun l hl z hz=>orig.2 l (by omega) z hz⟩
    have projected:=weighted_jet_precompose_contraction proj pnorm (fun z=>(w:ℝ)^k.val • f k z)
      (Ω:=univ) (B:=O) (K:=K) isOpen_univ (((reg k).const_smul _).contDiffOn)
      (subset_univ _) (fun _ hu=>hu.2) w N truncated
    have factor:=normalized_width_power_jets w K (fun u hu=>fit _ hu.1) N k.val
    have price:=weighted_jet_scalar_product (fun u:ℝ×Model=>(u.1/(w:ℝ))^k.val)
      ((fun z=>(w:ℝ)^k.val • f k z) ∘ proj) isOpen_univ ((contDiff_fst.div_const _).pow _).contDiffOn
      ((((reg k).const_smul _).comp proj.contDiff).contDiffOn) (subset_univ _) w N factor projected
    have scaleCost:(2:ℝ)^N*(((2:ℝ)^N)^k.val)*(fee k.val).2=
        ((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|:=by
      rw [abs_of_nonneg orig.1,pow_succ]
      ring
    rw [←scaleCost]
    exact price
  have posFee:0≤physicalDensityPolynomialFee p N fee:=by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg fun k _=>by positivity
  have poly:WeightedJetBound N w K rho (physicalDensityPolynomialFee p N fee):=by
    refine ⟨posFee,?_⟩
    intro l hl u hu
    rw [eqn,iteratedFDeriv_fun_sum_apply (fun k _=>(smoothTerm k).contDiffAt.of_le (by simp))]
    calc
      _ ≤ (w:ℝ)^l*∑k:Fin (p+1),‖iteratedFDeriv ℝ l (term k) u‖:=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)
      _ = ∑k:Fin (p+1),(w:ℝ)^l*‖iteratedFDeriv ℝ l (term k) u‖:=by rw [Finset.mul_sum]
      _ ≤ _:=Finset.sum_le_sum fun k _=>(paid k).2 l hl u hu
  have valRange (x:ℝ×Model) (hx:x∈K):rho x∈Icc (1/2:ℝ) (physicalDensityPolynomialFee p N fee):=by
    refine ⟨floor x.1 hx.1 ⟨x.2,hx.2⟩,?_⟩
    exact (le_abs_self _).trans (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] using poly.2 0 (Nat.zero_le _) x hx)
  let cap:=paid_half_density_sqrt N (physicalDensityPolynomialFee p N fee)
  have op:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=fun x hx=>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have gt(x:ℝ×Model)(hx:x∈K):0<rho x:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (valRange x hx).1
  refine ⟨regRho,fun x hx=>(Real.contDiffAt_sqrt (gt x hx).ne').comp x regRho.contDiffAt,poly,?_,?_⟩
  · change 0≤(N.factorial:ℝ)*cap.choose*(1+((N:ℝ)+1)*physicalDensityPolynomialFee p N fee)^N
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) cap.choose_spec.1.le) (pow_nonneg (by positivity) _)
  · intro k hk x hx
    exact weighted_spatial_operator_comp_price rho Real.sqrt isOpen_univ isOpen_Ioi
      regRho.contDiffOn op x (mem_univ x) hx (gt x hx) w N _ cap.choose poly
      (fun l hl=>cap.choose_spec.2 _ (valRange x hx) l hl) k hk

private theorem weighted_second_projection {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:X→Y×Z) (smooth:ContDiff ℝ ∞ f)
    (v:{s:ℝ//0<s}) (K:Set X) (N:ℕ) (fee:ℝ) (paid:WeightedJetBound N v K f fee) :
    WeightedJetBound N v K (fun x=>(f x).2) fee := by
  let P:=ContinuousLinearMap.snd ℝ Y Z
  have pn:‖P‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    rw [one_mul,Prod.norm_def]; change ‖x.2‖ ≤ _; exact le_max_right _ _)
  change WeightedJetBound N v K (⇑P ∘ f) fee
  simpa only [one_mul] using weighted_jet_linear_image P f isOpen_univ smooth.contDiffOn
    (subset_univ K) v N pn paid

/-- On either purchased band, the two original Gaussian position
coefficients carry one positive square root of the solved density. Joint
derivatives include the actual width coordinate and the moving center.
The scalar intensity stays attached to the same sheet and Haar law. -/
theorem ReachedGaussianPartition.paid_positive_position_coefficients
    (order p N J:ℕ) (orderFit:N+p≤J) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (w:{s:ℝ//0<s}) (fee:ℕ→ℝ×ℝ) (jointFee:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (flight:ℝ) (flightNN:0≤flight)
    (h:ℝ) (hpos:0<h) (hOne:h≤1)
    (length:(w:ℝ)=(1+flight)*h^(blockExponent stage/2-par.β-par.η)/128)
    (entry:h≤physicalSharedDensityEntry par flight site.atlas.radius fee J)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (source:∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀d∈Icc 0 (Real.sqrt (h^x)),∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(E₀.sharedTargets R order C k.val).intensities R E₀ k.val C i z
        ((G.labels z a).1) ((G.labels z a).2))
    (cost:(R i.val).packet.JointCoefficientPrice N w (E₀.equation R i).domain jointFee) :
    let P:=(R i.val).packet
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let O:=(E₀.equation R i).domain
    let Iset:=Icc 0 (Real.sqrt (h^x))
    let K:Set (Θ×(ℝ×Model)):=P.commonBody ×ˢ (Iset ×ˢ O)
    let unit:=E₀.unitPacket R order i a
    let strength:=fun q:ℝ×Model=>E₀.actualStrength R order p C i a q.1 q.2
    let rootFee:=physicalDensitySqrtFee p N fee
    (∀u∈Iset ×ˢ O,(1/2:ℝ)≤strength u ∧
      (Real.sqrt (strength u))^2=strength u ∧ ContDiffAt ℝ ∞ (Real.sqrt ∘ strength) u) ∧
    WeightedJetBound N w (Iset ×ˢ O) (Real.sqrt ∘ strength) rootFee ∧
    WeightedJetBound N w K (fun z=>
      Real.sqrt (strength z.2) • ((unit.raw z).realCoeff (0:Fin 1),(unit.raw z).imagCoeff (0:Fin 1)))
      (2^N*rootFee*jointFee) ∧
    ∀ u∈Iset ×ˢ O,∀ θ:P.commonBody,∀ m:M,
      let V:=((E₀.gaussian R order i).plan a).family u.1 u.2
      let α:=E₀.amplitude R i
      let pair:=(materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight
        (fun _=>max 0 (strength u))
      pair.realPosition θ m=Real.sqrt (strength u) • (α m • V.realPosition θ m) ∧
      pair.imagPosition θ m=Real.sqrt (strength u) • (α m • V.imagPosition θ m) := by
  classical
  intro P Θ O Iset K unit strength rootFee
  have floorAt (d:ℝ)(hd:d∈Iset)(z:O):(1/2:ℝ)≤strength (d,z.val):=by
    change _≤E₀.actualStrength R order p C i a d z.val
    rw [E₀.actualStrength_eq R order p C i a d z]
    exact floor d hd z
  have ratio:=((physicalSharedDensityEntry_spec par flight site.atlas.radius fee J
    flightNN site.atlas.radius_pos).2 h hpos entry).2
  have tail:1≤physicalSharedTailPrice J fee:=by
    simpa using
      (physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _))
  have fit(d:ℝ)(hd:d∈Iset):|d|≤(w:ℝ):=by
    rw [abs_of_nonneg hd.1]
    apply (div_le_one w.property).mp
    have step:=physical_band_density_ratio par flight flightNN h hpos hOne w length band hd.2
    have pos:0≤h^(par.β+par.η):=Real.rpow_nonneg hpos.le _
    nlinarith only [step,ratio,mul_nonneg (sub_nonneg.mpr tail) pos]
  obtain ⟨sr,germs,_,sqrtPaid⟩:=
    E₀.actualStrength_sqrt_jet R order p N J orderFit C i a w fee Iset fit source floorAt
  refine ⟨fun u hu=>⟨floorAt u.1 hu.1 ⟨u.2,hu.2⟩,
    Real.sq_sqrt ((by norm_num : (0:ℝ)≤1/2).trans (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)),germs u hu⟩,sqrtPaid,?_,?_⟩
  · let stage₀:=E₀.sharedTargets R order C 0
    let row:=stage₀.coefficient R E₀ order 0 C i a
    let G:=E₀.gaussian R order i
    let params:=fun u:Θ×(ℝ×Model)=>let m:=row.raw u
      (m.frequency,(m.damping,(m.chirp,(m.realCoeff (0:Fin 1),m.imagCoeff (0:Fin 1)))))
    have selected:=stage₀.coefficient_original_parameters R E₀ order 0 C i a
    have whole:=cost a (G.menu a).size row.raw (fun θ hθ z hz d=>
      selected.1 ⟨θ,hθ⟩ z (interior_subset (stage₀.thick R E₀ order 0 C i a (subset_closure hz))) d) (0:Fin 1)
    have paramsPaid:WeightedJetBound N w K params jointFee:=
      ⟨whole.1,fun k hk z hz=>whole.2 k hk z ⟨hz.1,hz.2.2⟩⟩
    have regular:ContDiff ℝ ∞ params:=row.smooth.frequency.prodMk
      (row.smooth.damping.prodMk (row.smooth.chirp.prodMk
        ((row.smooth.realCoeff (0:Fin 1)).prodMk (row.smooth.imagCoeff (0:Fin 1)))))
    have h₁:=weighted_second_projection params regular w K N jointFee paramsPaid
    have h₂:=weighted_second_projection _ regular.snd w K N jointFee h₁
    have h₃:=weighted_second_projection _ regular.snd.snd w K N jointFee h₂
    let proj:=ContinuousLinearMap.snd ℝ Θ (ℝ×Model)
    let V:Set (ℝ×Model):=strength ⁻¹' Ioi 0
    have openV:IsOpen V:=isOpen_Ioi.preimage sr.continuous
    have inside:Iset ×ˢ O⊆V:=fun u hu=>
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)
    have rootReg:ContDiffOn ℝ ∞ (Real.sqrt ∘ strength) V:=fun u hu=>
      ((Real.contDiffAt_sqrt (ne_of_gt hu)).comp u sr.contDiffAt).contDiffWithinAt
    have projNorm:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun u=>by rw [one_mul,Prod.norm_def]; change ‖u.2‖ ≤ _; exact le_max_right _ _)
    have rprice:=weighted_jet_precompose_contraction proj projNorm (Real.sqrt ∘ strength)
      openV rootReg inside (show MapsTo proj K (Iset ×ˢ O) from fun _ hz=>hz.2)
      w N sqrtPaid
    have complexPair:=weighted_jet_scalar_product ((Real.sqrt ∘ strength) ∘ proj)
      (fun z=>(params z).2.2.2) (openV.preimage proj.continuous)
      (rootReg.comp proj.contDiff.contDiffOn (fun _ hz=>hz))
      regular.snd.snd.snd.contDiffOn (fun _ hz=>inside hz.2) w N rprice h₃
    have same:row.raw=unit.raw:=rfl
    rw [←same]
    exact complexPair
  · intro u hu θ m V α pair
    have nn:0≤strength u:=(by norm_num : (0:ℝ)≤1/2).trans (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)
    dsimp only [pair]
    rw [max_eq_right nn]
    exact ⟨rfl,rfl⟩

/-- All factors from the unnormalised Haar product, signed scalar
density, Gaussian parameter derivatives, and offset integration. -/
def physicalGroundTaylorFee (mass density joint rate value ν:ℝ) (positive:0<rate)
    (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) : ℝ :=
  let N:=J+(q+1)
  let B:=max 1 (mass*density)*((N.factorial:ℝ)*
    groundParameterPrice rate value positive ν posν test slot N (q+1)*(max 1 joint)^N)
  ((1+mass)*B*materialTaylorOffsetFactor ν rate q)*
    ∫y:Model,Real.exp (-(rate/16)*‖y‖^2)

private theorem physicalGroundTaylorFee_nonneg (mass density joint rate value ν:ℝ) (m:1≤mass)
    (positive:0<rate) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) :
    0≤physicalGroundTaylorFee mass density joint rate value ν positive posν test slot J q := by
  have p:0≤groundParameterPrice rate value positive ν posν test slot (J+(q+1)) (q+1):=
    (ground_parameter_slot_prices rate value positive ν posν test slot _ _).choose_spec.1.le
  have fc:0≤materialTaylorOffsetFactor ν rate q:=by dsimp [materialTaylorOffsetFactor]; positivity
  have it:0≤∫y:Model,Real.exp (-(rate/16)*‖y‖^2):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  dsimp only [physicalGroundTaylorFee]
  positivity

/-- The actual masked position at either physical bandwidth has one
bound per slot. Their constants use the early Gaussian floor and sheet
prices; their width factors distinguish each amplitude derivative. -/
theorem ReachedGaussianTarget.paid_masked_position (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u₀ u₁:Model) (J q:ℕ) (v w:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (mass density joint maskFee:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=ball c (width/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let ν:=2*P.β/x
    let cost:=fun s:Fin 4=>physicalGroundTaylorFee mass density joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u₀ u₁ s) J (q+4-maskedMomentDegree s)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) v K joint) →
    (∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
    let d:=Real.sqrt (h₀^x)
    let field:=finiteWidthMaskedSlot G a row α u₀ u₁ d (h₀^P.β)-
      truncatedMaskedSlot G a row α u₀ u₁ (q+4) d
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field
      (∑s:Fin 4,d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
        (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree s+1)*cost s))) := by
  intro G packet row c width O α ν cost hMass hDensity densityPrice gaussian weights h₀ hh bandAdmitted d field
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have smoothα:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  apply fixed_width_masked_slot_price G a row α smoothα u₀ u₁ d (h₀^P.β) dd J q w v O O
    isOpen_ball Subset.rfl maskFee cost weights
  intro s k diff
  have degrees: J+(k+1)≤J+(q+5):=by dsimp only [k]; omega
  have density₁:WeightedJetBound (J+(k+1)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density :=
    ⟨densityPrice.1,fun t ht=>densityPrice.2 t (ht.trans degrees)⟩
  have gauss₁:∀K⊆packet.window,packet.JointCoefficientPrice (J+(k+1)) v K joint:=by
    intro K inside label count coefficient same l
    have paid:=gaussian K inside label count coefficient same l
    exact ⟨paid.1,fun t ht=>paid.2 t (ht.trans degrees)⟩
  obtain ⟨regular,bound⟩:=H₁.paid_integrated_source_from_center R E₀ order j C i a cut P band rate value positive
    early test (maskedMomentSlot u₀ u₁ s) J k v one mass density joint mpos hMass hDensity
    density₁ gauss₁ h₀ hh bandAdmitted
  have cpos:0≤cost s:=physicalGroundTaylorFee_nonneg _ _ _ _ _ _ mpos positive _ _ _ _ _
  refine ⟨regular,mul_nonneg (pow_nonneg (div_nonneg dd.le v.property.le) _) cpos,?_⟩
  intro l enough z hz
  have hdiff : integratedSlotError G a row (maskedMomentSlot u₀ u₁ s) k d (h₀ ^ P.β) =
      fun z => (∫ y : Model, movingCutAngularSlot G a row (maskedMomentSlot u₀ u₁ s) d (h₀ ^ P.β) z y) -
        ∑ l ∈ Finset.range (k + 1), d ^ l * ((l.factorial : ℝ)⁻¹ *
          ∫ y : Model, iteratedDeriv l (movingAngularSlot G a row (maskedMomentSlot u₀ u₁ s) z y) 0) := rfl
  simpa only [cost,physicalGroundTaylorFee,diff,hdiff,k,d,ν,G,row,mul_assoc] using bound z hz l enough

/-- Both physical bands carry the originally purchased normalized
amplitude, including its two differential terms. All four mask prices
are supplied by the same elected bumps on the original observation set. -/
theorem ReachedGaussianTarget.paid_physical_position (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u₀ u₁:Model) (J q:ℕ) (v w:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (within:(v:ℝ)≤w) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=ball c (width/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let maskFee:=(max 1 (max ‖u₀‖ ‖u₁‖))^2*(2^J*ampFee*ampFee)
    let ν:=2*P.β/x
    let cost:=fun s:Fin 4=>physicalGroundTaylorFee mass density joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u₀ u₁ s) J (q+4-maskedMomentDegree s)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) v K joint) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
    let d:=Real.sqrt (h₀^x)
    let field:=finiteWidthMaskedSlot G a row α u₀ u₁ d (h₀^P.β)-
      truncatedMaskedSlot G a row α u₀ u₁ (q+4) d
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field
      (∑s:Fin 4,d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
        (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree s+1)*cost s))) := by
  intro G packet row c width O α ampFee maskFee ν cost lawMass sheetMass weight raw
  have fits:O⊆(E₀.equation R i).domain:=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le))).trans
      ((E₀.buffer i.val).2.trans inter_subset_left)
  have mask:=E₀.selected_mask_prices R i w v bumps within siteSmall u₀ u₁ J
  exact H₁.paid_masked_position R E₀ order j C i a cut P band rate value positive early
    test u₀ u₁ J q v w one mass density joint maskFee mpos lawMass sheetMass weight raw
    (fun s=>⟨(mask s).1,fun l hl z hz=>(mask s).2 l hl z (fits hz)⟩)

/-- Price of one density degree against the four physical Hermitian terms.
Only the dimension, directions, selected Gaussian prices and finite orders
enter this number. The observation length is paid separately. -/
def physicalPaddedTaylorPrice (J q:ℕ) (u v:Model) (test:Fin n)
    (maskFee mass density joint rate value ν:ℝ) (hr:0<rate) (hν:0<ν) : ℝ :=
  (1+mass*density)*∑s:Fin 4,2^J*maskFee*
    physicalGroundTaylorFee mass 0 joint rate value ν hr hν test
      (maskedMomentSlot u v s) J (q+4-maskedMomentDegree s)

private theorem physical_padded_slot_factor (p j:ℕ) (hj:j≤p) (s:Fin 4)
    (w d M B:ℝ) (hw:0<w) (wOne:w≤1) (hd:0≤d) (mass:0≤M) (price:0≤B) :
    let q:=p-j
    let deg:=maskedMomentDegree s
    let cut:=maskedCutDerivativeCount s
    d^j*d^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)*max 1 (M*(B/w^j))≤
      (d/w)^(p+5)*(1+M*B) := by
  intro q deg cut
  have ratNN:0≤d/w:=div_nonneg hd hw.le
  have comparison:d≤d/w:=(le_div_iff₀ hw).2 (mul_le_of_le_one_right hd wOne)
  have wPow:0<w^j:=pow_pos hw _
  have wt:w^j*max 1 (M*(B/w^j))≤1+M*B:=by
    rw [mul_max_of_nonneg _ _ wPow.le,mul_one]
    apply max_le
    · exact (pow_le_one₀ hw.le wOne).trans (le_add_of_nonneg_right (mul_nonneg mass price))
    · rw [show w^j*(M*(B/w^j))=M*B by field_simp [wPow.ne']]
      linarith
  have factor:d^j=(d/w)^j*w^j:=by rw [div_pow,div_mul_cancel₀ _ wPow.ne']
  have cutPaid:cut≤deg:=by fin_cases s <;> decide
  have maxDegree:deg≤4:=by fin_cases s <;> decide
  have exponents:j+(deg-cut)+cut+(q+4-deg+1)=p+5:=by dsimp only [q]; omega
  have joint:(d/w)^j*(d/w)^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)=(d/w)^(p+5):=by
    rw [←pow_add,←pow_add,←pow_add,exponents]
  calc
    d^j*d^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)*max 1 (M*(B/w^j))=
        (d/w)^j*d^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)*(w^j*max 1 (M*(B/w^j))):=by
      rw [factor]
      ring
    _≤((d/w)^j*(d/w)^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1))*(1+M*B):=by
      apply mul_le_mul _ wt
        (mul_nonneg (pow_nonneg hw.le _) (zero_le_one.trans (le_max_left _ _))) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ratNN _)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ratNN _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd comparison _) (pow_nonneg ratNN _)
    _=_:=by rw [joint]

/-- Compare the actual integrated position of density degree `j` with
its Taylor polynomial through degree `p-j+4`. After multiplication by
the physical width to degree `j`, the normalized density price pays every
joint space derivative. The resulting power is exactly `p+5`. -/
theorem ReachedGaussianTarget.padded_physical_position (order p j:ℕ) (hj:j≤p) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u v:Model) (J:ℕ) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let O:=(E₀.equation R i).domain
    let V:=ball c (E₀.width i.val/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^J*amp*amp)
    let q:=p-j
    let ν:=2*P.β/x
    let cost:=physicalPaddedTaylorPrice J q u v test mask mass density joint rate value ν positive
      (physical_band_radius P band).1
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) w O
      (fun z=>(w:ℝ)^j • H₁.densityRead R E₀ order j C i a z) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) w K joint) →
    ∀h:ℝ,0<h→E₀.admitsBand R order P x h i a→
    let d:=Real.sqrt (h^x)
    let f:=finiteWidthMaskedSlot G a row α u v d (h^P.β)-truncatedMaskedSlot G a row α u v (q+4) d
    ContDiffOn ℝ J (fun z=>d^j • f z) V ∧
      WeightedJetBound J w V (fun z=>d^j • f z) ((d/(w:ℝ))^(p+5)*cost) := by
  intro G packet row c O V α amp mask q ν cost lawMass sheetMass normalized gaussian h hh admitted d f
  let scale:=(w:ℝ)^j
  have unscaled:=unscale_material_source (E₀.equation R i).openDomain _
    (H₁.densityRead_spec R E₀ order j C i a).1.contDiffOn w j density normalized
  have localPrice:WeightedJetBound (J+(q+5)) w (closedBall c (E₀.width i.val))
      (H₁.densityRead R E₀ order j C i a) (density/scale):=
    ⟨unscaled.1,fun m hm z hz=>unscaled.2 m hm z ((E₀.buffer i.val).2 hz).1⟩
  obtain ⟨regular,paid⟩:=H₁.paid_physical_position R E₀ order j C i a cut P band rate value positive
    early test u v J q w w one le_rfl bumps siteSmall mass (density/scale) joint mpos
    lawMass sheetMass localPrice gaussian h hh admitted
  let part:=fun s:Fin 4=>physicalGroundTaylorFee mass 0 joint rate value ν positive
    (physical_band_radius P band).1 test (maskedMomentSlot u v s) J (q+4-maskedMomentDegree s)
  have pn (s:Fin 4):0≤part s:=physicalGroundTaylorFee_nonneg _ _ _ _ _ _ mpos positive _ _ _ _ _
  have compare (s:Fin 4):physicalGroundTaylorFee mass (density/scale) joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u v s) J (q+4-maskedMomentDegree s)=
      max 1 (mass*(density/scale))*part s:=by
    simp only [part,physicalGroundTaylorFee,mul_zero,max_eq_left zero_le_one]
    ring
  have hd:0≤d:=Real.sqrt_nonneg _
  have maskNN:0≤mask:=by
    dsimp only [mask]
    have t:0≤(2:ℝ)^J*amp*amp:=by rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
    positivity
  have factor (s:Fin 4):=
    physical_padded_slot_factor p j hj s (w:ℝ) d mass density w.property one hd
      (zero_le_one.trans mpos) normalized.1
  let K:=fun s:Fin 4=>2^J*mask*part s
  have Knn (s:Fin 4):0≤K s:=mul_nonneg (mul_nonneg (by positivity) maskNN) (pn s)
  have targetNN:0≤(d/(w:ℝ))^(p+5)*cost:=by
    change 0≤(d/(w:ℝ))^(p+5)*((1+mass*density)*∑s:Fin 4,K s)
    have product:=mul_nonneg (zero_le_one.trans mpos) normalized.1
    exact mul_nonneg (pow_nonneg (div_nonneg hd w.property.le) _)
      (mul_nonneg (by linarith only [product]) (Finset.sum_nonneg (fun s _=>Knn s)))
  refine ⟨regular.const_smul _,targetNN,?_⟩
  intro l hl z hz
  rw [iteratedFDeriv_const_smul_apply' ((regular.contDiffAt (isOpen_ball.mem_nhds hz)).of_le
      (by exact_mod_cast hl)),norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd _),mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (paid.2 l hl z hz) (pow_nonneg hd _)).trans
  rw [Finset.mul_sum]
  change _≤(d/(w:ℝ))^(p+5)*((1+mass*density)*∑s:Fin 4,K s)
  rw [show (d/(w:ℝ))^(p+5)*((1+mass*density)*∑s:Fin 4,K s) =
      ∑s:Fin 4, ((d/(w:ℝ))^(p+5)*(1+mass*density))*K s by
    rw [←mul_assoc, Finset.mul_sum]]
  apply Finset.sum_le_sum
  intro s _
  dsimp only
  rw [compare s]
  calc
    _ = (d^j*d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
      (d/(w:ℝ))^(q+4-maskedMomentDegree s+1)*max 1 (mass*(density/scale)))*K s:=by
        dsimp only [K,d,mask]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (factor s) (Knn s)

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
