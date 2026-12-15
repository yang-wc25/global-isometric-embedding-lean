import CriticalEmbedding.Feedback.EmptyPrimaryPalette

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedNormalHistory
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Weight" => MixedPhysicalWeight Key n M

theorem funded_change_component {f g : X → ℝ} {z : X} {k : ℕ} {δ C : ℝ}
    {O : Set X} (op : IsOpen O) (hit : z ∈ O) (eq : EqOn g f O)
    (jet : Nonempty (QuarticComponentJet f z k δ C)) :
    Nonempty (QuarticComponentJet g z k δ C) := by
  obtain ⟨j⟩ := jet
  let W := j.window ∩ O
  have openW : IsOpen W := j.isOpen.inter op
  have memW : z ∈ W := ⟨j.mem,hit⟩
  have same : EqOn g f W := fun _ hy ↦ eq hy.2
  refine ⟨⟨W,openW,memW,?_,?_⟩⟩
  · exact (j.reg.mono (show W ⊆ j.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy ↦ same hy) memW
  rw [same.iteratedFDerivWithin (𝕜:=ℝ) k memW]
  exact j.restrict_bound openW memW

private theorem funded_demand_strain (site : Site) {c : ℕ} (means : Fin c → QuarticMeanField n M)
    (a : idx) {O : Set X} (op : IsOpen O) (read : Fin c → X → X → X → ℝ)
    (seen : ∀ t, NormalMeanReading site.G (site.chart a) site.slope (means t) O (read t))
    (u v : X) {y : X} (hy : y ∈ O) :
    quarticPacketComponent (site.chart a) u v
      (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) y =
      ∑ t,read t u v y := by
  have smoothG : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have maximal := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have terms (t : Fin c) (_ : t ∈ (Finset.univ : Finset (Fin c))) :=
    (seen t).eq_strain smoothG maximal site.slope_ne op y hy u v
  have total := (finite_normal_mean_strain Finset.univ means site.G site.slope).2
    ((site.chart a).symm y) (inverseChartTangent (site.chart a) y u) (inverseChartTangent (site.chart a) y v)
  exact total.trans (Finset.sum_congr rfl terms)

variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
  (r m : ℕ) (rates inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)

local notation "G₀" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
local notation "E₀" => ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))

/-- One finite list of normal fields carrying all three prices. The
strain comparison uses the actual demand in every observer. -/
structure FundedDemandMeanData where
  count : ℕ
  summands : Fin count → QuarticMeanField n M
  movement : ∀ a z, z ∈ site.obs a →
    (Real.sqrt site.amplitude)^2 *
      meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((site.chart a).symm : X → M))
        z G₀ site.δ ≤ (cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ))
  reading : ∀ a z, z ∈ site.obs a → ∃ (O : Set X) (read : Fin count → X → X → X → ℝ),
    IsOpen O ∧ z ∈ O ∧ ∀ t, NormalMeanReading site.G (site.chart a) site.slope (summands t) O (read t)
  strainError : ∀ a z, z ∈ site.obs a → ∀ k ≤ G₀, ∀ u v : X,
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart a) u v site.demand.val y -
      quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ summands).field) y) z k site.δ (E₀*(‖u‖*‖v‖)))
  jets : MaterialGridMeanJets (q:=q) j dual basis site phase wave r m rates cost 0 summands

local notation "Paid" => FundedDemandMeanData (q:=q) j dual basis site phase wave r m rates cost
local notation "live" => site.withMaterialPhases phase wave
local notation "Data" => MaterialGridMeanData (q:=q) j dual basis site phase wave r m rates cost

private theorem funded_demand_error :
    (Real.sqrt site.amplitude)^2 * E₀ = (cost.meanError 0:ℝ)*site.amplitude^(2+1/8:ℝ) := by
  rw [Real.sq_sqrt site.positive.le,show (2+1/8:ℝ) = 1+9/8 by norm_num,
    Real.rpow_add site.positive,Real.rpow_one]
  ring

/-- Use the actual placement as the quadratic solve, preserving its field
definitionally for the subsequent Gram calculation. -/
def fundedPlacedSecond (U : Weight) (zero : U.weight.mean = 0) (empty : U.weight.count = 0)
    (placed : Paid) : Data U U U 0 := by
  refine { count := placed.count, summands := placed.summands,
            value := fun a z ↦ meanObservationPrice
              ((finiteNormalMean Finset.univ placed.summands).field ∘ ((site.chart a).symm : X → M)) z G₀ site.δ,
            error := fun _ _ _ ↦ E₀, movement := fun _ _ _ ↦ le_rfl, remaining := ?_,
            paidPosition := ?_, paidError := ?_, jets := placed.jets }
  · intro a z hz k hk u v
    obtain ⟨O,read,op,hit,seen⟩ := placed.reading a z hz
    let f := quarticPacketComponent (site.chart a) u v site.demand.val
    refine ⟨O,read,f,0,E₀*(‖u‖*‖v‖),op,hit,fun t _ ↦ seen t,(zero_add _).le,?_,?_⟩
    · have eq : (fun y ↦ (mixedChartLift live U U U 0).formalMean a ((live).chart a) u v y - f y) =
          (0 : X → ℝ) := by
        funext y
        exact sub_eq_zero.mpr (funded_empty_quadratic_read live U empty zero a u v y)
      rw [eq]
      refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
      simp only [iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero,le_refl]
    refine funded_change_component op hit ?_ (placed.strainError a z hz k hk u v)
    intro y hy
    exact congrArg (fun t : ℝ ↦ f y - t) (funded_demand_strain site placed.summands a op read seen u v hy).symm
  · intro a z hz
    change (Real.sqrt site.amplitude)^2 * _ ≤
      (cost.meanMovement 0:ℝ)*(site.amplitude^((((1:ℕ):ℝ)+1)/2-1/40)*
        site.δ^(-3*((1:ℕ):ℝ)/2:ℝ))
    rw [Nat.cast_one,show ((1:ℝ)+1)/2 = 1 by norm_num,mul_one]
    exact placed.movement a z hz
  exact fun _ _ _ _ _ ↦ (funded_demand_error site cost).le


private theorem funded_normal_slots {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa (Key →₀ ℤ)) (kb : LiftedWeightCarriers pb (Key →₀ ℤ))
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients ka kb e z u v) =
      ∑ i, ∑ j,
        let x := realVelocityCoefficients pa e z u i
        let y := realVelocityCoefficients pb e z v j
        (if ka.slotLabel i = kb.slotLabel j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
        (if ka.slotLabel i+kb.slotLabel j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0) := by
  classical
  rw [physicalGramCoefficients_mean]
  simp [Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity] <;>
    congr! 24 <;> first | exact Subsingleton.elim _ _ | rfl

/-- The sole surviving zero-frequency term at order four is the
negative Gram of the actual quadratic mean. Its cross terms vanish
regardless of the cubic field. -/
theorem funded_fourth_of_normal (U V Z : Weight)
    (empty : U.weight.count = 0) (zero : U.weight.mean = 0)
    (empty₂ : V.weight.count = 0) (a : idx) (y u v : X) (hy : y ∈ (site.chart a).target) :
    chartBilinCoefficient (site.chart a) (mixedFourthZeroTensor live U V Z).val u v y =
      -inner ℝ (fderiv ℝ (V.weight.mean ∘ ((site.chart a).symm : X → M)) y u)
        (fderiv ℝ (V.weight.mean ∘ ((site.chart a).symm : X → M)) y v) := by
  refine (mixed_fourth_zero_tensor_mean site phase wave U V Z a y u v hy).trans ?_
  let e := site.chart a
  let k := fun A : Weight ↦ A.carriers ((live).phase a) ((live).wavelength a)
  let g := fun A B : Weight ↦ A.observedGram B ((live).phase a) ((live).wavelength a) e y u v
  have cross : g Z U = 0 :=
    (physicalGram_zero_transpose (k Z) (k U) e y u v).trans
      (funded_vanishing_gram live U Z empty zero a y v u)
  have rev : g U Z = 0 := funded_vanishing_gram live U Z empty zero a y u v
  change -(g U Z + g Z U + g V V) = _
  rw [cross,rev,zero_add,zero_add]
  let tab := WeightCarrierTable.integer V.weight V.label ((live).phase a) ((live).wavelength a)
  have maximal : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have real (w : X) : (realVelocityCoefficients tab e y w none).1 =
      fderiv ℝ (V.weight.mean ∘ (e.symm : X → M)) y w := by
    rw [← fullIntegerVelocityOperators_apply tab e y w none]
    simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
      inv_one,Complex.one_re,Complex.one_im,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      one_smul,zero_smul,neg_zero,sub_zero]
    exact (fderiv_chart_repr_apply V.weight.mean e maximal hy
      (V.weight.meanSmooth.contMDiffAt.mdifferentiableAt (by simp)) w).symm
  letI : IsEmpty (Fin V.weight.count) :=
    ⟨fun i ↦ Nat.not_lt_zero i.val (i.isLt.trans_eq empty₂)⟩
  have label : (k V).slotLabel none = 0 := rfl
  change -formalTrigMean (physicalGramCoefficients (k V) (k V) e y u v) = _
  rw [funded_normal_slots]
  simp only [Fintype.sum_option,Finset.univ_eq_empty,Finset.sum_empty,add_zero,zero_add,label,if_pos rfl]
  let x := realVelocityCoefficients tab e y u none
  let w := realVelocityCoefficients tab e y v none
  change -((inner ℝ x.1 w.1 + inner ℝ x.2 w.2)/2 + (inner ℝ x.1 w.1 - inner ℝ x.2 w.2)/2) = _
  dsimp only [x,w]
  rw [real u,real v]
  ring

local notation "G₄" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
local notation "E₄" => ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))

/-- The remaining comparison is on the one concrete field already
placed for the demand. There are no carrier or grid parameters. -/
structure FundedFourthPlacement (B : M → Y) where
  count : ℕ
  means : Fin count → QuarticMeanField n M
  movement : ∀ a z, z ∈ site.obs a →
    meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ ((site.chart a).symm : X → M))
      z G₄ site.δ ≤ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
  reading : ∀ a z, z ∈ site.obs a → ∃ (O : Set X) (read : Fin count → X → X → X → ℝ),
    IsOpen O ∧ z ∈ O ∧ ∀ t, NormalMeanReading site.G (site.chart a) site.slope (means t) O (read t)
  strainError : ∀ a z, z ∈ site.obs a → ∀ k ≤ G₄, ∀ u v : X,
    Nonempty (QuarticComponentJet (fun y ↦
      -inner ℝ (fderiv ℝ (B ∘ ((site.chart a).symm : X → M)) y u)
        (fderiv ℝ (B ∘ ((site.chart a).symm : X → M)) y v) -
      quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y) z k site.δ (E₄*(‖u‖*‖v‖)))

/-- At small gradient cost the entire quartic comparison can be paid
without another solve. The cost uses the derivative of the sum. -/
def fundedFourthSmall (B : QuarticMeanField n M)
    (small : ∀ a z, z ∈ site.obs a → ∃ c : ℝ, 0 ≤ c ∧ (2:ℝ)^G₄*c*c ≤ E₄ ∧
      ∀ k ≤ G₄, site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖ ≤ c) :
    FundedFourthPlacement site r m cost B.field := by
  let means : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
  have field : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by simp [finiteNormalMean]
  refine {
    count := 0
    means := means
    movement := ?_
    reading := fun _ _ _ ↦ ⟨univ,fun i ↦ Fin.elim0 i,isOpen_univ,mem_univ _,fun i ↦ Fin.elim0 i⟩
    strainError := ?_ }
  · intro a z hz
    rw [field]
    have vanish (k : ℕ) : ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : X →L[ℝ] Y)) z‖ = 0 := by
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    have free : meanObservationPrice (fun _ : X ↦ (0:Y)) z G₄ site.δ = 0 := by
      simp [meanObservationPrice,vanish]
    simp only [Function.comp_def,Pi.zero_apply,free]
    exact mul_nonneg (mul_nonneg (cost.meanMovement 2).2 (Real.rpow_nonneg site.positive.le _))
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  intro a z hz k hk u v
  obtain ⟨c,hc,fee,est⟩ := small a z hz
  let e := site.chart a
  let f := B.field ∘ (e.symm : X → M)
  let δ : {t : ℝ // 0 < t} := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have op := e.open_target
  have seen := singleton_subset_iff.mpr hit
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have reg : ContDiffOn ℝ ∞ f e.target :=
    (B.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have paid : ForcingJet G₄ δ e.target {z} (fderiv ℝ f) c := by
    apply ForcingJet.derivative op reg hc
    intro t ht y hy
    rw [mem_singleton_iff.mp hy]
    exact est t ht
  have view (w : X) : ForcingJet G₄ δ e.target {z} (fun y ↦ fderiv ℝ f y w) (c*‖w‖) := by
    let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y w
    have bound : ‖ev‖ ≤ ‖w‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun t ↦ (t.le_opNorm w).trans_eq (mul_comm _ _))
    exact (ForcingJet.linear op seen ev paid).increase
      ((mul_le_mul_of_nonneg_right bound hc).trans_eq (mul_comm _ _))
  let pair : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have short : ‖pair‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y ↦ norm_inner_le_norm x y)
  have gram := ForcingJet.neg op seen (ForcingJet.bilinear op seen pair short (view u) (view v))
  have compare : (2:ℝ)^G₄*(c*‖u‖)*(c*‖v‖) ≤ E₄*(‖u‖*‖v‖) :=
    (show (2:ℝ)^G₄*(c*‖u‖)*(c*‖v‖) = (2:ℝ)^G₄*c*c*(‖u‖*‖v‖) by ring).le.trans
      (mul_le_mul_of_nonneg_right fee (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  refine funded_change_component (f:=fun y ↦ -inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v)) op hit ?_ ?_
  · intro y hy
    have vanish := funded_demand_strain site means a op (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i) u v hy
    change -inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v) -
      quarticPacketComponent (site.chart a) u v
        (linearStrain site.slope site.G (finiteNormalMean Finset.univ means).field) y =
      -inner ℝ (fderiv ℝ f y u) (fderiv ℝ f y v)
    rw [vanish,Finset.univ_eq_empty,Finset.sum_empty,sub_zero] <;> rfl
  refine ⟨⟨_,op,hit,(gram.smooth _ hit).of_le (by simp),?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op hit]
  exact (gram.budget.2.2 k hk z (mem_singleton _)).trans compare

#print axioms fundedFourthSmall

local notation "gridRates" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i))
local notation "gridDepth" => nativeGridFeedbackDepth n r
local notation "gridCost" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "gridWindow" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "gridP" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas gridWindow r m gridRates cost
local notation "gridBuf" => (fun i : Fin 3 ↦ (gridRates i).buffered)
local notation "gridCap" => prepaidGridCap (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m gridDepth gridBuf gridCost
local notation "gridBook" => prepaidGridBook (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
  j dual basis m gridDepth gridBuf gridCost (nativeGridCountRate idx n)
local notation "gridFees" => prepaidGridRates (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
  j dual basis r m gridDepth gridBuf gridCost (nativeGridCountRate idx n) gridP
local notation "gridVel" => (fun (W : Weight) (i old : Fin 3) ↦
  ∀ y : ℝ, (y = blockExponent r ∨ y = blockExponent r+2*(gridP).β) →
  ∀ a z, z ∈ (live).obs a →
  let w : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (live).observedVelocityWindow W a (quarticFeedbackSourceOrder m gridDepth i)
    w ((gridBook).2 old) ((gridP).β+(gridP).η) old.val z)

/-- Build all three actual stages. The first and last finite lists may
be nonempty. The quadratic mean uses its original fee at both later grades. -/
theorem funded_normal_history (K fee : ℝ≥0)
    (o : idx → X) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(gridP).β → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(gridP).β) (cap : site.amplitude ≤ gridCap)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (placed : FundedDemandMeanData (q:=q) j dual basis site phase wave r m gridRates cost)
    (last : FundedFourthPlacement site r m cost (finiteNormalMean Finset.univ placed.summands).field) :
    ∃ history : SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box
      (fundedEmptyPrimary live m K fee).selected (fundedEmptyCover live m K fee),
      (history.second.output j dual basis).weight.count = 0 ∧
      (history.second.output j dual basis).weight.mean = (finiteNormalMean Finset.univ placed.summands).field ∧
      (history.third.output j dual basis).weight.count = 0 ∧
      (history.third.output j dual basis).weight.mean = 0 ∧
      (history.fourth.output j dual basis).weight.count = 0 ∧
      (history.fourth.output j dual basis).weight.mean = (finiteNormalMean Finset.univ last.means).field := by
  let U := (fundedEmptyPrimary live m K fee).selected
  let cover := fundedEmptyCover live m K fee
  have ec : U.weight.count = 0 := rfl
  have ez : U.weight.mean = 0 := rfl
  have many : cover.countRate ≤ cost.primaryCount.coefficient := by
    change (0:ℝ≥0) ≤ _
    exact bot_le
  have loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((gridP).β+(gridP).η) :=
    mul_nonneg cost.primaryCount.loss.2 (add_nonneg (gridP).beta_pos.le (gridP).eta_pos.le)
  have build (V Z : Weight) (i : Fin 3)
      (meanData : MaterialGridMeanData (q:=q) j dual basis site phase wave r m gridRates cost U V Z i)
      (priorV : 1 ≤ i.val → (live).uses V ((live).forcing U U U 0))
      (priorZ : 2 ≤ i.val → (live).uses Z ((live).forcing U V U 1))
      (second : 1 ≤ i.val → gridVel V i 1) (third : 2 ≤ i.val → gridVel Z i 2) :
      ∃ s : MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ)))) (q:=q)
        j dual basis live (gridBuf i) (gridFees i) (quarticFeedbackBase m gridDepth i)
        gridDepth U V Z i cover,
        MaterialGridReturn j dual basis site phase wave r m gridRates cost box U cover s ∧
        (s.output j dual basis).weight.count = 0 ∧ (s.output j dual basis).weight.mean =
          (finiteNormalMean Finset.univ meanData.summands).field := by
    obtain ⟨s,same,stored,selected⟩ := exists_selected_material_grid_stage_with_exponent
      j dual basis site phase wave r m gridRates cost o b box stencil U cover V Z i meanData
      (fun _ _ ↦ 0) (fun c l ↦ (funded_empty_palette live U cover ec c.val.1
        (nativeGridPaletteWindow live o b c.val.1 c.val.2) l.property).elim)
      priorV priorZ small fits width cap loss carry
      (fun _ _ a z hz ↦ funded_empty_velocity live U ez ec a z hz (quarticFeedbackSourceOrder m gridDepth i)
        _ ((gridBook).2 0) ((gridP).β+(gridP).η) 0) second third
    refine ⟨s,stored,?_,same⟩
    change s.count = 0
    by_contra nonzero
    let a : Fin s.count := ⟨0,Nat.pos_of_ne_zero nonzero⟩
    let c := s.cut a
    exact funded_empty_palette live U cover ec c.val.1
      (nativeGridPaletteWindow live o b c.val.1 c.val.2) (selected a).1
  let mean₂ := fundedPlacedSecond (q:=q) j dual basis site phase wave r m gridRates cost U ez ec placed
  obtain ⟨s,hs,es,ms⟩ := build U U 0 mean₂ (fun no ↦ by omega) (fun no ↦ by omega)
    (fun no ↦ by omega) (fun no ↦ by omega)
  let V := s.output j dual basis
  have measured : V.weight.mean = (finiteNormalMean Finset.univ placed.summands).field := ms
  have readB (k : Fin 3) (before : (0:Fin 3) < k) : gridVel V k 1 :=
    MaterialGridReturn.observed j dual basis site phase wave r m gridRates cost box U cover
      (0:Fin 2) k s hs width cap before (fun no ↦ by change 1 ≤ (0:ℕ) at no; omega) many loss
  let mean₃ := selectedQuadratic_cubicMeanData (q:=q) j dual basis site phase wave r m gridRates cost
    U V U cover ez (fun a ↦ (Nat.not_lt_zero a.val (a.isLt.trans_eq es)).elim)
  obtain ⟨t,ht,et,mt⟩ := build V U 1 mean₃ (fun _ ↦ s.uses_source j dual basis) (fun no ↦ by omega)
    (fun _ ↦ readB 1 (by decide)) (fun no ↦ by omega)
  let Z := t.output j dual basis
  have zt : Z.weight.mean = 0 := mt.trans (by
    change (∑ t, (mean₃.summands t).field) = 0
    have empty : mean₃.count = 0 := rfl
    exact Finset.sum_eq_zero (fun i _ ↦ (Nat.not_lt_zero i.val (i.isLt.trans_eq empty)).elim))
  let H : CommonGridFourthNormalMeans cost site phase wave r m U V Z :=
    { count := last.count, means := last.means, movement := last.movement, reading := last.reading,
      strainError := by
        intro a z hz k hk u v
        have hit : z ∈ (site.chart a).target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
        refine funded_change_component (site.chart a).open_target hit ?_ (last.strainError a z hz k hk u v)
        intro y hy
        have eq := funded_fourth_of_normal site phase wave U V Z ec ez es a y u v hy
        rw [measured] at eq
        exact congrArg (fun d : ℝ ↦ d - quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ last.means).field) y) eq }
  let mean₄ := H.materialMean (q:=q) j dual basis inverse cost site phase wave r m U V Z
  obtain ⟨w,hw,ew,mw⟩ := build V Z 2 mean₄ (fun _ ↦ s.uses_source j dual basis)
    (fun _ ↦ t.uses_source j dual basis) (fun _ ↦ readB 2 (by decide))
    (fun _ _ _ a z hz ↦ funded_empty_velocity live Z zt et a z hz (quarticFeedbackSourceOrder m gridDepth 2)
      _ ((gridBook).2 2) ((gridP).β+(gridP).η) 2)
  exact ⟨⟨s,hs,t,ht,w,hw⟩,es,measured,et,zt,ew,mw⟩

#print axioms funded_fourth_of_normal
#print axioms funded_normal_history

/-- If no actual history exists, each already paid quadratic placement
encounters a specific large derivative of its sum on the original grid. -/
theorem funded_normal_jet_obstruction (K fee : ℝ≥0)
    (o : idx → X) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(gridP).β → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(gridP).β) (cap : site.amplitude ≤ gridCap)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (placed : FundedDemandMeanData (q:=q) j dual basis site phase wave r m gridRates cost)
    (missing : ¬ Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box
      (fundedEmptyPrimary live m K fee).selected (fundedEmptyCover live m K fee))) :
    let B := finiteNormalMean Finset.univ placed.summands
    ¬ Nonempty (FundedFourthPlacement site r m cost B.field) ∧
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₄,
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖
      E₄ < (2:ℝ)^G₄*c*c := by
  intro B
  have noFourth : ¬ Nonempty (FundedFourthPlacement site r m cost B.field) := by
    rintro ⟨last⟩
    obtain ⟨history,_⟩ := funded_normal_history (q:=q) j dual basis site phase wave r m inverse cost
      K fee o b box stencil small fits width cap carry placed last
    exact missing ⟨history⟩
  refine ⟨noFourth,?_⟩
  by_contra no
  apply noFourth
  refine ⟨fundedFourthSmall site r m cost B ?_⟩
  intro a z hz
  let price := fun k : ℕ ↦ site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖
  obtain ⟨k,hit,top⟩ := Finset.exists_max_image (Finset.range (G₄+1)) price
    ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hk : k ≤ G₄ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hit)
  refine ⟨price k,mul_nonneg (pow_nonneg (Real.rpow_nonneg site.positive.le _) _) (norm_nonneg _),
    le_of_not_gt (fun ex ↦ no ⟨a,z,hz,k,hk,ex⟩),?_⟩
  exact fun l hl ↦ top l (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hl))

#print axioms funded_normal_jet_obstruction

/-- Fixed reserve for the square of the quadratic mean. It depends
only on the raw mean coefficient and the public fourth grade. -/
def fundedFourthBudget (r m : ℕ) (cost : NativeGridSeedCosts) : Prop :=
  (2:ℝ)^(quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2) *
    ((cost.mean 0).coefficient:ℝ) * ((cost.mean 0).coefficient:ℝ) ≤ (cost.meanError 2:ℝ)

def fundedFourthReserve (r m : ℕ) (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  let A := ((cost.mean 0).coefficient:ℝ)
  let bill := (2:ℝ)^(quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)*A*A
  {cost with meanError := fun i ↦ if i = 2 then max (cost.meanError i) bill.toNNReal else cost.meanError i}

theorem fundedFourthReserve_paid (r m : ℕ) (cost : NativeGridSeedCosts) :
    fundedFourthBudget (n:=n) r m (fundedFourthReserve (n:=n) r m cost) := by
  let A := ((cost.mean 0).coefficient:ℝ)
  let bill := (2:ℝ)^(quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2)*A*A
  have high : bill.toNNReal ≤ (fundedFourthReserve (n:=n) r m cost).meanError 2 := le_max_right _ _
  exact (Real.le_coe_toNNReal bill).trans
    (show (bill.toNNReal:ℝ) ≤ ((fundedFourthReserve (n:=n) r m cost).meanError 2:ℝ) from high)

/-- Pay one high derivative directly from its receipt at the original
coarse window. The gain is the exact difference of the two exponents. -/
private theorem funded_high_mean {h b x τ t : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (A : ForcingSeedRate) (k : ℕ)
    (paid : Real.sqrt (h^b)^k * t ≤ A.value h (h^x) τ 1)
    (high : 1/16 + (A.loss:ℝ)*τ + 3*x/2 ≤ (x-b/2)*(k:ℝ)) :
    (h^x)^k * t ≤ (A.coefficient:ℝ)*h^(1/16:ℝ) := by
  let y := (x-b/2)*(k:ℝ)
  have scale : (h^x)^k = h^y * Real.sqrt (h^b)^k := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    dsimp only [y]
    ring
  have cost : h^y * A.value h (h^x) τ 1 ≤ (A.coefficient:ℝ)*h^(1/16:ℝ) := by
    unfold ForcingSeedRate.value
    rw [Nat.cast_one,← Real.rpow_mul hp.le,mul_assoc (A.coefficient:ℝ),
      mul_left_comm (h^y),← Real.rpow_add hp,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp small (by dsimp only [y]; linarith only [high]))
      A.coefficient.2
  rw [scale,mul_assoc]
  exact (mul_le_mul_of_nonneg_left paid (Real.rpow_nonneg hp.le y)).trans cost

/-- Explicit grade left to check for the fourth Gram. -/
def FundedLowMeanOrder (r : ℕ) (cost : NativeGridSeedCosts) (x τ : ℝ) (k : ℕ) : Prop :=
  (x-blockExponent r/2)*(k:ℝ) < 1/16 + ((cost.mean 0).loss:ℝ)*τ + 3*x/2

/-- Read the actual loss in the cubic seed at the tensor universe
of the current installation. -/
theorem funded_mean_loss :
    ((cost.mean 0).loss : ℝ)*((gridP).β+(gridP).η) ≤ 1/160 := by
  let book := gridBook
  let gram := quarticGramSeedRate (quarticFeedbackSourceOrder m gridDepth 1)
    (book.2 0) (book.2 1) (book.2 2) 1
  have fromMean : (cost.mean 0).loss ≤ (book.2 1).loss := le_max_left _ _
  have product : (book.2 1).loss ≤ gram.loss := by
    change _ ≤ max (0+(book.2 0).loss+(book.2 1).loss) (0+(book.2 1).loss+(book.2 0).loss)
    exact (le_add_of_nonneg_left (show (0:ℝ≥0) ≤ 0 + (book.2 0).loss from bot_le)).trans (le_max_left _ _)
  have stage : book.1 1 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m gridDepth 1) 1
      ((gridCost).mask 1) (book.2 0) (book.2 1) (book.2 2) 1 :=
    prepaidGridBook_stage (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
      j dual basis m gridDepth gridBuf gridCost (nativeGridCountRate idx n) 1
  have folded : gram.loss ≤ (book.1 1).loss := by
    rw [stage]
    change gram.loss ≤ (0 + ((gridCost).mask 1).loss) + max gram.loss gram.loss
    rw [max_self]
    exact le_add_of_nonneg_left (show (0:ℝ≥0) ≤ 0 + ((gridCost).mask 1).loss from bot_le)
  let loss := nativeGridParameterLoss (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
    j dual basis r m gridBuf gridCost (nativeGridCountRate idx n)
  have upper := physicalSamplingParameters_fee n r Finset.univ loss (Finset.mem_univ (1 : Fin 3))
  have included : ((cost.mean 0).loss:ℝ) ≤ loss 1 := by
    exact (show ((cost.mean 0).loss:ℝ) ≤ ((book.1 1).loss:ℝ) from fromMean.trans (product.trans folded)).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg ((1 : Fin 3).val + 2)) (gridCost).primaryCount.loss.2))
  exact (mul_le_mul_of_nonneg_right included
    (add_nonneg (gridP).beta_pos.le (gridP).eta_pos.le)).trans upper

theorem funded_low_grade (width : site.exponent = blockExponent r + 2*(gridP).β)
    (k : ℕ) (low : FundedLowMeanOrder r cost site.exponent ((gridP).β+(gridP).η) k) :
    blockExponent r * (k:ℝ) < 67/400 := by
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  have scale : blockExponent r ≤ site.exponent := by linarith only [width,(gridP).beta_pos]
  have diff := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  unfold FundedLowMeanOrder at low
  linarith only [diff,low,loss,site.exponent_small]

#print axioms funded_mean_loss
#print axioms funded_low_grade

theorem FundedDemandMeanData.high_fourth
    (placed : FundedDemandMeanData (q:=q) j dual basis site phase wave r m gridRates cost)
    (paid : fundedFourthBudget (n:=n) r m cost) (a : idx) (z : X) (hz : z ∈ site.obs a)
    (k : ℕ) (hk : k ≤ G₄)
    (high : ¬ FundedLowMeanOrder r cost site.exponent ((gridP).β+(gridP).η) k) :
    let B := finiteNormalMean Finset.univ placed.summands
    let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖
    (2:ℝ)^G₄*c*c ≤ E₄ := by
  intro B c
  let w := Real.sqrt (site.amplitude^blockExponent r)
  obtain ⟨fees,pays,terms⟩ := placed.jets 0 rfl a z hz
  have below : k ≤ G₀+2 := by
    refine hk.trans ?_
    rw [(quarticFeedbackBase_values m (nativeGridFeedbackDepth n r)).2.2]
    exact (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 0).trans (Nat.le_add_right _ _)
  have bound := finiteNormalMean_observed_jet live placed.summands a z hz k w w
    (Real.sqrt_nonneg _) le_rfl fees (fun u ↦ terms u k below)
  let A := ((cost.mean 0).coefficient:ℝ)
  have cap : c ≤ A*site.amplitude^(1/16:ℝ) :=
    funded_high_mean (b:=blockExponent r) (x:=site.exponent) (τ:=(gridP).β+(gridP).η)
      site.positive site.small (cost.mean 0) k (bound.trans pays.bound) (le_of_not_gt high)
  have nn : 0 ≤ c := mul_nonneg (pow_nonneg (Real.rpow_nonneg site.positive.le _) _) (norm_nonneg _)
  have power : 0 ≤ (2:ℝ)^G₄ := by positivity
  calc
    _ ≤ (2:ℝ)^G₄*(A*site.amplitude^(1/16:ℝ))*(A*site.amplitude^(1/16:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left cap power) cap nn (mul_nonneg power (nn.trans cap))
    _ = (2:ℝ)^G₄*A*A*site.amplitude^(1/8:ℝ) := by
      rw [show (1/8:ℝ) = 1/16 + 1/16 by norm_num,Real.rpow_add site.positive]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg site.positive.le _)

def FundedNormalTest : Prop :=
  ∀ placed : FundedDemandMeanData (q:=q) j dual basis site phase wave r m gridRates cost,
    let B := finiteNormalMean Finset.univ placed.summands
    ¬ Nonempty (FundedFourthPlacement site r m cost B.field) ∧
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₄,
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖
      E₄ < (2:ℝ)^G₄*c*c ∧
      (fundedFourthBudget (n:=n) r m cost → blockExponent r * (k:ℝ) < 67/400)

#print axioms fundedFourthReserve_paid
#print axioms FundedDemandMeanData.high_fourth

/-- Only the low derivative orders need a separate estimate.
All higher orders are paid by the same raw summand table. -/
def fundedFourthOfLowOrders
    (placed : FundedDemandMeanData (q:=q) j dual basis site phase wave r m gridRates cost)
    (paid : fundedFourthBudget (n:=n) r m cost)
    (width : site.exponent = blockExponent r+2*(gridP).β)
    (low : ∀ a z, z ∈ site.obs a → ∀ k ≤ G₄, blockExponent r * (k:ℝ) < 67/400 →
      let B := finiteNormalMean Finset.univ placed.summands
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖
      (2:ℝ)^G₄*c*c ≤ E₄) :
    FundedFourthPlacement site r m cost (finiteNormalMean Finset.univ placed.summands).field := by
  let B := finiteNormalMean Finset.univ placed.summands
  refine fundedFourthSmall site r m cost B ?_
  intro a z hz
  let price := fun k : ℕ ↦ site.δ^k * ‖iteratedFDeriv ℝ (k+1) (B.field ∘ ((site.chart a).symm : X → M)) z‖
  obtain ⟨k,hit,top⟩ := Finset.exists_max_image (Finset.range (G₄+1)) price
    ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hk : k ≤ G₄ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hit)
  refine ⟨price k,mul_nonneg (pow_nonneg (Real.rpow_nonneg site.positive.le _) _) (norm_nonneg _),?_,
    fun l hl ↦ top l (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hl))⟩
  by_cases small : FundedLowMeanOrder r cost site.exponent ((gridP).β+(gridP).η) k
  · exact low a z hz k hk (funded_low_grade (q:=q) j dual basis site r m inverse cost width k small)
  exact FundedDemandMeanData.high_fourth (q:=q) j dual basis site phase wave r m inverse cost placed
    paid a z hz k hk small

#print axioms fundedFourthOfLowOrders

/-- Reserve the whole velocity sum before asking for the value of a
normal field. Its price uses only the preselected coarse coefficient. -/
def fundedMovementBudget (r m : ℕ) (cost : NativeGridSeedCosts) : Prop :=
  ((quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 : ℕ):ℝ≥0) *
    (cost.mean 0).coefficient ≤ cost.meanMovement 0

theorem funded_movement_of_value
    {cnt : ℕ} (means : Fin cnt → QuarticMeanField n M)
    (width : site.exponent = blockExponent r+2*(gridP).β)
    (paid : fundedMovementBudget (n:=n) r m cost)
    (jets : MaterialGridMeanJets (q:=q) j dual basis site phase wave r m gridRates cost 0 means)
    (a : idx) (z : X) (hz : z ∈ site.obs a) :
    let B := finiteNormalMean Finset.univ means
    let f := B.field ∘ ((site.chart a).symm : X → M)
    let price := (cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ))
    (Real.sqrt site.amplitude)^2 * ‖f z‖ ≤ price →
      (Real.sqrt site.amplitude)^2 * meanObservationPrice f z G₀ site.δ ≤ price := by
  intro B f price value
  let τ := (gridP).β+(gridP).η
  let A := cost.mean 0
  let w := Real.sqrt (site.amplitude^blockExponent r)
  have coarse : site.δ ≤ w := by
    dsimp only [w]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    linarith only [width,(gridP).beta_pos,site.exponent_nonneg]
  obtain ⟨fees,pays,terms⟩ := jets 0 rfl a z hz
  have jet (i : Fin (G₀+3)) :
      site.δ^i.val * ‖iteratedFDeriv ℝ i.val (fderiv ℝ f) z‖ ≤ A.value site.amplitude site.δ τ 1 := by
    rw [norm_iteratedFDeriv_fderiv]
    refine le_trans ?_ pays.bound
    exact finiteNormalMean_observed_jet live means a z hz i.val site.δ w
      (Real.rpow_nonneg site.positive.le _) coarse fees (fun u ↦ terms u i.val (by have := i.isLt; omega))
  have sum : (∑ i : Fin (G₀+3), site.δ^i.val * ‖iteratedFDeriv ℝ i.val (fderiv ℝ f) z‖) ≤
      ((G₀+3:ℕ):ℝ) * A.value site.amplitude site.δ τ 1 := by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ jet i)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have loss := funded_mean_loss (q:=q) j dual basis site r m inverse cost
  have height : site.amplitude * site.amplitude^(-(A.loss:ℝ)*τ) ≤ site.amplitude^(1-1/40:ℝ) := by
    rw [show site.amplitude * site.amplitude^(-(A.loss:ℝ)*τ) =
      site.amplitude^(1 + -(A.loss:ℝ)*τ) by rw [Real.rpow_add site.positive,Real.rpow_one]]
    refine Real.rpow_le_rpow_of_exponent_ge site.positive site.small ?_
    dsimp only [A,τ]
    linarith only [loss]
  have amount : ((G₀+3:ℕ):ℝ) * (A.coefficient:ℝ) ≤ (cost.meanMovement 0:ℝ) := by
    have lifted : (((((G₀+3:ℕ):ℝ≥0)*A.coefficient):ℝ≥0):ℝ) ≤ (cost.meanMovement 0:ℝ) := paid
    simpa only [NNReal.coe_mul,NNReal.coe_natCast] using lifted
  unfold meanObservationPrice
  rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
  refine max_le value ?_
  rw [Real.sq_sqrt site.positive.le]
  let δ := site.δ^(-3/2:ℝ)
  have δpos : 0 ≤ δ := Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _
  calc
    _ ≤ site.amplitude * (((G₀+3:ℕ):ℝ)*A.value site.amplitude site.δ τ 1) :=
      mul_le_mul_of_nonneg_left sum site.positive.le
    _ = ((G₀+3:ℕ):ℝ) * (A.coefficient:ℝ) * ((site.amplitude*site.amplitude^(-(A.loss:ℝ)*τ))*δ) := by
      simp only [ForcingSeedRate.value,Nat.cast_one,mul_one,δ]
      ring
    _ ≤ _ := mul_le_mul amount (mul_le_mul_of_nonneg_right height δpos)
      (mul_nonneg (mul_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _)) δpos)
      (cost.meanMovement 0).2

#print axioms funded_movement_of_value

end FundedNormalHistory

section FundedDividedReading
open CriticalEmbedding.Phase1 Installation.FirstJetClass Installation.PolarGap
open scoped InnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {κ idx M : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Site" => MixedPhysicalSite κ idx n M

/-- Changing the reference unit and its slope together preserves the
whole linear strain tensor, including for an arbitrary finite mean. -/
theorem funded_divided_strain (site : Site) (W : M → Y) :
    linearStrain (I:=IM) site.slope site.G W =
      linearStrain (I:=IM) site.σ site.reference W := by
  funext x
  ext u v
  let «D» := mvfderiv IM site.reference x
  let V := mvfderiv IM W x
  let G := mvfderiv IM site.G x
  have scale (w : TangentSpace IM x) : G w = (site.scale:ℝ)⁻¹ • «D» w := by
    let L := (site.scale:ℝ)⁻¹ • ContinuousLinearMap.id ℝ Y
    have hL : MDifferentiableAt IY IY L (site.reference x) := L.differentiableAt.mdifferentiableAt
    change mvfderiv IM ((L : Y → Y) ∘ site.reference) x w = _
    rw [mvfderiv_comp x hL ((site.smooth x).mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv,L.fderiv] <;> rfl
  change site.slope⁻¹ * (inner ℝ (G u) (V v) + inner ℝ (V u) (G v)) =
    ((site.scale:ℝ)*site.slope)⁻¹ * (inner ℝ («D» u) (V v) + inner ℝ (V u) («D» v))
  rw [scale u,scale v,real_inner_smul_left,real_inner_smul_right,mul_inv_rev]
  ring

private theorem funded_divided_jets (site : Site) (a : idx) :
    let e := site.chart a
    let F := site.reference ∘ (e.symm:X→M)
    let B := site.G ∘ (e.symm:X→M)
    ∀ z∈e.target, firstJetNormal (fderiv ℝ B z)=firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v,fderiv ℝ (fderiv ℝ B) z u v=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F B
  have atlas : e∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have smooth : ContDiffOn ℝ ∞ F e.target := fun y hy =>
    (((site.smooth (e.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hy)).contDiffAt).contDiffWithinAt
  have diff := smooth.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have first : EqOn (fderiv ℝ B) (fun y=>(site.scale:ℝ)⁻¹ • fderiv ℝ F y) e.target := by
    intro y hy
    have hd := ((smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  intro z hz
  have hd := ((diff.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have second : fderiv ℝ (fderiv ℝ B) z=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    ((first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq).trans
      (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  refine ⟨?_,fun u v=>congrArg (fun L => (L : X→L[ℝ] X→L[ℝ] Y) u v) second⟩
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(site.scale:ℝ) • v,?_⟩
    change (site.scale:ℝ)⁻¹ • (fderiv ℝ F z) ((site.scale:ℝ) • v)=_
    rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul] <;> rfl

/-- Keep the original mask, frame, stress, metric, forcing and row.
Only the two differential identities require conversion. -/
def _root_.CriticalEmbedding.Endpoint.NormalMeanChart.fundedDivided
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (site : Site) (a : idx)
    (N : NormalMeanChart S q site.reference (site.chart a) site.σ) :
    NormalMeanChart S q site.G (site.chart a) site.slope where
  domain:=N.domain
  openDomain:=N.openDomain
  inside:=N.inside
  support:=N.support
  compact:=N.compact
  buffered:=N.buffered
  stress:=N.stress
  metric:=N.metric
  row:=N.row
  frame:=N.frame
  forcing:=N.forcing
  metricSmooth:=N.metricSmooth
  rowSmooth:=N.rowSmooth
  frameSmooth:=N.frameSmooth
  forcingSmooth:=N.forcingSmooth
  positive:=N.positive
  onto:=N.onto
  vanishes:=N.vanishes
  normal:=by
    intro z hz b
    change N.frame z b∈firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart a).symm:X→M)) z)
    rw [(funded_divided_jets site a z (N.inside hz)).1]
    exact N.normal z hz b
  shape:=by
    intro z hz u v
    let e := site.chart a
    let B := site.G ∘ (e.symm:X→M)
    let F := site.reference ∘ (e.symm:X→M)
    have jets := funded_divided_jets site a z (N.inside hz)
    change N.row z (N.stress.symm (symmetricSquareProduct X u v))=
      site.slope⁻¹ • (N.frame z).adjoint
        ((firstJetNormal (fderiv ℝ B z)).starProjection (fderiv ℝ (fderiv ℝ B) z u v))
    have project (P Q : Submodule ℝ Y) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
        (same : P = Q) : P.starProjection = Q.starProjection := by
      subst Q
      rfl
    have projection := project (firstJetNormal (fderiv ℝ B z)) (firstJetNormal (fderiv ℝ F z)) jets.1
    rw [N.shape z hz u v,projection,jets.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _=_
    simp only [map_smul,smul_smul,mul_inv_rev] <;> rfl

/-- Both the inactive and active readings survive on the very same
open set and with the same reading function. -/
theorem _root_.CriticalEmbedding.Endpoint.NormalMeanReading.funded_divide
    (site : Site) (a : idx) {P : QuarticMeanField n M} {O : Set X} {R : X → X → X → ℝ}
    (read : NormalMeanReading site.reference (site.chart a) site.σ P O R) :
    NormalMeanReading site.G (site.chart a) site.slope P O R := by
  cases read with
  | active N inside same ann =>
    exact NormalMeanReading.active (NormalMeanChart.fundedDivided site a N) inside same ann
  | inactive outside => exact NormalMeanReading.inactive outside

/-- Pairing an actual owner germ with either tangent slot gives the
original kernel charge, with no change in sign or in the field. -/
theorem _root_.CriticalEmbedding.Endpoint.NormalMeanChart.funded_divided_kernel
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (site : Site) (a : idx)
    (N : NormalMeanChart S q site.reference (site.chart a) site.σ)
    {P : QuarticMeanField n M} {z : X} (active : z ∈ N.domain)
    (germ : P.field ∘ ((site.chart a).symm : X → M) =ᶠ[𝓝 z] N.position)
    (u v : X) :
    let t := N.stress.symm (symmetricSquareProduct X u v)
    N.forcing z t - quarticPacketComponent (site.chart a) u v
      (linearStrain (I:=IM) site.slope site.G P.field) z =
      N.forcing z ((NormalMeanChart.fundedDivided site a N).kernelPart z t) := by
  intro t
  have atlas : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have ne : site.σ ≠ 0 := mul_ne_zero site.scale.2.ne' site.slope_ne
  rw [funded_divided_strain, N.strain (P:=P) atlas site.smooth ne active germ u v]
  change N.forcing z t - (N.forcing z t - N.forcing z (N.kernelPart z t)) = _
  exact sub_sub_cancel _ _

#print axioms CriticalEmbedding.Endpoint.NormalMeanChart.funded_divided_kernel
#print axioms funded_divided_strain
#print axioms CriticalEmbedding.Endpoint.NormalMeanChart.fundedDivided
#print axioms CriticalEmbedding.Endpoint.NormalMeanReading.funded_divide
end FundedDividedReading

section FundedDividedJets
open CriticalEmbedding.Phase1 Correction.IntegerCarriers Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedDividedFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedDividedFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000

variable {κ idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

/-- In a reached state, any identity for the weighted kernel remainder
on an observer chart determines every scalar jet of the divided strain
error. The error's regularity follows from smoothing the actual demand. -/
theorem funded_reached_kernel_jet_iff
    {ag : BufferedScalarAtlas idx n M} (blocks : PhysicalTransferBlocks ag)
    {g : Reference.Draft.Metric n M} {F : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (c : idx → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
    {r : ℕ} (p : PhysicalIterationState (n:=n) (M:=M))
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ) :
    let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
    ∀ (P : QuarticMeanField n M) (a : idx) (z : X), z ∈ site.obs a → ∀ (u v : X) (K : X → ℝ),
      (∀ y ∈ (site.chart a).target,
        quarticPacketComponent (site.chart a) u v site.demand.val y -
          quarticPacketComponent (site.chart a) u v
            (linearStrain (I:=IM) site.σ site.reference P.field) y = K y) →
      ∀ (k : ℕ) (fee : ℝ),
        Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart a) u v site.demand.val y -
          quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G P.field) y)
            z k site.δ fee) ↔ site.δ^k * ‖iteratedFDeriv ℝ k K z‖ ≤ fee := by
  intro site P a z hz u v K balance k fee
  let e := site.chart a
  have valid : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  let σ := (s:ℝ)*μ
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have current : ContMDiff IM 𝓘(ℝ,Y) ∞ (installedPosition F p.position σ) :=
    smooth.add (contMDiff_const_rescale _ p.smooth σ)
  have tensor := incoming_tensor_total_contMDiff g (installedPosition F p.position σ)
    current p.positive.ne' demand (originalTransferDemand_spec g _ σ p.amplitude p.positive)
  have pair := smoothedCorrectionPair_spec (blocks.block r).grade (p.width*p.amplitude^(blocks.block r).ε)
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff (fun i ↦ (atlas.regular i).1)
    (fun i ↦ (atlas.regular i).2.1) (fun i ↦ (atlas.regular i).2.2) p.position p.smooth demand tensor
  have regular : ContDiffOn ℝ ∞ (chartTensorField e site.demand.val) e.target :=
    chartTensorField_contDiffOn e valid site.demand.val pair.2.2.2
  let err := fun y ↦ quarticPacketComponent e u v site.demand.val y -
    quarticPacketComponent e u v (linearStrain (I:=IM) site.σ site.reference P.field) y
  have reg : ContDiffOn ℝ ∞ err e.target := by
    have «D» : ContDiffOn ℝ ∞ (fun y ↦ chartTensorField e site.demand.val y u v) e.target :=
      (regular.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have T := metricCrossTerm_chart_contDiffOn e valid site.reference P.field site.smooth P.smooth u v
    exact «D».sub (T.const_smul (site.σ⁻¹))
  have same : EqOn err K e.target := fun y hy ↦ balance y hy
  have cost : iteratedFDerivWithin ℝ k err e.target z = iteratedFDeriv ℝ k K z := by
    rw [same.iteratedFDerivWithin (𝕜:=ℝ) k target,iteratedFDerivWithin_of_isOpen k e.open_target target]
  rw [funded_divided_strain site P.field, ← cost]
  change Nonempty (QuarticComponentJet err z k site.δ fee) ↔ _
  constructor
  · rintro ⟨jet⟩
    exact jet.restrict_bound e.open_target target
  · intro pay
    exact ⟨⟨e.target,e.open_target,target,(reg z target).of_le (by simp),pay⟩⟩

#print axioms funded_reached_kernel_jet_iff


/-- The residual is measured in observing coordinates, on the same
finite family of fields that supplies the divided normal readings. -/
structure FundedPlacementTest (site : MixedPhysicalSite κ idx n M) {cnt : ℕ}
    (summands : Fin cnt → QuarticMeanField n M) (K : idx → X → X → X → ℝ) : Prop where
  reading : ∀ a z, z ∈ site.obs a → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
    IsOpen O ∧ z ∈ O ∧ ∀ t, NormalMeanReading site.G (site.chart a) site.slope (summands t) O (read t)
  balance : ∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
    quarticPacketComponent (site.chart a) u v site.demand.val z -
      quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ summands).field) z = K a u v z
  jet : ∀ a z, z ∈ site.obs a → ∀ (u v : X) (k : ℕ) (fee : ℝ),
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart a) u v site.demand.val y -
      quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ summands).field) y) z k site.δ fee) ↔
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖ ≤ fee

end FundedDividedJets

section FundedPlacementFailures
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 230000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Key" => (ℕ ⊕ ℕ)

/-- In a failed state the same family of actual room fields gives one
of four numerical violations. The movement test needs only the position
itself. In the fourth case the offending derivative has low order. -/
def FundedPlacementViolation (site : MixedPhysicalSite Key idx n M) {cnt : ℕ}
    (summands : Fin cnt → QuarticMeanField n M) (K : idx → X → X → X → ℝ)
    (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) : Prop :=
  let d := nativeGridFeedbackDepth n r
  let G₀ := quarticFeedbackBase m d 0
  let G₄ := quarticFeedbackBase m d 2
  let P := finiteNormalMean Finset.univ summands
  let «D» := fun (a : idx) (z : X) (i : Fin cnt) (k : ℕ) ↦
    Real.sqrt (site.amplitude^(blockExponent r))^k *
      ‖iteratedFDeriv ℝ (k+1) ((summands i).field ∘ ((site.chart a).symm : X → M)) z‖
  (∃ a z, z ∈ site.obs a ∧
    (cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ)) <
      (Real.sqrt site.amplitude)^2 * ‖P.field ((site.chart a).symm z)‖) ∨
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₀, ∃ u v : X,
    ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) ∨
  (∃ a z, z ∈ site.obs a ∧ ∃ k : Fin cnt → ℕ, (∀ i, k i ≤ G₀+2) ∧
    (cost.mean 0).value site.amplitude site.δ τ 1 < ∑ i, «D» a z i (k i)) ∨
  (¬ Nonempty (FundedFourthPlacement site r m cost P.field) ∧
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₄, blockExponent r * (k:ℝ) < 67/400 ∧
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (P.field ∘ ((site.chart a).symm : X → M)) z‖
      (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) < (2:ℝ)^G₄*c*c)

theorem FundedPlacementTest.failed
    {site : MixedPhysicalSite Key idx n M} {cnt : ℕ}
    {summands : Fin cnt → QuarticMeanField n M} {K : idx → X → X → X → ℝ}
    (test : FundedPlacementTest site summands K)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) :
    let rates := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i)
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let pars := pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas win r m rates cost
    site.exponent = blockExponent r + 2*pars.β →
    fundedMovementBudget (n:=n) r m cost → fundedFourthBudget (n:=n) r m cost →
    FundedNormalTest (q:=q) j dual basis site phase wave r m inverse cost →
    FundedPlacementViolation site summands K r m (pars.β+pars.η) cost := by
  intro rates win pars width move fourth failure
  let d := nativeGridFeedbackDepth n r
  let G₀ := quarticFeedbackBase m d 0
  let G₄ := quarticFeedbackBase m d 2
  let P := finiteNormalMean Finset.univ summands
  let «D» := fun (a : idx) (z : X) (i : Fin cnt) (k : ℕ) ↦
    Real.sqrt (site.amplitude^(blockExponent r))^k *
      ‖iteratedFDeriv ℝ (k+1) ((summands i).field ∘ ((site.chart a).symm : X → M)) z‖
  unfold FundedPlacementViolation
  by_contra denied
  have jets : MaterialGridMeanJets (q:=q) j dual basis site phase wave r m rates cost 0 summands := by
    intro l eq a z hz
    have hl : l = 0 := Fin.ext (show l.val = 0 from congrArg Fin.val eq)
    subst l
    have top (i : Fin cnt) := Finset.exists_max_image (Finset.range (G₀+2+1)) («D» a z i)
      ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    choose k mem high using top
    have lim (i : Fin cnt) : k i ≤ G₀+2 :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (mem i))
    refine ⟨fun i ↦ «D» a z i (k i),⟨?_,?_⟩,?_⟩
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)
    · exact le_of_not_gt fun ex ↦ denied (Or.inr (Or.inr (Or.inl ⟨a,z,hz,k,lim,ex⟩)))
    exact fun i t ht ↦ high i t (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ht))
  let placed : FundedDemandMeanData (q:=q) j dual basis site phase wave r m rates cost :=
    { count := cnt, summands := summands, reading := test.reading, jets := jets
      movement := by
        intro a z hz
        apply funded_movement_of_value (q:=q) j dual basis site phase wave r m inverse cost
          summands width move jets a z hz
        exact le_of_not_gt fun ex ↦ denied (Or.inl ⟨a,z,hz,ex⟩)
      strainError := by
        intro a z hz k hk u v
        apply (test.jet a z hz u v k _).mpr
        exact le_of_not_gt fun ex ↦ denied (Or.inr (Or.inl ⟨a,z,hz,k,hk,u,v,ex⟩)) }
  obtain ⟨lost,a,z,hz,k,hk,ex,low⟩ := failure placed
  exact denied (Or.inr (Or.inr (Or.inr ⟨lost,a,z,hz,k,hk,low fourth,ex⟩)))

#print axioms FundedPlacementTest.failed
end FundedPlacementFailures

end CriticalEmbedding.Convergence
end
