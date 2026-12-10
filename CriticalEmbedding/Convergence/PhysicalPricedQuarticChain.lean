import CriticalEmbedding.Convergence.PhysicalPricedGridInputs
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary

/-! The material grid at each weight sees the preceding *actual*
quadratures. The prices of these earlier velocities come from their
purchased words and the finite list of smooth mean positions. Their
native charts, common phase and quadrature marks remain fixed. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- Differentiate the sum of this grid's original smooth mean positions.
All derivative costs remain attached to the original summand index; in
particular a stage can have an empty list of smooth means. -/
theorem finiteNormalMean_observed_jet (L : Site) {v : ℕ} (means : Fin v → QuarticMeanField n M)
    (a : «ι») (z : X) (hz : z ∈ L.obs a) (t : ℕ) (receiver original : ℝ)
    (positive : 0 ≤ receiver) (smaller : receiver ≤ original) (fee : Fin v → ℝ)
    (prices : ∀ k, original^t*‖iteratedFDeriv ℝ (t+1)
      ((means k).field ∘ ((L.chart a).symm : X → M)) z‖ ≤ fee k) :
    receiver^t*‖iteratedFDeriv ℝ (t+1)
      ((finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : X → M)) z‖ ≤ ∑ k,fee k := by
  let f := fun k : Fin v ↦ (means k).field ∘ ((L.chart a).symm : X → M)
  have target := nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale) target
  have reg (k : Fin v) (_ : k ∈ Finset.univ) : ContDiffAt ℝ (t+1 : ℕ) (f k) z :=
    (((means k).smooth.contMDiffAt.comp z inverse).contDiffAt).of_le (by simp)
  have same : (finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : X → M) = ∑ k,f k := by
    funext x
    simp [finiteNormalMean,f,Function.comp_def,Finset.sum_apply]
  rw [same,iteratedFDeriv_sum_apply reg]
  calc
    _ ≤ receiver^t*∑ k,‖iteratedFDeriv ℝ (t+1) (f k) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg positive _)
    _ = ∑ k,receiver^t*‖iteratedFDeriv ℝ (t+1) (f k) z‖ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ positive smaller t) (norm_nonneg _)).trans (prices k)

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "Lᵖ" => site.withMaterialPhases phase wave
local notation "dᵖ" => nativeGridFeedbackDepth n r
local notation "Qᵖ" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "Rᵖ" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "Pᵖ" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m Rᵖ Qᵖ (nativeGridCountRate «ι» n)
local notation "τᵖ" => ((Pᵖ).β+(Pᵖ).η)
local notation "bookᵖ" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m dᵖ Rᵖ Qᵖ (nativeGridCountRate «ι» n)
local notation "ratesᵖ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵖ Rᵖ Qᵖ (nativeGridCountRate «ι» n) Pᵖ
local notation "capᵖ" => prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵖ Rᵖ Qᵖ
local notation "orderᵖ" => quarticFeedbackSourceOrder m dᵖ
local notation "gradeᵖ" => quarticFeedbackBase m dᵖ
local notation "coarseᵖ" => (blockExponent r)
local notation "fineᵖ" => (blockExponent r+2*(Pᵖ).β)
local notation "coarseRadiusᵖ" => Real.sqrt (site.amplitude^coarseᵖ)

variable (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
local notation "Cutsᵖ" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "partitionᵖ" => physicalGridPartition site.atlas site.center site.scale o b box enough
local notation "bodyᵖ" => (fun t : Cutsᵖ ↦ physicalGridSourceBody site.atlas site.center site.scale o b t.val.1 t.val.2)
local notation "searchᵖ" => (fun t : Cutsᵖ ↦ nativeGridPaletteWindow Lᵖ o b t.val.1 t.val.2)
variable (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "paletteᵖ" => (fun t : Cutsᵖ ↦ fourierCellPrimaryPalette Lᵖ U cover t.val.1 (searchᵖ t))

/-- Only two earlier smooth means can be read by a later receiver.
Here the table is at the larger of the two radii, individually for
each original summand. A weight-four solve has no subsequent reader. -/
def MaterialGridMeanJets (i : Fin 3) {v : ℕ} (means : Fin v → QuarticMeanField n M) : Prop :=
  ∀ (l : Fin 2), l.castSucc = i → ∀ a z, z ∈ (Lᵖ).obs a →
    ∃ fee : Fin v → ℝ, (rawCost.mean l).Pays site.amplitude (Lᵖ).δ τᵖ (l.val+1) (∑ u,fee u) ∧
      ∀ u t, t ≤ gradeᵖ i+2 →
        coarseRadiusᵖ^t*‖iteratedFDeriv ℝ (t+1) ((means u).field ∘ (((Lᵖ).chart a).symm : X → M)) z‖ ≤ fee u

/-- The uncombined continuum and sampling remainders of the real grid.
The low mean and high derivative prices belong to the very same finite
list of mean fields. -/
structure MaterialGridMeanData (V Z : Weight) (i : Fin 3) where
  count : ℕ
  summands : Fin count → QuarticMeanField n M
  value : «ι» → X → ℝ
  error : «ι» → X → ℕ → ℝ
  movement : ∀ a z, z ∈ (Lᵖ).obs a →
    meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ (((Lᵖ).chart a).symm : X → M)) z (gradeᵖ i) (Lᵖ).δ ≤ value a z
  remaining : ∀ a z, z ∈ (Lᵖ).obs a → ∀ k ≤ gradeᵖ i, ∀ u v : X,
    ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
      IsOpen O ∧ z ∈ O ∧
      (∀ t ∈ Finset.univ, NormalMeanReading (Lᵖ).G ((Lᵖ).chart a) (Lᵖ).slope (summands t) O (read t)) ∧
      left+right ≤ error a z k*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun x ↦ (mixedChartLift Lᵖ U V Z i).formalMean a ((Lᵖ).chart a) u v x-continuum x)
        z k (Lᵖ).δ left) ∧
      Nonempty (QuarticComponentJet (fun x ↦ continuum x-∑ t,read t u v x) z k (Lᵖ).δ right)
  paidPosition : ∀ a z, z ∈ (Lᵖ).obs a → (Real.sqrt site.amplitude)^(i.succ.val+1)*value a z ≤
    (rawCost.meanMovement i:ℝ)*(site.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lᵖ).δ^(-3*(i.succ.val:ℝ)/2))
  paidError : ∀ a z, z ∈ (Lᵖ).obs a → ∀ k ≤ gradeᵖ i, (Real.sqrt site.amplitude)^(i.succ.val+1)*error a z k ≤
    (rawCost.meanError i:ℝ)*site.amplitude^(2+1/8:ℝ)
  jets : MaterialGridMeanJets (q := q) j β basis site phase wave r m rawRates rawCost i summands

/-- Geometric and continuous mean input for one observed Fourier grid.
It need only construct an inverse patch for words selected on the
current compact physical mask. -/
structure MaterialGridForcing (V Z : Weight) (i : Fin 3) where
  patch : ∀ t : Cutsᵖ, Row → MaterialWordPatch Lᵖ j t.val.1 F q
  measured : ∀ t l, l ∈ selectedReturnWordSet (paletteᵖ t) (i.val+2) (bodyᵖ t) ((Lᵖ).forcing U V Z i t.val.1) →
    ((patch t l).atGridMask o b t.val.2).Measured β basis (rawRates i) (orderᵖ i) l
  band : ∀ t l, l ∈ selectedReturnWordSet (paletteᵖ t) (i.val+2) (bodyᵖ t) ((Lᵖ).forcing U V Z i t.val.1) →
    (patch t l).exponent = coarseᵖ ∨ (patch t l).exponent = fineᵖ
  floor : ∀ t l, l ∈ selectedReturnWordSet (paletteᵖ t) (i.val+2) (bodyᵖ t) ((Lᵖ).forcing U V Z i t.val.1) →
    site.amplitude^(Pᵖ).detLoss ≤ (rawCost.det i:ℝ)*(patch t l).determinant
  means : MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z i

local notation "stageᵖ" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := Cutsᵖ) (q := q)
    j β basis Lᵖ (Rᵖ i) (ratesᵖ i) (gradeᵖ i) dᵖ U V Z i cover)
local notation "sourceᵖ" => MaterialGridForcing (q := q) j β basis site phase wave r m rawRates rawCost o b box U cover

/-- Retain the exact phase, determinant and band of every resulting
word, and move the chosen individual mean prices to its actual output
mean using the equality of the two realized position fields. -/
def MaterialGridReturn {V Z : Weight} {i : Fin 3} (s : stageᵖ i V Z) : Prop :=
  (∀ a, let «D» := s.words a
    («D».exponent = coarseᵖ ∨ «D».exponent = fineᵖ) ∧ site.amplitude^(Pᵖ).detLoss ≤ ((Qᵖ).det i:ℝ)*«D».determinant ∧
    «D».phase = (Lᵖ).phase «D».source ∧ «D».wavelength = (Lᵖ).wavelength «D».source) ∧
  ∀ (l : Fin 2), l.castSucc = i → ∀ (k : Fin 3), i < k →
    ∀ y, (y = coarseᵖ ∨ y = fineᵖ) → ∀ a z, z ∈ (Lᵖ).obs a →
      ∃ fee : ℝ, (rawCost.mean l).Pays site.amplitude (Lᵖ).δ τᵖ (l.val+1) fee ∧
      ∀ t ≤ orderᵖ k, (Real.sqrt (site.amplitude^y))^t*‖iteratedFDeriv ℝ (t+1)
        ((finiteNormalMean Finset.univ s.summands).field ∘ (((Lᵖ).chart a).symm : X → M)) z‖ ≤ fee

local notation "receiptᵖ" => MaterialGridReturn j β basis site phase wave r m rawRates rawCost box U cover
local notation "velocityᵖ" => (fun (W : Weight) (i old : Fin 3) ↦ ∀ y : ℝ, (y = coarseᵖ ∨ y = fineᵖ) →
  ∀ a z, z ∈ (Lᵖ).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (Lᵖ).observedVelocityWindow W a (orderᵖ i) w ((bookᵖ).2 old) τᵖ old.val z)

include enough in
/-- Buy a material stage from its primitive data and earlier occupied
velocity windows. Its return is strong enough for either later band. -/
theorem exists_material_grid_return (V Z : Weight) (i : Fin 3) (primitive : sourceᵖ V Z i)
    (priorV : 1 ≤ i.val → (Lᵖ).uses V ((Lᵖ).forcing U U U 0)) (priorZ : 2 ≤ i.val → (Lᵖ).uses Z ((Lᵖ).forcing U V U 1))
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarseᵖ ∨ y = fineᵖ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineᵖ) (amplitudeCap : site.amplitude ≤ capᵖ)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τᵖ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (first : velocityᵖ U i 0) (second : 1 ≤ i.val → velocityᵖ V i 1) (third : 2 ≤ i.val → velocityᵖ Z i 2) :
    ∃ s : stageᵖ i V Z, receiptᵖ s := by
  obtain ⟨G,ho,hp,hw,hπ,use⟩ := exists_priced_material_grid_stage_with_mean j β basis site phase wave r m
    rawRates rawCost o b box enough U V Z i cover priorV priorZ primitive.patch primitive.measured primitive.band
    primitive.floor small fits width amplitudeCap loss carry
    (fun a y band z hz ↦ ⟨first y band a z hz,fun hi ↦ second hi y band a z hz,fun hi ↦ third hi y band a z hz⟩)
  let data := primitive.means
  obtain ⟨s,meanEq,symbols⟩ := use data.count data.summands data.value data.error data.movement data.remaining
    data.paidPosition data.paidError
  refine ⟨s,symbols,?_⟩
  intro l il k earlier y band a z hz
  obtain ⟨fee,paid,row⟩ := data.jets l il a z hz
  refine ⟨∑ u,fee u,paid,?_⟩
  intro t ht
  have smaller : Real.sqrt (site.amplitude^y) ≤ coarseRadiusᵖ := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases band with h | h
    · exact h.ge
    · rw [h]; linarith only [(Pᵖ).beta_pos]
  rw [meanEq]
  exact finiteNormalMean_observed_jet Lᵖ data.summands a z hz t _ _ (Real.sqrt_nonneg _) smaller fee
    (fun u ↦ row u t (ht.trans (quarticFeedback_earlier_order m dᵖ i k earlier)))

/-- Read a previous actual return with the identical mean pricing
attached to that stage by its geometric and quadrature inputs. -/
theorem MaterialGridReturn.observed {V Z : Weight} (l : Fin 2) (k : Fin 3)
    (s : stageᵖ l.castSucc V Z) (stored : receiptᵖ s)
    (width : site.exponent = fineᵖ) (small : site.amplitude ≤ capᵖ) (earlier : l.castSucc < k)
    (uses : 1 ≤ l.castSucc.val → (Lᵖ).uses V ((Lᵖ).forcing U U U 0))
    (countBound : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τᵖ) :
    velocityᵖ (s.output j β basis) k l.succ := by
  intro y kind a z hz
  obtain ⟨fee,paid,jet⟩ := stored.2 l rfl k earlier y kind a z hz
  exact s.priced_grid_return_window j β basis site phase wave r m rawRates rawCost U V Z l k width small
    earlier stored.1 uses countBound loss y kind a z hz fee paid jet

include enough in
/-- Construct the three successive outputs in order. The second and
third geometry and mean solvers receive the preceding *chosen* stages.
The smooth primary is the only independent earlier velocity. The other
two slots are purchased here from the returned positions and means. -/
theorem exists_priced_material_grid_history
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarseᵖ ∨ y = fineᵖ → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fineᵖ) (amplitudeCap : site.amplitude ≤ capᵖ)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τᵖ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, velocityᵖ U i 0)
    (firstData : sourceᵖ U U 0)
    (secondData : ∀ s : stageᵖ 0 U U, receiptᵖ s → Nonempty (sourceᵖ (s.output j β basis) U 1))
    (thirdData : ∀ (s : stageᵖ 0 U U) (t : stageᵖ 1 (s.output j β basis) U),
       receiptᵖ s → receiptᵖ t → Nonempty (sourceᵖ (s.output j β basis) (t.output j β basis) 2)) :
    ∃ s : stageᵖ 0 U U, receiptᵖ s ∧ ∃ t : stageᵖ 1 (s.output j β basis) U, receiptᵖ t ∧
      ∃ v : stageᵖ 2 (s.output j β basis) (t.output j β basis), receiptᵖ v := by
  have build := exists_material_grid_return (q := q) j β basis site phase wave r m rawRates rawCost o b box enough U cover
  obtain ⟨s,hs⟩ := build U U 0 firstData (fun no ↦ by omega) (fun no ↦ by omega)
    small fits width amplitudeCap loss carry (primary 0) (fun no ↦ by omega) (fun no ↦ by omega)
  let B := s.output j β basis
  have useB : (Lᵖ).uses B ((Lᵖ).forcing U U U 0) := s.uses_source j β basis
  have readB (k : Fin 3) (before : (0 : Fin 3) < k) : velocityᵖ B k 1 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (0:Fin 2) k s hs width amplitudeCap before (fun no ↦ by change 1 ≤ (0 : ℕ) at no; omega) many loss
  obtain ⟨second⟩ := secondData s hs
  obtain ⟨t,ht⟩ := build B U 1 second (fun _ ↦ useB) (fun no ↦ by omega) small fits width amplitudeCap
    loss carry (primary 1) (fun _ ↦ readB 1 (by decide)) (fun no ↦ by omega)
  let C := t.output j β basis
  have useC : (Lᵖ).uses C ((Lᵖ).forcing U B U 1) := t.uses_source j β basis
  have readC : velocityᵖ C 2 2 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (1:Fin 2) 2 t ht width amplitudeCap (by decide) (fun _ ↦ useB) many loss
  obtain ⟨third⟩ := thirdData s t hs ht
  obtain ⟨v,hv⟩ := build B C 2 third (fun _ ↦ useB) (fun _ ↦ useC) small fits width amplitudeCap
    loss carry (primary 2) (fun _ ↦ readB 2 (by decide)) (fun _ ↦ readC)
  exact ⟨s,hs,t,ht,v,hv⟩

/-- Read the four chosen global positions as a physical quartic.
Their mean, mode and two-slot terminal prices come from the three chosen
material solves. The scalar block bounds refer to the finite numerical
schedule and may be fixed using the uniform early block theorem. -/
theorem quarticPackets_of_priced_grid_history
    (s : stageᵖ 0 U U) (t : stageᵖ 1 (s.output j β basis) U)
    (v : stageᵖ 2 (s.output j β basis) (t.output j β basis))
    (block : TransferBlock) (K E : ℝ) (positive : 0 ≤ K)
    (primary : ∀ a z, z ∈ (Lᵖ).obs a → Nonempty (QuarticWeightPrices 0 0 U.weight (Lᵖ).reference ((Lᵖ).chart a) z m
      (Real.sqrt (Lᵖ).amplitude) (Lᵖ).σ (Lᵖ).amplitude (Lᵖ).δ K E))
    (budget : 4*K ≤ block.velocityPrice ∧ 4*E+2^m*(10*K^2) ≤ block.comparisonPrice)
    (fees : ∀ i : Fin 3, let f := mixedChainPrices (q := q) j β basis Lᵖ (Rᵖ i) (ratesᵖ i) (gradeᵖ i) dᵖ (i.val+2) cover.countRate
      f.1 ≤ K ∧ f.2 ≤ E) :
    let B := s.output j β basis
    let C := t.output j β basis
    let «D» := v.output j β basis
    let pack := QuarticPacketFamily.ofWeights ![U.weight,B.weight,C.weight,«D».weight]
    ∀ a z, z ∈ (Lᵖ).obs a → Nonempty (QuarticPacketPrices pack (Lᵖ).demand (Lᵖ).reference ((Lᵖ).chart a) z block m
      (Real.sqrt (Lᵖ).amplitude) (Lᵖ).σ (Lᵖ).amplitude (Lᵖ).δ) := by
  intro B C «D» pack a z hz
  have bUses := s.uses_source j β basis
  have cUses := t.uses_source j β basis
  have nonneg : 0 ≤ (Lᵖ).δ := Real.rpow_nonneg (Lᵖ).positive.le _
  refine ⟨quarticPacketPrices_of_weightPrices ![U.weight,B.weight,C.weight,«D».weight] (Lᵖ).demand (Lᵖ).reference
    ((Lᵖ).chart a) z block m (Real.sqrt (Lᵖ).amplitude) (Lᵖ).σ (Lᵖ).amplitude (Lᵖ).δ K E positive budget.1 budget.2 ?_⟩
  intro i
  apply Classical.choice
  fin_cases i <;> refine ⟨?_⟩
  · exact (primary a z hz).some
  · exact ((s.weightPrices j β basis (fun no ↦ by omega) (fun no ↦ by omega) a z hz).some.lower_order
      (quarticFeedbackBase_ge m dᵖ 0)).enlarge (Lᵖ).positive.le nonneg (fees 0).1 (fees 0).2
  · exact ((t.weightPrices j β basis (fun _ ↦ bUses) (fun no ↦ by omega) a z hz).some.lower_order
      (quarticFeedbackBase_ge m dᵖ 1)).enlarge (Lᵖ).positive.le nonneg (fees 1).1 (fees 1).2
  · exact ((v.weightPrices j β basis (fun _ ↦ bUses) (fun _ ↦ cUses) a z hz).some.lower_order
      (quarticFeedbackBase_ge m dᵖ 2)).enlarge (Lᵖ).positive.le nonneg (fees 2).1 (fees 2).2

/-- Increasing the preselected primary occupancy only enlarges the
two numerical grid prices, with all other purchased factors unchanged. -/
theorem earlyMixedPrice_monotone (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (R₀ : MixedInverseRates) (c : MixedStageRates) (grade₀ depth degree : ℕ)
    {a b : ℝ≥0} (ab : a ≤ b) :
    let price := earlyMixedPrice (κ := κ) (q := q) j β basis A windows R₀ c grade₀ depth degree
    (price a).1 ≤ (price b).1 ∧ (price a).2 ≤ (price b).2 := by
  intro price
  let T := A.integerPacketTransitionCost windows.window windows.closed windows.inside grade₀
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R₀ grade₀ depth
  have bought := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R₀ grade₀ depth
  have ht : 0 ≤ T := zero_le_one.trans (A.integerPacketTransitionCost_spec windows.window windows.closed windows.inside grade₀).1
  have hg : 0 ≤ fees.1 := zero_le_one.trans bought.1
  have hf : 0 ≤ fees.2 := bought.2.1
  have hm : 0 ≤ mixedMovementPrice T c.determinant fees.2 grade₀ depth := by
    dsimp only [mixedMovementPrice,packetTransitionPrice,packetTransportPrice]; positivity
  have he : 0 ≤ mixedLastPrice T fees.1 c.determinant fees.2 grade₀ depth := by
    dsimp only [mixedLastPrice,packetTransitionPrice,packetTransportPrice]; positivity
  have step : (1+2*(a:ℝ))^degree ≤ (1+2*(b:ℝ))^degree :=
    pow_le_pow_left₀ (by positivity) (by gcongr) degree
  have charge := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step c.cut.2) c.seed.2
  exact ⟨add_le_add (le_refl (c.meanMovement:ℝ)) (mul_le_mul_of_nonneg_left charge hm),
    add_le_add (le_refl (c.meanError:ℝ)) (mul_le_mul_of_nonneg_left charge he)⟩

/-- Evaluate the finite uniform budget on the actual chosen profile.
The bound on occupancy can be fixed before the Gaussian nodes. Both
terminal prices are computed from the same fixed datum. -/
theorem quarticPackets_of_prepaid_grid_history
    (s : stageᵖ 0 U U) (t : stageᵖ 1 (s.output j β basis) U)
    (v : stageᵖ 2 (s.output j β basis) (t.output j β basis))
    (block : TransferBlock) (K₀ E₀ : ℝ)
    (primary : ∀ a z, z ∈ (Lᵖ).obs a → Nonempty (QuarticWeightPrices 0 0 U.weight (Lᵖ).reference ((Lᵖ).chart a) z m
      (Real.sqrt (Lᵖ).amplitude) (Lᵖ).σ (Lᵖ).amplitude (Lᵖ).δ K₀ E₀))
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient) :
    let windows : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let total := earlyMixedTotals (κ := κ) (q := q) j β basis site.atlas windows m dᵖ Rᵖ ratesᵖ
      rawCost.primaryCount.coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    let pack := QuarticPacketFamily.ofWeights ![U.weight,(s.output j β basis).weight,(t.output j β basis).weight,(v.output j β basis).weight]
    ∀ a z, z ∈ (Lᵖ).obs a → Nonempty (QuarticPacketPrices pack (Lᵖ).demand (Lᵖ).reference ((Lᵖ).chart a) z block m
      (Real.sqrt (Lᵖ).amplitude) (Lᵖ).σ (Lᵖ).amplitude (Lᵖ).δ) := by
  intro windows total budget
  have caps := earlyMixedTotals_spec (κ := κ) (q := q) j β basis site.atlas windows m dᵖ Rᵖ ratesᵖ
    rawCost.primaryCount.coefficient.2 K₀ E₀
  refine quarticPackets_of_priced_grid_history j β basis site phase wave r m rawRates rawCost box U cover
    s t v block total.1 total.2 caps.1 ?_ budget ?_
  · intro a z hz
    exact ⟨(primary a z hz).some.enlarge site.positive.le (Real.rpow_nonneg site.positive.le _) caps.2.2.1 caps.2.2.2.1⟩
  · intro i
    rw [mixedChainPrices_eq_early j β basis site.atlas windows Lᵖ rfl rfl]
    have lower := earlyMixedPrice_monotone (κ := κ) (q := q) j β basis site.atlas windows
      (Rᵖ i) (ratesᵖ i) (gradeᵖ i) dᵖ (i.val+2) many
    have bound := caps.2.2.2.2 i
    exact ⟨lower.1.trans bound.1,lower.2.trans bound.2⟩

section FixedMoment
private local instance quarticFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- Fix the cost of a common N-mark Gaussian source from its mass,
compact cutoff, smooth normalized factors and chart prices. Neither
the moment test nor the node positions occur in the choice. -/
def NativeGridSeedCosts.withFixedMomentGaussian (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (windows : MixedPriceGeometry A) (r m N : ℕ) (cut shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let depth := nativeGridFeedbackDepth n r
  let maxOrder := quarticFeedbackOrder m depth
  let chart := returnedVelocityAtlasBudget A windows.window windows.closed windows.inside m depth
  { K with
    primaryCount := ForcingSeedRate.fixed N
    primary := sampledPrimarySeedRate (ForcingSeedRate.fixed N) 1 ((2:ℝ≥0)^(maxOrder+1)*cut*shape) frequency chart maxOrder}

variable {Θ Vₘ : Type*} [MeasurableSpace Θ] [NormedAddCommGroup Vₘ] [InnerProductSpace ℝ Vₘ]
  [FiniteDimensional ℝ Vₘ] {μ : Measure Θ} {φ : Θ → Vₘ} {N : ℕ}
local notation "Key" => (ℕ ⊕ ℕ)
variable (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) («D» : Θ → FixedGaussianMaterial base)
  (rule : PositiveMomentRule μ φ N) (other : (ℕ ⊕ ℕ) → M → ℝ) (oldWave : (ℕ ⊕ ℕ) → ℝ)
local notation "φₘ" => fixedGaussianMaterial_phases base «D» rule other
local notation "λₘ" => fixedGaussianMaterial_waves base «D» rule oldWave
local notation "Lₘ" => base.withMaterialPhases φₘ λₘ
local notation "wₘ" => (fun t : Fin N ↦ ((«D» (rule.node t)).width:ℝ)^2)
local notation "cellsₘ" => (fixedLabelCells N)
local notation "marks" => ((FixedGaussianMaterial.family «D»).select rule.node)
local notation "winₘ" => (⟨base.window,base.closed,base.inside⟩ : MixedPriceGeometry base.atlas)
variable (cut₀ shape₀ freq₀ : ℝ≥0) (rawFee : NativeGridSeedCosts)
local notation "rawₘ" => rawFee.withFixedMomentGaussian base.atlas winₘ r m N cut₀ shape₀ freq₀
local notation "Qₘ" => (rawₘ).physicalAtlasPrices base.atlas base.window base.closed base.inside r m
local notation "Rₘ" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "Pₘ" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m Rₘ Qₘ (nativeGridCountRate «ι» n)
local notation "cₘ" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m dᵖ Rₘ Qₘ (nativeGridCountRate «ι» n) Pₘ
local notation "capₘ" => prepaidGridCap (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m dᵖ Rₘ Qₘ
local notation "bookₘ" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis m dᵖ Rₘ Qₘ (nativeGridCountRate «ι» n)
local notation "orderₘ" => quarticFeedbackOrder m dᵖ
local notation "unitWidth" => (⟨1,one_pos⟩ : Pos)
variable {K₀ E₀ : ℝ}
variable (prim : SampledPrimaryCosts (fixedLabelCells N) rule.indexMass id
  ((FixedGaussianMaterial.family «D»).select rule.node)
  (fun t : Fin N ↦ ((«D» (rule.node t)).width:ℝ)^2)
  (base.withMaterialPhases (fixedGaussianMaterial_phases base «D» rule other)
    (fixedGaussianMaterial_waves base «D» rule oldWave)) m (nativeGridFeedbackDepth n r) K₀ E₀)
local notation "componentsₘ" => prim.components cellsₘ rule.indexMass id marks wₘ
local notation "Uₘ" => (componentsₘ).selected
local notation "coverₘ" => fixedGaussianMaterial_primaryCover base «D» rule other oldWave prim
local notation "sourceₘ" => MaterialGridForcing (q := q) j β basis base φₘ λₘ r m rawRates rawₘ o b box Uₘ coverₘ
local notation "stageₘ" => (fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦ MixedStageInput
  (Cut := Cutsᵖ) (q := q) j β basis Lₘ (Rₘ i) (cₘ i) (gradeᵖ i) dᵖ Uₘ V Z i coverₘ)
local notation "receiptₘ" => MaterialGridReturn j β basis base φₘ λₘ r m rawRates rawₘ box Uₘ coverₘ

/-- All four fields of this physical operation have the same positive
moment rule. The three mixed solves receive the original marked
Gaussian velocities, the actual preceding returns, their primitive
normal means and their own surviving material words. The block charge
uses N chosen before the late spectral rule, without an occupancy or
primary velocity-table hypothesis. -/
theorem exists_fixedMoment_priced_quartic
    (stencil : ∀ a x, x ∈ tsupport (base.atlas.part a) → gridCardinalStencil (nativeChart (base.chart a) (o a) b x) ⊆ box)
    (mesh : (b:ℝ) ≤ 1)
    (fit : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pₘ).β → Real.sqrt (base.amplitude^y) ≤ b)
    (width : base.exponent = blockExponent r+2*(Pₘ).β) (small : base.amplitude ≤ capₘ)
    (carried : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a)
    (x : Fin N → ℝ) (radius : ∀ t, ((«D» (rule.node t)).width:ℝ) = Real.sqrt (base.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₘ).β)
    (profile : ∀ t : Fin N, let B := «D» (rule.node t)
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (orderₘ+1) unitWidth univ Z B.cutoff cut₀ ∧
      ForcingJet (orderₘ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape₀ ∧
      ForcingJet (orderₘ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape₀)
    (frequency : ∀ t, ‖(«D» (rule.node t)).frequency‖ ≤ freq₀)
    (firstData : sourceₘ Uₘ Uₘ 0)
    (secondData : ∀ s : stageₘ 0 Uₘ Uₘ, receiptₘ s → Nonempty (sourceₘ (s.output j β basis) Uₘ 1))
    (thirdData : ∀ (s : stageₘ 0 Uₘ Uₘ) (t : stageₘ 1 (s.output j β basis) Uₘ),
      receiptₘ s → receiptₘ t → Nonempty (sourceₘ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ m dᵖ Rₘ cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
        (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  intro total budget
  have many : (coverₘ).countRate ≤ (rawₘ).primaryCount.coefficient := le_rfl
  have loss : ((coverₘ).loss:ℝ) ≤ ((rawₘ).primaryCount.loss:ℝ)*((Pₘ).β+(Pₘ).η) := by change (0:ℝ) ≤ 0*_; simp
  have primary (i : Fin 3) (y : ℝ) (hy : y = blockExponent r ∨ y = blockExponent r+2*(Pₘ).β)
      (a : «ι») (z : X) (hz : z ∈ (Lₘ).obs a) :
      let ell : Pos := ⟨Real.sqrt (base.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      (Lₘ).observedVelocityWindow Uₘ a (orderᵖ i) ell ((bookₘ).2 0) ((Pₘ).β+(Pₘ).η) 0 z := by
    let chart := returnedVelocityAtlasBudget base.atlas base.window base.closed base.inside m dᵖ
    exact (fixedGaussianMaterial_primary_window base «D» rule other oldWave prim orderₘ (orderᵖ i)
      (quarticFeedbackSourceOrder_le m dᵖ i) (blockExponent r) (Pₘ).β (Pₘ).η (blockExponent_pos r).le
      (Pₘ).beta_pos.le (Pₘ).eta_pos.le x radius bands y hy cut₀ shape₀ freq₀ chart profile frequency
      (returnedVelocityAtlasBudget_covers Lₘ m dᵖ i) a z hz).2.2
  obtain ⟨s,_,t,_,v,_⟩ := exists_priced_material_grid_history j β basis base φₘ λₘ r m rawRates rawₘ
    o b box stencil Uₘ coverₘ mesh fit width small many loss carried primary firstData secondData thirdData
  obtain ⟨W,mem,price⟩ := QuarticComponentSolve.exists_weight (componentsₘ).componentSolve
  have same : W = (Uₘ).weight := mem
  subst W
  let pack := QuarticPacketFamily.ofWeights ![(Uₘ).weight,(s.output j β basis).weight,(t.output j β basis).weight,(v.output j β basis).weight]
  refine ⟨pack,rfl,?_⟩
  exact quarticPackets_of_prepaid_grid_history j β basis base φₘ λₘ r m rawRates rawₘ box Uₘ coverₘ
    s t v block K₀ E₀ price many budget

end FixedMoment

#print axioms exists_fixedMoment_priced_quartic
#print axioms finiteNormalMean_observed_jet
#print axioms exists_material_grid_return
#print axioms exists_priced_material_grid_history
#print axioms quarticPackets_of_priced_grid_history
end CriticalEmbedding.Convergence
end
