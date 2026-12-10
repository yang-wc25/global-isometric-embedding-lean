import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-!
# The actual cubic forcing has zero formal mean

The free integer register, before any finite phase quotient, sends each
primary label to 1 or -1. Its quadratic forcing has no coefficient with
either of these readings. The support theorem for the actual second
return transfers this exclusion to its full physical velocities. Both
ordered cubic Grams therefore have zero character on the entire open
chart. This constructs the empty mean provider for the third weight;
the selected nonzero words and the fourth-weight neutral terms remain.
-/

noncomputable section
open Set Function Filter MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Endpoint
open Installation Convergence Convergence.Smoothing Correction.Phase1

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- The original free integer character. No reduction modulo a finite
phase-grid order occurs in this definition. -/
def primaryIntegerCharacter : Row →+ ℤ where
  toFun m := m.sum (fun _ a ↦ a)
  map_zero' := by simp
  map_add' m k := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp] theorem primaryIntegerCharacter_single (a : κ) (k : ℤ) :
    primaryIntegerCharacter (Finsupp.single a k) = k := by
  simp [primaryIntegerCharacter]

private theorem coefficient_zero_of_missed_pairs {A G V : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Finset A) (label : A → G)
    (L R : A → V × V) (m : G)
    (miss : ∀ a ∈ S, ∀ b ∈ S, L a ≠ 0 → R b ≠ 0 →
      m ≠ label a-label b ∧ m ≠ label a+label b) :
    let f := trigGramCoefficients S label (fun a ↦ (L a).1) (fun a ↦ (L a).2)
      (fun a ↦ (R a).1) (fun a ↦ (R a).2)
    f.1 m = 0 ∧ f.2 m = 0 := by
  classical
  intro f
  let evaluate : ((G →₀ ℝ) × (G →₀ ℝ)) →+ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 m,p.2 m), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have zero : evaluate f = 0 := by
    simp only [f,trigGramCoefficients,map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    by_cases left : L a = 0
    · simp [evaluate,left]
    by_cases right : R b = 0
    · simp [evaluate,right]
    obtain ⟨difference,sum⟩ := miss a ha b hb left right
    simp [evaluate,Finsupp.single_apply,difference,sum,Ne.symm difference,Ne.symm sum]
  exact ⟨congrArg Prod.fst zero,congrArg Prod.snd zero⟩

/-- Test the original two rectangular lists of actual velocity slots.
Zero slots require no condition on their labels, and repeated labels
are retained in the coefficient sums. -/
theorem physicalGram_zero_of_no_resonance {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa G) (kb : LiftedWeightCarriers pb G)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : G)
    (miss : ∀ a b, realVelocityCoefficients pa e z u a ≠ 0 →
      realVelocityCoefficients pb e z v b ≠ 0 →
      m ≠ ka.slotLabel a-kb.slotLabel b ∧ m ≠ ka.slotLabel a+kb.slotLabel b) :
    (physicalGramCoefficients ka kb e z u v).1 m = 0 ∧
      (physicalGramCoefficients ka kb e z u v).2 m = 0 := by
  apply coefficient_zero_of_missed_pairs Finset.univ (jointVelocityLabels ka kb)
    (jointLeftVelocity (B := B) pa e z u) (jointRightVelocity (A := A) pb e z v) m
  intro a _ b _ left right
  cases a with
  | inr a => exact (left rfl).elim
  | inl a =>
    cases b with
    | inl b => exact (right rfl).elim
    | inr b => exact miss a b left right

/-- Differentiate the germ of the actual global zero mean, rather than
assigning a zero label to a potentially nonzero velocity. -/
theorem realVelocityCoefficients_none_of_zero_mean {A : QuarticWeight n M}
    (pa : WeightCarrierTable A) (zero : A.mean = 0)
    (e : OpenPartialHomeomorph M X) (z u : X) :
    realVelocityCoefficients pa e z u none = 0 := by
  have velocity : weightChartVelocity e (0 : M → Y) z u = 0 := by
    change (mfderiv IM IY (fun _ : M ↦ (0:Y)) (e.symm z)) (inverseChartTangent e z u) = 0
    simp
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients,weightFourierVelocity,weightRealSlot,weightImagSlot,
      demodulatedVelocity,zero,velocity]

/-- Outside both closed supports the complete returned velocities
vanish, including derivatives of the cutoff and carrier. -/
theorem realVelocityCoefficients_zero_off_support {A : QuarticWeight n M}
    (pa : WeightCarrierTable A) (e : OpenPartialHomeomorph M X) (z u : X) (a : Fin A.count)
    (outside : e.symm z ∉ tsupport (A.realField a) ∪ tsupport (A.imagField a)) :
    realVelocityCoefficients pa e z u (some a) = 0 := by
  have killed (f : M → Y) (off : e.symm z ∉ tsupport f) : weightChartVelocity e f z u = 0 := by
    have germ : f =ᶠ[𝓝 (e.symm z)] (fun _ ↦ (0:Y)) := notMem_tsupport_iff_eventuallyEq.mp off
    have same := germ.mfderiv_eq (I := IM) (I' := IY)
    change (mfderiv IM IY f (e.symm z)) (inverseChartTangent e z u) = 0
    rw [same]
    simp
  have re := killed (A.realField a) (fun h ↦ outside (Or.inl h))
  have im := killed (A.imagField a) (fun h ↦ outside (Or.inr h))
  apply Prod.ext <;> ext c <;>
    simp [realVelocityCoefficients,weightFourierVelocity,weightRealSlot,weightImagSlot,
      demodulatedVelocity,re,im]

private theorem primary_velocity_character {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    (ka : LiftedWeightCarriers pa Row) (zero : A.mean = 0)
    (label : ∀ a, primaryIntegerCharacter (ka.label a) = 1 ∨ primaryIntegerCharacter (ka.label a) = -1)
    (e : OpenPartialHomeomorph M X) (z u : X) (a : Option (Fin A.count))
    (active : realVelocityCoefficients pa e z u a ≠ 0) :
    primaryIntegerCharacter (ka.slotLabel a) = 1 ∨ primaryIntegerCharacter (ka.slotLabel a) = -1 := by
  cases a with
  | none => exact (active (realVelocityCoefficients_none_of_zero_mean pa zero e z u)).elim
  | some a => exact label a

/-- Every coefficient of the quadratic primary Gram whose original
integer character is 1 or -1 is zero in both real quadratures. This
includes both orientations of every possible single primary label. -/
theorem primaryGram_no_single_character {A : QuarticWeight n M} {pa : WeightCarrierTable A}
    (ka : LiftedWeightCarriers pa Row) (zero : A.mean = 0)
    (label : ∀ a, primaryIntegerCharacter (ka.label a) = 1 ∨ primaryIntegerCharacter (ka.label a) = -1)
    (e : OpenPartialHomeomorph M X) (z u v : X) (m : Row)
    (single : primaryIntegerCharacter m = 1 ∨ primaryIntegerCharacter m = -1) :
    (physicalGramCoefficients ka ka e z u v).1 m = 0 ∧
      (physicalGramCoefficients ka ka e z u v).2 m = 0 := by
  apply physicalGram_zero_of_no_resonance ka ka e z u v m
  intro a b left right
  have first := primary_velocity_character ka zero label e z u a left
  have second := primary_velocity_character ka zero label e z v b right
  constructor
  · intro same
    have read := congrArg primaryIntegerCharacter same
    rw [map_sub] at read
    omega
  · intro same
    have read := congrArg primaryIntegerCharacter same
    rw [map_add] at read
    omega

/-- The actual support ancestry forces every second-return slot at a
single primary character to have zero full velocity. The source is
tested somewhere in the same open observation, not just at the point
where its value may vanish. -/
theorem quadraticReturn_no_single_velocity {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row)
    (zero : A.mean = 0)
    (label : ∀ a, primaryIntegerCharacter (ka.label a) = 1 ∨ primaryIntegerCharacter (ka.label a) = -1)
    (e : OpenPartialHomeomorph M X) (O : Set X)
    (uses : PhysicalReturnUsesSource kb e O (fun u v z ↦ -physicalGramCoefficients ka ka e z u v))
    (z : X) (hz : z ∈ O) (u : X) (b : Fin B.count)
    (single : primaryIntegerCharacter (kb.label b) = 1 ∨ primaryIntegerCharacter (kb.label b) = -1) :
    realVelocityCoefficients pb e z u (some b) = 0 := by
  by_cases active : e.symm z ∈ tsupport (B.realField b) ∪ tsupport (B.imagField b)
  · exfalso
    rcases uses z hz b active with trivial | ⟨w,hw,a,c,present⟩
    · simp [trivial] at single
    · have negSingle : primaryIntegerCharacter (-kb.label b) = 1 ∨ primaryIntegerCharacter (-kb.label b) = -1 := by
        rw [map_neg]
        omega
      have positive := primaryGram_no_single_character ka zero label e w a c (kb.label b) single
      have negative := primaryGram_no_single_character ka zero label e w a c (-kb.label b) negSingle
      simp [positive.1,positive.2,negative.1,negative.2] at present
  · exact realVelocityCoefficients_zero_off_support pb e z u b active

/-- Both equal and opposite resonances are absent in the original
ordered primary/second-return Gram. The second-return smooth mean is
allowed to be nonzero: the first mean is zero and a primary has a
nonzero integer character. -/
theorem primary_quadraticReturn_gram_zero {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row)
    (zero : A.mean = 0)
    (label : ∀ a, primaryIntegerCharacter (ka.label a) = 1 ∨ primaryIntegerCharacter (ka.label a) = -1)
    (e : OpenPartialHomeomorph M X) (O : Set X)
    (uses : PhysicalReturnUsesSource kb e O (fun u v z ↦ -physicalGramCoefficients ka ka e z u v))
    (z : X) (hz : z ∈ O) (u v : X) :
    (physicalGramCoefficients ka kb e z u v).1 0 = 0 ∧
      (physicalGramCoefficients ka kb e z u v).2 0 = 0 := by
  apply physicalGram_zero_of_no_resonance ka kb e z u v 0
  intro a b left right
  have first := primary_velocity_character ka zero label e z u a left
  have second : ¬(primaryIntegerCharacter (kb.slotLabel b) = 1 ∨ primaryIntegerCharacter (kb.slotLabel b) = -1) := by
    cases b with
    | none => simp [LiftedWeightCarriers.slotLabel]
    | some b =>
      intro single
      exact right (quadraticReturn_no_single_velocity ka kb zero label e O uses z hz v b single)
  constructor
  · intro same
    have read := congrArg primaryIntegerCharacter same
    rw [map_zero,map_sub] at read
    omega
  · intro same
    have read := congrArg primaryIntegerCharacter same
    rw [map_zero,map_add] at read
    omega

/-- Whole-chart cubic identity for the same physical site, lower
weight and carrier register. No averaging over a finite phase grid
is used to infer this free integer zero character. -/
theorem cubic_formalMean_eq_zero (L : Site) (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (uses : L.uses V (L.forcing U U U 0))
    (b : «ι») (u v : X) :
    EqOn (fun z ↦ (mixedChartLift L U V Z 1).formalMean b (L.chart b) u v z)
      (fun _ ↦ (0:ℝ)) (L.chart b).target := by
  intro z hz
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := V.carriers (L.phase b) (L.wavelength b)
  have label (a : Fin U.weight.count) :
      primaryIntegerCharacter (ka.label a) = 1 ∨ primaryIntegerCharacter (ka.label a) = -1 := by
    change primaryIntegerCharacter (U.label a) = 1 ∨ primaryIntegerCharacter (U.label a) = -1
    rcases cover.label a with pos | neg
    · rw [pos]
      simp
    · rw [neg]
      simp
  have inherited : PhysicalReturnUsesSource kb (L.chart b) (L.chart b).target
      (fun a c w ↦ -physicalGramCoefficients ka ka (L.chart b) w a c) := by
    have original := uses b (L.chart b).target (L.chart b).open_target Subset.rfl
    have eq : L.forcing U U U 0 b = (fun a c w ↦ -physicalGramCoefficients ka ka (L.chart b) w a c) := by
      funext a c w
      rfl
    rw [eq] at original
    exact original
  have left := (primary_quadraticReturn_gram_zero ka kb zero label (L.chart b) (L.chart b).target inherited z hz u v).1
  have reversed := (primary_quadraticReturn_gram_zero ka kb zero label (L.chart b) (L.chart b).target inherited z hz v u).1
  have right : (physicalGramCoefficients kb ka (L.chart b) z u v).1 0 = 0 :=
    (physicalGram_zero_transpose kb ka (L.chart b) z u v).trans reversed
  change -((physicalGramCoefficients ka kb (L.chart b) z u v).1 0+
    (physicalGramCoefficients kb ka (L.chart b) z u v).1 0) = 0
  rw [left,right]
  simp

section ActualStage
variable {J S F Cut : Type*} {q : ℕ} [Fintype «ι»] [T2Space M] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]

/-- Apply the identity to any actual first mixed return. Its existing
support theorem supplies the ancestry; its chosen nonzero words,
quadratures and mean summands are left intact. -/
theorem actual_second_return_cubic_mean (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (L : Site) (R : MixedInverseRates) (c : MixedStageRates) (m depth : ℕ)
    (U Z : Weight) (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (stage : MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U U U 0 cover)
    (b : «ι») (u v : X) :
    EqOn (fun z ↦ (mixedChartLift L U (stage.output j β basis) Z 1).formalMean b (L.chart b) u v z)
      (fun _ ↦ (0:ℝ)) (L.chart b).target :=
  cubic_formalMean_eq_zero L U _ Z cover zero (stage.uses_source j β basis) b u v

end ActualStage

private def zero_jet_on_open {f : X → ℝ} {O : Set X} (openO : IsOpen O) {z : X}
    (hz : z ∈ O) (zero : EqOn f (fun _ ↦ (0:ℝ)) O) (k : ℕ) (δ : ℝ) :
    QuarticComponentJet f z k δ 0 := by
  refine ⟨O,openO,hz,contDiffWithinAt_const.congr_of_mem (fun _ h ↦ zero h) hz,?_⟩
  rw [zero.iteratedFDerivWithin k hz]
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]

private theorem zero_mean_observation_price (z : X) (m : ℕ) (δ : ℝ) :
    meanObservationPrice (fun _ : X ↦ (0:Y)) z m δ = 0 := by
  have jets (k : ℕ) : ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : X →L[ℝ] Y)) z‖ = 0 := by
    cases k with
    | zero => simp
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  simp [meanObservationPrice,jets]

section MaterialGrid
variable {J S F : Type*} {q : ℕ} [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave

/-- The original third-weight material grid requires no smooth mean
position. Its continuum, sampling and normal errors are all proved zero
on the full chart, while the nonzero grid words are constructed by the
unchanged material forcing supplier. -/
def cubicMaterialGridMeanData (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (uses : (L).uses V ((L).forcing U U U 0)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z 1 := by
  let means : Fin 0 → QuarticMeanField n M := fun a ↦ Fin.elim0 a
  have field : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by
    simp [finiteNormalMean]
  refine {
    count := 0
    summands := means
    value := fun _ _ ↦ 0
    error := fun _ _ _ ↦ 0
    movement := ?_
    remaining := ?_
    paidPosition := ?_
    paidError := ?_
    jets := ?_ }
  · intro a z hz
    rw [field]
    simpa only [Function.comp_def,Pi.zero_apply] using (zero_mean_observation_price (n := n) z _ (L).δ).le
  · intro a z hz k hk u v
    let e := (L).chart a
    have inside : z ∈ e.target := nativeOuterCutoff_support_in_chart ((L).atlas.supportCutoff a) _ _ hz
    have formal := cubic_formalMean_eq_zero L U V Z cover zero uses a u v
    refine ⟨e.target,(fun t ↦ Fin.elim0 t),(fun _ ↦ (0:ℝ)),0,0,e.open_target,inside,?_,by simp,?_,?_⟩
    · intro t
      exact Fin.elim0 t
    · exact ⟨zero_jet_on_open e.open_target inside (by intro x hx; simpa using formal hx) k (L).δ⟩
    · exact ⟨zero_jet_on_open e.open_target inside (by intro x hx; simp) k (L).δ⟩
  · intro a z hz
    simp only [mul_zero]
    exact mul_nonneg (rawCost.meanMovement 1).property
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro a z hz k hk
    simp only [mul_zero]
    exact mul_nonneg (rawCost.meanError 1).property (Real.rpow_nonneg site.positive.le _)
  · intro l hl a z hz
    refine ⟨fun _ ↦ (0:ℝ),⟨by simp,?_⟩,?_⟩
    · let d := nativeGridFeedbackDepth n r
      let Q := rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let R := fun i : Fin 3 ↦ (rawRates i).buffered
      let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
      simp only [Finset.sum_const_zero]
      have hδ : 0 ≤ (L).δ := Real.rpow_nonneg site.positive.le _
      exact (rawCost.mean l).value_nonneg site.positive.le hδ (P.β+P.η) (l.val+1)
    · intro t
      exact Fin.elim0 t

@[simp] theorem cubicMaterialGridMeanData_count (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (uses : (L).uses V ((L).forcing U U U 0)) :
    (cubicMaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z cover zero uses).count = 0 := rfl

/-- A genuine first return supplies the entire ancestry hypothesis of
the empty cubic mean provider. No assumption on its own smooth mean is
needed, and no modification is made to that earlier field. -/
def actualSecondReturn_cubicMeanData {Cut : Type*} [DecidableEq Cut]
    (R : MixedInverseRates) (c : MixedStageRates) (grade depth : ℕ) (U Z : Weight)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (stage : MixedStageInput (Cut := Cut) (q := q) j β basis L R c grade depth U U U 0 cover) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U (stage.output j β basis) Z 1 :=
  cubicMaterialGridMeanData j β basis site phase wave r m rawRates rawCost U _ Z cover zero (stage.uses_source j β basis)

end MaterialGrid

section Sampled
variable {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [Fintype «ι»]
  {rad : ℝ}
variable (cells : MeanSamplingCells Θ rad) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (G : GlobalSamplingPrimary Θ n M) (wave : Fin cells.count → ℝ)
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {m depth : ℕ} {K fee : ℝ}

/-- The empty initial mean is a literal field identity of the sampled
primary constructor, including zero cell mass and an empty index set. -/
@[simp] theorem SampledPrimaryCosts.selected_mean_zero
    (cost : SampledPrimaryCosts cells law pick G wave site m depth K fee) :
    (cost.components cells law pick G wave).selected.weight.mean = 0 := rfl

/-- Apply the cubic identity directly to the original sampled primary.
Its source supports and any repeated or opposite labels are read from
the original cover, and both later physical fields keep their labels. -/
theorem SampledPrimaryCosts.cubic_formalMean_zero
    (cost : SampledPrimaryCosts cells law pick G wave site m depth K fee)
    (cover : MixedPrimaryCover site (cost.components cells law pick G wave).selected)
    (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (uses : site.uses V (site.forcing (cost.components cells law pick G wave).selected
      (cost.components cells law pick G wave).selected (cost.components cells law pick G wave).selected 0))
    (b : «ι») (u v : X) :
    EqOn (fun z ↦ (mixedChartLift site (cost.components cells law pick G wave).selected V Z 1).formalMean
      b (site.chart b) u v z) (fun _ ↦ (0:ℝ)) (site.chart b).target :=
  cubic_formalMean_eq_zero site _ V Z cover rfl uses b u v

/-- The actual sampled primary supplies the zero-mean field hypothesis
of the material grid constructor by reduction. The later site's global
phase register and every earlier returned field are the original ones. -/
def SampledPrimaryCosts.cubicMeanData {J S F : Type*} {q : ℕ}
    [DecidableEq «ι»] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (baseSite : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (registerWave : (ℕ ⊕ ℕ) → ℝ) (r targetGrade : ℕ)
    (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (cost : SampledPrimaryCosts cells law pick G wave (baseSite.withMaterialPhases phase registerWave) m depth K fee)
    (cover : MixedPrimaryCover (baseSite.withMaterialPhases phase registerWave)
      (cost.components cells law pick G wave).selected)
    (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (uses : (baseSite.withMaterialPhases phase registerWave).uses V
      ((baseSite.withMaterialPhases phase registerWave).forcing (cost.components cells law pick G wave).selected
        (cost.components cells law pick G wave).selected (cost.components cells law pick G wave).selected 0)) :
    MaterialGridMeanData (q := q) j β basis baseSite phase registerWave r targetGrade rawRates rawCost
      (cost.components cells law pick G wave).selected V Z 1 :=
  cubicMaterialGridMeanData j β basis baseSite phase registerWave r targetGrade rawRates rawCost
    _ V Z cover rfl uses

end Sampled
end CriticalEmbedding.Endpoint
end
