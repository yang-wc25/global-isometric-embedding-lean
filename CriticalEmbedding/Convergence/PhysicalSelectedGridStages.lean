import CriticalEmbedding.Endpoint.CubicPrimaryMean
import CriticalEmbedding.Convergence.PhysicalMaterialGridGeometry
import CriticalEmbedding.Convergence.PhysicalPrimaryProfileBudgets

/-! Buy exactly the surviving physical cut/word pairs. A geometric
word is requested only under its actual membership proof; the finite
index of a globally empty spectrum is empty throughout. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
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



section Slots
variable {Cut S₀ F₀ : Type*} [Fintype Cut] [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
  [FiniteDimensional ℝ S₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
local notation "Word₀" => MixedIntegerWord κ «ι» S₀ F₀ n q

/-- Substitute the source chart, label and material register into one
actual selected geometric word. There is no extension off the
dependent subtype of selected rows. -/
def selectedGridWord (L : Site) (labels : Cut → Finset Row) (origin : Cut → «ι»)
    (geometry : (c : Cut) → ↥(labels c) → Word₀) (a : Fin (Fintype.card (MixedGridEntries labels))) : Word₀ :=
  let entry := mixedGridIndex labels a
  { geometry entry.1 entry.2 with
    source := origin entry.1
    label := entry.2.val
    phase := L.phase (origin entry.1)
    wavelength := L.wavelength (origin entry.1) }

/-- The real signed principal sum over the dependent selected pairs.
The single-word identity is applied separately to the actual word at
its selected slot; the earlier Fourier expansion uses only the spectrum. -/
theorem selectedGrid_physical_principal_sum (site : Site) (phase : κ → M → ℝ) (wavelength : κ → ℝ)
    (U B C : Weight) (i : Fin 3) (origin : Cut → «ι») (P : Cut → Finset κ) (O : Cut → Set X)
    («π» : SmoothPartitionOfUnity Cut IM M univ) (j : S₀ ≃ₗ[ℝ] SymmetricSquare X) :
    let L := site.withMaterialPhases phase wavelength
    let f := fun c ↦ L.forcing U B C i (origin c)
    let S := fun c ↦ selectedReturnWordSet (P c) (i.val+2) (O c) (f c)
    ∀ geometry : (c : Cut) → ↥(S c) → Word₀,
    (∀ c y, y ∈ O c → ∀ u v, IntegerTableOn (P c) (i.val+2) (f c u v y)) →
    (∀ c x, «π» c x ≠ 0 → x ∈ (L.chart (origin c)).source ∧ L.chart (origin c) x ∈ O c) →
    (∀ c m, O c ⊆ (geometry c m).domain) →
    ∀ (b : «ι») (z u v : X), z ∈ (L.chart b).target →
    let θ := materialIntegerAngle (L.phase b) (L.wavelength b) z
    let obs := fun u v ↦ L.forcing U B C i b u v z
    let W := fun a : Fin (Fintype.card (MixedGridEntries S)) ↦
      let c := mixedGridCell S a
      let raw := selectedGridWord L S origin geometry a
      raw.withFoldedSource j L U B C i (fun y ↦ «π» c ((L.chart (origin c)).symm y))
    (trigRealize θ (obs u v)+trigRealize θ (obs v u))/2-
      (∑ a, (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z*
        observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain
          (integerReturnPrincipal j (W a).forcing) u v z).re) = ((obs u v).1 0+(obs v u).1 0)/2 := by
  classical
  intro L f S geometry words covered domains b z u v hz θ obs W
  let x := (L.chart b).symm z
  let center := fun c ↦ L.chart (origin c) x
  let J := fun c ↦ fderiv ℝ ((L.chart (origin c) : M → X) ∘ ((L.chart b).symm : X → M)) z
  let t := fun (u v : X) (a : Fin (Fintype.card (MixedGridEntries S))) ↦
    let c := mixedGridCell S a
    let m := mixedGridLabel S a
    «π» c x*(materialIntegerPhase m (L.phase (origin c)) (L.wavelength (origin c)) (center c)*
      foldedIntegerSource (f c (J c u) (J c v) (center c)) m).re
  have each (u v : X) : trigRealize θ (obs u v) = (obs u v).1 0+∑ a, t u v a :=
    mixedGrid_physical_fourier_sum site phase wavelength U B C i origin P O «π» words covered b z u v hz
  let term := fun a ↦ (observedIntegerCarrier (L.chart (W a).source) (L.chart b) (W a).domain (W a).carrier z*
    observedIntegerPrincipal (L.chart (W a).source) (L.chart b) (W a).domain (integerReturnPrincipal j (W a).forcing) u v z).re
  have sym (a) : term a = (t u v a+t v u a)/2 := by
    let entry := mixedGridIndex S a
    let W₀ := geometry entry.1 entry.2
    exact mixedGrid_observed_principal L j U B C i «π» S origin (fun _ _ ↦ W₀) a (fun x active ↦
      ⟨(covered _ x active).1,domains entry.1 entry.2 (covered _ x active).2⟩) b z u v hz
  have ledger : (∑ a, term a) = ((∑ a, t u v a)+(∑ a, t v u a))/2 := by
    calc
      _ = ∑ a, (t u v a+t v u a)/2 := Finset.sum_congr rfl (fun a _ ↦ sym a)
      _ = _ := by rw [← Finset.sum_add_distrib,Finset.sum_div]
  change (trigRealize θ (obs u v)+trigRealize θ (obs v u))/2-(∑ a,term a) = _
  rw [each u v,each v u,ledger]
  ring

end Slots

section Spectrum
variable {Cut : Type*}

/-- Read the old physical alphabet on an open chart sector before introducing
any new material geometry. This applies even when no label survives. -/
theorem physicalGrid_source_spectrum (L : Site) (U V Z : Weight) (i : Fin 3) (P : MixedPrimaryCover L U)
    (origin : Cut → «ι») (window : Cut → Set X) (openWindow : ∀ c, IsOpen (window c))
    (inTarget : ∀ c, window c ⊆ (L.chart (origin c)).target)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0)) (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    let palette := fun c ↦ fourierCellPrimaryPalette L U P (origin c) (window c)
    ∀ c y, y ∈ window c → ∀ u v, IntegerTableOn (palette c) (i.val+2) (L.forcing U V Z i (origin c) u v y) := by
  classical
  intro palette
  have primary (c) (y) (hy : y ∈ window c) (a) (active : (L.chart (origin c)).symm y ∈
      tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a)) :
      U.label a ∈ integerPrimaryWords (palette c) 1 := by
    have body : (L.chart (origin c)).symm y ∈ (L.chart (P.source a)).symm '' P.body a :=
      active.elim (fun h ↦ P.realBody a h) (fun h ↦ P.imagBody a h)
    have mem : P.primary a ∈ palette c :=
      Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,body⟩,rfl⟩
    exact integerPrimaryWords_of_letter ((mem_integerPrimaryLetters (palette c) _).2
      (Or.inr ⟨P.primary a,mem,P.label a⟩))
  have second (h : 1 ≤ i.val) (c) (y) (hy : y ∈ window c) (a) (active : (L.chart (origin c)).symm y ∈
      tsupport (V.weight.realField a) ∪ tsupport (V.weight.imagField a)) :
      V.label a ∈ integerPrimaryWords (palette c) 2 := by
    exact grid_returned_label L V U U U 0 (palette c) (origin c) (window c)
      (priorB h (origin c) (window c) (openWindow c) (inTarget c))
      (fun z hz ↦ grid_velocities L U (palette c) 1 (origin c) z (primary c z hz))
      (fun bad ↦ by omega) (fun bad ↦ by omega) y hy a active
  have third (h : 2 ≤ i.val) (c) (y) (hy : y ∈ window c) (a) (active : (L.chart (origin c)).symm y ∈
      tsupport (Z.weight.realField a) ∪ tsupport (Z.weight.imagField a)) :
      Z.label a ∈ integerPrimaryWords (palette c) 3 := by
    exact grid_returned_label L Z U V U 1 (palette c) (origin c) (window c)
      (priorC h (origin c) (window c) (openWindow c) (inTarget c))
      (fun z hz ↦ grid_velocities L U (palette c) 1 (origin c) z (primary c z hz))
      (fun _ z hz ↦ grid_velocities L V (palette c) 2 (origin c) z (second (by omega) c z hz))
      (fun bad ↦ by omega) y hy a active

  intro c y hy u v
  let b := origin c
  let p := palette c
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := V.carriers (L.phase b) (L.wavelength b)
  let kc := Z.carriers (L.phase b) (L.wavelength b)
  have one := grid_velocities L U p 1 b y (primary c y hy)
  have two (need : 1 ≤ i.val) := grid_velocities L V p 2 b y (second need c y hy)
  have three (need : 2 ≤ i.val) := grid_velocities L Z p 3 b y (third need c y hy)
  fin_cases i
  · exact (physicalGram_integerTableOn ka ka p 1 1 _ y u v (one u) (one v)).neg
  · exact ((physicalGram_integerTableOn ka kb p 1 2 _ y u v (one u) (two (by decide) v)).add
      (physicalGram_integerTableOn kb ka p 2 1 _ y u v (two (by decide) u) (one v))).neg
  · exact (quartic_physical_integer_word_tables ka kb kc p _ y u v one (two (by decide)) (three (by decide))).2.2

end Spectrum

private theorem primary_character_on_cover (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (a : Fin U.weight.count) : primaryIntegerCharacter (U.label a) = 1 ∨
      primaryIntegerCharacter (U.label a) = -1 := by
  rcases cover.label a with pos | neg
  · rw [pos]
    simp
  · rw [neg]
    simp

/-- A surviving quadratic label has a nonzero folded source somewhere on
its original cell. Neither orientation of a single character can survive. -/
theorem selected_quadratic_label_no_single_character (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (b : «ι») (P : Finset κ) (O : Set X) (l : Row)
    (selected : l ∈ selectedReturnWordSet P 2 O (L.forcing U U U 0 b)) :
    ¬(primaryIntegerCharacter l = 1 ∨ primaryIntegerCharacter l = -1) := by
  intro single
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
  let ka := U.carriers (L.phase b) (L.wavelength b)
  change foldedIntegerSource (-physicalGramCoefficients ka ka (L.chart b) z u v) l ≠ 0 at active
  have opposite : primaryIntegerCharacter (-l) = 1 ∨ primaryIntegerCharacter (-l) = -1 := by
    rw [map_neg]
    omega
  have pos := primaryGram_no_single_character ka zero (primary_character_on_cover L U cover)
    (L.chart b) z u v l single
  have neg := primaryGram_no_single_character ka zero (primary_character_on_cover L U cover)
    (L.chart b) z u v (-l) opposite
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [pos.1,pos.2,neg.1,neg.2] at present

/-- Global exclusion of the two primary characters in the installed label
list kills the cubic mean, including the terms involving the smooth
quadratic position. This comparison can be made in every observer. -/
theorem cubic_formalMean_zero_of_quadratic_labels (L : Site) (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0)
    (labels : ∀ a, ¬(primaryIntegerCharacter (V.label a) = 1 ∨ primaryIntegerCharacter (V.label a) = -1))
    (b : «ι») (u v z : X) :
    (mixedChartLift L U V Z 1).formalMean b (L.chart b) u v z = 0 := by
  let ka := U.carriers (L.phase b) (L.wavelength b)
  let kb := V.carriers (L.phase b) (L.wavelength b)
  have cross (p q : X) : (physicalGramCoefficients ka kb (L.chart b) z p q).1 0 = 0 := by
    refine (physicalGram_zero_of_no_resonance ka kb (L.chart b) z p q 0 ?_).1
    intro a c active _
    have first : primaryIntegerCharacter (ka.slotLabel a) = 1 ∨ primaryIntegerCharacter (ka.slotLabel a) = -1 := by
      cases a with
      | none => exact (active (realVelocityCoefficients_none_of_zero_mean _ zero (L.chart b) z p)).elim
      | some a => exact primary_character_on_cover L U cover a
    have second : ¬(primaryIntegerCharacter (kb.slotLabel c) = 1 ∨
        primaryIntegerCharacter (kb.slotLabel c) = -1) := by
      cases c with
      | none => simp [LiftedWeightCarriers.slotLabel]
      | some c => exact labels c
    constructor
    · intro same
      have read := congrArg primaryIntegerCharacter same
      rw [map_zero,map_sub] at read
      omega
    · intro same
      have read := congrArg primaryIntegerCharacter same
      rw [map_zero,map_add] at read
      omega
  have right := (physicalGram_zero_transpose kb ka (L.chart b) z u v).trans (cross v u)
  change -((physicalGramCoefficients ka kb (L.chart b) z u v).1 0+
    (physicalGramCoefficients kb ka (L.chart b) z u v).1 0) = 0
  rw [cross u v,right]
  simp

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite κ «ι» n M)) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "book" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n)
local notation "rates" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q (nativeGridCountRate «ι» n) P
local notation "cap" => prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q
local notation "order" => quarticFeedbackSourceOrder m d
local notation "grade" => quarticFeedbackBase m d
local notation "coarse" => (blockExponent r)
local notation "fine" => (blockExponent r+2*(P).β)
local notation "coarseRadius" => Real.sqrt (site.amplitude^coarse)

/-- A first output carrying the surviving quadratic labels supplies the
empty cubic mean on the material grid, with its original field and
carrier list. Its words can come from different charts and cells. -/
def selectedQuadratic_cubicMeanData (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0)
    (selected : ∀ a, ∃ (b : «ι») (alphabet : Finset κ) (O : Set X),
      V.label a ∈ selectedReturnWordSet alphabet 2 O ((L).forcing U U U 0 b)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z 1 := by
  let means : Fin 0 → QuarticMeanField n M := fun a ↦ Fin.elim0 a
  have field : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by simp [finiteNormalMean]
  have labels (a : Fin V.weight.count) :
      ¬(primaryIntegerCharacter (V.label a) = 1 ∨ primaryIntegerCharacter (V.label a) = -1) := by
    obtain ⟨b,alphabet,O,hit⟩ := selected a
    exact selected_quadratic_label_no_single_character L U cover zero b alphabet O (V.label a) hit
  have formal := cubic_formalMean_zero_of_quadratic_labels L U V Z cover zero labels
  have zeroJet (z : X) (k : ℕ) :
      Nonempty (QuarticComponentJet (fun _ : X ↦ (0:ℝ)) z k (L).δ 0) := by
    refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
  refine { count := 0, summands := means, value := fun _ _ ↦ 0, error := fun _ _ _ ↦ 0,
           movement := ?_, remaining := ?_, paidPosition := ?_, paidError := ?_, jets := ?_ }
  · intro a z hz
    rw [field]
    have jets (k : ℕ) : ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : X →L[ℝ] Y)) z‖ = 0 := by
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    have free : meanObservationPrice (fun _ : X ↦ (0:Y)) z (grade 1) (L).δ = 0 := by
      simp [meanObservationPrice,jets]
    simpa only [Function.comp_def,Pi.zero_apply] using free.le
  · intro a z hz k hk u v
    refine ⟨univ,(fun t ↦ Fin.elim0 t),(fun _ ↦ (0:ℝ)),0,0,isOpen_univ,mem_univ _,?_,by simp,?_,?_⟩
    · intro t
      exact Fin.elim0 t
    · simpa only [formal,sub_zero] using zeroJet z k
    · simpa using zeroJet z k
  · intro a z hz
    simp only [mul_zero]
    exact mul_nonneg (rawCost.meanMovement 1).property
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro a z hz k hk
    simp only [mul_zero]
    exact mul_nonneg (rawCost.meanError 1).property (Real.rpow_nonneg site.positive.le _)
  · intro l hl a z hz
    refine ⟨fun _ ↦ (0:ℝ),⟨by simp,?_⟩,?_⟩
    · simp only [Finset.sum_const_zero]
      have hδ : 0 ≤ (L).δ := Real.rpow_nonneg site.positive.le _
      exact (rawCost.mean l).value_nonneg site.positive.le hδ τ (l.val+1)
    · intro t
      exact Fin.elim0 t

@[simp] theorem selectedQuadratic_cubicMeanData_count (U V Z : Weight) (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0)
    (selected : ∀ a, ∃ (b : «ι») (alphabet : Finset κ) (O : Set X),
      V.label a ∈ selectedReturnWordSet alphabet 2 O ((L).forcing U U U 0 b)) :
    (selectedQuadratic_cubicMeanData (q := q) j β basis site phase wave r m rawRates rawCost
      U V Z cover zero selected).count = 0 := rfl

/-- The component assembly indexed by the actual quadratic grid entries
inherits each selected label from its own cell. The smooth mean and both
quadratures of this first return remain the supplied components. -/
def selectedGridComponents_cubicMeanData {Cut : Type*} [Fintype Cut]
    (U Z : Weight) (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (origin : Cut → «ι») (palette : Cut → Finset κ) (cell : Cut → Set X) :
    let labels := fun c ↦ selectedReturnWordSet (palette c) 2 (cell c) ((L).forcing U U U 0 (origin c))
    let count := Fintype.card (MixedGridEntries labels)
    ∀ («D» : QuarticComponentData n «ι» count) (mean : QuarticMeanField n M) (modes : Fin count → QuarticModeField n M),
      MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U
        ⟨QuarticWeight.fromComponents «D».wavelength mean modes,mixedGridLabel labels⟩ Z 1 := by
  intro labels count «D» mean modes
  apply selectedQuadratic_cubicMeanData j β basis site phase wave r m rawRates rawCost U _ Z cover zero
  intro a
  let entry := mixedGridIndex labels a
  exact ⟨origin entry.1,palette entry.1,cell entry.1,entry.2.property⟩

variable (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
local notation "Cuts" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))

/-- Source chart and outer body of each finished word on its selected physical cell. -/
abbrev SelectedGridWordLocations {count : ℕ} (cut : Fin count → Cuts)
    (words : Fin count → MixedIntegerWord κ «ι» S F n q) : Prop :=
  ∀ a, (words a).source = (cut a).val.1 ∧
    (words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b (cut a).val.1 (cut a).val.2

local notation "partition" => physicalGridPartition site.atlas site.center site.scale o b box enough
local notation "body" => (fun t : Cuts ↦ physicalGridSourceBody site.atlas site.center site.scale o b t.val.1 t.val.2)
local notation "search" => (fun t : Cuts ↦ nativeGridPaletteWindow L o b t.val.1 t.val.2)
variable (U : (MixedPhysicalWeight κ n M))
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "palette" => (fun t : Cuts ↦ fourierCellPrimaryPalette L U cover t.val.1 (search t))

section SelectedAssembly
variable (V Z : (MixedPhysicalWeight κ n M)) (i : Fin 3)
local notation "base" => (fun c : Cuts ↦ c.val.1)
local notation "labels" => (fun c : Cuts ↦ selectedReturnWordSet (palette c) (i.val+2) (body c) ((L).forcing U V Z i (base c)))
local notation "slotCount" => Fintype.card (MixedGridEntries labels)
local notation "cell" => mixedGridCell labels
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Geo" => ((c : Cuts) → ↥(labels c) → Word)
local notation "F0" => (mixedChartSelection (L).demand U V Z (L).phase (L).wavelength i)
local notation "lift0" => (mixedChartLift L U V Z i)
variable (geometry :
  let material := site.withMaterialPhases phase wave
  (c : ↥(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) →
    ↥(selectedReturnWordSet
      (fourierCellPrimaryPalette material U cover c.val.1 (nativeGridPaletteWindow material o b c.val.1 c.val.2))
      (i.val+2) (physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2)
      (material.forcing U V Z i c.val.1)) → MixedIntegerWord κ «ι» S F n q)
local notation "raw" => selectedGridWord L labels base geometry
local notation "mask" => (fun (a : Fin slotCount) (y : X) ↦ partition (cell a) (((L).chart (raw a).source).symm y))
local notation "words" => (fun a : Fin slotCount ↦ (raw a).prepaidMaterialCell j L U V Z i (mask a) (order i)
    ((Q).mask i) ((book).2 0) ((book).2 1) ((book).2 2) τ)
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) (grade i) d
variable (meanData : MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z i)
local notation "gridDataₚ" => mixedComponentData words j (L).chart d (grade i) (L).slope (L).amplitude (fees).1 (fees).2
  ((L).transition (grade i)) (L).δ meanData.value meanData.error

/-- Subtract the selected nonzero principals from the full physical
Gram and recover its zero Fourier coefficient in each native chart. -/
theorem selectedGrid_principal_remainder
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (domains : ∀ c l, body c ⊆ (geometry c l).domain) (a : «ι») (u v : X) :
    EqOn (fun z ↦ (F0).observed a ((L).chart a) z u v-(lift0).formalMean a ((L).chart a) u v z-
      ∑ h, ((gridDataₚ).carrier a h z*(gridDataₚ).principal a h u v z).re) 0 ((L).chart a).target := by
  intro z hz
  have buff (c : Cuts) := nativeGridPaletteWindow_spec L o b (base c) c.val.2
  have all := physicalGrid_source_spectrum L U V Z i cover base search (fun c ↦ (buff c).1)
    (fun c ↦ (buff c).2.1) priorV priorZ
  have spec (c : Cuts) (y : X) (hy : y ∈ body c) := all c y ((buff c).2.2 hy)
  have carries (c : Cuts) (x : M) (hx : partition c x ≠ 0) :
      x ∈ ((L).chart (base c)).source ∧ (L).chart (base c) x ∈ body c := by
    have live : x ∈ tsupport (physicalGridMask site.atlas site.center site.scale o b (base c) c.val.2) :=
      subset_tsupport _ hx
    exact ⟨site.atlas.subordinate (base c) (physicalGridMask_tsupport site.atlas site.center site.scale o b _ _ live),
      ⟨x,live,rfl⟩⟩
  let θ := materialIntegerAngle ((L).phase a) ((L).wavelength a) z
  let uv := (L).forcing U V Z i a u v z
  let vu := (L).forcing U V Z i a v u z
  let sum := ∑ h, ((gridDataₚ).carrier a h z*(gridDataₚ).principal a h u v z).re
  have calcSum := selectedGrid_physical_principal_sum site phase wave U V Z i base palette body partition j geometry
    spec carries domains a z u v hz
  change (trigRealize θ uv+trigRealize θ vu)/2-sum = (uv.1 0+vu.1 0)/2 at calcSum
  obtain ⟨sameZero,sameValue⟩ := mixedForcing_zero_and_realize_symmetric L U V Z i a z u v
  change uv.1 0 = vu.1 0 at sameZero
  change trigRealize θ uv = trigRealize θ vu at sameValue
  rw [← sameZero,← sameValue] at calcSum
  have osc := mixedChartLift_oscillatory L U V Z i a z u v
  change (F0).observed a ((L).chart a) z u v-(lift0).formalMean a ((L).chart a) u v z = trigRealize θ uv-uv.1 0 at osc
  change (F0).observed a ((L).chart a) z u v-(lift0).formalMean a ((L).chart a) u v z-sum = 0
  linarith only [calcSum,osc]

/-- The exact selected-principal identity pays its entire contribution
at every order, leaving the same two genuine normal-mean errors. -/
theorem selectedGrid_meanBook
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (domains : ∀ c l, body c ⊆ (geometry c l).domain) :
    FourierMeanErrorBounds F0 gridDataₚ (L).chart (L).obs (L).G (L).slope (L).δ (grade i) Finset.univ meanData.summands := by
  intro a z hz k hk u v
  obtain ⟨O,read,continuum,e₁,e₂,op,hit,normal,bound,⟨left⟩,right⟩ := meanData.remaining a z hz k hk u v
  refine ⟨O,read,continuum,e₁,e₂,op,hit,normal,bound,?_,right⟩
  have target := nativeOuterCutoff_support_in_chart ((L).atlas.supportCutoff a) ((L).center a) (L).scale hz
  let T := left.window ∩ ((L).chart a).target
  have ot : IsOpen T := left.isOpen.inter ((L).chart a).open_target
  have there : z ∈ T := ⟨left.mem,target⟩
  have same : EqOn (fun x ↦ (F0).observed a ((L).chart a) x u v-
      (∑ h, ((gridDataₚ).carrier a h x*(gridDataₚ).principal a h u v x).re)-continuum x)
      (fun x ↦ (lift0).formalMean a ((L).chart a) u v x-continuum x) T := by
    intro x hx
    have calcSum := selectedGrid_principal_remainder j β basis site phase wave r m rawRates rawCost o b box enough
      U cover V Z i geometry meanData priorV priorZ domains a u v hx.2
    change (F0).observed a ((L).chart a) x u v-(lift0).formalMean a ((L).chart a) u v x-
      ∑ h, ((gridDataₚ).carrier a h x*(gridDataₚ).principal a h u v x).re = 0 at calcSum
    dsimp only
    linarith only [calcSum]
  refine ⟨⟨T,ot,there,?_,?_⟩⟩
  · exact (left.reg.mono Set.inter_subset_left).congr_of_eventuallyEq_of_mem (same.eventuallyEq_of_mem self_mem_nhdsWithin) there
  · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k there]
    exact left.restrict_bound ot there

/-- Quantities read from a selected solve patch. Both its sampling set
and its outer body are the exact compact support of the native mask.
There is no derivative input for the folded physical source here. -/
structure SelectedGridWordInput (c : Cuts) (l : ↥(labels c)) (W : Word) : Prop where
  source : W.source = base c
  label : W.label = l.val
  phase : W.phase = (L).phase (base c)
  wave : W.wavelength = (L).wavelength (base c)
  samples : W.samples = body c
  outer : W.outerBody = body c
  inside : body c ⊆ W.domain
  band : W.exponent = coarse ∨ W.exponent = fine
  floor : site.amplitude^(P).detLoss ≤ ((Q).det i:ℝ)*W.determinant
  blank : (R i).words j β basis ({W.blank with seed := 1} : Word)
    ((L).chart W.source) (L).G (L).slope (L).amplitude (order i)

local notation "entry" => SelectedGridWordInput (q := q) j β basis site phase wave r m rawRates rawCost o b box U cover V Z i
local notation "stage" => MixedStageInput (Cut := Cuts) (q := q) j β basis L (R i) (rates i) (grade i) d U V Z i cover
local notation "receipt" => MaterialGridReturn j β basis site phase wave r m rawRates rawCost box U cover
local notation "velocity" => (fun (W : Weight) (old : Fin 3) ↦ ∀ y : ℝ, (y = coarse ∨ y = fine) →
  ∀ a z, z ∈ (L).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (L).observedVelocityWindow W a (order i) w ((book).2 old) τ old.val z)

include enough in
/-- Construct the physical stage from the chosen patches of its finite
surviving spectrum. A chart containing only a zero mode requires no
word at all. The sum of the two normal-mean errors handles exactly the
same special case. -/
theorem exists_selected_material_grid_stage_with_rows (ex : Cuts → Row → ℝ)
    (rowFact : Cuts → Row → (X → S →L[ℝ] E q) → Set X → (X → S ≃L[ℝ] StrongDual ℝ S) → Prop)
    (supply : ∀ c l, ∃ W : Word, entry c l W ∧ W.exponent = ex c l ∧ rowFact c l W.B W.samples W.H)
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velocity U 0) (second : 1 ≤ i.val → velocity V 1) (third : 2 ≤ i.val → velocity Z 2) :
    ∃ s : stage, (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ meanData.summands).field ∧
      receipt s ∧ (∀ a, (s.words a).label ∈ labels (s.cut a) ∧
        (s.words a).exponent = ex (s.cut a) (s.words a).label) ∧
      (∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2) ∧
      ∀ a, rowFact (s.cut a) (s.words a).label (s.words a).B (s.words a).samples (s.words a).H := by
  classical
  choose geometry owns exponent retained using supply
  let word := selectedGridWord L labels base geometry
  let readMask := fun (a : Fin slotCount) (y : X) ↦ partition (cell a) (((L).chart (word a).source).symm y)
  let out := fun a : Fin slotCount ↦ (word a).prepaidMaterialCell j L U V Z i (readMask a) (order i)
    ((Q).mask i) ((book).2 0) ((book).2 1) ((book).2 2) τ
  have actual (a : Fin slotCount) : entry (cell a) (mixedGridIndex labels a).2 (word a) := by
    let e := mixedGridIndex labels a
    let W := geometry e.1 e.2
    have o := owns e.1 e.2
    have eq : word a = W := by
      change {W with source := base e.1,label := e.2.val,phase := (L).phase (base e.1),wavelength := (L).wavelength (base e.1)} = W
      rw [← o.phase,← o.wave,← o.source,← o.label]
    rw [eq]
    exact o
  have sub := (physicalGridPartition_spec site.atlas site.center site.scale o b box enough).2.1
  have maskSub (a : Fin slotCount) :
      (word a).domain ∩ tsupport (readMask a) ⊆ (word a).outerBody := by
    rw [(actual a).outer]
    exact (physicalGrid_mask_samples site.atlas site.center site.scale o b (base (cell a)) (cell a).val.2 site.smallScale
      (actual a).blank.inChart).1
  have points (a : Fin slotCount) (z : X) (hz : z ∈ (word a).samples ∩ tsupport (readMask a)) :
      Nonempty (MixedCellPointTables (word a) L U V Z i (order i) (readMask a) ((Q).mask i)
        ((book).2 0) ((book).2 1) ((book).2 2) τ z) := by
    have geom := actual a
    have inBody : z ∈ body (cell a) := by rw [← geom.samples]; exact hz.1
    have observed := (physicalGridSourceBody_spec site.atlas site.center site.scale o b (base (cell a))
      (cell a).val.2 site.smallScale).2.1 inBody
    exact (word a).observedGridPointTable L o b (cell a).val.2 (order i) small (fits _ geom.band)
      geom.blank.openDomain geom.blank.inChart z (geom.blank.sample hz.1) inBody U V Z i
      ((book).2 0) ((book).2 1) ((book).2 2) τ (primary _ geom.band _ z observed)
      (fun h ↦ second h _ geom.band _ z observed) (fun h ↦ third h _ geom.band _ z observed)
  have sourceWidth : (L).δ = (L).amplitude^fine := congrArg (fun y : ℝ ↦ site.amplitude^y) width
  have band (a : Fin slotCount) := prepaid_nativeGrid_band P (L).positive (L).small
    ((Q).determinant i).property (actual a).floor (actual a).band
  have outside (a : Fin slotCount) (z : X) (hz : z ∈ (word a).domain) (off : z ∉ (word a).outerBody) :
      readMask a z = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ off (maskSub a ⟨hz,h⟩))).eq_of_nhds
  have geom (a : Fin slotCount) := (word a).prepaid_geometry_of_mask_samples j β basis L (R i) U V Z i (order i)
    (readMask a) ((Q).mask i) ((book).2 0) ((book).2 1) ((book).2 2) τ (add_nonneg (P).beta_pos.le (P).eta_pos.le)
    (actual a).blank (outside a) (band a).2.1 (fun z hz ↦ (points a z hz).some)
  have inWindow (a : Fin slotCount) : ((L).chart (word a).source).symm '' (word a).outerBody ⊆ (L).window (word a).source := by
    rw [(actual a).outer]
    change ((L).chart (base (cell a))).symm '' body (cell a) ⊆ (L).window (base (cell a))
    erw [physicalGridSourceBody_inverse_image L o b (base (cell a)) (cell a).val.2]
    exact (physicalGridMask_tsupport site.atlas site.center site.scale o b _ _).trans (carry _)
  have inTarget (a : Fin slotCount) : (out a).body ⊆ ((L).chart (out a).source).target :=
    (mixedWordBody_subset (out a).forcing (geom a).compact.isClosed (geom a).input.2.2.1).trans
      ((geom a).sampledBody.trans ((geom a).sample.trans (geom a).inChart))
  have cutCount := mixedGrid_cutCount_of_partition site.chart (fun a ↦ (site.chart a).source) o b Cuts
    partition sub L j U V Z i word cell readMask (fun _ _ _ h ↦ h) inTarget
  have gain := (prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q).2.2
    i (L).amplitude (L).positive amplitudeCap
  have mean := selectedGrid_meanBook j β basis site phase wave r m rawRates rawCost o b box enough U cover
    V Z i geometry meanData priorV priorZ (fun c l ↦ (owns c l).inside)
  let s : stage := {
    count := slotCount
    «words» := out
    cut := cell
    unique := mixedGridCell_label_injective labels
    «mask» := readMask
    reads := fun a k ↦ (word k).prepaidMaterialCell_reads j site phase wave U V Z i (order i) (readMask k)
      ((Q).mask i) ((book).2 0) ((book).2 1) ((book).2 2) τ (actual k).blank.inChart a
    geometry := geom
    inWindow := inWindow
    band := fun a ↦ ⟨sourceWidth.trans_le (band a).1,(band a).2.1,(band a).2.2.1,
      by rw [sourceWidth]; exact (band a).2.2.2.1,(band a).2.2.2.2⟩
    depthGain := (nativeGridFeedbackDepth_spec n r).2
    smallGain := gain.1
    reserve := nativeGridFeedbackParameters_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m R Q (nativeGridCountRate «ι» n) i cover.loss loss
    seedBound := by
      intro a
      have pay := ((word a).prepaidMaterialCell_seed_value j L U V Z i (order i) (readMask a) ((Q).mask i)
        ((book).2 0) ((book).2 1) ((book).2 2) τ (prepaidGridBase r Q (nativeGridCountRate «ι» n) i)).le
      change _ ≤ ((((book).1 i).stageRates (prepaidGridBase r Q (nativeGridCountRate «ι» n) i) τ).seed:ℝ)*
        (L).amplitude^(-(((book).1 i).stageRates (prepaidGridBase r Q (nativeGridCountRate «ι» n) i) τ).seedLoss)*(L).δ^(-3*(i.val:ℝ)/2)
      rw [prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n) i]
      exact pay
    cutCount := by
      intro a z _
      change _ ≤ (nativeGridCountRate «ι» n:ℝ)*(L).amplitude^(-(0:ℝ))
      rw [neg_zero,Real.rpow_zero,mul_one]
      have countBound : ((Finset.image cell (activeIntegerPacketModes (L).chart (fun a ↦ (out a).source)
          (fun a ↦ (out a).body) a z)).card : ℝ) ≤ (Fintype.card «ι» : ℝ) * 2 ^ n := cutCount a z
      simpa only [nativeGridCountRate, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using countBound
    meanCount := meanData.count
    summands := meanData.summands
    meanValue := meanData.value
    meanError := meanData.error
    meanPosition := meanData.movement
    meanBook := mean
    meanMovement := meanData.paidPosition
    meanLast := meanData.paidError }
  refine ⟨s,rfl,⟨fun a ↦ ⟨(actual a).band,(actual a).floor,rfl,rfl⟩,?_⟩,
    (fun a ↦ ⟨(mixedGridIndex labels a).2.property,exponent (cell a) (mixedGridIndex labels a).2⟩),
    (fun a ↦ ⟨(actual a).source,(actual a).outer⟩),
    fun a ↦ retained (cell a) (mixedGridIndex labels a).2⟩
  intro l il k hk y shape a z hz
  obtain ⟨fee,paid,rows⟩ := meanData.jets l il a z hz
  refine ⟨∑ u,fee u,paid,?_⟩
  intro t ht
  have smaller : Real.sqrt (site.amplitude^y) ≤ coarseRadius := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rcases shape with h | h
    · exact h.ge
    · rw [h]; linarith only [(P).beta_pos]
  exact finiteNormalMean_observed_jet L meanData.summands a z hz t _ _ (Real.sqrt_nonneg _) smaller fee
    (fun u ↦ rows u t (ht.trans (quarticFeedback_earlier_order m d i k hk)))

include enough in
/-- The selected stage with its original source chart and compact mask body
for every installed word. -/
theorem exists_selected_material_grid_stage_with_geometry (ex : Cuts → Row → ℝ)
    (supply : ∀ c l, ∃ W : Word, entry c l W ∧ W.exponent = ex c l)
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velocity U 0) (second : 1 ≤ i.val → velocity V 1) (third : 2 ≤ i.val → velocity Z 2) :
    ∃ s : stage, (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ meanData.summands).field ∧
      receipt s ∧ (∀ a, (s.words a).label ∈ labels (s.cut a) ∧
        (s.words a).exponent = ex (s.cut a) (s.words a).label) ∧
      ∀ a, (s.words a).source = (s.cut a).val.1 ∧
        (s.words a).outerBody = physicalGridSourceBody site.atlas site.center site.scale o b
          (s.cut a).val.1 (s.cut a).val.2 := by
  obtain ⟨s,mean,stored,selected,located,_⟩ := exists_selected_material_grid_stage_with_rows
    j β basis site phase wave r m rawRates rawCost o b box enough U cover V Z i meanData ex
    (fun _ _ _ _ _ ↦ True) (fun c l ↦ by
      obtain ⟨W,owned,installed⟩ := supply c l
      exact ⟨W,owned,installed,True.intro⟩) priorV priorZ small fits width amplitudeCap loss carry primary second third
  exact ⟨s,mean,stored,selected,located⟩

include enough in
/-- Retain the selected labels and their material exponents from the
same stage construction. -/
theorem exists_selected_material_grid_stage_with_exponent (ex : Cuts → Row → ℝ)
    (supply : ∀ c l, ∃ W : Word, entry c l W ∧ W.exponent = ex c l)
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velocity U 0) (second : 1 ≤ i.val → velocity V 1) (third : 2 ≤ i.val → velocity Z 2) :
    ∃ s : stage, (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ meanData.summands).field ∧
      receipt s ∧ ∀ a, (s.words a).label ∈ labels (s.cut a) ∧
        (s.words a).exponent = ex (s.cut a) (s.words a).label := by
  obtain ⟨s,same,stored,selected,_⟩ :=
    exists_selected_material_grid_stage_with_geometry j β basis site phase wave r m rawRates rawCost
      o b box enough U cover V Z i meanData ex supply priorV priorZ small fits width amplitudeCap
      loss carry primary second third
  exact ⟨s,same,stored,selected⟩

include enough in
/-- The stage and its original receipt, for callers that need only the two-band
bound on the purchased exponent. -/
private theorem selected_material_grid_stage_with_locations (supply : ∀ c l, ∃ W : Word, entry c l W)
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velocity U 0) (second : 1 ≤ i.val → velocity V 1) (third : 2 ≤ i.val → velocity Z 2) :
    ∃ s : stage, (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ meanData.summands).field ∧
      receipt s ∧ SelectedGridWordLocations site o b box s.cut s.words := by
  classical
  let ex := fun c : Cuts ↦ fun l : Row ↦
    if h : l ∈ labels c then ((supply c ⟨l,h⟩).choose).exponent else 0
  have selected (c : Cuts) (l : ↥(labels c)) :
      ∃ W : Word, entry c l W ∧ W.exponent = ex c l := by
    exact ⟨(supply c l).choose,(supply c l).choose_spec,by simp [ex,l.property]⟩
  obtain ⟨s,same,stored,_,located⟩ :=
    exists_selected_material_grid_stage_with_geometry j β basis site phase wave r m rawRates rawCost
      o b box enough U cover V Z i meanData ex selected priorV priorZ small fits width amplitudeCap
      loss carry primary second third
  exact ⟨s,same,stored,located⟩

include enough in
theorem exists_selected_material_grid_stage (supply : ∀ c l, ∃ W : Word, entry c l W)
    (priorV : 1 ≤ i.val → (L).uses V ((L).forcing U U U 0)) (priorZ : 2 ≤ i.val → (L).uses Z ((L).forcing U V U 1))
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : velocity U 0) (second : 1 ≤ i.val → velocity V 1) (third : 2 ≤ i.val → velocity Z 2) :
    ∃ s : stage, (finiteNormalMean Finset.univ s.summands).field = (finiteNormalMean Finset.univ meanData.summands).field ∧
      receipt s := by
  obtain ⟨s,same,stored,_⟩ :=
    selected_material_grid_stage_with_locations j β basis site phase wave r m rawRates rawCost
      o b box enough U cover V Z i meanData supply priorV priorZ small fits width amplitudeCap
      loss carry primary second third
  exact ⟨s,same,stored⟩

include enough in
/-- Buy the previous selected-word inputs from the center matrix and
the smooth carrier family of the known selected patches. The old
determinant bound buys the half determinant of exactly this produced
kernel on the material ball. -/
theorem selectedGridInputs_of_material (inverse : MixedInverseRates) (C : MaterialGridKernelCosts)
    (calibrated : rawRates i = MaterialGridKernelCosts.rates basis inverse)
    (x Δ : Cuts → Row → ℝ) (collar : 2*materialGridRadius n b ≤ site.atlas.radius)
    (sizes : ∀ c (l : ↥(labels c)), 0 < Δ c l ∧ Δ c l ≤ 1 ∧
      materialGridRadius n b ≤ (C.spectralFraction j β basis inverse:ℝ)*Δ c l)
    (kinds : ∀ c (l : ↥(labels c)), x c l = coarse ∨ x c l = fine)
    (floors : ∀ c (l : ↥(labels c)), site.amplitude^(P).detLoss ≤ (rawCost.det i:ℝ)*Δ c l)
    (material : ∀ c (l : ↥(labels c)), Metric.closedBall (nativeGridCenter (o (base c)) b c.val.2)
        (materialGridRadius n b) ⊆ (L).obs (base c) →
      MaterialGridCarrierSource (q := q) L j β basis inverse C (order i) (base c) l
        (nativeGridCenter (o (base c)) b c.val.2) (materialGridRadius n b) (x c l) (Δ c l)) :
    ∀ c l, ∃ W : Word, entry c l W := by
  obtain ⟨_,seen,W,actual⟩ := exists_selected_material_grid_geometry (q := q) L o b box enough j β basis inverse C (order i)
    U V Z i cover x Δ collar sizes material
  intro c l
  have row := actual c l (seen c l)
  refine ⟨W c l,row.origin,row.frequency,row.phase,row.wavelength,row.samples,row.outer.trans row.samples,?_,?_,?_,?_⟩
  · intro z hz
    apply row.solving
    rw [row.samples]
    exact hz
  · rw [row.exponent]; exact kinds c l
  · rw [row.determinant]
    apply rawCost.buffered_floor
    exact floors c l
  · dsimp only
    rw [calibrated,row.origin]
    exact row.raw

/-- Only the selected nonzero words and their physical chart geometry. -/
abbrev SelectedMaterialGridWords : Prop := ∀ c l, ∃ W : Word, entry c l W

/-- Raw data for one selected spectrum. Its geometric input is only
indexed by actual selected labels; its mean still reads the original
quadratures including their zero character. -/
structure SelectedMaterialGridForcing where
  word : ∀ c l, ∃ W : Word, entry c l W
  mean : MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z i

local notation "supplyₓ" => SelectedMaterialGridForcing (q := q) j β basis site phase wave r m rawRates rawCost o b box U cover
local notation "stageₓ" => (fun (i : Fin 3) (V Z : Weight) ↦ MixedStageInput (Cut := Cuts) (q := q)
    j β basis L (R i) (rates i) (grade i) d U V Z i cover)
local notation "retₓ" => MaterialGridReturn j β basis site phase wave r m rawRates rawCost box U cover
local notation "velₓ" => (fun (W : Weight) (i old : Fin 3) ↦ ∀ y : ℝ, (y = coarse ∨ y = fine) →
  ∀ a z, z ∈ (L).obs a →
  let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  (L).observedVelocityWindow W a (order i) w ((book).2 old) τ old.val z)
/-- The installed cubic modes at either receiving width, charged to the same stage (book). -/
private theorem cubic_mode_window
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (geometry : ∀ l, let «D» := t.words l
      («D».exponent = coarse ∨ «D».exponent = fine) ∧ site.amplitude^(P).detLoss ≤ ((Q).det 1:ℝ)*«D».determinant ∧
      «D».phase = (L).phase «D».source ∧ «D».wavelength = (L).wavelength «D».source)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (y : ℝ) (kind : y = coarse ∨ y = fine) (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let C := t.output j β basis
    let tab := WeightCarrierTable.integer C.weight C.label ((L).phase a) ((L).wavelength a)
    let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    ∃ O : Set X, ∃ f : Fin C.weight.count → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
      (∀ l, ForcingJet (order 2) w O {z} (fun x ↦ (fullIntegerVelocityOperators tab ((L).chart a) x (some l)).1) (f l) ∧
        ForcingJet (order 2) w O {z} (fun x ↦ (fullIntegerVelocityOperators tab ((L).chart a) x (some l)).2) (f l)) ∧
      ((book).2 2).Pays (L).amplitude (L).δ τ 2 (∑ l,f l) := by
  intro C tab w
  have tariff := (rawCost.physicalAtlasPrices_spec L r m).2.2 (1 : Fin 2) (2 : Fin 3)
  obtain ⟨O₃,f₃,op₃,h₃,target,j₃,modePaid⟩ :=
    t.returned_velocity_mode_window j β basis r m d R Q (nativeGridCountRate «ι» n) P site phase wave
      U (s.output j β basis) U (1 : Fin 2) (2 : Fin 3) width small (by decide) y kind
      (fun l ↦ (geometry l).1) (fun l ↦ (geometry l).2.1) (fun l ↦ by
        let «D» := t.words l
        change materialIntegerPhase «D».label ((L).phase «D».source) ((L).wavelength «D».source) =
          materialIntegerPhase «D».label «D».phase «D».wavelength
        rw [(geometry l).2.2.1,(geometry l).2.2.2])
      (fun _ ↦ s.uses_source j β basis) many loss tariff a z hz
  have dp : 0 < (L).δ := Real.rpow_pos_of_pos (L).positive _
  have zero : ((Q).mean 1).Pays (L).amplitude (L).δ τ 2 0 :=
    ⟨le_rfl,((Q).mean 1).value_nonneg (L).positive.le dp.le _ _⟩
  have p₃ : ((book).2 2).Pays (L).amplitude (L).δ τ 2 (∑ l,f₃ l) := by
    have hret := prepaidGridBook_returned (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis m d R Q (nativeGridCountRate «ι» n) (1 : Fin 2)
    change ((book).2 (1 : Fin 2).succ).Pays (L).amplitude (L).δ τ 2 (∑ l,f₃ l)
    rw [hret]
    have purchased := zero.add (L).positive (L).small dp (add_nonneg (P).beta_pos.le (P).eta_pos.le) modePaid
    rw [zero_add] at purchased
    exact purchased
  exact ⟨O₃,f₃,op₃,h₃,target,j₃,p₃⟩

/-- The cubic mean vanishes for this actual second return. Its full velocity
table therefore uses the installed mode fees and zero for the mean slot. -/
theorem MaterialGridReturn.observed_of_zero_cubic_mean
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (geometry : ∀ l, let «D» := t.words l
      («D».exponent = coarse ∨ «D».exponent = fine) ∧ site.amplitude^(P).detLoss ≤ ((Q).det 1:ℝ)*«D».determinant ∧
      «D».phase = (L).phase «D».source ∧ «D».wavelength = (L).wavelength «D».source)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (zero : (t.output j β basis).weight.mean = 0) : velₓ (t.output j β basis) 2 2 := by
  intro y kind a z hz w
  obtain ⟨O,f,opened,hit,target,modes,paid⟩ :=
    cubic_mode_window j β basis site phase wave r m rawRates rawCost box U cover s t geometry
      width small many loss y kind a z hz
  let C := t.output j β basis
  let tab := WeightCarrierTable.integer C.weight C.label ((L).phase a) ((L).wavelength a)
  refine ⟨O,Option.elim' 0 f,opened,hit,target,?_,?_⟩
  · exact fullVelocityJetTable_of_zero_mean_modes tab ((L).chart a)
      (nativeChart_mem_maximalAtlas ((L).atlas.smoothChart a) _ _) (order 2) w O {z} opened
      (Set.singleton_subset_iff.2 hit) target zero f modes
  · simp only [Fintype.sum_option,Option.elim',zero_add,add_zero]
    exact paid

/-- Read every slot of this selected return at the actual width of its words.
The stored mean pays its original rate at this very radius. The unit inverse
keeps its coefficient and the incoming seed keeps its positive-rate loss. -/
theorem MaterialGridReturn.observed_same_width
    (l : Fin 2) (k : Fin 3) (s : stageₓ l.castSucc V Z) (stored : retₓ s)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap) (earlier : l.castSucc < k)
    (uses : 1 ≤ l.castSucc.val → (L).uses V ((L).forcing U U U 0))
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (y : ℝ) (kind : y = coarse ∨ y = fine) (sameWidth : ∀ a, (s.words a).exponent = y)
    (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let unitReturn := (prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
      (R l.castSucc) (grade l.castSucc) d ((Q).det l.castSucc)).2
    let feeRate := ((Q).mean l).plus (mixedActiveSeedRate (l.val+2) (Q).primaryCount
      (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) ((ForcingSeedRate.fixed ((Q).chart l)).times
        (((book).1 l.castSucc).positiveRate.times (ForcingSeedRate.fixed unitReturn.coefficient))))
    (L).observedVelocityWindow (s.output j β basis) a (order k) w feeRate τ (l.val+1) z := by
  intro w unitReturn feeRate
  obtain ⟨meanFee,paid,jet⟩ := stored.2 l rfl k earlier y kind a z hz
  have chartFee := (rawCost.physicalAtlasPrices_spec L r m).2.2 l k
  refine s.returned_velocity_window_same_width j β basis r m d R Q (nativeGridCountRate «ι» n) P
    site phase wave U V Z l k width small earlier y kind sameWidth (fun c ↦ (stored.1 c).2.1) ?_
    uses many loss chartFee a z hz meanFee paid jet
  intro c
  let «D» := s.words c
  change materialIntegerPhase «D».label ((L).phase «D».source) ((L).wavelength «D».source) =
    materialIntegerPhase «D».label «D».phase «D».wavelength
  rw [(stored.1 c).2.2.1,(stored.1 c).2.2.2]

include enough in
/-- Construct the three successive outputs in order. The second and
third geometry and mean solvers receive the preceding *chosen* stages.
The smooth primary is the only independent earlier velocity. The other
two slots are purchased here from the returned positions and means. -/
private theorem selected_history_with_purchased_mean
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, velₓ U i 0)
    (firstData : supplyₓ U U 0)
    (secondData : ∀ s : stageₓ 0 U U, retₓ s → supplyₓ (s.output j β basis) U 1)
    (cubicVelocity : ∀ (s : stageₓ 0 U U) (hs : retₓ s) (t : stageₓ 1 (s.output j β basis) U),
       retₓ t → (t.output j β basis).weight.mean = (finiteNormalMean Finset.univ (secondData s hs).mean.summands).field →
       velₓ (t.output j β basis) 2 2)
    (thirdData : ∀ (s : stageₓ 0 U U) (hs : retₓ s) (t : stageₓ 1 (s.output j β basis) U),
       retₓ t → (t.output j β basis).weight.mean = (finiteNormalMean Finset.univ (secondData s hs).mean.summands).field →
       Nonempty (supplyₓ (s.output j β basis) (t.output j β basis) 2)) :
    ∃ (s : stageₓ 0 U U) (hs : retₓ s) (t : stageₓ 1 (s.output j β basis) U), retₓ t ∧
      (t.output j β basis).weight.mean = (finiteNormalMean Finset.univ (secondData s hs).mean.summands).field ∧
      ∃ v : stageₓ 2 (s.output j β basis) (t.output j β basis), retₓ v ∧
        SelectedGridWordLocations site o b box s.cut s.words ∧
        SelectedGridWordLocations site o b box t.cut t.words ∧
        SelectedGridWordLocations site o b box v.cut v.words := by
  have build (V Z : Weight) (i : Fin 3) (supplier : supplyₓ V Z i) :=
    selected_material_grid_stage_with_locations j β basis site phase wave r m rawRates rawCost o b box enough U cover
      V Z i supplier.mean supplier.word
  obtain ⟨s,_,hs,gs⟩ := build U U 0 firstData (fun no ↦ by omega) (fun no ↦ by omega)
    small fits width amplitudeCap loss carry (primary 0) (fun no ↦ by omega) (fun no ↦ by omega)
  let B := s.output j β basis
  have useB : (L).uses B ((L).forcing U U U 0) := s.uses_source j β basis
  have readB (k : Fin 3) (before : (0 : Fin 3) < k) : velₓ B k 1 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (0:Fin 2) k s hs width amplitudeCap before (fun no ↦ by change 1 ≤ (0:ℕ) at no; omega) many loss
  obtain ⟨t,sameMean,ht,gt⟩ := build B U 1 (secondData s hs) (fun _ ↦ useB) (fun no ↦ by omega) small fits width amplitudeCap
    loss carry (primary 1) (fun _ ↦ readB 1 (by decide)) (fun no ↦ by omega)
  let C := t.output j β basis
  have useC : (L).uses C ((L).forcing U B U 1) := t.uses_source j β basis
  have readC : velₓ C 2 2 := cubicVelocity s hs t ht sameMean
  obtain ⟨third⟩ := thirdData s hs t ht sameMean
  obtain ⟨v,_,hv,gv⟩ := build B C 2 third (fun _ ↦ useB) (fun _ ↦ useC) small fits width amplitudeCap
    loss carry (primary 2) (fun _ ↦ readB 2 (by decide)) (fun _ ↦ readC)
  exact ⟨s,hs,t,ht,sameMean,v,hv,gs,gt,gv⟩

include enough in
/-- Retain the original history interface for arbitrary material means. -/
theorem exists_selected_material_grid_history
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, velₓ U i 0)
    (firstData : supplyₓ U U 0)
    (secondData : ∀ s : stageₓ 0 U U, retₓ s → Nonempty (supplyₓ (s.output j β basis) U 1))
    (thirdData : ∀ (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U),
       retₓ s → retₓ t → Nonempty (supplyₓ (s.output j β basis) (t.output j β basis) 2)) :
    ∃ s : stageₓ 0 U U, retₓ s ∧ ∃ t : stageₓ 1 (s.output j β basis) U, retₓ t ∧
      ∃ v : stageₓ 2 (s.output j β basis) (t.output j β basis), retₓ v := by
  classical
  obtain ⟨s,hs,t,ht,_,v,hv,_⟩ :=
    selected_history_with_purchased_mean j β basis site phase wave r m rawRates rawCost o b box enough U cover
      small fits width amplitudeCap many loss carry primary firstData (fun s hs ↦ (secondData s hs).some)
      (fun s _ t ht _ ↦ MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
        (1:Fin 2) 2 t ht width amplitudeCap (by decide) (fun _ ↦ s.uses_source j β basis) many loss)
      (fun s hs t ht _ ↦ thirdData s t hs ht)
  exact ⟨s,hs,t,ht,v,hv⟩

include enough in
/-- The actual first return supplies the empty cubic mean. Only nonzero words
are purchased for the next return, whose precise mean field is retained. -/
theorem exists_selected_history_with_zero_cubic_mean_and_geometry
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, velₓ U i 0)
    (firstData : supplyₓ U U 0)
    (primaryZero : U.weight.mean = 0)
    (secondWords : ∀ s : stageₓ 0 U U, retₓ s → SelectedMaterialGridWords (q := q) j β basis site phase wave
      r m rawRates rawCost o b box U cover (s.output j β basis) U 1)
    (thirdData : ∀ (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U),
       retₓ s → retₓ t → (t.output j β basis).weight.mean = 0 →
       Nonempty (supplyₓ (s.output j β basis) (t.output j β basis) 2)) :
    ∃ s : stageₓ 0 U U, retₓ s ∧ ∃ t : stageₓ 1 (s.output j β basis) U, retₓ t ∧
      (t.output j β basis).weight.mean = 0 ∧ ∃ v : stageₓ 2 (s.output j β basis) (t.output j β basis), retₓ v ∧
        SelectedGridWordLocations site o b box s.cut s.words ∧
        SelectedGridWordLocations site o b box t.cut t.words ∧
        SelectedGridWordLocations site o b box v.cut v.words := by
  let data (s : stageₓ 0 U U) (hs : retₓ s) : supplyₓ (s.output j β basis) U 1 :=
    ⟨secondWords s hs, actualSecondReturn_cubicMeanData j β basis site phase wave r m rawRates rawCost
      (R 0) (rates 0) (grade 0) d U U cover primaryZero s⟩
  have empty (s : stageₓ 0 U U) (hs : retₓ s) :
      (finiteNormalMean Finset.univ (data s hs).mean.summands).field = 0 := by
    let means : Fin 0 → QuarticMeanField n M := fun i ↦ Fin.elim0 i
    change (finiteNormalMean Finset.univ means).field = 0
    simp [finiteNormalMean]
  obtain ⟨s,hs,t,ht,same,v,hv,gs,gt,gv⟩ :=
    selected_history_with_purchased_mean j β basis site phase wave r m rawRates rawCost o b box enough U cover
      small fits width amplitudeCap many loss carry primary firstData data
      (fun s hs t ht same ↦ MaterialGridReturn.observed_of_zero_cubic_mean j β basis site phase wave r m
        rawRates rawCost box U cover s t ht.1 width amplitudeCap many loss (same.trans (empty s hs)))
      (fun s hs t ht same ↦ thirdData s t hs ht (same.trans (empty s hs)))
  exact ⟨s,hs,t,ht,same.trans (empty s hs),v,hv,gs,gt,gv⟩

include enough in
theorem exists_selected_history_with_zero_cubic_mean
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (primary : ∀ i : Fin 3, velₓ U i 0)
    (firstData : supplyₓ U U 0)
    (primaryZero : U.weight.mean = 0)
    (secondWords : ∀ s : stageₓ 0 U U, retₓ s → SelectedMaterialGridWords (q := q) j β basis site phase wave
      r m rawRates rawCost o b box U cover (s.output j β basis) U 1)
    (thirdData : ∀ (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U),
       retₓ s → retₓ t → (t.output j β basis).weight.mean = 0 →
       Nonempty (supplyₓ (s.output j β basis) (t.output j β basis) 2)) :
    ∃ s : stageₓ 0 U U, retₓ s ∧ ∃ t : stageₓ 1 (s.output j β basis) U, retₓ t ∧
      (t.output j β basis).weight.mean = 0 ∧ ∃ v : stageₓ 2 (s.output j β basis) (t.output j β basis), retₓ v := by
  obtain ⟨s,hs,t,ht,zero,v,hv,_⟩ :=
    exists_selected_history_with_zero_cubic_mean_and_geometry j β basis site phase wave r m rawRates rawCost
      o b box enough U cover small fits width amplitudeCap many loss carry primary firstData primaryZero secondWords thirdData
  exact ⟨s,hs,t,ht,zero,v,hv⟩

/-- On the coarse observation width, the two returned stages and their original
primary give the normalized fourth source at the third solve's purchased order.
The three full velocity tables are read on one neighborhood of the same point. -/
theorem MaterialGridReturn.normalized_fourth_at_coarse_width
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (hs : retₓ s) (ht : retₓ t)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primary : velₓ U 2 0) (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let B := s.output j β basis
    let C := t.output j β basis
    let k := fun W : Weight ↦ W.carriers ((L).phase a) ((L).wavelength a)
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
      ForcingJet (order 2) w O {z}
        (A₀⁻¹ • fun y ↦ (quarticIntegerBinary (k U) (k B) (k C) ((L).chart a) y 0 2).1)
        ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro B C k w A₀ rate
  have readB : velₓ B 2 1 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (0 : Fin 2) 2 s hs width small (by decide) (fun bad ↦ by change 1 ≤ (0:ℕ) at bad; omega) many loss
  have readC : velₓ C 2 2 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (1 : Fin 2) 2 t ht width small (by decide) (fun _ ↦ s.uses_source j β basis) many loss
  obtain ⟨O₁,f₁,open₁,in₁,target₁,j₁,p₁⟩ := primary coarse (Or.inl rfl) a z hz
  obtain ⟨O₂,f₂,open₂,in₂,_,j₂,p₂⟩ := readB coarse (Or.inl rfl) a z hz
  obtain ⟨O₃,f₃,open₃,in₃,_,j₃,p₃⟩ := readC coarse (Or.inl rfl) a z hz
  let O := (O₁ ∩ O₂) ∩ O₃
  have opened : IsOpen O := (open₁.inter open₂).inter open₃
  have inside : z ∈ O := ⟨⟨in₁,in₂⟩,in₃⟩
  have sub₁ : O ⊆ O₁ := fun _ hy ↦ hy.1.1
  have sub₂ : O ⊆ O₂ := fun _ hy ↦ hy.1.2
  have sub₃ : O ⊆ O₃ := fun _ hy ↦ hy.2
  have sourceWidth : (L).δ = site.amplitude^fine := congrArg (fun y : ℝ ↦ site.amplitude^y) width
  rw [sourceWidth] at p₁ p₂ p₃
  have jet := normalized_fourth_seed_fee (e := coarse) (x := fine) (k U) (k B) (k C) ((L).chart a)
    (order 2) w O {z} opened (Set.singleton_subset_iff.2 inside) f₁ f₂ f₃
    ((book).2 0) ((book).2 1) ((book).2 2) site.positive site.small (add_nonneg (P).beta_pos.le (P).eta_pos.le)
    (fullVelocityJetTable_restrict_domain j₁ sub₁) (fullVelocityJetTable_restrict_domain j₂ sub₂)
    (fullVelocityJetTable_restrict_domain j₃ sub₃) p₁ p₂ p₃
  have reserve : (rate.loss:ℝ)*τ+6*(P).β < coarse/64 :=
    nativeGridFeedbackParameters_fourth_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r m R Q (nativeGridCountRate «ι» n) (order 2)
  refine ⟨O,opened,inside,sub₁.trans target₁,jet.increase ?_⟩
  change (rate.coefficient:ℝ)*site.amplitude^(coarse/32-(rate.loss:ℝ)*τ-3*(fine-coarse)) ≤ _
  apply mul_le_mul_of_nonneg_left _ rate.coefficient.property
  exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [reserve])

/-- The global zero-mode tensor of the selected primary and its two actual
returns has the same normalized jet bound on their shared observer window. -/
theorem MaterialGridReturn.normalized_fourth_tensor_at_coarse_width
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (hs : retₓ s) (ht : retₓ t)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primary : velₓ U 2 0) (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let B := s.output j β basis
    let C := t.output j β basis
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
      ForcingJet (order 2) w O {z}
        (A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val)
        ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro B C w A₀ rate
  obtain ⟨O,opened,hit,target,paid⟩ :=
    MaterialGridReturn.normalized_fourth_at_coarse_width j β basis site phase wave r m rawRates rawCost
      box U cover s t hs ht width small many loss primary a z hz
  refine ⟨O,opened,hit,target,ForcingJet.congr opened (Set.singleton_subset_iff.2 hit) paid ?_⟩
  intro y hy
  change A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val y =
    A₀⁻¹ • mixedFourthZeroForm L U B C a y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U B C a y (target hy))

/-- The normalized tensor of these same returns is smooth in every maximal
chart. Its local germs come from the paid coarse-width windows. -/
theorem MaterialGridReturn.normalized_fourth_tensor_regular
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U)
    (hs : retₓ s) (ht : retₓ t)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primary : velₓ U 2 0)
    (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob
      (mixedFourthZeroTensor L U (s.output j β basis) (t.output j β basis)).val) ob.target := by
  intro A₀
  refine mixed_fourth_zero_tensor_regular L U (s.output j β basis) (t.output j β basis) A₀⁻¹ ?_ ob ho
  intro a z hz
  obtain ⟨O,opened,hit,_,jet⟩ :=
    MaterialGridReturn.normalized_fourth_tensor_at_coarse_width j β basis site phase wave r m rawRates rawCost
      box U cover s t hs ht width small many loss primary a z hz
  exact ⟨O,opened,hit,jet.smooth⟩

/-- For a primary with zero mean, the fourth zero tensor depends on the
installed modes of the third weight. Its normal mean needs no jet receipt.
The second weight retains its mean and both ordered cross terms remain. -/
theorem MaterialGridReturn.normalized_fourth_tensor_of_modes
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U) (hs : retₓ s)
    (geometry : ∀ l, let «D» := t.words l
      («D».exponent = coarse ∨ «D».exponent = fine) ∧ site.amplitude^(P).detLoss ≤ ((Q).det 1:ℝ)*«D».determinant ∧
      «D».phase = (L).phase «D».source ∧ «D».wavelength = (L).wavelength «D».source)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primaryMean : U.weight.mean = 0) (primary : velₓ U 2 0) (a : «ι») (z : X) (hz : z ∈ (L).obs a) :
    let B := s.output j β basis
    let C := t.output j β basis
    let w : Pos := ⟨coarseRadius,Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let rate := quarticGramSeedRate (order 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((L).chart a).target ∧
      ForcingJet (order 2) w O {z}
        (A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val)
        ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro B C w A₀ rate
  have readB : velₓ B 2 1 :=
    MaterialGridReturn.observed j β basis site phase wave r m rawRates rawCost box U cover
      (0 : Fin 2) 2 s hs width small (by decide) (fun bad ↦ by change 1 ≤ (0:ℕ) at bad; omega) many loss
  obtain ⟨O₁,f₁,op₁,h₁,target,j₁,p₁⟩ := primary coarse (Or.inl rfl) a z hz
  obtain ⟨O₂,f₂,op₂,h₂,_,j₂,p₂⟩ := readB coarse (Or.inl rfl) a z hz
  obtain ⟨O₃,f₃,op₃,h₃,_,j₃,p₃⟩ :=
    cubic_mode_window j β basis site phase wave r m rawRates rawCost box U cover s t geometry
      width small many loss coarse (Or.inl rfl) a z hz
  let O := (O₁ ∩ O₂) ∩ O₃
  have opened : IsOpen O := (op₁.inter op₂).inter op₃
  have hit : z ∈ O := ⟨⟨h₁,h₂⟩,h₃⟩
  have hzO : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.2 hit
  have sub₁ : O ⊆ O₁ := fun _ h ↦ h.1.1
  have sub₂ : O ⊆ O₂ := fun _ h ↦ h.1.2
  have sub₃ : O ⊆ O₃ := fun _ h ↦ h.2
  have physical : (L).δ = site.amplitude^fine := congrArg (fun u : ℝ ↦ site.amplitude^u) width
  rw [physical] at p₁ p₂ p₃
  have jet := normalized_fourth_seed_fee_of_modes L U B C a cover (order 2) w O {z} opened hzO
    (sub₁.trans target) primaryMean f₁ f₂ f₃ ((book).2 0) ((book).2 1) ((book).2 2)
    (e := coarse) (x := fine) site.positive site.small (add_nonneg (P).beta_pos.le (P).eta_pos.le)
    (fullVelocityJetTable_restrict_domain j₁ sub₁) (fullVelocityJetTable_restrict_domain j₂ sub₂)
    (fun l ↦ ⟨(j₃ l).1.restrict_domain sub₃,(j₃ l).2.restrict_domain sub₃⟩) p₁ p₂ p₃
  have reserve := nativeGridFeedbackParameters_fourth_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R Q (nativeGridCountRate «ι» n) (order 2)
  change (rate.loss:ℝ)*τ+6*(P).β < coarse/64 at reserve
  have bound : (rate.coefficient:ℝ)*site.amplitude^(coarse/32-(rate.loss:ℝ)*τ-3*(fine-coarse)) ≤
      (rate.coefficient:ℝ)*site.amplitude^(coarse/64) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [reserve])) rate.coefficient.property
  refine ⟨O,opened,hit,sub₁.trans target,ForcingJet.congr opened hzO (jet.increase bound) ?_⟩
  intro y hy
  change A₀⁻¹ • chartTensorField ((L).chart a) (mixedFourthZeroTensor L U B C).val y =
    A₀⁻¹ • mixedFourthZeroForm L U B C a y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave U B C a y (target (sub₁ hy)))

/-- The mode-only purchase on each observer supplies the smooth germs of
the same normalized global tensor on every maximal chart. -/
theorem MaterialGridReturn.normalized_fourth_tensor_regular_of_modes
    (s : stageₓ 0 U U) (t : stageₓ 1 (s.output j β basis) U) (hs : retₓ s)
    (geometry : ∀ l, let «D» := t.words l
      («D».exponent = coarse ∨ «D».exponent = fine) ∧ site.amplitude^(P).detLoss ≤ ((Q).det 1:ℝ)*«D».determinant ∧
      «D».phase = (L).phase «D».source ∧ «D».wavelength = (L).wavelength «D».source)
    (width : site.exponent = fine) (small : site.amplitude ≤ cap)
    (many : cover.countRate ≤ rawCost.primaryCount.coefficient)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (primaryMean : U.weight.mean = 0) (primary : velₓ U 2 0)
    (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob
      (mixedFourthZeroTensor L U (s.output j β basis) (t.output j β basis)).val) ob.target := by
  intro A₀
  refine mixed_fourth_zero_tensor_regular L U (s.output j β basis) (t.output j β basis) A₀⁻¹ ?_ ob ho
  intro a z hz
  obtain ⟨O,opened,hit,_,jet⟩ :=
    MaterialGridReturn.normalized_fourth_tensor_of_modes j β basis site phase wave r m rawRates rawCost
      box U cover s t hs geometry width small many loss primaryMean primary a z hz
  exact ⟨O,opened,hit,jet.smooth⟩


end SelectedAssembly

private local instance sgsFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section FixedMoment
variable (demand : ℕ)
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
local notation "cₘ" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m d Rₘ Qₘ (nativeGridCountRate «ι» n) Pₘ
local notation "capₘ" => prepaidGridCap (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m d Rₘ Qₘ
local notation "bookₘ" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis m d Rₘ Qₘ (nativeGridCountRate «ι» n)
local notation "orderₘ" => quarticFeedbackOrder m d
local notation "unitWidth" => (⟨1,one_pos⟩ : Pos)
variable {K₀ E₀ : ℝ}
variable (prim : SampledPrimaryCosts (fixedLabelCells N) rule.indexMass id
  ((FixedGaussianMaterial.family «D»).select rule.node) (fun t : Fin N ↦ ((«D» (rule.node t)).width:ℝ)^2)
  (base.withMaterialPhases (fixedGaussianMaterial_phases base «D» rule other)
    (fixedGaussianMaterial_waves base «D» rule oldWave)) m (nativeGridFeedbackDepth n r) K₀ E₀)
local notation "componentsₘ" => prim.components cellsₘ rule.indexMass id marks wₘ
local notation "Uₘ" => (componentsₘ).selected
local notation "coverₘ" => fixedGaussianMaterial_primaryCover base «D» rule other oldWave prim
local notation "sourceₘ" => SelectedMaterialGridForcing (q := q) j β basis base φₘ λₘ r m rawRates rawₘ o b box Uₘ coverₘ
local notation "stageₘ" => (fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦ MixedStageInput
  (Cut := Cuts) (q := q) j β basis Lₘ (Rₘ i) (cₘ i) (grade i) d Uₘ V Z i coverₘ)
local notation "receiptₘ" => MaterialGridReturn j β basis base φₘ λₘ r m rawRates rawₘ box Uₘ coverₘ

/-- All four fields of this physical operation have the same positive
moment rule. The three mixed solves receive the original marked
Gaussian velocities, the actual preceding returns, their primitive
normal means and their own surviving material words. The block charge
uses N chosen before the late spectral rule, without an occupancy or
primary velocity-table hypothesis. -/
private theorem fixedMoment_selected_history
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
    (secondWords : ∀ s : stageₘ 0 Uₘ Uₘ, receiptₘ s → SelectedMaterialGridWords (q := q) j β basis base φₘ λₘ
      r m rawRates rawₘ o b box Uₘ coverₘ (s.output j β basis) Uₘ 1)
    (thirdData : ∀ (s : stageₘ 0 Uₘ Uₘ) (t : stageₘ 1 (s.output j β basis) Uₘ),
      receiptₘ s → receiptₘ t → (t.output j β basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor Lₘ Uₘ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (order 2) ((bookₘ).2 0) ((bookₘ).2 1) ((bookₘ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₘ (s.output j β basis) (t.output j β basis) 2)) :
    ∃ s : stageₘ 0 Uₘ Uₘ, receiptₘ s ∧ ∃ t : stageₘ 1 (s.output j β basis) Uₘ, receiptₘ t ∧
      (t.output j β basis).weight.mean = 0 ∧
      ∃ v : stageₘ 2 (s.output j β basis) (t.output j β basis), receiptₘ v ∧
        SelectedGridWordLocations base o b box s.cut s.words ∧
        SelectedGridWordLocations base o b box t.cut t.words ∧
        SelectedGridWordLocations base o b box v.cut v.words := by
  have many : (coverₘ).countRate ≤ (rawₘ).primaryCount.coefficient := le_rfl
  have loss : ((coverₘ).loss:ℝ) ≤ ((rawₘ).primaryCount.loss:ℝ)*((Pₘ).β+(Pₘ).η) := by change (0:ℝ) ≤ 0*_; simp
  have primary (i : Fin 3) (y : ℝ) (hy : y = blockExponent r ∨ y = blockExponent r+2*(Pₘ).β)
      (a : «ι») (z : X) (hz : z ∈ (Lₘ).obs a) :
      let ell : Pos := ⟨Real.sqrt (base.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      (Lₘ).observedVelocityWindow Uₘ a (order i) ell ((bookₘ).2 0) ((Pₘ).β+(Pₘ).η) 0 z := by
    let chart := returnedVelocityAtlasBudget base.atlas base.window base.closed base.inside m d
    exact (fixedGaussianMaterial_primary_window base «D» rule other oldWave prim orderₘ (order i)
      (quarticFeedbackSourceOrder_le m d i) (blockExponent r) (Pₘ).β (Pₘ).η (blockExponent_pos r).le
      (Pₘ).beta_pos.le (Pₘ).eta_pos.le x radius bands y hy cut₀ shape₀ freq₀ chart profile frequency
      (returnedVelocityAtlasBudget_covers Lₘ m d i) a z hz).2.2
  exact exists_selected_history_with_zero_cubic_mean_and_geometry j β basis base φₘ λₘ r m rawRates rawₘ
    o b box stencil Uₘ coverₘ mesh fit width small many loss carried primary firstData rfl secondWords
    (fun s t hs ht zero ↦ thirdData s t hs ht zero
      (MaterialGridReturn.normalized_fourth_tensor_of_modes j β basis base φₘ λₘ r m rawRates rawₘ
        box Uₘ coverₘ s t hs ht.1 width small many loss rfl (primary 2))
      (MaterialGridReturn.normalized_fourth_tensor_regular_of_modes j β basis base φₘ λₘ r m rawRates rawₘ
        box Uₘ coverₘ s t hs ht.1 width small many loss rfl (primary 2)))

/-- The selected fixed-moment history pays the block at its purchased order. -/
theorem exists_fixedMoment_selected_quartic_with_zero_cubic_mean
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
    (secondWords : ∀ s : stageₘ 0 Uₘ Uₘ, receiptₘ s → SelectedMaterialGridWords (q := q) j β basis base φₘ λₘ
      r m rawRates rawₘ o b box Uₘ coverₘ (s.output j β basis) Uₘ 1)
    (thirdData : ∀ (s : stageₘ 0 Uₘ Uₘ) (t : stageₘ 1 (s.output j β basis) Uₘ),
      receiptₘ s → receiptₘ t → (t.output j β basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor Lₘ Uₘ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (order 2) ((bookₘ).2 0) ((bookₘ).2 1) ((bookₘ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₘ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ m d Rₘ cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧
      pack.mean 2 = 0 ∧ ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
        (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  intro total budget
  obtain ⟨s,_,t,_,zero,v,_⟩ := fixedMoment_selected_history j β basis r m rawRates o b box base «D» rule
    other oldWave cut₀ shape₀ freq₀ rawFee prim stencil mesh fit width small carried x radius bands profile
    frequency firstData secondWords thirdData
  obtain ⟨W,mem,price⟩ := QuarticComponentSolve.exists_weight (componentsₘ).componentSolve
  have same : W = (Uₘ).weight := mem
  subst W
  let pack := QuarticPacketFamily.ofWeights ![(Uₘ).weight,(s.output j β basis).weight,(t.output j β basis).weight,(v.output j β basis).weight]
  refine ⟨pack,rfl,zero,?_⟩
  exact quarticPackets_of_prepaid_grid_history j β basis base φₘ λₘ r m rawRates rawₘ box Uₘ coverₘ
    s t v block K₀ E₀ price le_rfl budget

/-- Fixed-moment callers with a full second supplier may use its selected
word geometry. The cubic mean is already provided by the first return. -/
theorem exists_fixedMoment_selected_quartic_with_fourth_source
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
      receiptₘ s → receiptₘ t →
      let T := mixedFourthZeroTensor Lₘ Uₘ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (order 2) ((bookₘ).2 0) ((bookₘ).2 1) ((bookₘ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₘ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ m d Rₘ cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
        (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  intro total budget
  obtain ⟨pack,first,_,prices⟩ :=
    exists_fixedMoment_selected_quartic_with_zero_cubic_mean j β basis r m rawRates o b box base «D» rule
      other oldWave cut₀ shape₀ freq₀ rawFee prim stencil mesh fit width small carried x radius bands profile
      frequency firstData (fun s hs ↦ (secondData s hs).some.word)
      (fun s t hs ht _ ↦ thirdData s t hs ht) block budget
  exact ⟨pack,first,prices⟩

/-- The original fixed-moment interface for fourth-stage suppliers that use the
previous physical receipts directly. -/
theorem exists_fixedMoment_selected_quartic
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
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ m d Rₘ cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
        (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  exact exists_fixedMoment_selected_quartic_with_fourth_source j β basis r m rawRates o b box base «D» rule
    other oldWave cut₀ shape₀ freq₀ rawFee prim stencil mesh fit width small carried x radius bands profile
    frequency firstData secondData (fun s t hs ht _ _ ↦ thirdData s t hs ht) block

section ReservedMoment
local notation "topₕ" => (max m demand)
local notation "rawₕ" => rawFee.withFixedMomentGaussian base.atlas winₘ r topₕ N cut₀ shape₀ freq₀
local notation "Qₕ" => (rawₕ).physicalAtlasPrices base.atlas base.window base.closed base.inside r topₕ
local notation "Pₕ" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M)
  j β basis r topₕ Rₘ Qₕ (nativeGridCountRate «ι» n)
local notation "ratesₕ" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M)
  j β basis r topₕ d Rₘ Qₕ (nativeGridCountRate «ι» n) Pₕ
local notation "capₕ" => prepaidGridCap (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r topₕ d Rₘ Qₕ
local notation "bookₕ" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M)
  j β basis topₕ d Rₘ Qₕ (nativeGridCountRate «ι» n)
local notation "maxOrderₕ" => quarticFeedbackOrder topₕ d
local notation "orderₕ" => quarticFeedbackSourceOrder topₕ d
variable (reserved : SampledPrimaryCosts (fixedLabelCells N) rule.indexMass id
  ((FixedGaussianMaterial.family «D»).select rule.node) (fun t : Fin N ↦ ((«D» (rule.node t)).width:ℝ)^2)
  (base.withMaterialPhases (fixedGaussianMaterial_phases base «D» rule other)
    (fixedGaussianMaterial_waves base «D» rule oldWave)) (max m demand) (nativeGridFeedbackDepth n r) K₀ E₀)
local notation "componentsₕ" => reserved.components cellsₘ rule.indexMass id marks wₘ
local notation "Uₕ" => (componentsₕ).selected
local notation "coverₕ" => fixedGaussianMaterial_primaryCover base «D» rule other oldWave reserved
local notation "sourceₕ" => SelectedMaterialGridForcing (q := q) j β basis base φₘ λₘ r topₕ rawRates rawₕ o b box Uₕ coverₕ
local notation "receiptₕ" => MaterialGridReturn j β basis base φₘ λₘ r topₕ rawRates rawₕ box Uₕ coverₕ
local notation "stageₕ" => (fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦ MixedStageInput
  (Cut := Cuts) (q := q) j β basis Lₘ (Rₘ i) (ratesₕ i) (quarticFeedbackBase topₕ d i) d Uₕ V Z i coverₕ)
local notation "rowₕ" => (fun (i : Fin 3) (W : MixedIntegerWord Key «ι» S F n q) ↦ 0 < W.seed ∧
  IntegerReturnInput W.domain W.samples W.outerBody (Real.sqrt (base.amplitude^W.exponent)) demand W.seed W.forcing ∧
  W.seed ≤ ((ratesₕ i).seed:ℝ)*base.amplitude^(-(ratesₕ i).seedLoss)*(Lₘ).δ^(-3*(i.val:ℝ)/2))

/-- Select the fixed-moment fields once at the maximum of the block and
source orders. Each of their three native sources retains its requested
jet, and these same four weights pay the comparison price at block order. -/
theorem exists_fixedMoment_selected_quartic_at_reserved_order_with_geometry
    (stencil : ∀ a x, x ∈ tsupport (base.atlas.part a) → gridCardinalStencil (nativeChart (base.chart a) (o a) b x) ⊆ box)
    (mesh : (b:ℝ) ≤ 1)
    (fit : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pₕ).β → Real.sqrt (base.amplitude^y) ≤ b)
    (width : base.exponent = blockExponent r+2*(Pₕ).β) (small : base.amplitude ≤ capₕ)
    (carried : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a)
    (x : Fin N → ℝ) (radius : ∀ t, ((«D» (rule.node t)).width:ℝ) = Real.sqrt (base.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₕ).β)
    (profile : ∀ t : Fin N, let B := «D» (rule.node t)
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (maxOrderₕ+1) unitWidth univ Z B.cutoff cut₀ ∧
      ForcingJet (maxOrderₕ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape₀ ∧
      ForcingJet (maxOrderₕ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape₀)
    (frequency : ∀ t, ‖(«D» (rule.node t)).frequency‖ ≤ freq₀)
    (firstData : sourceₕ Uₕ Uₕ 0)
    (secondWords : ∀ s : stageₕ 0 Uₕ Uₕ, receiptₕ s → SelectedMaterialGridWords (q := q) j β basis base φₘ λₘ
      r topₕ rawRates rawₕ o b box Uₕ coverₕ (s.output j β basis) Uₕ 1)
    (thirdData : ∀ (s : stageₕ 0 Uₕ Uₕ) (t : stageₕ 1 (s.output j β basis) Uₕ),
      receiptₕ s → receiptₕ t → (t.output j β basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor Lₘ Uₕ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (orderₕ 2) ((bookₕ).2 0) ((bookₕ).2 1) ((bookₕ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (orderₕ 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₕ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ topₕ d Rₘ ratesₕ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ s : stageₕ 0 Uₕ Uₕ, receiptₕ s ∧ ∃ t : stageₕ 1 (s.output j β basis) Uₕ, receiptₕ t ∧
      ∃ v : stageₕ 2 (s.output j β basis) (t.output j β basis), receiptₕ v ∧
      SelectedGridWordLocations base o b box s.cut s.words ∧
      SelectedGridWordLocations base o b box t.cut t.words ∧
      SelectedGridWordLocations base o b box v.cut v.words ∧
      let pack := QuarticPacketFamily.ofWeights
        ![(Uₕ).weight,(s.output j β basis).weight,(t.output j β basis).weight,(v.output j β basis).weight]
      pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧ pack.mean 2 = 0 ∧
      (∀ a, rowₕ 0 (s.words a)) ∧ (∀ a, rowₕ 1 (t.words a)) ∧ (∀ a, rowₕ 2 (v.words a)) ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
        ((Lₘ).chart a) z block m (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  intro total budget
  obtain ⟨s,hs,t,ht,zero,v,hv,gs,gt,gv⟩ :=
    fixedMoment_selected_history j β basis r topₕ rawRates o b box base «D» rule other oldWave
      cut₀ shape₀ freq₀ rawFee reserved stencil mesh fit width small carried x radius bands profile
      frequency firstData secondWords thirdData
  obtain ⟨W,mem,price⟩ := QuarticComponentSolve.exists_weight (componentsₕ).componentSolve
  have same : W = (Uₕ).weight := mem
  subst W
  have caps := earlyMixedTotals_spec (κ := Key) (q := q) j β basis base.atlas winₘ topₕ d Rₘ ratesₕ
    (N : ℝ≥0).property K₀ E₀
  refine ⟨s,hs,t,ht,v,hv,gs,gt,gv,rfl,zero,?_⟩
  apply quarticPacketPrices_of_reserved_grid_stages («Cuts» := Cuts) j β basis r m demand Rₘ Qₕ
    (nativeGridCountRate «ι» n) Lₘ Uₕ coverₕ block s t v K₀ E₀
    (fun a z hz ↦ ⟨(price a z hz).some.lower_order (Nat.le_max_left m demand)⟩)
    total.1 total.2 caps.1 caps.2.2.1 caps.2.2.2.1 budget
  intro i
  rw [mixedChainPrices_eq_early j β basis base.atlas winₘ Lₘ rfl rfl]
  exact caps.2.2.2.2 i

/-- The reserved-order packet estimate obtained from the same selected history. -/
theorem exists_fixedMoment_selected_quartic_at_reserved_order
    (stencil : ∀ a x, x ∈ tsupport (base.atlas.part a) → gridCardinalStencil (nativeChart (base.chart a) (o a) b x) ⊆ box)
    (mesh : (b:ℝ) ≤ 1)
    (fit : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pₕ).β → Real.sqrt (base.amplitude^y) ≤ b)
    (width : base.exponent = blockExponent r+2*(Pₕ).β) (small : base.amplitude ≤ capₕ)
    (carried : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a)
    (x : Fin N → ℝ) (radius : ∀ t, ((«D» (rule.node t)).width:ℝ) = Real.sqrt (base.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₕ).β)
    (profile : ∀ t : Fin N, let B := «D» (rule.node t)
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (maxOrderₕ+1) unitWidth univ Z B.cutoff cut₀ ∧
      ForcingJet (maxOrderₕ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape₀ ∧
      ForcingJet (maxOrderₕ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape₀)
    (frequency : ∀ t, ‖(«D» (rule.node t)).frequency‖ ≤ freq₀)
    (firstData : sourceₕ Uₕ Uₕ 0)
    (secondWords : ∀ s : stageₕ 0 Uₕ Uₕ, receiptₕ s → SelectedMaterialGridWords (q := q) j β basis base φₘ λₘ
      r topₕ rawRates rawₕ o b box Uₕ coverₕ (s.output j β basis) Uₕ 1)
    (thirdData : ∀ (s : stageₕ 0 Uₕ Uₕ) (t : stageₕ 1 (s.output j β basis) Uₕ),
      receiptₕ s → receiptₕ t → (t.output j β basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor Lₘ Uₕ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (orderₕ 2) ((bookₕ).2 0) ((bookₕ).2 1) ((bookₕ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (orderₕ 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₕ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ topₕ d Rₘ ratesₕ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ s : stageₕ 0 Uₕ Uₕ, receiptₕ s ∧ ∃ t : stageₕ 1 (s.output j β basis) Uₕ, receiptₕ t ∧
      ∃ v : stageₕ 2 (s.output j β basis) (t.output j β basis), receiptₕ v ∧
      let pack := QuarticPacketFamily.ofWeights
        ![(Uₕ).weight,(s.output j β basis).weight,(t.output j β basis).weight,(v.output j β basis).weight]
      pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧ pack.mean 2 = 0 ∧
      (∀ a, rowₕ 0 (s.words a)) ∧ (∀ a, rowₕ 1 (t.words a)) ∧ (∀ a, rowₕ 2 (v.words a)) ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
        ((Lₘ).chart a) z block m (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  intro total budget
  obtain ⟨s,hs,t,ht,v,hv,_,_,_,paid⟩ :=
    exists_fixedMoment_selected_quartic_at_reserved_order_with_geometry (demand := demand)
      j β basis r m rawRates o b box base «D» rule other oldWave cut₀ shape₀ freq₀ rawFee reserved
      stencil mesh fit width small carried x radius bands profile frequency firstData secondWords thirdData block budget
  exact ⟨s,hs,t,ht,v,hv,paid⟩

/-- The selected grid uses a profile certificate for the sampled nodes. All
word locations, source budgets and packet prices refer to the same three stages. -/
abbrev FixedMomentReservedGridSelectionFrom (profileData : Prop) (block : TransferBlock) : Prop :=
  ∀ (stencil : ∀ a x, x ∈ tsupport (base.atlas.part a) → gridCardinalStencil (nativeChart (base.chart a) (o a) b x) ⊆ box)
    (mesh : (b:ℝ) ≤ 1)
    (fit : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pₕ).β → Real.sqrt (base.amplitude^y) ≤ b)
    (width : base.exponent = blockExponent r+2*(Pₕ).β) (small : base.amplitude ≤ capₕ)
    (carried : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a)
    (x : Fin N → ℝ) (radius : ∀ t, ((«D» (rule.node t)).width:ℝ) = Real.sqrt (base.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₕ).β)
    (profile : profileData)
    (frequency : ∀ t, ‖(«D» (rule.node t)).frequency‖ ≤ freq₀)
    (firstData : sourceₕ Uₕ Uₕ 0)
    (secondWords : ∀ s : stageₕ 0 Uₕ Uₕ, receiptₕ s → SelectedMaterialGridWords (q := q) j β basis base φₘ λₘ
      r topₕ rawRates rawₕ o b box Uₕ coverₕ (s.output j β basis) Uₕ 1)
    (thirdData : ∀ (s : stageₕ 0 Uₕ Uₕ) (t : stageₕ 1 (s.output j β basis) Uₕ),
      receiptₕ s → receiptₕ t → (t.output j β basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor Lₘ Uₕ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (orderₕ 2) ((bookₕ).2 0) ((bookₕ).2 1) ((bookₕ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (orderₕ 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₕ (s.output j β basis) (t.output j β basis) 2)),
    ∃ s : stageₕ 0 Uₕ Uₕ, receiptₕ s ∧ ∃ t : stageₕ 1 (s.output j β basis) Uₕ, receiptₕ t ∧
      ∃ v : stageₕ 2 (s.output j β basis) (t.output j β basis), receiptₕ v ∧
      SelectedGridWordLocations base o b box s.cut s.words ∧
      SelectedGridWordLocations base o b box t.cut t.words ∧
      SelectedGridWordLocations base o b box v.cut v.words ∧
      let pack := QuarticPacketFamily.ofWeights
        ![(Uₕ).weight,(s.output j β basis).weight,(t.output j β basis).weight,(v.output j β basis).weight]
      pack.field 0 = (rule.weightField (FixedGaussianMaterial.family «D») wₘ).field ∧ pack.mean 2 = 0 ∧
      (∀ a, rowₕ 0 (s.words a)) ∧ (∀ a, rowₕ 1 (t.words a)) ∧ (∀ a, rowₕ 2 (v.words a)) ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference
        ((Lₘ).chart a) z block m (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ)

/-- The three stages selected on a fixed moment rule, with their native word
receipts at the reserved order and the same four weights priced on `block`. -/
abbrev FixedMomentReservedGridSelection (block : TransferBlock) : Prop :=
  FixedMomentReservedGridSelectionFrom (q := q) (demand := demand) j β basis r m rawRates
    o b box base «D» rule other oldWave cut₀ shape₀ freq₀ rawFee reserved
    (∀ t : Fin N, let B := «D» (rule.node t)
      let Z := GaussianPrimary.offset B.center B.width '' B.body
      ForcingJet (maxOrderₕ+1) unitWidth univ Z B.cutoff cut₀ ∧
      ForcingJet (maxOrderₕ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.cosine y) shape₀ ∧
      ForcingJet (maxOrderₕ+1) unitWidth univ Z (fun y ↦ GaussianPrimary.envelope y • B.sine y) shape₀) block

/-- The atlas and window buy one correction block before the grid, Gaussian
material and moment rule. The selected words on each later grid pay that block
at order `m` and retain their original forcing through order `demand`. -/
theorem exists_prepaid_fixedMoment_selected_quartic :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ topₕ d Rₘ ratesₕ N K₀ E₀
    ∃ block : TransferBlock,
      block.grade = Checks.outputGrade (blockExponent r) ∧ block.ε = blockExponent r/2048 ∧
      4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice ∧
      CorrectionSourceObservation base.atlas block (quarticFeedbackOrder topₕ d) ∧
      ∀ (origin : «ι» → E n) (spacing : {t : ℝ // 0 < t}) (grid : Finset (Fin n → ℤ))
        (material : Θ → FixedGaussianMaterial base) (moments : PositiveMomentRule μ φ N)
        (restPhase : Key → M → ℝ) (restWave : Key → ℝ)
        (primary : SampledPrimaryCosts (fixedLabelCells N) moments.indexMass id
          ((FixedGaussianMaterial.family material).select moments.node)
          (fun t : Fin N ↦ ((material (moments.node t)).width:ℝ)^2)
          (base.withMaterialPhases (fixedGaussianMaterial_phases base material moments restPhase)
            (fixedGaussianMaterial_waves base material moments restWave)) topₕ d K₀ E₀),
        FixedMomentReservedGridSelection (q := q) (demand := demand) j β basis r m rawRates
          origin spacing grid base material moments restPhase restWave cut₀ shape₀ freq₀ rawFee primary block := by
  intro total
  obtain ⟨block,gradeBlock,epsilon,velocity,comparison,observe,pay⟩ :=
    exists_reserved_prepaid_grid_block (κ := Key) (q := q) j β basis base.atlas winₘ r m demand Rₘ Qₕ
      (nativeGridCountRate «ι» n) N K₀ E₀
  refine ⟨block,gradeBlock,epsilon,velocity,comparison,observe,?_⟩
  intro origin spacing grid material moments restPhase restWave primary
  intro stencil mesh fit width small carried x radius bands profile frequency firstData secondWords thirdData
  obtain ⟨s,hs,t,ht,zero,v,hv,gs,gt,gv⟩ :=
    fixedMoment_selected_history j β basis r topₕ rawRates origin spacing grid base material moments
      restPhase restWave cut₀ shape₀ freq₀ rawFee primary stencil mesh fit width small carried x radius
      bands profile frequency firstData secondWords thirdData
  let components := primary.components (fixedLabelCells N) moments.indexMass id
    ((FixedGaussianMaterial.family material).select moments.node)
    (fun t : Fin N ↦ ((material (moments.node t)).width:ℝ)^2)
  obtain ⟨W,mem,price⟩ := QuarticComponentSolve.exists_weight components.componentSolve
  have same : W = components.selected.weight := mem
  subst W
  let momentSite := base.withMaterialPhases (fixedGaussianMaterial_phases base material moments restPhase)
    (fixedGaussianMaterial_waves base material moments restWave)
  let cover := fixedGaussianMaterial_primaryCover base material moments restPhase restWave primary
  refine ⟨s,hs,t,ht,v,hv,gs,gt,gv,rfl,zero,?_⟩
  exact pay (↥(Finset.univ ×ˢ grid : Finset («ι» × (Fin n → ℤ)))) momentSite components.selected cover
    rfl rfl rfl s t v (fun a z hz ↦ ⟨(price a z hz).some.lower_order (Nat.le_max_left m demand)⟩)

/-- The finite chirped menu pays the three Gaussian profile jets at the
reserved order. Its prices and the correction block precede the actual chart
centers, parameter values, grid and positive moment rule. -/
theorem PrimaryChirpedMenu.exists_prepaid_selected_quartic
    {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
    (menu : PrimaryChirpedMenu Index Param n) :
    let profileDegree := quarticFeedbackOrder (max m demand) d+1
    let cut := menu.cutoffPrice profileDegree
    let shape := menu.gaussianSumPrice profileDegree
    let materialCosts := rawFee.withFixedMomentGaussian base.atlas winₘ r topₕ N cut shape freq₀
    let atlasCosts := materialCosts.physicalAtlasPrices base.atlas base.window base.closed base.inside r topₕ
    let params := nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M)
      j β basis r topₕ Rₘ atlasCosts (nativeGridCountRate «ι» n)
    let stageRates := prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M)
      j β basis r topₕ d Rₘ atlasCosts (nativeGridCountRate «ι» n) params
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ topₕ d Rₘ stageRates N K₀ E₀
    ∃ block : TransferBlock,
      block.grade = Checks.outputGrade (blockExponent r) ∧ block.ε = blockExponent r/2048 ∧
      4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice ∧
      CorrectionSourceObservation base.atlas block (quarticFeedbackOrder topₕ d) ∧
      ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
        (origin : Θ → «ι») (center : Θ → E n) (ξ : Θ → StrongDual ℝ (E n))
        (spatial : Θ → {t : ℝ // 0 < t})
        (target : ∀ θ, primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ (base.chart (origin θ)).target)
        (windows : ∀ θ, (base.chart (origin θ)).symm '' primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ base.window (origin θ))
        (coordinate : Θ → Param) (factor : Θ → ℝ) (moments : PositiveMomentRule μ φ N)
        (restPhase : Key → M → ℝ) (restWave : Key → ℝ),
        let material := fun θ ↦ menu.material base (origin θ) (center θ) (ξ θ) (spatial θ)
          (target θ) (windows θ) (coordinate θ) (factor θ)
        ∀ primary : SampledPrimaryCosts (fixedLabelCells N) moments.indexMass id
          ((FixedGaussianMaterial.family material).select moments.node)
          (fun t : Fin N ↦ ((material (moments.node t)).width:ℝ)^2)
          (base.withMaterialPhases (fixedGaussianMaterial_phases base material moments restPhase)
            (fixedGaussianMaterial_waves base material moments restWave)) topₕ d K₀ E₀,
        FixedMomentReservedGridSelectionFrom (q := q) (demand := demand) j β basis r m rawRates
          o b box base material moments restPhase restWave cut shape freq₀ rawFee primary
          ((∀ t, coordinate (moments.node t) ∈ menu.parameters) ∧
            (∀ t, (spatial (moments.node t):ℝ) ∈ menu.kernelWidth) ∧
            (∀ t, |factor (moments.node t)| ≤ 1)) block := by
  intro profileDegree cut shape materialCosts atlasCosts params stageRates total
  obtain ⟨block,gradeBlock,epsilon,velocity,comparison,observe,buy⟩ :=
    exists_prepaid_fixedMoment_selected_quartic (q := q) (μ := μ) (φ := φ) (N := N)
      (K₀ := K₀) (E₀ := E₀) (demand := demand) (j := j) (β := β) (basis := basis)
      (r := r) (m := m) (rawRates := rawRates) (base := base) (cut₀ := cut) (shape₀ := shape)
      (freq₀ := freq₀) (rawFee := rawFee)
  refine ⟨block,gradeBlock,epsilon,velocity,comparison,observe,?_⟩
  intro o b box origin center ξ spatial target windows coordinate factor moments restPhase restWave material primary
  intro stencil mesh fit width small carried x radius bands data
  obtain ⟨membership,sizes,factors⟩ := data
  exact buy o b box material moments restPhase restWave primary stencil mesh fit width small carried x radius bands
    (fun t ↦ menu.material_profile base (origin (moments.node t)) (center (moments.node t))
      (ξ (moments.node t)) (spatial (moments.node t)) (target (moments.node t)) (windows (moments.node t))
      profileDegree (coordinate (moments.node t)) (membership t) (sizes t) (factor (moments.node t)) (factors t))

end ReservedMoment

end FixedMoment

section FiniteMenu
variable {Θ Vₘ : Type*} [MeasurableSpace Θ] [NormedAddCommGroup Vₘ] [InnerProductSpace ℝ Vₘ]
  [FiniteDimensional ℝ Vₘ] {μ : Measure Θ} {φ : Θ → Vₘ} {N : ℕ}
local notation "Key" => (ℕ ⊕ ℕ)
variable {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  (menu : PrimaryChirpedMenu Index Param n) (base : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (origin : Θ → «ι»)
  (center : Θ → (E n)) (ξ : Θ → StrongDual ℝ (E n)) (spatial : Θ → {t : ℝ // 0 < t})
  (target : ∀ θ, primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ (base.chart (origin θ)).target)
  (windows : ∀ θ, (base.chart (origin θ)).symm '' primaryCutoffBody menu.cutoff (center θ) (spatial θ) ⊆ base.window (origin θ))
  (coordinate : Θ → Param) (factor : Θ → ℝ) (rule : PositiveMomentRule μ φ N)
  (other : (ℕ ⊕ ℕ) → M → ℝ) (oldWave : (ℕ ⊕ ℕ) → ℝ)
local notation "materialₘ" => (fun θ ↦ menu.material base (origin θ) (center θ) (ξ θ) (spatial θ)
  (target θ) (windows θ) (coordinate θ) (factor θ))
local notation "φₘ" => fixedGaussianMaterial_phases base materialₘ rule other
local notation "λₘ" => fixedGaussianMaterial_waves base materialₘ rule oldWave
local notation "Lₘ" => base.withMaterialPhases φₘ λₘ
local notation "wₘ" => (fun t : Fin N ↦ ((materialₘ (rule.node t)).width:ℝ)^2)
local notation "cellsₘ" => (fixedLabelCells N)
local notation "marks" => ((FixedGaussianMaterial.family materialₘ).select rule.node)
local notation "winₘ" => (⟨base.window,base.closed,base.inside⟩ : MixedPriceGeometry base.atlas)
variable (freq₀ : ℝ≥0) (rawFee : NativeGridSeedCosts)
local notation "cut₀" => menu.cutoffPrice (quarticFeedbackOrder m d+1)
local notation "shape₀" => menu.gaussianSumPrice (quarticFeedbackOrder m d+1)
local notation "rawₘ" => rawFee.withFixedMomentGaussian base.atlas winₘ r m N cut₀ shape₀ freq₀
local notation "Qₘ" => (rawₘ).physicalAtlasPrices base.atlas base.window base.closed base.inside r m
local notation "Rₘ" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "Pₘ" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m Rₘ Qₘ (nativeGridCountRate «ι» n)
local notation "cₘ" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m d Rₘ Qₘ (nativeGridCountRate «ι» n) Pₘ
local notation "capₘ" => prepaidGridCap (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m d Rₘ Qₘ
local notation "bookₘ" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis m d Rₘ Qₘ (nativeGridCountRate «ι» n)
local notation "orderₘ" => quarticFeedbackOrder m d
local notation "unitWidth" => (⟨1,one_pos⟩ : Pos)
variable {K₀ E₀ : ℝ}
variable (prim :
  let material := fun θ : Θ ↦ menu.material base (origin θ) (center θ) (ξ θ) (spatial θ)
    (target θ) (windows θ) (coordinate θ) (factor θ)
  SampledPrimaryCosts (fixedLabelCells N) rule.indexMass id ((FixedGaussianMaterial.family material).select rule.node)
    (fun t : Fin N ↦ ((material (rule.node t)).width:ℝ)^2)
    (base.withMaterialPhases (fixedGaussianMaterial_phases base material rule other)
      (fixedGaussianMaterial_waves base material rule oldWave)) m (nativeGridFeedbackDepth n r) K₀ E₀)
local notation "componentsₘ" => prim.components cellsₘ rule.indexMass id marks wₘ
local notation "Uₘ" => (componentsₘ).selected
local notation "coverₘ" => fixedGaussianMaterial_primaryCover base materialₘ rule other oldWave prim
local notation "sourceₘ" => SelectedMaterialGridForcing (q := q) j β basis base φₘ λₘ r m rawRates rawₘ o b box Uₘ coverₘ
local notation "stageₘ" => (fun (i : Fin 3) (V Z : MixedPhysicalWeight Key n M) ↦ MixedStageInput
  (Cut := Cuts) (q := q) j β basis Lₘ (Rₘ i) (cₘ i) (grade i) d Uₘ V Z i coverₘ)
local notation "receiptₘ" => MaterialGridReturn j β basis base φₘ λₘ r m rawRates rawₘ box Uₘ coverₘ

/-- Use the finite chirped coefficient menu in the actual selected
quartic. At a corrected node the only profile information requested
is its membership in the original compact menu and its scale factor.
The derivative constants were purchased at the common maximal order. -/
theorem PrimaryChirpedMenu.exists_selected_quartic_with_zero_cubic_mean
    (stencil : ∀ a x, x ∈ tsupport (base.atlas.part a) → gridCardinalStencil (nativeChart (base.chart a) (o a) b x) ⊆ box)
    (mesh : (b:ℝ) ≤ 1)
    (fit : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pₘ).β → Real.sqrt (base.amplitude^y) ≤ b)
    (width : base.exponent = blockExponent r+2*(Pₘ).β) (small : base.amplitude ≤ capₘ)
    (carried : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a)
    (x : Fin N → ℝ) (radius : ∀ t, ((materialₘ (rule.node t)).width:ℝ) = Real.sqrt (base.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₘ).β)
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1)
    (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq₀)
    (firstData : sourceₘ Uₘ Uₘ 0)
    (secondWords : ∀ s : stageₘ 0 Uₘ Uₘ, receiptₘ s → SelectedMaterialGridWords (q := q) j β basis base φₘ λₘ
      r m rawRates rawₘ o b box Uₘ coverₘ (s.output j β basis) Uₘ 1)
    (thirdData : ∀ (s : stageₘ 0 Uₘ Uₘ) (t : stageₘ 1 (s.output j β basis) Uₘ),
      receiptₘ s → receiptₘ t → (t.output j β basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor Lₘ Uₘ (s.output j β basis) (t.output j β basis)
      let A₀ := (base.amplitude^(blockExponent r))^(-3:ℝ)*base.amplitude^(-(blockExponent r/32))
      let w : Pos := ⟨Real.sqrt (base.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos base.positive _)⟩
      let rate := quarticGramSeedRate (order 2) ((bookₘ).2 0) ((bookₘ).2 1) ((bookₘ).2 2) 2
      (∀ a z, z ∈ (Lₘ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lₘ).chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField ((Lₘ).chart a) T.val)
          ((rate.coefficient:ℝ)*base.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (sourceₘ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ m d Rₘ cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧
      pack.mean 2 = 0 ∧ ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
        (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  exact exists_fixedMoment_selected_quartic_with_zero_cubic_mean j β basis r m rawRates o b box base materialₘ rule other oldWave
    cut₀ shape₀ freq₀ rawFee prim stencil mesh fit width small carried x radius bands
    (fun t ↦ menu.material_profile base (origin (rule.node t)) (center (rule.node t)) (ξ (rule.node t))
      (spatial (rule.node t)) (target (rule.node t)) (windows (rule.node t)) (orderₘ+1)
      (coordinate (rule.node t)) (membership t) (sizes t) (factor (rule.node t)) (factors t))
    frequency firstData secondWords thirdData block

/-- The full-supplier menu interface uses the selected words of its second
supplier. Its fourth supplier consumes the two preceding physical returns. -/
theorem PrimaryChirpedMenu.exists_selected_quartic
    (stencil : ∀ a x, x ∈ tsupport (base.atlas.part a) → gridCardinalStencil (nativeChart (base.chart a) (o a) b x) ⊆ box)
    (mesh : (b:ℝ) ≤ 1)
    (fit : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(Pₘ).β → Real.sqrt (base.amplitude^y) ≤ b)
    (width : base.exponent = blockExponent r+2*(Pₘ).β) (small : base.amplitude ≤ capₘ)
    (carried : ∀ a, tsupport (base.atlas.part a) ⊆ base.window a)
    (x : Fin N → ℝ) (radius : ∀ t, ((materialₘ (rule.node t)).width:ℝ) = Real.sqrt (base.amplitude^(x t)))
    (bands : ∀ t, x t = blockExponent r ∨ x t = blockExponent r+2*(Pₘ).β)
    (membership : ∀ t, coordinate (rule.node t) ∈ menu.parameters)
    (sizes : ∀ t, (spatial (rule.node t):ℝ) ∈ menu.kernelWidth)
    (factors : ∀ t, |factor (rule.node t)| ≤ 1)
    (frequency : ∀ t, ‖ξ (rule.node t)‖ ≤ freq₀)
    (firstData : sourceₘ Uₘ Uₘ 0)
    (secondData : ∀ s : stageₘ 0 Uₘ Uₘ, receiptₘ s → Nonempty (sourceₘ (s.output j β basis) Uₘ 1))
    (thirdData : ∀ (s : stageₘ 0 Uₘ Uₘ) (t : stageₘ 1 (s.output j β basis) Uₘ),
      receiptₘ s → receiptₘ t → Nonempty (sourceₘ (s.output j β basis) (t.output j β basis) 2))
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β basis base.atlas winₘ m d Rₘ cₘ N K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ pack : QuarticPacketFamily n M, pack.field 0 = (rule.weightField (FixedGaussianMaterial.family materialₘ) wₘ).field ∧
      ∀ a z, z ∈ (Lₘ).obs a → Nonempty (QuarticPacketPrices pack (Lₘ).demand (Lₘ).reference ((Lₘ).chart a) z block m
        (Real.sqrt base.amplitude) (Lₘ).σ base.amplitude (Lₘ).δ) := by
  intro total budget
  obtain ⟨pack,first,_,prices⟩ :=
    PrimaryChirpedMenu.exists_selected_quartic_with_zero_cubic_mean j β basis r m rawRates o b box
      menu base origin center ξ spatial target windows coordinate factor rule other oldWave freq₀ rawFee prim
      stencil mesh fit width small carried x radius bands membership sizes factors frequency firstData
      (fun s hs ↦ (secondData s hs).some.word) (fun s t hs ht _ _ _ ↦ thirdData s t hs ht) block budget
  exact ⟨pack,first,prices⟩

end FiniteMenu

#print axioms PrimaryChirpedMenu.exists_selected_quartic_with_zero_cubic_mean
#print axioms PrimaryChirpedMenu.exists_selected_quartic
#print axioms PrimaryChirpedMenu.exists_prepaid_selected_quartic

#print axioms selected_quadratic_label_no_single_character
#print axioms cubic_formalMean_zero_of_quadratic_labels
#print axioms selectedQuadratic_cubicMeanData
#print axioms selectedGridComponents_cubicMeanData

#print axioms selectedGrid_physical_principal_sum
#print axioms selectedGridInputs_of_material
#print axioms exists_selected_material_grid_stage_with_geometry
#print axioms exists_selected_material_grid_stage_with_rows
#print axioms exists_selected_material_grid_stage_with_exponent
#print axioms exists_selected_material_grid_stage
#print axioms exists_selected_history_with_zero_cubic_mean
#print axioms exists_selected_history_with_zero_cubic_mean_and_geometry
#print axioms MaterialGridReturn.observed_of_zero_cubic_mean
#print axioms MaterialGridReturn.observed_same_width
#print axioms MaterialGridReturn.normalized_fourth_at_coarse_width
#print axioms MaterialGridReturn.normalized_fourth_tensor_at_coarse_width
#print axioms MaterialGridReturn.normalized_fourth_tensor_regular
#print axioms MaterialGridReturn.normalized_fourth_tensor_of_modes
#print axioms MaterialGridReturn.normalized_fourth_tensor_regular_of_modes
#print axioms exists_fixedMoment_selected_quartic_with_fourth_source
#print axioms exists_fixedMoment_selected_quartic_with_zero_cubic_mean
#print axioms exists_fixedMoment_selected_quartic_at_reserved_order
#print axioms exists_fixedMoment_selected_quartic_at_reserved_order_with_geometry
#print axioms exists_prepaid_fixedMoment_selected_quartic
#print axioms exists_fixedMoment_selected_quartic
end CriticalEmbedding.Convergence
end
