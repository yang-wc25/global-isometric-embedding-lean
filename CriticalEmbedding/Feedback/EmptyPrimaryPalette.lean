import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Endpoint.NativeOriginalCubature

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedEmptyPrimary
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key idx n M
local notation "Weight" => MixedPhysicalWeight Key n M

/-- An empty primary alphabet admits no selected nonzero word, even
before imposing any restriction on the two returned weights. -/
theorem funded_empty_palette (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (empty : U.weight.count = 0) (c : idx) (O : Set X)
    {k : ℕ} {Z : Set X}
    {forcing : X → X → X → ((Key →₀ ℤ) →₀ ℝ) × ((Key →₀ ℤ) →₀ ℝ)}
    {l : Key →₀ ℤ}
    (h : l ∈ selectedReturnWordSet (fourierCellPrimaryPalette L U cover c O) k Z forcing) : False := by
  obtain ⟨nz,used,_⟩ := selectedReturnWordSet_spec h
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr nz
  obtain ⟨j,_,_⟩ := Finset.mem_image.mp (used ha)
  exact Nat.not_lt_zero j.val (j.isLt.trans_eq empty)

/-- An empty family with zero mean has zero cost on every receiving
window, including the true derivative of the mean. -/
theorem funded_empty_velocity (L : Site) (U : Weight)
    (zero : U.weight.mean = 0) (empty : U.weight.count = 0)
    (i : idx) (z : X) (hz : z ∈ L.obs i) (N : ℕ) (ell : {v : ℝ // 0 < v})
    (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) :
    L.observedVelocityWindow U i N ell rate τ prior z := by
  let e := L.chart i
  have inside : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) _ _ hz
  let cost : Fin U.weight.count → ℝ := fun _ ↦ 0
  refine ⟨e.target,Option.elim' 0 cost,e.open_target,inside,Subset.rfl,?_,?_⟩
  · exact fullVelocityJetTable_of_zero_mean_modes _ e
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale) N ell _ _
      e.open_target (Set.singleton_subset_iff.mpr inside) Subset.rfl zero cost
      (fun j ↦ (Nat.not_lt_zero j.val (j.isLt.trans_eq empty)).elim)
  have nonePaid : Option.elim' (0:ℝ) cost = fun _ ↦ 0 := by
    funext j
    cases j <;> rfl
  rw [nonePaid,Finset.sum_const_zero]
  exact ⟨le_rfl,rate.value_nonneg L.positive.le (Real.rpow_nonneg L.positive.le _) τ prior⟩

/-- The primary forcing is identically zero. Its zero solution is
available at any two nonnegative prices. The full tensor demand
remains in the second forcing. -/
def fundedEmptyPrimary (site : Site) (m : ℕ) (K fee : ℝ≥0) :
    PrimaryFeedbackComponents site m K fee := by
  let mean : QuarticMeanField n M := ⟨0,contMDiff_const⟩
  let data : QuarticComponentData n idx 0 :=
    { wavelength := fun _ ↦ 0, carrier := fun _ _ _ ↦ 0, principal := fun _ _ _ _ _ ↦ 0,
      meanValue := fun _ _ ↦ 0, packetValue := fun _ _ _ ↦ 0,
      meanError := fun _ _ _ ↦ 0, packetError := fun _ _ _ _ ↦ 0 }
  refine ⟨0,data,mean,(fun a ↦ Fin.elim0 a),(fun a ↦ Fin.elim0 a),?_,
    (fun a ↦ Fin.elim0 a),?_,?_⟩
  · have vanish : linearStrain (I:=IM) site.σ site.reference (0 : M → Y) = 0 := by
      funext x
      ext u v
      change site.σ⁻¹ * metricCrossTerm (I:=IM) site.reference (fun _ : M ↦ (0:Y)) x u v = 0
      rw [← deriv_actual_metric_path site.reference _ site.smooth contMDiff_const]
      simp
    intro i z _
    refine ⟨⟨by simp [mean,data],?_⟩,?_⟩
    · intro j _
      change site.δ^j*‖iteratedFDerivWithin ℝ (j+1) (fun _ : X ↦ (0:Y)) (site.chart i).target z‖ ≤ 0
      simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]
    intro k _ u v
    have eq : (fun y ↦ quarticPacketComponent (site.chart i) u v (0:TensorSection (I:=IM) (M:=M)) y -
        quarticPacketComponent (site.chart i) u v (linearStrain (I:=IM) site.σ site.reference mean.field) y -
        ∑ a, (data.carrier i a y * data.principal i a u v y).re) = fun _ : X ↦ (0:ℝ) := by
      funext y
      rw [show mean.field = (0 : M → Y) from rfl,vanish,sub_self]
      simp [data]
    rw [eq]
    refine ⟨⟨Set.univ,isOpen_univ,Set.mem_univ _,contDiffWithinAt_const,?_⟩⟩
    cases k with
    | zero => simp [data,norm_iteratedFDerivWithin_zero]
    | succ j => simp [data,iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]
  · intro i z _
    simp only [data,Finset.sum_const_zero,add_zero,mul_zero]
    exact mul_nonneg K.property (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro i z _ k _
    simp only [data,Finset.sum_const_zero,add_zero,mul_zero]
    exact mul_nonneg fee.property (Real.rpow_nonneg site.positive.le _)

def fundedEmptyCover (site : Site) (m : ℕ) (K fee : ℝ≥0) :
    MixedPrimaryCover site (fundedEmptyPrimary site m K fee).selected := by
  let source : Fin 0 → idx := fun j ↦ Fin.elim0 j
  let body : Fin 0 → Set X := fun j ↦ Fin.elim0 j
  refine ⟨source,body,(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),
    (fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),(fun j ↦ Fin.elim0 j),0,0,?_⟩
  intro i z _
  have empty : activeIntegerPacketModes site.chart source body i z = ∅ := by
    apply Finset.ext
    intro j
    exact Fin.elim0 j
  rw [empty]
  simp

#print axioms funded_empty_palette
#print axioms funded_empty_velocity
#print axioms fundedEmptyPrimary
#print axioms fundedEmptyCover

end FundedEmptyPrimary

section FundedEmptyStage
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
variable {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "R" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := (ℕ ⊕ ℕ)) («ι» := «ι») (q := q) (M := M) j β basis r m R Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "book" => prepaidGridBook (κ := (ℕ ⊕ ℕ)) («ι» := «ι») (q := q) (M := M) j β basis m d R Q (nativeGridCountRate «ι» n)
local notation "rates" => prepaidGridRates (κ := (ℕ ⊕ ℕ)) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q (nativeGridCountRate «ι» n) P
local notation "cap" => prepaidGridCap (κ := (ℕ ⊕ ℕ)) («ι» := «ι») (q := q) (M := M) j β basis r m d R Q
local notation "order" => quarticFeedbackSourceOrder m d
local notation "grade" => quarticFeedbackBase m d
local notation "coarse" => (blockExponent r)
local notation "fine" => (blockExponent r+2*(P).β)
variable (o : «ι» → (E n)) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
  (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) → gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
local notation "Cuts" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
variable (U : (MixedPhysicalWeight (ℕ ⊕ ℕ) n M))
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
variable (V Z : (MixedPhysicalWeight (ℕ ⊕ ℕ) n M)) (i : Fin 3)
variable (meanData : MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z i)
local notation "stage" => MixedStageInput (Cut := Cuts) (q := q) j β basis L (R i) (rates i) (grade i) d U V Z i cover
local notation "receipt" => MaterialGridReturn j β basis site phase wave r m rawRates rawCost box U cover

include enough in
/-- No physical word can be bought from an empty primary alphabet.
The selected stage still stores the full grid receipt and returns a
weight with zero mean whenever the mean solve has no summands. -/
theorem exists_funded_empty_stage
    (emptyU : U.weight.count = 0) (zeroU : U.weight.mean = 0)
    (emptyV : V.weight.count = 0) (zeroV : V.weight.mean = 0)
    (emptyZ : Z.weight.count = 0) (zeroZ : Z.weight.mean = 0)
    (meanEmpty : meanData.count = 0)
    (small : (b:ℝ) ≤ 1) (fits : ∀ y, y = coarse ∨ y = fine → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = fine) (amplitudeCap : site.amplitude ≤ cap)
    (loss : (cover.loss:ℝ) ≤ (rawCost.primaryCount.loss:ℝ)*τ)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a) :
    ∃ s : stage, receipt s ∧ (s.output j β basis).weight.count = 0 ∧
      (s.output j β basis).weight.mean = 0 := by
  obtain ⟨s,same,stored,selected⟩ := exists_selected_material_grid_stage_with_exponent
    j β basis site phase wave r m rawRates rawCost o b box enough U cover V Z i meanData
    (fun _ _ ↦ 0) (fun c l ↦ (funded_empty_palette L U cover emptyU c.val.1
      (nativeGridPaletteWindow L o b c.val.1 c.val.2) l.property).elim)
    (by
      intro _ _ _ _ _ _ _ a
      exact (Nat.not_lt_zero a.val (a.isLt.trans_eq emptyV)).elim)
    (by
      intro _ _ _ _ _ _ _ a
      exact (Nat.not_lt_zero a.val (a.isLt.trans_eq emptyZ)).elim)
    small fits width amplitudeCap loss carry
    (fun _ _ a z hz ↦ funded_empty_velocity L U zeroU emptyU a z hz (order i) _ ((book).2 0) τ 0)
    (fun _ _ _ a z hz ↦ funded_empty_velocity L V zeroV emptyV a z hz (order i) _ ((book).2 1) τ 1)
    (fun _ _ _ a z hz ↦ funded_empty_velocity L Z zeroZ emptyZ a z hz (order i) _ ((book).2 2) τ 2)
  refine ⟨s,stored,?_,same.trans ?_⟩
  · change s.count = 0
    by_contra h
    let a : Fin s.count := ⟨0,Nat.pos_of_ne_zero h⟩
    let c := s.cut a
    exact funded_empty_palette L U cover emptyU c.val.1
      (nativeGridPaletteWindow L o b c.val.1 c.val.2) (selected a).1
  · change (∑ a, (meanData.summands a).field) = 0
    exact Finset.sum_eq_zero (fun a _ ↦ (Nat.not_lt_zero a.val (a.isLt.trans_eq meanEmpty)).elim)

#print axioms exists_funded_empty_stage
end FundedEmptyStage

section FundedEmptyMean
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)


local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
variable (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
  (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "Live" => site.withMaterialPhases phase wave
local notation "gradeAt" => quarticFeedbackBase m (nativeGridFeedbackDepth n r)

/-- There is no placement cost when the true mean residual itself fits
the comparison budget. This works at any of the three receiving grades. -/
def funded_empty_mean_data (U V Z : Weight) (i : Fin 3) (price : ℝ)
    (jets : ∀ a z, z ∈ (Live).obs a → ∀ k ≤ gradeAt i, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ (mixedChartLift Live U V Z i).formalMean a
        ((Live).chart a) u v y) z k (Live).δ (price*(‖u‖*‖v‖))))
    (paid : (Real.sqrt site.amplitude)^(i.succ.val+1)*price ≤
      (cost.meanError i:ℝ)*site.amplitude^(2+1/8:ℝ)) :
    MaterialGridMeanData (q:=q) j dual basis site phase wave r m raw cost U V Z i := by
  let means : Fin 0 → QuarticMeanField n M := fun a ↦ Fin.elim0 a
  have field : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by simp [finiteNormalMean]
  have zeroJet (z : X) (k : ℕ) :
      Nonempty (QuarticComponentJet (fun _ : X ↦ (0:ℝ)) z k (Live).δ 0) := by
    refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
  refine { count := 0, summands := means, value := fun _ _ ↦ 0, error := fun _ _ _ ↦ price,
           movement := ?_, remaining := ?_, paidPosition := ?_, paidError := ?_, jets := ?_ }
  · intro a z hz
    rw [field]
    have vanish (k : ℕ) : ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : X →L[ℝ] Y)) z‖ = 0 := by
      cases k with
      | zero => simp [norm_iteratedFDeriv_zero]
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    have free : meanObservationPrice (fun _ : X ↦ (0:Y)) z (gradeAt i) (Live).δ = 0 := by
      simp [meanObservationPrice,vanish]
    simpa only [Function.comp_def,Pi.zero_apply] using free.le
  · intro a z hz k hk u v
    refine ⟨univ,(fun t ↦ Fin.elim0 t),(fun _ ↦ (0:ℝ)),price*(‖u‖*‖v‖),0,isOpen_univ,mem_univ _,?_,by simp,?_,?_⟩
    · intro t
      exact Fin.elim0 t
    · simpa only [sub_zero] using jets a z hz k hk u v
    · simpa using zeroJet z k
  · intro a z hz
    simp only [mul_zero]
    exact mul_nonneg (cost.meanMovement i).property
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  · intro a z hz k hk
    exact paid
  · intro l hl a z hz
    refine ⟨fun _ ↦ (0:ℝ),⟨by simp,?_⟩,?_⟩
    · let d := nativeGridFeedbackDepth n r
      let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
      let R := fun i : Fin 3 ↦ (raw i).buffered
      let P := nativeGridFeedbackParameters (κ:=Key) («ι»:=idx) (q:=q) (M:=M)
        j dual basis r m R Q (nativeGridCountRate idx n)
      simp only [Finset.sum_const_zero]
      have hδ : 0 ≤ (Live).δ := Real.rpow_nonneg site.positive.le _
      exact (cost.mean l).value_nonneg site.positive.le hδ (P.β+P.η) (l.val+1)
    · intro t
      exact Fin.elim0 t

#print axioms funded_empty_mean_data

/-- The zero slot also vanishes when the first carrier has zero mean
and its mode index is empty, without any assumption on the second. -/
theorem funded_vanishing_gram (U V : Weight) (noneLeft : U.weight.count = 0)
    (zero : U.weight.mean = 0) (a : idx) (z u v : X) :
    U.observedGram V (site.phase a) (site.wavelength a) (site.chart a) z u v = 0 := by
  let ka := U.carriers (site.phase a) (site.wavelength a)
  let kb := V.carriers (site.phase a) (site.wavelength a)
  refine (physicalGram_zero_of_no_resonance ka kb (site.chart a) z u v 0 ?_).1
  intro l w active _
  cases l with
  | none => exact (active (realVelocityCoefficients_none_of_zero_mean _ zero (site.chart a) z u)).elim
  | some i => exact (Nat.not_lt_zero i.val (i.isLt.trans_eq noneLeft)).elim

theorem funded_empty_quadratic_read (U : Weight) (empty : U.weight.count = 0)
    (zero : U.weight.mean = 0) (a : idx) (u v z : X) :
    (mixedChartLift site U U U 0).formalMean a (site.chart a) u v z =
      quarticPacketComponent (site.chart a) u v site.demand.val z := by
  change quarticPacketComponent (site.chart a) u v site.demand.val z -
    U.observedGram U (site.phase a) (site.wavelength a) (site.chart a) z u v = _
  rw [funded_vanishing_gram site U U empty zero,sub_zero]

theorem funded_empty_fourth_read (U V Z : Weight)
    (empty : U.weight.count = 0) (zero : U.weight.mean = 0)
    (empty₂ : V.weight.count = 0) (zero₂ : V.weight.mean = 0)
    (a : idx) (u v z : X) :
    (mixedChartLift site U V Z 2).formalMean a (site.chart a) u v z = 0 := by
  let g := fun A B : Weight ↦ A.observedGram B (site.phase a) (site.wavelength a) (site.chart a) z u v
  have cross : g Z U = 0 :=
    (physicalGram_zero_transpose (Z.carriers (site.phase a) (site.wavelength a))
      (U.carriers (site.phase a) (site.wavelength a)) (site.chart a) z u v).trans
        (funded_vanishing_gram site U Z empty zero a z v u)
  have rev : g U Z = 0 := funded_vanishing_gram site U Z empty zero a z u v
  have diag : g V V = 0 := funded_vanishing_gram site V V empty₂ zero₂ a z u v
  change -(g U Z + g Z U + g V V) = 0
  rw [cross,rev,diag]
  norm_num

#print axioms funded_empty_quadratic_read
#print axioms funded_empty_fourth_read

def FundedQuietDemand (site : MixedPhysicalSite Key idx n M) (r m : ℕ) (cost : NativeGridSeedCosts) : Prop :=
  ∀ a z, z ∈ site.obs a → ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0, ∀ u v : X,
    Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart a) u v site.demand.val y)
      z k site.δ (((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))

def funded_quiet_second (U : Weight) (empty : U.weight.count = 0) (zero : U.weight.mean = 0)
    (quiet : FundedQuietDemand site r m cost) :
    MaterialGridMeanData (q:=q) j dual basis site phase wave r m raw cost U U U 0 := by
  refine funded_empty_mean_data (q:=q) j dual basis site phase wave r m raw cost U U U 0
    ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ)) ?_ ?_
  · intro a z hz k hk u v
    have eq := funext (funded_empty_quadratic_read Live U empty zero a u v)
    rw [eq]
    exact quiet a z hz k hk u v
  · change (Real.sqrt site.amplitude)^2 * _ ≤ _
    rw [Real.sq_sqrt site.positive.le,show (2+1/8:ℝ) = 1+9/8 by norm_num,
      Real.rpow_add site.positive,Real.rpow_one]
    exact le_of_eq (by ring)

def funded_quiet_fourth (U V Z : Weight)
    (empty : U.weight.count = 0) (zero : U.weight.mean = 0)
    (empty₂ : V.weight.count = 0) (zero₂ : V.weight.mean = 0) :
    MaterialGridMeanData (q:=q) j dual basis site phase wave r m raw cost U V Z 2 := by
  refine funded_empty_mean_data (q:=q) j dual basis site phase wave r m raw cost U V Z 2 0 ?_ ?_
  · intro a z hz k _ u v
    have eq := funext (funded_empty_fourth_read Live U V Z empty zero empty₂ zero₂ a u v)
    rw [eq,zero_mul]
    refine ⟨⟨univ,isOpen_univ,mem_univ _,contDiffWithinAt_const,?_⟩⟩
    cases k with
    | zero => simp [norm_iteratedFDerivWithin_zero]
    | succ k => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero k)]
  · rw [mul_zero]
    exact mul_nonneg (cost.meanError 2).2 (Real.rpow_nonneg site.positive.le _)

#print axioms funded_quiet_second
#print axioms funded_quiet_fourth
end FundedEmptyMean

section FundedQuietHistory
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)


local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
variable (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
  (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
local notation "liveSite" => site.withMaterialPhases phase wave
local notation "gridRates" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (inverse i))
local notation "gridDepth" => nativeGridFeedbackDepth n r
local notation "gridCost" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
set_option quotPrecheck false in
local notation "gridWindow" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "gridP" => pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas gridWindow r m gridRates cost
set_option quotPrecheck false in
local notation "gridCap" => prepaidGridCap (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m gridDepth
  (fun i : Fin 3 ↦ (gridRates i).buffered) gridCost

/-- The zero primary pays a full history whenever the actual demand
fits the comparison budget. Each stage receives the preceding output,
even though every selected alphabet and mean family is empty. -/
theorem funded_quiet_history (K fee : ℝ≥0)
    (o : idx → X) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    (small : (b:ℝ) ≤ 1)
    (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(gridP).β → Real.sqrt (site.amplitude^y) ≤ b)
    (width : site.exponent = blockExponent r+2*(gridP).β) (cap : site.amplitude ≤ gridCap)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (quiet : FundedQuietDemand site r m cost) :
    Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box
      (fundedEmptyPrimary liveSite m K fee).selected (fundedEmptyCover liveSite m K fee)) := by
  let U := (fundedEmptyPrimary liveSite m K fee).selected
  let cover := fundedEmptyCover liveSite m K fee
  have ec : U.weight.count = 0 := rfl
  have ez : U.weight.mean = 0 := rfl
  have loss : (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*((gridP).β+(gridP).η) :=
    mul_nonneg cost.primaryCount.loss.2 (add_nonneg (gridP).beta_pos.le (gridP).eta_pos.le)
  let mean₂ := funded_quiet_second (q:=q) j dual basis site phase wave r m gridRates cost U ec ez quiet
  obtain ⟨s,hs,es,zs⟩ := exists_funded_empty_stage (q:=q) j dual basis
    site phase wave r m gridRates cost o b box stencil U cover U U 0 mean₂
    ec ez ec ez ec ez rfl small fits width cap loss carry
  let V := s.output j dual basis
  let mean₃ := selectedQuadratic_cubicMeanData (q:=q) j dual basis site phase wave r m gridRates cost
    U V U cover ez (fun a ↦ (Nat.not_lt_zero a.val (a.isLt.trans_eq es)).elim)
  obtain ⟨t,ht,et,zt⟩ := exists_funded_empty_stage (q:=q) j dual basis
    site phase wave r m gridRates cost o b box stencil U cover V U 1 mean₃
    ec ez es zs ec ez rfl small fits width cap loss carry
  let Z := t.output j dual basis
  let mean₄ := funded_quiet_fourth (q:=q) j dual basis site phase wave r m gridRates cost U V Z ec ez es zs
  obtain ⟨w,hw,_,_⟩ := exists_funded_empty_stage (q:=q) j dual basis
    site phase wave r m gridRates cost o b box stencil U cover V Z 2 mean₄
    ec ez es zs et zt rfl small fits width cap loss carry
  exact ⟨⟨s,hs,t,ht,w,hw⟩⟩

#print axioms funded_quiet_history
end FundedQuietHistory

end CriticalEmbedding.Convergence
end
