import CriticalEmbedding.Convergence.PhysicalAppendedActiveTensor

/-! The third-order response to U × W is a separate solve.  Its selected
labels contain one letter of each colour.  We use the ordinary mixed row
solver only; no predecessor identity for W as a return of U × U is used. -/

noncomputable section
namespace CriticalEmbedding.Convergence.FreshRegister
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal Classical

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Row" => (Key →₀ ℤ)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

def twoColour (m : Row) : Prop :=
  ∃ i j : ℕ, ∃ a b : ℤ, |a| = 1 ∧ |b| = 1 ∧
    m = Finsupp.single (.inl i) a + Finsupp.single (.inr j) b

private theorem cross_neg_single (k : Key) (n₀ : ℤ) :
    (Finsupp.single k (-n₀) : Row) = -Finsupp.single k n₀ := by
  ext t
  by_cases hit : k = t
  · subst t
    simp
  · simp [Finsupp.single_apply,hit,Ne.symm hit]

private theorem colour_neg (m : Row) (h : twoColour (-m)) : twoColour m := by
  obtain ⟨i,j,a,b,ha,hb,eq⟩ := h
  exact ⟨i,j,-a,-b,by rwa [abs_neg],by rwa [abs_neg], by
    simpa only [neg_neg,neg_add,cross_neg_single] using congrArg Neg.neg eq⟩

theorem twoColour.spec {m : Row} (h : twoColour m) :
    2 ≤ m.support.card ∧ |rightCharge m| = 1 ∧ ∀ t, |m (.inr t)| ≤ 1 := by
  obtain ⟨i,j,a,b,ha,hb,rfl⟩ := h
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  refine ⟨?_,?_,?_⟩
  · by_contra! small
    have le : (Finsupp.single (Sum.inl i : Key) a +
        Finsupp.single (Sum.inr j) b).support.card ≤ 1 := by omega
    have bad : (Sum.inl i : Key) = .inr j :=
      Finset.card_le_one.mp le (.inl i)
        (Finsupp.mem_support_iff.mpr (by simp [ha'])) (.inr j)
        (Finsupp.mem_support_iff.mpr (by simp [hb']))
    cases bad
  · rw [map_add]
    simpa [rightCharge] using hb
  · intro t
    by_cases hit : j = t
    · subst t; simp [hb]
    · simp [Finsupp.single_apply,hit,Ne.symm hit]

variable {M «ι» : Type*} {n : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key «ι» n M

/-- The argument applies to every selected address, including dormant
slots of the eventual solution.  It uses the two actual velocities. -/
theorem selected_two_colour (L : Site) (U A : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (zu : U.weight.mean = 0) (zw : A.weight.mean = 0)
    (b : «ι») (P : Finset Key) (O : Set X) (m : Row)
    (selected : m ∈ selectedReturnWordSet P 3 O (L.forcing U (secondary A) U 1 b)) :
    twoColour m := by
  by_contra miss
  obtain ⟨_,_,_,z,_,u,v,active⟩ := selectedReturnWordSet_spec selected
  let W := secondary A
  let k := fun B : Weight ↦ B.carriers (L.phase b) (L.wavelength b)
  let g := fun B C : Weight ↦ physicalGramCoefficients (k B) (k C) (L.chart b) z u v
  have gone (l : Row) (bad : ¬twoColour l) :
      (g U W).1 l = 0 ∧ (g U W).2 l = 0 ∧ (g W U).1 l = 0 ∧ (g W U).2 l = 0 := by
    have left : (g U W).1 l = 0 ∧ (g U W).2 l = 0 := by
      refine physicalGram_zero_of_no_resonance (k U) (k W) (L.chart b) z u v l ?_
      rintro (_|i) (_|j) hu hw
      · exact (hu (realVelocityCoefficients_none_of_zero_mean _ zu (L.chart b) z u)).elim
      · exact (hu (realVelocityCoefficients_none_of_zero_mean _ zu (L.chart b) z u)).elim
      · exact (hw (realVelocityCoefficients_none_of_zero_mean _ (show W.weight.mean = 0 from zw) (L.chart b) z v)).elim
      · change l ≠ U.label i - W.label j ∧ l ≠ U.label i + W.label j
        rw [old i]
        constructor
        · intro eq
          exact bad ⟨i.val,j.val,1,-1,by norm_num,by norm_num,by
            rw [eq,sub_eq_add_neg,cross_neg_single] <;> rfl⟩
        · intro eq
          exact bad ⟨i.val,j.val,1,1,by norm_num,by norm_num,eq⟩
    refine ⟨left.1,left.2,physicalGram_zero_of_no_resonance (k W) (k U) (L.chart b) z u v l ?_⟩
    rintro (_|i) (_|j) hw hu
    · exact (hw (realVelocityCoefficients_none_of_zero_mean _ (show W.weight.mean = 0 from zw) (L.chart b) z u)).elim
    · exact (hw (realVelocityCoefficients_none_of_zero_mean _ (show W.weight.mean = 0 from zw) (L.chart b) z u)).elim
    · exact (hu (realVelocityCoefficients_none_of_zero_mean _ zu (L.chart b) z v)).elim
    · change l ≠ W.label i - U.label j ∧ l ≠ W.label i + U.label j
      rw [old j]
      constructor
      · intro eq
        exact bad ⟨j.val,i.val,-1,1,by norm_num,by norm_num,by
          rw [eq,sub_eq_add_neg,add_comm,cross_neg_single] <;> rfl⟩
      · intro eq
        exact bad ⟨j.val,i.val,1,1,by norm_num,by norm_num,by rw [eq,add_comm] <;> rfl⟩
  obtain ⟨a,c,d,f⟩ := gone m miss
  obtain ⟨p,q,r,s⟩ := gone (-m) (fun h ↦ miss (colour_neg m h))
  change foldedIntegerSource (-(g U W + g W U)) m ≠ 0 at active
  have present := (foldedIntegerSource_ne_zero_iff _ _).1 active
  simp [a,c,d,f,p,q,r,s] at present

theorem cross_zero (L : Site) (U A : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (zw : A.weight.mean = 0) (b : «ι») (u v z : X) :
    (mixedChartLift L U (secondary A) U 1).formalMean b (L.chart b) u v z = 0 := by
  have uncharged : ∀ i, rightCharge (U.label i) = 0 := by
    intro i
    rw [old i]
    simp [rightCharge]
  have charged : ∀ i, rightCharge ((secondary A).label i) ≠ 0 := by
    intro i
    simp [rightCharge,secondary]
  change -(U.observedGram (secondary A) (L.phase b) (L.wavelength b) (L.chart b) z u v +
    (secondary A).observedGram U (L.phase b) (L.wavelength b) (L.chart b) z u v) = 0
  rw [U.observedGram_separated (secondary A) zw rightCharge uncharged charged,
    U.observedGram_separated_reverse (secondary A) zw rightCharge uncharged charged]
  simp

variable {J S F : Type*} {q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J] [T2Space M] [CompactSpace M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
  (site : (MixedPhysicalSite Key «ι» n M)) (phase : Key → M → ℝ) (wave : Key → ℝ) (r m : ℕ)
  (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "d" => nativeGridFeedbackDepth n r
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "BufferedRates" => (fun i : Fin 3 ↦ (rawRates i).buffered)
local notation "P" => nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m BufferedRates Q (nativeGridCountRate «ι» n)
local notation "τ" => ((P).β+(P).η)
local notation "grade" => quarticFeedbackBase m d

/-- The auxiliary cubic response has an empty physical mean list. -/
def crossEmptyMean (U A : Weight)
    (old : ∀ i, U.label i = Finsupp.single (.inl i.val) 1)
    (zw : A.weight.mean = 0) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U (secondary A) U 1 := by
  let means : Fin 0 → QuarticMeanField n M := fun a ↦ Fin.elim0 a
  have field : (finiteNormalMean Finset.univ means).field = (0 : M → Y) := by simp [finiteNormalMean]
  have formal := cross_zero L U A old zw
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


variable {Cut : Type*} [DecidableEq Cut] [Fintype Cut]

/-- Actual third output of the mixed-row solver. The only incoming
ancestry bound is on the palette of the joint rooms. The unit row, seed
and determinant estimates are explicitly required only for mixed words. -/
theorem selected_split_cubic (U A : MixedPhysicalWeight Key n M)
    (G : RegisteredGridSpectrum (L) U (secondary A) U 1 Cut)
    (geometry : Cut → Row → MixedIntegerWord Key «ι» S F n q)
    (R : MixedInverseRates) (c : MixedStageRates) (depth : ℕ)
    (old : ∀ i : Fin U.weight.count, U.label i = Finsupp.single (Sum.inl i.val : Key) 1)
    (zu : U.weight.mean = 0) (zw : A.weight.mean = 0)
    (move : (rawCost.meanMovement 1:ℝ) ≤ 3) (last : (rawCost.meanError 1:ℝ) ≤ 3)
    (cover : MixedPrimaryCover (L) U)
    (palette : RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)
    (price : mixedReturnFitsFour (q:=q) j β basis (L) R c (grade 1) depth 1
      cover.countRate cover.loss)
    (depthGain : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (smallGain : (mixedUnitFees (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis R (grade 1) depth).1*((c.determinant:ℝ)*site.amplitude^c.gap) ≤ 1)
    (cuts : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss))
    (raw : ∀ a, R.words j β basis (mixedGridWord (L) G.labels G.origin geometry a).blank ((L).chart (mixedGridWord (L) G.labels G.origin geometry a).source)
      (L).G (L).slope site.amplitude (grade 1+3+depth))
    (slow : ∀ a, MixedWordNativeSource j (mixedGridWord (L) G.labels G.origin geometry a) (L) U (secondary A) U 1
      (grade 1+3+depth) (fun y => G.partition (mixedGridCell G.labels a)
        (((L).chart (G.origin (mixedGridCell G.labels a))).symm y)))
    (inside : ∀ a, G.body (mixedGridCell G.labels a) ⊆ (mixedGridWord (L) G.labels G.origin geometry a).domain)
    (inWindow : ∀ a, ((L).chart (mixedGridWord (L) G.labels G.origin geometry a).source).symm '' (mixedGridWord (L) G.labels G.origin geometry a).outerBody ⊆
      (L).window (mixedGridWord (L) G.labels G.origin geometry a).source)
    (band : ∀ a, let w := site.amplitude^(mixedGridWord (L) G.labels G.origin geometry a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (mixedGridWord (L) G.labels G.origin geometry a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(mixedGridWord (L) G.labels G.origin geometry a).determinant ∧
      w/(Real.sqrt w*(mixedGridWord (L) G.labels G.origin geometry a).determinant) ≤ c.determinant*site.amplitude^c.gap)
    (seed : ∀ a, (mixedGridWord (L) G.labels G.origin geometry a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss)*
      site.δ^(-3*((1:Fin 3).val:ℝ)/2)) :
    ∃ B : RegisteredSplitStage (q:=q) j β basis site phase wave r m rawRates rawCost
      U (secondary A) U 1 Cut,
      B.spectrum = G ∧ B.mean.count = 0 ∧ B.output.weight.mean = 0 ∧
      B.output.hasLetterOrder 3 ∧
      (∀ i, twoColour (B.output.label i)) ∧
      (L).uses B.output ((L).forcing U (secondary A) U 1) ∧
      (∀ windows : Cut → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
        B.output.carriedByRooms windows G.palette) ∧
      Nonempty (B.output.Native site.chart site.obs (grade 1+2) site.δ) ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2
        (quarticThirdForcing U.weight A.weight) B.output.weight site.reference
        (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5) := by
  classical
  let low := crossEmptyMean (q:=q) j β basis site phase wave r m rawRates rawCost U A old zw
  let harm : QuarticComponentData n «ι» G.count := ⟨0,0,0,0,0,0,0⟩
  let idle : Fin G.count → QuarticModeField n M :=
    fun _ ↦ ⟨fun _ ↦ 0,fun _ ↦ 0,contMDiff_const⟩
  have noOne (a : Fin G.count) (h : (mixedGridLabel G.labels a).support.card ≤ 1) : False := by
    let t := mixedGridCell G.labels a
    have big := (selected_two_colour (L) U A old zu zw (G.origin t)
      (G.palette t) (G.body t) (mixedGridLabel G.labels a)
      (mixedGridIndex G.labels a).2.property).spec.1
    exact (by decide : ¬(2:ℕ) ≤ 1) (big.trans h)
  have paid : quarticModeBill (L) (1:Fin 3).succ (grade 1) harm
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) := by
    intro b z hz
    have ha := site.positive
    have hd : 0 < site.δ := Real.rpow_pos_of_pos ha _
    constructor
    · simp only [harm,Pi.zero_apply,Finset.sum_const_zero,mul_zero]
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hd.le _)
    · intro k hk
      simp only [harm,Pi.zero_apply,Finset.sum_const_zero,mul_zero]
      exact Real.rpow_nonneg ha.le _
  obtain ⟨B,same,noMean,order,rooms,uses,native,_modes,_rows⟩ :=
    RegisteredGridSpectrum.exists_split_stage_with_rows (q:=q) j β basis site phase wave
      G geometry R c depth r m rawRates rawCost low move last harm idle
      (fun a h ↦ (noOne a h).elim) paid cover (.inr palette) price depthGain smallGain
      cuts (fun a _ ↦ raw a) (fun a _ ↦ slow a) (fun a _ ↦ inside a)
      (fun a _ ↦ inWindow a) (fun a _ ↦ band a) (fun a _ ↦ seed a)
  have count : B.mean.count = 0 := by rw [noMean] <;> rfl
  refine ⟨B,same,count,?_,order,?_,uses (fun a h ↦ (noOne a h).elim),
    (fun windows sub ↦ rooms windows sub (fun a h ↦ (noOne a h).elim)),
    native (fun a h ↦ (noOne a h).elim),?_⟩
  · have empty : (Finset.univ : Finset (Fin B.mean.count)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i _
      exact (Nat.not_lt_zero i.val) (i.isLt.trans_eq count)
    change (finiteNormalMean Finset.univ B.mean.summands).field = 0
    simp only [finiteNormalMean,empty,Finset.sum_empty]
  · intro i
    let t := mixedGridCell B.spectrum.labels i
    exact selected_two_colour (L) U A old zu zw (B.spectrum.origin t)
      (B.spectrum.palette t) (B.spectrum.body t) (B.output.label i)
      (mixedGridIndex B.spectrum.labels i).2.property
  · obtain ⟨V,hV,priced⟩ := QuarticComponentSolve.exists_weight B.solve
    have fixed : V = B.output.weight := hV
    subst V
    exact priced

#print axioms twoColour.spec
#print axioms selected_two_colour
#print axioms cross_zero
#print axioms crossEmptyMean
#print axioms selected_split_cubic

end CriticalEmbedding.Convergence.FreshRegister
end
