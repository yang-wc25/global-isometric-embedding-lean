import CriticalEmbedding.Feedback.FundedRoomTensor

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing Installation
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

section OwnerPositions
open Installation.FirstJetClass
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false
@[reducible] private local instance fundedOwnerFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedOwnerFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {Room : Type*} [Fintype Room]
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)
variable (site : Site) (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (owner : Room → OpenPartialHomeomorph M X)
  (N : ∀ l, NormalMeanChart S q site.reference (owner l) site.σ)

section FundedOwnerPrice
open scoped Classical

/-- One placed field in the observer coordinates. The mask is evaluated
at the observed physical point. Both the row and its inverse use the
original coordinates of that room. -/
def fundedOwnerField (T : RoomTensor) (l : Room) (ob : OpenPartialHomeomorph M X) (y : X) : Y :=
  let x := ob.symm y
  let p := owner l x
  (N l).frame p ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
    ((-1/2 : ℝ) • metricRowCoefficient ((N l).metric p) ((N l).row p)
      (part l x • (N l).readGlobalMeanTensor T p)))

variable {site part owner N} {T : RoomTensor} {means : Room → QuarticMeanField n M}

/-- The pointwise identity holds globally, including the zero extension
away from the mask. This gives the full transported function before
taking any derivative. -/
theorem FundedOwnerFormula.field_eq
    (formula : FundedOwnerFormula site part owner N T means)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (l : Room) (ob : OpenPartialHomeomorph M X) :
    (means l).field ∘ (ob.symm : X → M) = fundedOwnerField site part owner N T l ob := by
  funext y
  let x := ob.symm y
  let e := owner l
  change (means l).field x = (N l).frame (e x)
    ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
      ((-1/2 : ℝ) • metricRowCoefficient ((N l).metric (e x)) ((N l).row (e x))
        (part l x • (N l).readGlobalMeanTensor T (e x))))
  by_cases hit : x ∈ tsupport (part l)
  · have inside : e x ∈ (N l).domain := (N l).buffered (by
      rw [mapped l]
      exact ⟨x,hit,rfl⟩)
    have value := ((formula l).2 (owner l x) inside).eq_of_nhds
    simp only [Function.comp_apply,(owner l).left_inv (src l hit)] at value
    exact value
  · have off : x ∉ tsupport (means l).field := fun h ↦ hit ((formula l).1 h)
    rw [image_eq_zero_of_notMem_tsupport off]
    simp [image_eq_zero_of_notMem_tsupport hit,metricRowCoefficient]

end FundedOwnerPrice

section FundedOwnerPosition
open scoped Classical
variable {site part owner N} {T : RoomTensor} {means : Room → QuarticMeanField n M}
  {B : ℝ}

/-- The operator norm is taken on the original stress covector, before
multiplication by the mask. The inverse is that of the very chart used
in the field formula, so the Riesz estimate applies to fundedOrthogonal. -/
theorem FundedOwnerFormula.position_le
    (formula : FundedOwnerFormula site part owner N T means)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (ob : OpenPartialHomeomorph M X) (z : X) (l : Room) :
    let x := ob.symm z
    let p := owner l x
    ‖(means l).field x‖ ≤ part l x *
      ((1/2 : ℝ) * ‖(N l).frame p‖ * B * ‖(N l).readGlobalMeanTensor T p‖) := by
  intro x p
  let A := (N l).frame p
  let R := metricRowRightInverse ((N l).metric p) ((N l).row p)
  let φ := (N l).readGlobalMeanTensor T p
  let J := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E q)).symm
  have mask : 0 ≤ part l x := part.nonneg l x
  rw [show (means l).field x = fundedOwnerField site part owner N T l ob z from
    congrFun (formula.field_eq src mapped l ob) z]
  change ‖A (J ((-1/2 : ℝ) • (part l x • φ).comp R))‖ ≤
    part l x * ((1/2 : ℝ) * ‖A‖ * B * ‖φ‖)
  calc
    _ ≤ ‖A‖ * ‖J ((-1/2 : ℝ) • (part l x • φ).comp R)‖ := A.le_opNorm _
    _ = ‖A‖ * ((1/2 : ℝ) * ‖(part l x • φ).comp R‖) := by
      rw [J.norm_map,norm_smul,show ‖(-1/2 : ℝ)‖ = 1/2 by norm_num [Real.norm_eq_abs]]
    _ ≤ ‖A‖ * ((1/2 : ℝ) * (‖part l x • φ‖ * ‖R‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)) (norm_nonneg A)
    _ = part l x * ((1/2 : ℝ) * ‖A‖ * ‖R‖ * ‖φ‖) := by
      rw [norm_smul,Real.norm_of_nonneg mask]
      ring
    _ ≤ _ := by
      by_cases off : part l x = 0
      · rw [off,zero_mul,zero_mul]
      have hit : x ∈ tsupport (part l) := subset_tsupport _ off
      have inside : p ∈ (N l).domain := (N l).buffered (by
        rw [mapped l]
        exact ⟨x,hit,rfl⟩)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inverse l p inside) (by positivity)) (norm_nonneg φ)) mask

/-- A position overrun gives a strictly positive mask at the very same
point, an overrun of the actual masked field and a strict local price.
The normalization uses the sum of the masks even at their boundaries. -/
theorem FundedOwnerFormula.position_excess
    (formula : FundedOwnerFormula site part owner N T means)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (ob : OpenPartialHomeomorph M X) (z : X) (weight fee : ℝ) (hw : 0 ≤ weight)
    (expensive : fee < weight * ‖(finiteNormalMean Finset.univ means).field (ob.symm z)‖) :
    let x := ob.symm z
    ∃ l ∈ part.fintsupport x, 0 < part l x ∧ x ∈ (owner l).source ∧
      let p := owner l x
      p ∈ (N l).support ∧ p ∈ (N l).domain ∧
      part l x * fee < weight * ‖(means l).field x‖ ∧
      fee < weight * ((1/2 : ℝ) * ‖(N l).frame p‖ * B * ‖(N l).readGlobalMeanTensor T p‖) := by
  intro x
  have large : fee < ∑ l, weight * ‖(means l).field x‖ := by
    rw [← Finset.mul_sum]
    refine expensive.trans_le (mul_le_mul_of_nonneg_left ?_ hw)
    change ‖(∑ l, (means l).field) x‖ ≤ _
    rw [Finset.sum_apply]
    exact norm_sum_le _ _
  have one : ∑ l, part l x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
  have violation : ∃ l, part l x * fee < weight * ‖(means l).field x‖ := by
    by_contra! low
    apply (not_le_of_gt large)
    calc
      _ ≤ ∑ l, part l x * fee := Finset.sum_le_sum (fun l _ ↦ low l)
      _ = fee := by rw [← Finset.sum_mul,one,one_mul]
  obtain ⟨l,high⟩ := violation
  let p := owner l x
  let price := (1/2 : ℝ) * ‖(N l).frame p‖ * B * ‖(N l).readGlobalMeanTensor T p‖
  have strict : part l x * fee < part l x * (weight * price) := by
    rw [mul_left_comm]
    exact high.trans_le (mul_le_mul_of_nonneg_left
      (formula.position_le src mapped inverse ob z l) hw)
  have pos : 0 < part l x := lt_of_le_of_ne (part.nonneg l x) (fun h ↦ by
    rw [← h,zero_mul,zero_mul] at strict
    exact lt_irrefl _ strict)
  have hit : x ∈ tsupport (part l) := subset_tsupport _ pos.ne'
  have supported : p ∈ (N l).support := by
    rw [mapped l]
    exact ⟨x,hit,rfl⟩
  refine ⟨l,(part.mem_fintsupport_iff _ _).mpr hit,pos,src l hit,supported,
    (N l).buffered supported,high,?_⟩
  exact lt_of_not_ge fun low ↦ (not_le_of_gt strict) (mul_le_mul_of_nonneg_left low pos.le)

/-- A common local allowance bounds the position of the complete sum. -/
theorem FundedOwnerFormula.position_sum_le
    (formula : FundedOwnerFormula site part owner N T means)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (ob : OpenPartialHomeomorph M X) (z : X) (fee : ℝ)
    (budget : ∀ l, 0 < part l (ob.symm z) →
      let p := owner l (ob.symm z)
      (1/2 : ℝ) * ‖(N l).frame p‖ * B * ‖(N l).readGlobalMeanTensor T p‖ ≤ fee) :
    ‖(finiteNormalMean Finset.univ means).field (ob.symm z)‖ ≤ fee := by
  by_contra! high
  obtain ⟨l,_,pos,_,_,_,_,bad⟩ := formula.position_excess src mapped inverse ob z
    1 fee zero_le_one (by simpa only [one_mul] using high)
  rw [one_mul] at bad
  exact (not_le_of_gt bad) (budget l pos)

#print axioms FundedOwnerFormula.position_le
#print axioms FundedOwnerFormula.position_excess
#print axioms FundedOwnerFormula.position_sum_le
end FundedOwnerPosition

section FundedOwnerGram
open scoped Classical
variable {site part owner N} {P : QuarticMeanField n M}
  {means : Room → QuarticMeanField n M} {B : ℝ}

/-- In the same owner chart the negative Gram costs at most the square
of the first displacement derivative times the fixed stress reader. -/
theorem NormalMeanChart.funded_gram_read_le
    {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    («D» : NormalMeanChart S q F e σ) (P : QuarticMeanField n M)
    (valid : e ∈ maximalAtlas IM ∞ M) (p : X) (hp : p ∈ «D».domain) :
    ‖«D».readGlobalMeanTensor (fundedNegativeGram P) p‖ ≤
      ‖integerFeedbackStressRead «D».stress‖ * ‖fderiv ℝ (P.field ∘ (e.symm : X → M)) p‖^2 := by
  let L := fderiv ℝ (P.field ∘ (e.symm : X → M)) p
  have gram : ‖chartTensorField e (fundedNegativeGram P).val p‖ ≤ ‖L‖^2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖quarticPacketComponent e u v (fundedNegativeGram P).val p‖ ≤ ‖L‖^2 * ‖u‖ * ‖v‖
    rw [fundedNegativeGram_component P valid u v p («D».inside hp),norm_neg]
    calc
      _ ≤ ‖L u‖ * ‖L v‖ := norm_inner_le_norm _ _
      _ ≤ (‖L‖ * ‖u‖) * (‖L‖ * ‖v‖) :=
        mul_le_mul (L.le_opNorm u) (L.le_opNorm v) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [«D».readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply]
  exact ((integerFeedbackStressRead «D».stress).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left gram (norm_nonneg _))

/-- Localize a fourth position overrun to the first field at a single
active owner. The constant has no room count or overlap factor. -/
theorem FundedOwnerFormula.fourth_position_excess
    (formula : FundedOwnerFormula site part owner N (fundedNegativeGram P) means)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (maximal : ∀ l, owner l ∈ maximalAtlas IM ∞ M)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (ob : OpenPartialHomeomorph M X) (z : X) (fee : ℝ)
    (expensive : fee < ‖(finiteNormalMean Finset.univ means).field (ob.symm z)‖) :
    let x := ob.symm z
    ∃ l ∈ part.fintsupport x, 0 < part l x ∧ x ∈ (owner l).source ∧
      let p := owner l x
      p ∈ (N l).support ∧ p ∈ (N l).domain ∧
      fee < (1/2 : ℝ) * ‖(N l).frame p‖ * B *
        (‖integerFeedbackStressRead (N l).stress‖ *
          ‖fderiv ℝ (P.field ∘ ((owner l).symm : X → M)) p‖^2) := by
  intro x
  obtain ⟨l,live,pos,source,support,inside,_,high⟩ := formula.position_excess src mapped inverse ob z
    1 fee zero_le_one (by simpa only [one_mul] using expensive)
  rw [one_mul] at high
  have hB : 0 ≤ B := (norm_nonneg _).trans (inverse l _ inside)
  exact ⟨l,live,pos,source,support,inside,high.trans_le (mul_le_mul_of_nonneg_left
    ((N l).funded_gram_read_le P (maximal l) _ inside) (by positivity))⟩

#print axioms NormalMeanChart.funded_gram_read_le
#print axioms FundedOwnerFormula.fourth_position_excess
end FundedOwnerGram

section FundedInverseContact
open scoped Classical

/-- Both fields use the same owner, the same stress reader and the
same inverse bound. At an overrun the owner has positive mask. -/
structure FundedInverseContact (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : ℝ) (cost : NativeGridSeedCosts) (means returned : Room → QuarticMeanField n M) : Prop where
  inverse : ∀ l, ∀ p ∈ (N l).domain,
    ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B
  position :
    let name := (Fintype.equivFin Room).symm
    let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
    ∀ (ob : OpenPartialHomeomorph M X) (z : X) (l : Room),
      let x := ob.symm z
      let p := owner l x
      let A := (1/2 : ℝ) * ‖(N l).frame p‖ * B
      ‖(means l).field x‖ ≤ part l x * (A *
        (‖integerFeedbackStressRead j‖ * ‖chartTensorField (owner l) site.demand.val p‖)) ∧
      ‖(returned l).field x‖ ≤ part l x * (A *
        (‖integerFeedbackStressRead j‖ * ‖fderiv ℝ (P.field ∘ ((owner l).symm : X → M)) p‖^2))
  demand :
    let name := (Fintype.equivFin Room).symm
    let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
    let L₀ := (cost.meanMovement 0:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-3/2:ℝ)
    ∀ (a : idx) (z : X), z ∈ site.obs a →
      let x := (site.chart a).symm z
      (cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ)) <
        (Real.sqrt site.amplitude)^2 * ‖P.field x‖ →
      ∃ l ∈ part.fintsupport x, 0 < part l x ∧ x ∈ (owner l).source ∧
        let p := owner l x
        p ∈ (N l).support ∧ p ∈ (N l).domain ∧
        part l x * L₀ < ‖(means l).field x‖ ∧
        L₀ < (1/2 : ℝ) * ‖(N l).frame p‖ * B *
          (‖integerFeedbackStressRead j‖ * ‖chartTensorField (owner l) site.demand.val p‖)
  fourth :
    let name := (Fintype.equivFin Room).symm
    let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
    let Q := finiteNormalMean Finset.univ returned
    let L₂ := (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)
    ∀ (a : idx) (z : X), z ∈ site.obs a →
      let x := (site.chart a).symm z
      L₂ < ‖Q.field x‖ →
      ∃ l ∈ part.fintsupport x, 0 < part l x ∧ x ∈ (owner l).source ∧
        let p := owner l x
        p ∈ (N l).support ∧ p ∈ (N l).domain ∧
        L₂ < (1/2 : ℝ) * ‖(N l).frame p‖ * B *
          (‖integerFeedbackStressRead j‖ * ‖fderiv ℝ (P.field ∘ ((owner l).symm : X → M)) p‖^2)

/-- Both local tests use the elected reader. The first price is divided
by exactly the positive amplitude in the original movement test. -/
theorem funded_inverse_contact (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (B : ℝ) (cost : NativeGridSeedCosts)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (maximal : ∀ l, owner l ∈ maximalAtlas IM ∞ M)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (stress : ∀ l, (N l).stress = j)
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (means returned : Room → QuarticMeanField n M)
    (first : FundedOwnerFormula site part owner N site.demand means)
    (second :
      let name := (Fintype.equivFin Room).symm
      let P := finiteNormalMean Finset.univ (fun i ↦ means (name i))
      FundedOwnerFormula site part owner N (fundedNegativeGram P) returned) :
    FundedInverseContact site part owner N j B cost means returned := by
  have read (l : Room) (p : X) (hp : p ∈ (N l).domain) :
      let A := (1/2 : ℝ) * ‖(N l).frame p‖ * B
      A * ‖(N l).readGlobalMeanTensor site.demand p‖ ≤
        A * (‖integerFeedbackStressRead j‖ * ‖chartTensorField (owner l) site.demand.val p‖) := by
    intro A
    have hB : 0 ≤ B := (norm_nonneg _).trans (inverse l p hp)
    rw [(N l).readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,stress l]
    exact mul_le_mul_of_nonneg_left ((integerFeedbackStressRead j).le_opNorm _)
      (by dsimp only [A]; positivity)
  refine ⟨inverse,?_,?_,?_⟩
  · intro name P ob z l x p A
    have last : FundedOwnerFormula site part owner N (fundedNegativeGram P) returned := second
    have firstPrice := first.position_le src mapped inverse ob z l
    have lastPrice := last.position_le src mapped inverse ob z l
    by_cases off : part l x = 0
    · change part l (ob.symm z) = 0 at off
      simpa only [x,off,zero_mul] using And.intro firstPrice lastPrice
    have hp : p ∈ (N l).domain := (N l).buffered (by
      rw [mapped l]
      exact ⟨x,subset_tsupport _ off,rfl⟩)
    have hB : 0 ≤ B := (norm_nonneg _).trans (inverse l p hp)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have gram := (N l).funded_gram_read_le P (maximal l) p hp
    rw [stress l] at gram
    exact ⟨firstPrice.trans (mul_le_mul_of_nonneg_left (read l p hp) (part.nonneg l x)),
      lastPrice.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left gram hA) (part.nonneg l x))⟩
  · intro name P L₀ a z _ x high
    have indexed : P.field = (finiteNormalMean Finset.univ means).field :=
      name.sum_comp (fun l : Room ↦ (means l).field)
    have normalize :
        (cost.meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ)) =
          site.amplitude * L₀ := by
      dsimp only [L₀]
      rw [sub_eq_add_neg,Real.rpow_add site.positive,Real.rpow_one]
      ring
    rw [normalize,Real.sq_sqrt site.positive.le,indexed] at high
    have large : L₀ < ‖(finiteNormalMean Finset.univ means).field x‖ :=
      lt_of_not_ge fun low ↦ (not_le_of_gt high) (mul_le_mul_of_nonneg_left low site.positive.le)
    obtain ⟨l,live,pos,source,supp,hp,charge,amount⟩ :=
      first.position_excess src mapped inverse (site.chart a) z 1 L₀ zero_le_one
        (by simpa only [one_mul] using large)
    rw [one_mul] at charge amount
    exact ⟨l,live,pos,source,supp,hp,charge,amount.trans_le (read l _ hp)⟩
  intro name P Q L₂ a z _ x high
  have last : FundedOwnerFormula site part owner N (fundedNegativeGram P) returned := second
  obtain ⟨l,live,pos,source,supp,hp,amount⟩ :=
    last.fourth_position_excess src maximal mapped inverse (site.chart a) z L₂ high
  rw [stress l] at amount
  exact ⟨l,live,pos,source,supp,hp,amount⟩

#print axioms funded_inverse_contact
end FundedInverseContact

end OwnerPositions
end CriticalEmbedding.Endpoint
end
