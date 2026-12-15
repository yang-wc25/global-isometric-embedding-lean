import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalMixedChartSources
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder

/-! The actual secondary packet on the mainline physical chart. The
append and orthogonality identities are taken from BlockModes (PR 722)
with the rectangular Gram formula specialized directly from the mainline
physicalGramCoefficients_mean. No calibrated-grid assumption is used. -/

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Retain the original mean and concatenate both quadratures of the
oscillatory lists. No multiplier is applied to the installed fields. -/
def MixedPhysicalWeight.appendModes (A B : Weight) : Weight :=
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  let pick := (Fintype.equivFin J).symm
  { weight := {
      count := Fintype.card J
      mean := A.weight.mean
      meanSmooth := A.weight.meanSmooth
      realField := fun j => Sum.elim A.weight.realField B.weight.realField (pick j)
      imagField := fun j => Sum.elim A.weight.imagField B.weight.imagField (pick j)
      wavelength := fun j => Sum.elim A.weight.wavelength B.weight.wavelength (pick j)
      realSmooth := by
        intro j
        cases pick j with
        | inl i => exact A.weight.realSmooth i
        | inr i => exact B.weight.realSmooth i }
    label := fun j => Sum.elim A.label B.label (pick j) }

theorem MixedPhysicalWeight.appendModes_field (A B : Weight) (zero : B.weight.mean = 0) :
    (A.appendModes B).weight.field = A.weight.field + B.weight.field := by
  let J := Fin A.weight.count ⊕ Fin B.weight.count
  let f := Sum.elim A.weight.realField B.weight.realField
  change A.weight.mean + (∑ j, f ((Fintype.equivFin J).symm j)) =
    (A.weight.mean + ∑ j, A.weight.realField j) + (B.weight.mean + ∑ j, B.weight.realField j)
  rw [(Fintype.equivFin J).symm.sum_comp f,zero,zero_add,add_assoc]
  exact congrArg (A.weight.mean + ·) (Fintype.sum_sum_type f)


/-- No inserted mask, enlarged support or partial velocity agreement:
each of the two original quadrature supports tests precisely its own
letters, including points of the boundary of its support. -/
theorem MixedPhysicalWeight.appendModes_material (A B : Weight)
    (L : MixedPhysicalSite κ «ι» n M) (a b : «ι») (z : X) :
    (A.appendModes B).materialAgreement L a b z ↔
      A.materialAgreement L a b z ∧ B.materialAgreement L a b z := by
  simp only [MixedPhysicalWeight.materialAgreement]
  let pick := Fintype.equivFin (Fin A.weight.count ⊕ Fin B.weight.count)
  constructor
  · intro h
    constructor
    · intro i
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inl] using
        h (pick (Sum.inl i))
    · intro i
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr] using
        h (pick (Sum.inr i))
  · rintro ⟨ha,hb⟩ i
    obtain ⟨j,rfl⟩ := pick.surjective i
    cases j with
    | inl j =>
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inl] using ha j
    | inr j =>
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr] using hb j

private theorem slot_sum_append {a b : ℕ}
    (P : Option (Fin (Fintype.card (Fin a ⊕ Fin b))) → ℝ)
    (A : Option (Fin a) → ℝ) (B : Option (Fin b) → ℝ)
    (base : P none = A none) (zero : B none = 0)
    (left : ∀ i, P (some (Fintype.equivFin (Fin a ⊕ Fin b) (.inl i))) = A (some i))
    (right : ∀ i, P (some (Fintype.equivFin (Fin a ⊕ Fin b) (.inr i))) = B (some i)) :
    ∑ j, P j = (∑ j, A j) + ∑ j, B j := by
  simp only [Fintype.sum_option,base,zero,add_zero,zero_add]
  have partition := (Fintype.equivFin (Fin a ⊕ Fin b)).sum_comp (fun j => P (some j))
  rw [← partition,Fintype.sum_sum_type]
  simp only [left,right] <;> ac_rfl

private def registeredGramSlot (l : Row) (x : Y × Y) (r : Row) (y : Y × Y) : ℝ :=
  (if l = r then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0) +
  (if l+r = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0)

private def registeredSlotValue (A : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z v : X) (G : Row → Y × Y → ℝ)
    (i : Option (Fin A.weight.count)) : ℝ :=
  G ((A.carriers φ wave).slotLabel i)
    (realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z v i)

private theorem registeredSlotValue_append (A B : Weight) (zero : B.weight.mean = 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z v : X)
    (G : Row → Y × Y → ℝ) (vanish : G 0 0 = 0) :
    (∑ j, registeredSlotValue (A.appendModes B) φ wave e z v G j) =
      (∑ j, registeredSlotValue A φ wave e z v G j) + ∑ j, registeredSlotValue B φ wave e z v G j := by
  refine slot_sum_append (a:=A.weight.count) (b:=B.weight.count)
    (registeredSlotValue (A.appendModes B) φ wave e z v G)
    (registeredSlotValue A φ wave e z v G) (registeredSlotValue B φ wave e z v G) rfl ?_ ?_ ?_
  · unfold registeredSlotValue
    rw [realVelocityCoefficients_none_of_zero_mean _ zero]
    exact vanish
  · intro i
    simp only [registeredSlotValue,MixedPhysicalWeight.appendModes,MixedPhysicalWeight.carriers,
      LiftedWeightCarriers.slotLabel,LiftedWeightCarriers.integer,WeightCarrierTable.integer,
      realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
      Equiv.symm_apply_apply,Sum.elim_inl]
  · intro i
    simp only [registeredSlotValue,MixedPhysicalWeight.appendModes,MixedPhysicalWeight.carriers,
      LiftedWeightCarriers.slotLabel,LiftedWeightCarriers.integer,WeightCarrierTable.integer,
      realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
      Equiv.symm_apply_apply,Sum.elim_inr]

/-- Zero character of an ordered Gram, written as the actual two
rectangular slot sums. This includes means on either side and both
the equal and opposite carrier resonances. -/
private theorem appended_gram_rectangular {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row) (e : OpenPartialHomeomorph M X)
    (z u v : X) :
    let x := realVelocityCoefficients pa e z u
    let y := realVelocityCoefficients pb e z v
    (physicalGramCoefficients ka kb e z u v).1 0 =
      ∑ i, ∑ j, ((if ka.slotLabel i = kb.slotLabel j then
        (inner ℝ (x i).1 (y j).1+inner ℝ (x i).2 (y j).2)/2 else 0)+
        (if ka.slotLabel i+kb.slotLabel j = 0 then
          (inner ℝ (x i).1 (y j).1-inner ℝ (x i).2 (y j).2)/2 else 0)) := by
  classical
  intro x y
  have eq := physicalGramCoefficients_mean ka kb e z u v
  simp only [formalTrigMean,Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity,
    Sum.elim_inl,Sum.elim_inr,Prod.fst_zero,Prod.snd_zero,inner_zero_left,inner_zero_right,
    add_zero,zero_add,sub_zero,zero_div,ite_self,Finset.sum_const_zero] at eq
  rw [eq]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  dsimp only [x, y]
  congr 1 <;> (split_ifs <;> rfl)

theorem MixedPhysicalWeight.observedGram_append_right (A B C : Weight)
    (zero : C.weight.mean = 0) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    A.observedGram (B.appendModes C) φ wave e z u v =
      A.observedGram B φ wave e z u v + A.observedGram C φ wave e z u v := by
  unfold observedGram formalTrigMean
  rw [appended_gram_rectangular,appended_gram_rectangular,appended_gram_rectangular,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let x := realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u i
  let l := (A.carriers φ wave).slotLabel i
  exact registeredSlotValue_append B C zero φ wave e z v (registeredGramSlot l x) (by
    simp [registeredGramSlot])

theorem MixedPhysicalWeight.observedGram_append_left (A B C : Weight)
    (zero : B.weight.mean = 0) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    (A.appendModes B).observedGram C φ wave e z u v =
      A.observedGram C φ wave e z u v + B.observedGram C φ wave e z u v := by
  have flip («D» : Weight) :
      «D».observedGram C φ wave e z u v = C.observedGram «D» φ wave e z v u :=
    physicalGram_zero_transpose _ _ _ _ _ _
  rw [flip,flip A,flip B]
  exact C.observedGram_append_right A B zero φ wave e z v u

/-- Test separation with a homomorphism of the free abelian group of labels.
The old modes have charge zero. New modes may have either sign and
may repeat. The extra mean must vanish in the actual field. -/
theorem MixedPhysicalWeight.observedGram_separated (A B : Weight) (zero : B.weight.mean = 0)
    (charge : Row →+ ℤ)
    (old : ∀ i, charge (A.label i) = 0) (fresh : ∀ i, charge (B.label i) ≠ 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    A.observedGram B φ wave e z u v = 0 := by
  refine (physicalGram_zero_of_no_resonance (A.carriers φ wave) (B.carriers φ wave)
    e z u v 0 ?_).1
  intro i j _ active
  have a : charge ((A.carriers φ wave).slotLabel i) = 0 := by
    cases i with
    | none => exact map_zero charge
    | some k => exact old k
  have b : charge ((B.carriers φ wave).slotLabel j) ≠ 0 := by
    cases j with
    | none => exact (active (realVelocityCoefficients_none_of_zero_mean _ zero e z v)).elim
    | some k => exact fresh k
  constructor
  · intro same
    have eq := congrArg charge same
    rw [map_zero,map_sub,a,zero_sub] at eq
    exact b (neg_eq_zero.mp eq.symm)
  · intro same
    have eq := congrArg charge same
    rw [map_zero,map_add,a,zero_add] at eq
    exact b eq.symm


theorem MixedPhysicalWeight.observedGram_separated_reverse (A B : Weight) (zero : B.weight.mean = 0)
    (charge : Row →+ ℤ)
    (old : ∀ i, charge (A.label i) = 0) (fresh : ∀ i, charge (B.label i) ≠ 0)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u v : X) :
    B.observedGram A φ wave e z u v = 0 :=
  (physicalGram_zero_transpose (B.carriers φ wave) (A.carriers φ wave) e z u v).trans
    (A.observedGram_separated B zero charge old fresh φ wave e z v u)

/-- An independent list in the second weight, accompanied by the mixed
list in the third weight. The cubic mean is unchanged. The fourth mean
loses precisely the diagonal Gram of the independent list. No restriction
is made on the original third weight, even at old single characters. -/
theorem appended_secondary_means (L : MixedPhysicalSite κ «ι» n M) (U V Z W H : Weight)
    (w0 : W.weight.mean = 0) (h0 : H.weight.mean = 0)
    (charge : Row →+ ℤ)
    (uOld : ∀ i, charge (U.label i) = 0) (vOld : ∀ i, charge (V.label i) = 0)
    (wNew : ∀ i, charge (W.label i) ≠ 0) (hNew : ∀ i, charge (H.label i) ≠ 0)
    (a : «ι») (z u v : X) :
    let V' := V.appendModes W
    let Z' := Z.appendModes H
    (mixedChartLift L U V' Z' 1).formalMean a (L.chart a) u v z =
      (mixedChartLift L U V Z 1).formalMean a (L.chart a) u v z ∧
    (mixedChartLift L U V' Z' 2).formalMean a (L.chart a) u v z =
      (mixedChartLift L U V Z 2).formalMean a (L.chart a) u v z -
        W.observedGram W (L.phase a) (L.wavelength a) (L.chart a) z u v := by
  intro V' Z'
  let G := fun P Q : Weight => P.observedGram Q (L.phase a) (L.wavelength a) (L.chart a) z u v
  have right (A B C : Weight) (zero : C.weight.mean = 0) :
      G A (B.appendModes C) = G A B + G A C :=
    A.observedGram_append_right B C zero _ _ _ _ _ _
  have left (A B C : Weight) (zero : B.weight.mean = 0) :
      G (A.appendModes B) C = G A C + G B C :=
    A.observedGram_append_left B C zero _ _ _ _ _ _
  have cross (A B : Weight) (zero : B.weight.mean = 0)
      (old : ∀ i, charge (A.label i) = 0) (fresh : ∀ i, charge (B.label i) ≠ 0) :
      G A B = 0 ∧ G B A = 0 :=
    ⟨A.observedGram_separated B zero charge old fresh _ _ _ _ _ _,
     A.observedGram_separated_reverse B zero charge old fresh _ _ _ _ _ _⟩
  obtain ⟨uw,wu⟩ := cross U W w0 uOld wNew
  obtain ⟨uh,hu⟩ := cross U H h0 uOld hNew
  obtain ⟨vw,wv⟩ := cross V W w0 vOld wNew
  constructor
  · change -(G U (V.appendModes W) + G (V.appendModes W) U) = -(G U V + G V U)
    rw [right U V W w0,left V W U w0,uw,wu,add_zero,add_zero]
  · change -(G U (Z.appendModes H) + G (Z.appendModes H) U +
        G (V.appendModes W) (V.appendModes W)) =
      -(G U Z + G Z U + G V V) - G W W
    rw [right U Z H h0,left Z H U h0,uh,hu,left V W (V.appendModes W) w0,
      right V V W w0,right W V W w0,vw,wv]
    ring

theorem secondary_fourth_tensor_read (site : MixedPhysicalSite κ «ι» n M)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (U V Z W H : Weight)
    (w0 : W.weight.mean = 0) (h0 : H.weight.mean = 0)
    (charge : Row →+ ℤ)
    (uOld : ∀ i, charge (U.label i) = 0) (vOld : ∀ i, charge (V.label i) = 0)
    (wNew : ∀ i, charge (W.label i) ≠ 0) (hNew : ∀ i, charge (H.label i) ≠ 0)
    (a : «ι») (z u v : X) (hz : z ∈ (site.chart a).target) :
    let L := site.withMaterialPhases phase wave
    chartBilinCoefficient (L.chart a)
      (mixedFourthZeroTensor L U (V.appendModes W) (Z.appendModes H)).val u v z =
      chartBilinCoefficient (L.chart a) (mixedFourthZeroTensor L U V Z).val u v z -
        W.observedGram W (L.phase a) (L.wavelength a) (L.chart a) z u v := by
  intro L
  rw [mixed_fourth_zero_tensor_mean site phase wave U (V.appendModes W) (Z.appendModes H) a z u v hz,
    mixed_fourth_zero_tensor_mean site phase wave U V Z a z u v hz]
  exact (appended_secondary_means L U V Z W H w0 h0 charge uOld vOld wNew hNew a z u v).2


/-- The source condition is a real restriction. Since zero-order
characters in U are uncharged, their entire quadratic forcing is
uncharged, even if both positive and negative resummed labels occur.
Apply to the literal two-quadrature support on the observer, not
merely field values at a single point. -/
theorem secondary_old_support (L : MixedPhysicalSite κ «ι» n M) (U E₀ : Weight)
    (charge : Row →+ ℤ) (uOld : ∀ i, charge (U.label i) = 0)
    (source : L.uses E₀ (L.forcing U U U 0))
    (a : «ι») (z : X) (hz : z ∈ (L.chart a).target)
    (i : Fin E₀.weight.count)
    (hit : (L.chart a).symm z ∈ tsupport (E₀.weight.realField i) ∪ tsupport (E₀.weight.imagField i)) :
    charge (E₀.label i) = 0 := by
  classical
  let P := U.carriers (L.phase a) (L.wavelength a)
  have active (j) : charge (P.slotLabel j) = 0 := by
    cases j with
    | none => exact map_zero charge
    | some i => exact uOld i
  have excluded (w u v : X) (m : Row) (outside : charge m ≠ 0) :
      (L.forcing U U U 0 a u v w).1 m = 0 ∧ (L.forcing U U U 0 a u v w).2 m = 0 := by
    have miss : (physicalGramCoefficients P P (L.chart a) w u v).1 m = 0 ∧
        (physicalGramCoefficients P P (L.chart a) w u v).2 m = 0 := by
      apply physicalGram_zero_of_no_resonance
      intro j l _ _
      constructor
      · intro equal
        exact outside (by rw [equal,map_sub,active j,active l,sub_zero])
      · intro equal
        exact outside (by rw [equal,map_add,active j,active l,add_zero])
    change (-(physicalGramCoefficients P P (L.chart a) w u v).1) m = 0 ∧
      (-(physicalGramCoefficients P P (L.chart a) w u v).2) m = 0
    simp only [Finsupp.neg_apply,miss.1,miss.2,neg_zero,and_self]
  by_contra h
  have hn : charge (-(E₀.label i)) ≠ 0 := by rw [map_neg,neg_ne_zero]; exact h
  rcases source a (L.chart a).target (L.chart a).open_target Set.Subset.rfl z hz i hit with
    off | ⟨w,_,u,v,amp⟩
  · change E₀.label i = 0 at off
    exact h (by rw [off,map_zero])
  have hp := excluded w u v _ h
  have hm := excluded w u v _ hn
  rcases amp with first | second
  · apply first
    exact (congrArg₂ (·+·) hp.1 hm.1).trans (zero_add _)
  · apply second
    exact (congrArg₂ (·-·) hp.2 hm.2).trans (sub_zero _)

/-- A genuine charged secondary harmonic cannot be smuggled into
the old native second return using its old source receipt. -/
theorem appended_secondary_not_old (L : MixedPhysicalSite κ «ι» n M) (U V W : Weight)
    (charge : Row →+ ℤ) (uOld : ∀ i, charge (U.label i) = 0)
    (a : «ι») (z : X) (hz : z ∈ (L.chart a).target)
    (i : Fin W.weight.count) (fresh : charge (W.label i) ≠ 0)
    (hit : (L.chart a).symm z ∈ tsupport (W.weight.realField i) ∪ tsupport (W.weight.imagField i)) :
    ¬ L.uses (V.appendModes W) (L.forcing U U U 0) := by
  intro old
  let pick := Fintype.equivFin (Fin V.weight.count ⊕ Fin W.weight.count)
  apply fresh
  have h := secondary_old_support L U (V.appendModes W) charge uOld old a z hz (pick (.inr i))
  simp only [MixedPhysicalWeight.appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr] at h
  exact h hit


theorem MixedPhysicalWeight.append_order (A B : Weight) {d : ℕ}
    (a : A.hasLetterOrder d) (b : B.hasLetterOrder d) : (A.appendModes B).hasLetterOrder d := by
  intro i
  let pick := Fintype.equivFin (Fin A.weight.count ⊕ Fin B.weight.count)
  obtain ⟨j,rfl⟩ := pick.surjective i
  cases j with
  | inl j => simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inl] using a j
  | inr j => simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr] using b j

/-- Exact on arbitrary physical observation sets, with no position count
paid twice for opposite labels and no widening of the closed supports. -/
theorem MixedPhysicalWeight.append_letters (A B : Weight) (U : Set M) :
    (A.appendModes B).occupiedLetters U = A.occupiedLetters U ∪ B.occupiedLetters U := by
  classical
  let pick := Fintype.equivFin (Fin A.weight.count ⊕ Fin B.weight.count)
  ext l
  simp only [occupiedLetters,occupiedModes,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hit,letter⟩
    obtain ⟨j,rfl⟩ := pick.surjective i
    cases j with
    | inl j =>
      left
      refine ⟨j,?_⟩
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inl] using And.intro hit letter
    | inr j =>
      right
      refine ⟨j,?_⟩
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr] using And.intro hit letter
  · rintro (⟨j,hit,letter⟩ | ⟨j,hit,letter⟩)
    · refine ⟨pick (.inl j),?_⟩
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inl] using And.intro hit letter
    · refine ⟨pick (.inr j),?_⟩
      simpa only [appendModes,pick,Equiv.symm_apply_apply,Sum.elim_inr] using And.intro hit letter

/-- Rebuild the actual final spectrum on exactly the same partition
as before. The two lower orders need ancestry, not the impossible
old quadratic source receipt for fresh modes. -/
def secondary_grid [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
    (L : MixedPhysicalSite κ «ι» n M) (U V Z W H : Weight)
    (cover : MixedPrimaryCover L U)
    (v₂ : V.hasLetterOrder 2) (w₂ : W.hasLetterOrder 2)
    (z₃ : Z.hasLetterOrder 3) (h₃ : H.hasLetterOrder 3)
    (o : «ι» → X) (b : {x : ℝ // 0 < x}) (box : Finset (Fin n → ℤ))
    (stencil : ∀ i z, z ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box) :
    RegisteredGridSpectrum L U (V.appendModes W) (Z.appendModes H) 2
      (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ))) :=
  RegisteredGridSpectrum.of_occupied_modes
    (Cut := ↥(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) L U (V.appendModes W) (Z.appendModes H) 2
    cover.hasLetterOrder (fun _ ↦ V.append_order W v₂ w₂) (fun _ ↦ Z.append_order H z₃ h₃)
    (fun c ↦ c.val.1)
    (fun c ↦ physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2)
    (physicalGridPartition L.atlas L.center L.scale o b box stencil)
    (by
      intro c x hx
      have inside : x ∈ tsupport (physicalGridMask L.atlas L.center L.scale o b c.val.1 c.val.2) :=
        subset_tsupport _ hx
      exact ⟨L.atlas.subordinate _ (physicalGridMask_tsupport L.atlas L.center L.scale o b _ _ inside),
        x,inside,rfl⟩)

/-- Only the additional *letters* (not all their quadratic and cubic
combinations) need to be paid at the palette stage. -/
theorem appended_palette (U V Z W H : Weight) (A : Set M) :
    occupiedFeedbackPalette U (V.appendModes W) (Z.appendModes H) 2 A =
      occupiedFeedbackPalette U V Z 2 A ∪ (W.occupiedLetters A ∪ H.occupiedLetters A) := by
  classical
  unfold occupiedFeedbackPalette
  have h₁ : 1 ≤ (2 : Fin 3).val := by decide
  have h₂ : 2 ≤ (2 : Fin 3).val := by decide
  simp only [if_pos h₁,if_pos h₂,MixedPhysicalWeight.append_letters]
  ext l
  simp only [Finset.mem_union]
  tauto


/-- The true charge of the new cubic companion is *not* its count.
The cubic material palette is inherited from U and V+W on its whole
cutoff room. Only V must be pulled back a second time. Neither of the
two cut partitions has to agree with the new final one. -/
theorem secondary_palette_pullback {C₂ C₃ : Type*}
    (U V W Z' : Weight) (R₂ O₂ : C₂ → Set M) (R₃ O₃ : C₃ → Set M)
    (second : V.carriedByRooms O₂ (fun c ↦ U.occupiedLetters (R₂ c)))
    (third : Z'.carriedByRooms O₃ (fun c ↦ U.occupiedLetters (R₃ c) ∪
      (V.appendModes W).occupiedLetters (R₃ c))) (B : Set M) :
    let C := returnSourceRegion R₃ O₃ B
    occupiedFeedbackPalette U (V.appendModes W) Z' 2 B ⊆
      U.occupiedLetters (returnSourceRegion R₂ O₂ C) ∪ W.occupiedLetters C := by
  intro C
  have lift (A : Set M) (le : A ⊆ C) : U.occupiedLetters A ∪
      (V.appendModes W).occupiedLetters A ⊆
      U.occupiedLetters (returnSourceRegion R₂ O₂ C) ∪ W.occupiedLetters C := by
    rw [MixedPhysicalWeight.append_letters,← Finset.union_assoc]
    refine Finset.union_subset_union ?_ (W.occupiedLetters_mono le)
    exact (Finset.union_subset_union (U.occupiedLetters_mono le) (V.occupiedLetters_mono le)).trans
      (occupiedThirdPalette_pullback U V R₂ O₂ second C)
  unfold occupiedFeedbackPalette
  rw [if_pos (by decide : 1 ≤ (2:Fin 3).val),if_pos (by decide : 2 ≤ (2:Fin 3).val)]
  refine Finset.union_subset (lift B Set.subset_union_left) ?_
  intro l h
  obtain ⟨i,hi,e⟩ := Finset.mem_biUnion.mp h
  obtain ⟨_,x,hx,atX⟩ := Finset.mem_filter.mp hi
  obtain ⟨c,letters,moved⟩ := third i
  exact lift (R₃ c) (fun _ hy ↦ Or.inr ⟨c,hy,x,hx,moved atX⟩) (letters e)

/-- In particular a secondary table with one fresh letter per slot
costs only the occupied slots of U plus those of W. -/
theorem secondary_joint_count {C₂ C₃ Cut : Type*} [Fintype Cut]
    {L : MixedPhysicalSite κ «ι» n M} {U V W Z' : Weight}
    (G : RegisteredGridSpectrum L U (V.appendModes W) Z' 2 Cut)
    (cover : MixedPrimaryCover L U) (fresh : W.hasLetterOrder 1)
    (R₂ O₂ : C₂ → Set M) (R₃ O₃ : C₃ → Set M)
    (second : V.carriedByRooms O₂ (fun c ↦ U.occupiedLetters (R₂ c)))
    (third : Z'.carriedByRooms O₃ (fun c ↦ U.occupiedLetters (R₃ c) ∪
      (V.appendModes W).occupiedLetters (R₃ c)))
    (room : Cut → Set M)
    (actual : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U (V.appendModes W) Z' 2 (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells)
    (K : ℕ) (cap : ∀ c ∈ cells,
      let C := returnSourceRegion R₃ O₃ (room c)
      (U.occupiedModes (returnSourceRegion R₂ O₂ C)).card + (W.occupiedModes C).card ≤ K) :
    slots.card ≤ cells.card*(1+2*K)^4 := by
  refine G.count_over_rooms (K:=K) slots cells used ?_
  intro c hc
  let C := returnSourceRegion R₃ O₃ (room c)
  have prior := U.occupiedLetters_bound cover.hasLetterOrder (returnSourceRegion R₂ O₂ C)
  have next₀ := W.occupiedLetters_bound fresh C
  rw [Nat.mul_one] at prior next₀
  have pull := secondary_palette_pullback U V W Z' R₂ O₂ R₃ O₃ second third (room c)
  exact (Finset.card_le_card ((actual c).trans pull)).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add prior next₀).trans (cap c hc)))

end CriticalEmbedding.Convergence
