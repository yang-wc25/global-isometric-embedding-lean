import CriticalEmbedding.Feedback.CalibratedGridSeeds

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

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

theorem MixedPhysicalWeight.observedGram_append_right (A B C : Weight)
    (zero : C.weight.mean = 0) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    A.observedGram (B.appendModes C) φ wave e z u v =
      A.observedGram B φ wave e z u v + A.observedGram C φ wave e z u v := by
  unfold observedGram
  rw [fourth_gram_resonant_slots,fourth_gram_resonant_slots,fourth_gram_resonant_slots,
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

#print axioms MixedPhysicalWeight.appendModes_field
#print axioms MixedPhysicalWeight.observedGram_append_right
#print axioms MixedPhysicalWeight.observedGram_append_left
#print axioms MixedPhysicalWeight.observedGram_separated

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

#print axioms appended_secondary_means
#print axioms secondary_fourth_tensor_read

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

/-- The coefficients depend on the sample, never on the point at which
the field is differentiated. Negative coefficients are allowed. -/
def MixedPhysicalWeight.rescaledModes (A : Weight) (b : Fin A.weight.count → ℝ) : Weight :=
  { weight := {
      count := A.weight.count
      mean := 0
      meanSmooth := contMDiff_const
      realField := fun i x => b i • A.weight.realField i x
      imagField := fun i x => b i • A.weight.imagField i x
      realSmooth := fun i => contMDiff_const_rescale _ (A.weight.realSmooth i) (b i)
      wavelength := A.weight.wavelength }
    label := A.label }

private theorem registeredVelocity_const (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (b : ℝ) (e : OpenPartialHomeomorph M X) (z u : X) :
    weightChartVelocity e (fun x => b • F x) z u = b • weightChartVelocity e F z u := by
  have vel : actualVelocity (I:=IM) (fun x => b • F x) (e.symm z) =
      b • actualVelocity (I:=IM) F (e.symm z) :=
    const_smul_mfderiv (smooth.mdifferentiable (by simp) (e.symm z)) b
  exact congrArg (fun d => d (inverseChartTangent e z u)) vel

private theorem registeredDemodulation_const (a : ℂ) (r s : Y) (b : ℝ)
    (j : Fin (criticalDim n)) :
    demodulatedVelocity a (b • r) (b • s) j =
      (b : ℂ) * demodulatedVelocity a r s j := by
  simp only [demodulatedVelocity,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  ring

def MixedPhysicalWeight.observedSlot (A : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (i : Fin A.weight.count) : Y × Y :=
  realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u (some i)

theorem MixedPhysicalWeight.rescaledModes_slot (A : Weight) (b : Fin A.weight.count → ℝ)
    (smooth : ∀ i, ContMDiff IM IY ∞ (A.weight.imagField i))
    (φ : κ → X → ℝ) (wave : κ → ℝ) (e : OpenPartialHomeomorph M X) (z u : X)
    (i : Fin A.weight.count) :
    (A.rescaledModes b).observedSlot φ wave e z u i = b i • A.observedSlot φ wave e z u i := by
  apply Prod.ext <;> ext j <;>
    simp [observedSlot,rescaledModes,realVelocityCoefficients,weightFourierVelocity,
      weightPhaseSlot,weightRealSlot,weightImagSlot,WeightCarrierTable.integer,
      registeredVelocity_const _ (A.weight.realSmooth i),
      registeredVelocity_const _ (smooth i),registeredDemodulation_const,Complex.mul_re,
      Complex.mul_im,PiLp.smul_apply,smul_eq_mul]

/-- Only the old single slot with the same index survives. A signed
multiple of that installed slot is read with exactly its scalar multiplier. -/
theorem rescaled_gram_diagonal (L : MixedPhysicalSite κ «ι» n M) (U : Weight)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM IY ∞ (U.weight.imagField i))
    (distinct : Injective U.label) (oriented : ∀ i, primaryIntegerCharacter (U.label i) = 1)
    (b : Fin U.weight.count → ℝ) (a : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) :
    let slot := U.observedSlot (L.phase a) (L.wavelength a) (L.chart a) z
    U.observedGram (U.rescaledModes b) (L.phase a) (L.wavelength a) (L.chart a) z u v =
      ∑ i, b i * (inner ℝ (slot u i).1 (slot v i).1 + inner ℝ (slot u i).2 (slot v i).2) / 2 := by
  classical
  intro slot
  have signed (i j : Fin U.weight.count) : U.label i + U.label j ≠ 0 := by
    intro h
    have eq := congrArg primaryIntegerCharacter h
    rw [map_add,oriented i,oriented j,map_zero] at eq
    norm_num at eq
  have old := fourth_primary_cubic_slots L U (U.rescaledModes b) cover zero a z u v hz
  apply old.trans
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · let y := (U.rescaledModes b).observedSlot (L.phase a) (L.wavelength a) (L.chart a) z v i
    change ((if U.label i = U.label i then
      (inner ℝ (slot u i).1 y.1 + inner ℝ (slot u i).2 y.2)/2 else 0) +
      (if U.label i + U.label i = 0 then
      (inner ℝ (slot u i).1 y.1 - inner ℝ (slot u i).2 y.2)/2 else 0)) = _
    have eq : y = b i • slot v i := U.rescaledModes_slot b smooth _ _ _ _ _ i
    rw [if_pos rfl,if_neg (signed i i),add_zero,eq]
    change (inner ℝ (slot u i).1 (b i • (slot v i).1) +
      inner ℝ (slot u i).2 (b i • (slot v i).2))/2 = _
    rw [real_inner_smul_right,real_inner_smul_right,mul_add]
  · intro j _ ne
    have miss : U.label i ≠ (U.rescaledModes b).label j := fun eq => ne (distinct eq).symm
    have opposite : U.label i + (U.rescaledModes b).label j ≠ 0 := signed i j
    simp only [if_neg miss,if_neg opposite,zero_add]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Appending the signed copy to the third weight changes the fourth
formal mean by a prescribed linear combination of the old diagonal
energies. The first and second weights have not moved. -/
theorem rescaled_fourth_mean (L : MixedPhysicalSite κ «ι» n M) (U V Z : Weight)
    (cover : MixedPrimaryCover L U) (zero : U.weight.mean = 0)
    (smooth : ∀ i, ContMDiff IM IY ∞ (U.weight.imagField i))
    (distinct : Injective U.label) (oriented : ∀ i, primaryIntegerCharacter (U.label i) = 1)
    (b : Fin U.weight.count → ℝ) (a : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) :
    let slot := U.observedSlot (L.phase a) (L.wavelength a) (L.chart a) z
    (mixedChartLift L U V (Z.appendModes (U.rescaledModes b)) 2).formalMean a (L.chart a) u v z =
      (mixedChartLift L U V Z 2).formalMean a (L.chart a) u v z -
        ∑ i, b i * (inner ℝ (slot u i).1 (slot v i).1 + inner ℝ (slot u i).2 (slot v i).2) := by
  intro slot
  let R := U.rescaledModes b
  let G := fun A B : Weight => A.observedGram B (L.phase a) (L.wavelength a) (L.chart a) z u v
  have rev : G R U = G U R := by
    have flip : G R U = U.observedGram R (L.phase a) (L.wavelength a) (L.chart a) z v u :=
      physicalGram_zero_transpose _ _ _ _ _ _
    exact flip.trans ((rescaled_gram_diagonal L U cover zero smooth distinct oriented b a z v u hz).trans
      (by
        apply Eq.trans _ (rescaled_gram_diagonal L U cover zero smooth distinct oriented b a z u v hz).symm
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (slot v i).1,real_inner_comm (slot v i).2]))
  have split₁ : G U (Z.appendModes R) = G U Z + G U R :=
    U.observedGram_append_right Z R rfl _ _ _ _ _ _
  have split₂ : G (Z.appendModes R) U = G Z U + G R U :=
    Z.observedGram_append_left R U rfl _ _ _ _ _ _
  have value : G U R = ∑ i, b i *
      (inner ℝ (slot u i).1 (slot v i).1 + inner ℝ (slot u i).2 (slot v i).2) / 2 :=
    rescaled_gram_diagonal L U cover zero smooth distinct oriented b a z u v hz
  change -(G U (Z.appendModes R) + G (Z.appendModes R) U + G V V) =
    -(G U Z + G Z U + G V V) - _
  rw [split₁,split₂,rev,value,← Finset.sum_div]
  ring

#print axioms MixedPhysicalWeight.rescaledModes_slot
#print axioms rescaled_gram_diagonal
#print axioms rescaled_fourth_mean

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The receiving grade is known from the index before any price is read. -/
def registeredBlockComparison (r : ℕ) : ℝ≥0 :=
  ⟨4*4 + (2:ℝ)^(Checks.outputGrade (blockExponent (r+1))) * (10*4^2),by positivity⟩

def registeredBlockVelocity (_ : ℕ) : ℝ≥0 := ⟨4*4,by norm_num⟩

theorem registered_block_budgets {n : ℕ} {M «ι» : Type*} [Fintype «ι»] [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    (prices : QuarticBlockPrices B registeredBlockComparison registeredBlockVelocity) (r : ℕ) :
    4*(4:ℝ) ≤ (B.block r).velocityPrice ∧
    4*4 + (2:ℝ)^(B.block (r+1)).grade * (10*4^2) ≤ (B.block r).comparisonPrice := by
  rw [(prices r).2.2.2,(prices r).2.2.1,(prices (r+1)).1]
  exact ⟨le_rfl,le_rfl⟩

/-- A finite quote for all the nonzero mixed modes. -/
def registeredMixedSquares (book : Fin 3 → ℝ × ℝ) : ℝ :=
  ∑ i, ((book i).1^2 + (book i).2^2)

/-- Squaring the coefficient pays a gain of 3/80, which exceeds the
1/40 gain available from the installed schedule. -/
theorem registered_mixed_discount {«D» h u : ℝ} (hp : 0 < h) (hu : u ≤ 1)
    (paid : ∀ cost gain : ℝ, cost ≤ «D» → 1/40 ≤ gain → cost*h^gain ≤ u)
    (book : Fin 3 → ℝ × ℝ) (fits : registeredMixedSquares book ≤ «D») (i : Fin 3) :
    (book i).1*h^(3/160:ℝ) ≤ 1 ∧ (book i).2*h^(3/160:ℝ) ≤ 1 := by
  have one (c : ℝ) (hc : c^2 ≤ «D») : c*h^(3/160:ℝ) ≤ 1 := by
    have sq := (paid (c^2) (3/160+3/160) hc (by norm_num)).trans hu
    rw [Real.rpow_add hp,← pow_two,← mul_pow] at sq
    nlinarith only [sq,sq_nonneg (c*h^(3/160:ℝ)-1)]
  have both : (book i).1^2 + (book i).2^2 ≤ «D» :=
    (Finset.single_le_sum (f:=fun j => (book j).1^2 + (book j).2^2)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)).trans fits
  exact ⟨one _ ((le_add_of_nonneg_right (sq_nonneg _)).trans both),
    one _ ((le_add_of_nonneg_left (sq_nonneg _)).trans both)⟩

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- Preserve the exact exponent from the grid selector. -/
theorem registered_grid_loss (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) (i : Fin 3) :
    let d := nativeGridFeedbackDepth n r
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K count P
    ∀ loss : ℝ, loss ≤ (K.primaryCount.loss:ℝ)*(P.β+P.η) →
      (rates i).cutLoss+((i.val+2:ℕ):ℝ)*loss+(rates i).seedLoss ≤ 1/160 := by
  intro d P rates loss hl
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  have p := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ i)
  change (((i.val+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ))*(P.β+P.η) ≤ 1/160 at p
  have cap : 0+((i.val+2:ℕ):ℝ)*((K.primaryCount.loss:ℝ)*(P.β+P.η))+
      ((book.1 i).loss:ℝ)*(P.β+P.η) ≤ 1/160 := by nlinarith only [p]
  exact (add_le_add (add_le_add (le_refl (0:ℝ))
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((i.val+2:ℕ):ℝ))))
    (le_refl (((book.1 i).loss:ℝ)*(P.β+P.η)))).trans cap

/-- Spend the unused part of the loss allowance directly in the active
source sum. Neither the source nor either returned mode is changed. -/
theorem registered_mode_sums {h A g B K E₀ S₀ velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1/100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1/160) (depth : 3 ≤ g*((L+1 : ℕ) : ℝ))
    (move : K*B*h^(3/160:ℝ) ≤ 1) (last : E₀*B*h^(3/160:ℝ) ≤ 1) :
    let v := h^A
    let i := r+1
    S₀ ≤ B*h^(-loss)*v^(-3*(r : ℝ)/2) →
    velocity ≤ K*v^(-3/2 : ℝ)*S₀ →
    error ≤ E₀*h^(g*((L+1 : ℕ) : ℝ))*S₀ →
    (Real.sqrt h)^(i+1)*velocity ≤ 1 * (h^(((i : ℝ)+1)/2-1/40)*v^(-3*(i : ℝ)/2)) ∧
    (Real.sqrt h)^(i+1)*error ≤ 1*h^(2+1/8 : ℝ) := by
  intro v i active movement residual
  have charged : S₀ ≤ (B*h^(3/160:ℝ))*h^(-(loss+3/160))*v^(-3*(r : ℝ)/2) := by
    rw [mul_assoc B,←Real.rpow_add hh,show (3:ℝ)/160 + -(loss+3/160) = -loss by ring]
    exact active
  have entered : loss+3/160 ≤ 1/40 := by linarith only [reserve]
  have paid := integerReturn_quartic_purchase (r:=r) (L:=L) hh h1 hA smallA hr
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE entered depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _))),
    paid.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

/-- A common amplitude allowance for the returned seeds. The number of
primary carriers is charged at its preselected coefficient. -/
def registeredReturnSeedPrice (count : ℝ≥0) (c : MixedStageRates) (i : Fin 3)
    (h δ : ℝ) : ℝ :=
  ((c.cut:ℝ)*(1+2*(count:ℝ))^(i.val+2)*c.seed)*h^(-(1/160:ℝ))*δ^(-3*(i.val:ℝ)/2)

private theorem registered_return_seed_price (count actual : ℝ≥0) (c : MixedStageRates)
    (i : Fin 3) (h δ loss : ℝ) (hp : 0 < h) (small : h ≤ 1) (hd : 0 ≤ δ)
    (many : actual ≤ count) (tight : loss ≤ 1/160) :
    ((c.cut:ℝ)*(1+2*(actual:ℝ))^(i.val+2)*c.seed)*h^(-loss)*δ^(-3*(i.val:ℝ)/2) ≤
      registeredReturnSeedPrice count c i h δ := by
  unfold registeredReturnSeedPrice
  have crowded : 1+2*(actual:ℝ) ≤ 1+2*(count:ℝ) :=
    add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr many) (by norm_num))
  have front : (c.cut:ℝ)*(1+2*(actual:ℝ))^(i.val+2)*c.seed ≤
      (c.cut:ℝ)*(1+2*(count:ℝ))^(i.val+2)*c.seed :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) crowded _) c.cut.2) c.seed.2
  exact mul_le_mul_of_nonneg_right (mul_le_mul front
    (Real.rpow_le_rpow_of_exponent_ge hp small (neg_le_neg tight))
    (Real.rpow_nonneg hp.le _) (by positivity)) (Real.rpow_nonneg hd _)

namespace MixedStageInput
variable {L : MixedPhysicalSite κ «ι» n M} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} {cover : MixedPrimaryCover L U}
  (S₀ : MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover)
local notation "fees" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth

/-- Only the zero mode remains to be paid at the fixed block price. -/
def RegisteredMeanBounds : Prop :=
  (∀ b z, z ∈ L.obs b → (Real.sqrt L.amplitude)^(i.succ.val+1)*S₀.meanValue b z ≤
    3*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2))) ∧
  (∀ b z, z ∈ L.obs b → ∀ k ≤ m, (Real.sqrt L.amplitude)^(i.succ.val+1)*S₀.meanError b z k ≤
    3*L.amplitude^(2+1/8:ℝ))

theorem registered_mean_of_prices (move : (c.meanMovement:ℝ) ≤ 3) (last : (c.meanError:ℝ) ≤ 3) :
    S₀.RegisteredMeanBounds j β basis := by
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  exact ⟨fun b z hz => (S₀.meanMovement b z hz).trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg L.positive.le _) (Real.rpow_nonneg hv.le _))),
    fun b z hz k hk => (S₀.meanLast b z hz k hk).trans
      (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg L.positive.le _))⟩

/-- Reuse the actual word pieces, their quadratures, summands, masks
and supports, with the previous output unchanged at each stage. -/
def registeredPaidStage
    (tight : c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/160)
    (discount : let bill := mixedChainPrices (q:=q) j β basis L R c m depth (i.val+2) cover.countRate
      bill.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ bill.2*L.amplitude^(3/160:ℝ) ≤ 1)
    (mean : S₀.RegisteredMeanBounds j β basis) : PaidQuarticStage L m U V Z i (4,4) := by
  classical
  let «D» := S₀.data j β basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j β basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H L.scale L.reference
    L.smooth L.slope L.δ m P (S₀.paidMean j β basis)
  refine PaidQuarticStage.ofComponents (L := L) (U := U) (V := V) (Z := Z) (i := i)
    «D» P modes (fun a ↦ (S₀.words a).label) physicalMean
    (fun a ↦ (S₀.paidModes j β basis a).1) (fun a b z hz ↦ ((S₀.paidModes j β basis a).2 b z hz).2)
    (S₀.uses_source j β basis) ?_
  intro priorB priorC b z hz
  have E := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have C₀ : 0 ≤ fees.1 := zero_le_one.trans E.1
  have K₀ : 0 ≤ fees.2 := E.2.1
  have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]; positivity
  have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]; positivity
  have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv E.1 K₀
    c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
  let B := (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed
  have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)*L.amplitude^(3/160:ℝ) ≤ 1) :
      x*L.amplitude^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
      (Real.rpow_nonneg L.positive.le _)).trans hf
  have pay (k : ℕ) (hk : k ≤ m) := registered_mode_sums (r := i.val) (L := depth) L.positive L.small
    L.exponent_nonneg L.exponent_small (by omega)
    (show 0 ≤ B by dsimp only [B]; positivity)
    nonnegM nonnegE tight S₀.depthGain
    (discounted _ _ c.meanMovement.property discount.1)
    (discounted _ _ c.meanError.property discount.2)
    (S₀.seedSum j β basis b z hz priorB priorC) bound.1 (bound.2 k hk)
  constructor
  · rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mean.1 b z hz) (pay 0 (Nat.zero_le m)).1).trans_eq
      (by rw [←add_mul,show (3:ℝ)+1 = 4 by norm_num] <;> rfl)
  · intro k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (mean.2 b z hz k hk) (pay k hk).2).trans_eq
      (by rw [←add_mul,show (3:ℝ)+1 = 4 by norm_num] <;> rfl)

theorem registeredPaidStage_output
    (tight : c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/160)
    (discount : let bill := mixedChainPrices (q:=q) j β basis L R c m depth (i.val+2) cover.countRate
      bill.1*L.amplitude^(3/160:ℝ) ≤ 1 ∧ bill.2*L.amplitude^(3/160:ℝ) ≤ 1)
    (mean : S₀.RegisteredMeanBounds j β basis) :
    (S₀.registeredPaidStage j β basis tight discount mean).output = S₀.output j β basis := rfl

/-- Count a returned mode only once, including when both quadratures
are supported at the observation. -/
def supportedReturnModes (x : M) : Finset (Fin S₀.count) := by
  classical
  exact Finset.univ.filter (fun a =>
    x ∈ tsupport ((S₀.output j β basis).weight.realField a) ∨
    x ∈ tsupport ((S₀.output j β basis).weight.imagField a))

theorem supportedReturnModes_carried (x : M) {a : Fin S₀.count}
    (ha : a ∈ S₀.supportedReturnModes j β basis x) :
    x ∈ (L.chart (S₀.words a).source).symm '' (S₀.words a).body ∧
    x ∈ L.window (S₀.words a).source := by
  classical
  have hit : x ∈ (L.chart (S₀.words a).source).symm '' (S₀.words a).body := by
    unfold supportedReturnModes at ha
    rcases (Finset.mem_filter.mp ha).2 with h | h
    · exact (S₀.piece j β basis a).paid.realSupport h
    · exact (S₀.piece j β basis a).paid.imagSupport h
  have outer : (S₀.words a).body ⊆ (S₀.words a).outerBody :=
    mixedWordBody_subset (S₀.words a).forcing (S₀.geometry a).compact.isClosed (S₀.geometry a).input.2.2.1
  exact ⟨hit,S₀.inWindow a (Set.image_mono outer hit)⟩

def supportedReturnSeed (x : M) : ℝ :=
  ∑ a ∈ S₀.supportedReturnModes j β basis x, (S₀.words a).seed

theorem supportedReturnSeed_le {count : ℝ≥0} (many : cover.countRate ≤ count)
    (tight : c.cutLoss+((i.val+2:ℕ):ℝ)*cover.loss+c.seedLoss ≤ 1/160)
    (b : «ι») (z : E n) (hz : z ∈ L.obs b)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    S₀.supportedReturnSeed j β basis ((L.chart b).symm z) ≤
      registeredReturnSeedPrice count c i L.amplitude L.δ := by
  classical
  let active := activeIntegerPacketModes L.chart (fun a ↦ (S₀.words a).source)
    (fun a ↦ (S₀.words a).body) b z
  have sub : S₀.supportedReturnModes j β basis ((L.chart b).symm z) ⊆ active := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(S₀.supportedReturnModes_carried j β basis _ ha).1⟩
  have bound : S₀.supportedReturnSeed j β basis ((L.chart b).symm z) ≤
      ∑ a ∈ active, (S₀.words a).seed :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => (S₀.geometry a).seed_pos.le)
  have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  exact (bound.trans (S₀.seedSum j β basis b z hz priorB priorC)).trans
    (registered_return_seed_price count cover.countRate c i L.amplitude L.δ _
      L.positive L.small hv.le many tight)

end MixedStageInput

#print axioms registered_block_budgets
#print axioms registered_mixed_discount
#print axioms registered_grid_loss
#print axioms registeredReturnSeedPrice
#print axioms MixedStageInput.registeredPaidStage_output
#print axioms MixedStageInput.supportedReturnModes
#print axioms MixedStageInput.supportedReturnModes_carried
#print axioms MixedStageInput.supportedReturnSeed
#print axioms MixedStageInput.supportedReturnSeed_le
#print axioms MixedStageInput.registeredPaidStage

end CriticalEmbedding.Convergence

end
