import CriticalEmbedding.Convergence.PhysicalMixedWeightAssembly
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Foundations.Phase1.KernelUniform
import CriticalEmbedding.SignedPencils.P03.FourPointKernelReconstruction
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Full stress-dual inputs of the three nonlinear weight solves. The
price is accumulated over the actual velocity slots, including means.
Coincident sum and difference labels are charged with their original
multiplicities. Both chart Jacobians, the cutoff and the fixed symmetric
quotient reader are applied to the same signed Fourier coefficient. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology InnerProductSpace
namespace CriticalEmbedding.Convergence
open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets
variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Op" => X →L[ℝ] Y
local notation "Form" => ChartForm X
local notation "Label" => κ →₀ ℤ
local notation "Pos" => {t : ℝ // 0 < t}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private abbrev forcingMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev forcingMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev forcingMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] forcingMapNorm forcingMapSeminorm forcingMapSpace

private abbrev forcingMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev forcingMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := forcingMapNorm A B
  infer_instance

attribute [local instance 2300] forcingMapOpNorm forcingMapTopology

private abbrev forcingDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] forcingDualSeminorm

private abbrev forcingFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev forcingFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] forcingFormNorm forcingFormSeminorm

private abbrev forcingFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] forcingFormSpace

private abbrev forcingStressReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2400] forcingStressReaderNorm

private abbrev forcingGramTargetTopology (n : ℕ) :
    TopologicalSpace ((E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n)) :=
  forcingMapTopology (E n →L[ℝ] E (criticalDim n)) (ChartForm (E n))

attribute [local instance 2400] forcingGramTargetTopology

/-- Smoothness on the buffer and a weighted finite price on its sampling set. -/
structure ForcingJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (ell : Pos) (U Z : Set X) (f : X → V) (C : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f U
  budget : JetBudget N ell U Z f C

namespace ForcingJet
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {N : ℕ} {ell : Pos} {U Z : Set (E n)} {f g : (E n) → V} {C «D» : ℝ}

/-- A fixed stress direction costs its norm at order zero and has vanishing
positive derivatives at every width. -/
theorem const (v : V) : ForcingJet N ell U Z (fun _ : X ↦ v) ‖v‖ := by
  refine ⟨contDiffOn_const,contDiffOn_const,norm_nonneg v,?_⟩
  intro k _ z _
  cases k with
  | zero => simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,le_rfl]
  | succ k =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) v,Pi.zero_apply,norm_zero,mul_zero]
    exact norm_nonneg v

theorem zero : ForcingJet N ell U Z (0 : X → V) 0 := by
  rw [show (0 : X → V) = fun _ : X ↦ (0 : V) by funext x; exact Pi.zero_apply x]
  simpa only [norm_zero] using (ForcingJet.const (N := N) (ell := ell) (U := U) (Z := Z) (0 : V))

theorem increase (h : ForcingJet N ell U Z f C) (bound : C ≤ «D») : ForcingJet N ell U Z f D :=
  ⟨h.smooth,h.budget.le bound⟩

theorem congr (openU : IsOpen U) (inside : Z ⊆ U) (h : ForcingJet N ell U Z f C)
    (same : EqOn g f U) : ForcingJet N ell U Z g C := by
  refine ⟨h.smooth.congr same,h.budget.1.congr same,h.budget.2.1,?_⟩
  intro k hk z hz
  rw [((same.eventuallyEq_of_mem (openU.mem_nhds (inside hz))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact h.budget.2.2 k hk z hz

theorem add (ho : IsOpen U) (hz : Z ⊆ U) (a : ForcingJet N ell U Z f C)
    (b : ForcingJet N ell U Z g «D») : ForcingJet N ell U Z (f+g) (C+«D») :=
  ⟨a.smooth.add b.smooth,JetBudget.add ho hz a.budget b.budget⟩

theorem scale (ho : IsOpen U) (hz : Z ⊆ U) (r : ℝ) (a : ForcingJet N ell U Z f C) :
    ForcingJet N ell U Z (r • f) (|r| *C) :=
  ⟨a.smooth.const_smul r,JetBudget.const_smul ho hz r a.budget⟩

theorem neg (ho : IsOpen U) (hz : Z ⊆ U) (a : ForcingJet N ell U Z f C) :
    ForcingJet N ell U Z (-f) C := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using scale ho hz (-1) a

theorem sub (ho : IsOpen U) (hz : Z ⊆ U) (a : ForcingJet N ell U Z f C)
    (b : ForcingJet N ell U Z g «D») : ForcingJet N ell U Z (f-g) (C+«D») := by
  simpa only [sub_eq_add_neg] using add ho hz a (neg ho hz b)

theorem sum {I : Type*} (ho : IsOpen U) (hz : Z ⊆ U) (s : Finset I) (F : I → X → V)
    (p : I → ℝ) (paid : ∀ i ∈ s, ForcingJet N ell U Z (F i) (p i)) :
    ForcingJet N ell U Z (fun x ↦ ∑ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,norm_zero] using
      (ForcingJet.const (N := N) (ell := ell) (U := U) (Z := Z) (0 : V))
  | insert a s off ih =>
    simp only [Finset.sum_insert off]
    exact add ho hz (paid a (Finset.mem_insert_self _ _)) (ih (fun i hi ↦ paid i (Finset.mem_insert_of_mem hi)))

theorem linear (ho : IsOpen U) (hz : Z ⊆ U) (L : V →L[ℝ] P) (a : ForcingJet N ell U Z f C) :
    ForcingJet N ell U Z (L ∘ f) (‖L‖*C) := by
  refine ⟨L.contDiff.comp_contDiffOn a.smooth,L.contDiff.comp_contDiffOn a.budget.1,
    mul_nonneg (norm_nonneg _) a.budget.2.1,?_⟩
  intro k hk z h
  have reg : ContDiffAt ℝ k f z := (a.smooth.contDiffAt (ho.mem_nhds (hz h))).of_le (by simp)
  rw [L.iteratedFDeriv_comp_left reg le_rfl]
  calc
    _ ≤ (ell : ℝ)^k*(‖L‖*‖iteratedFDeriv ℝ k f z‖) :=
      mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) (pow_nonneg ell.property.le _)
    _ = ‖L‖*((ell : ℝ)^k*‖iteratedFDeriv ℝ k f z‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (a.budget.2.2 k hk z h) (norm_nonneg _)

/-- Read both slots of the same tensor jet. The scalar price keeps the
original observing width and the norms of the two actual test vectors. -/
theorem bilinear_component {T : X → Form} (ho : IsOpen U) (hz : Z ⊆ U)
    (h : ForcingJet N ell U Z T C) (v w : X) :
    ForcingJet N ell U Z (fun y ↦ T y v w) (C*(‖v‖*‖w‖)) := by
  have regular : ContDiffOn ℝ ∞ (fun y ↦ T y v w) U :=
    (h.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  refine ⟨regular,regular.of_le (by simp),
    mul_nonneg h.budget.2.1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)),?_⟩
  intro k hk z hit
  have reg : ContDiffAt ℝ k T z := (h.smooth.contDiffAt (ho.mem_nhds (hz hit))).of_le (by simp)
  have coefficient := bilinear_coefficient_jet_norm_le reg v w
  calc
    _ ≤ (ell:ℝ)^k*(‖iteratedFDeriv ℝ k T z‖*‖v‖*‖w‖) :=
      mul_le_mul_of_nonneg_left coefficient (pow_nonneg ell.property.le _)
    _ = ((ell:ℝ)^k*‖iteratedFDeriv ℝ k T z‖)*‖v‖*‖w‖ := by ring
    _ ≤ C*‖v‖*‖w‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.budget.2.2 k hk z hit) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

theorem bilinear (ho : IsOpen U) (hz : Z ⊆ U) (L : V →L[ℝ] P →L[ℝ] Q) (one : ‖L‖ ≤ 1)
    {v : X → P} (a : ForcingJet N ell U Z f C) (b : ForcingJet N ell U Z v «D») :
    ForcingJet N ell U Z (fun x ↦ L (f x) (v x)) ((2:ℝ)^N*C*«D») :=
  ⟨(L.contDiff.comp_contDiffOn a.smooth).clm_apply b.smooth,JetBudget.bilinear ho hz L one a.budget b.budget⟩

theorem product (ho : IsOpen U) (hz : Z ⊆ U) {s : X → ℝ} (a : ForcingJet N ell U Z s «D»)
    (b : ForcingJet N ell U Z f C) :
    ForcingJet N ell U Z (fun x ↦ s x • f x) ((2:ℝ)^N*«D»*C) := by
  let L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  have one : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖r • v‖ ≤ 1*‖r‖*‖v‖
    simp only [norm_smul,one_mul,le_rfl]
  exact bilinear ho hz L one a b

end ForcingJet

#print axioms ForcingJet.bilinear_component

private def forcingGramReader {n : ℕ} :
    (E n →L[ℝ] E (criticalDim n)) →L[ℝ] (E n →L[ℝ] E (criticalDim n)) →L[ℝ] ChartForm (E n) :=
  (LinearMap.mk₂ ℝ (fun (A B : E n →L[ℝ] E (criticalDim n)) ↦
    (innerSL ℝ (E := E (criticalDim n))).bilinearComp A B)
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_left])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_left])
    (by intro A B «D»; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,inner_add_right])
    (by intro r A B; ext u v; simp [ContinuousLinearMap.bilinearComp_apply,real_inner_smul_right])).toContinuousBilinearMap

private theorem forcingGramReader_apply (A B : Op) (u v : X) :
    forcingGramReader A B u v = inner ℝ (A u) (B v) := rfl

private theorem forcingGramReader_norm :
    @Norm.norm _ (forcingMapOpNorm Op (Op →L[ℝ] Form)) (forcingGramReader (n := n)) ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖inner ℝ (A u) (B v)‖ ≤ 1*‖A‖*‖B‖*‖u‖*‖v‖
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (A.le_opNorm _) (B.le_opNorm _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Each of the two real quadratures has the indicated price. The
mean is the actual none-slot. A spatially absent slot has zero price
on a patch on which its entire germ vanishes. -/
def FullVelocityJetTable {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (ob : OpenPartialHomeomorph M X) (N : ℕ) (ell : Pos) (U Z : Set X)
    (cost : Option (Fin W.count) → ℝ) : Prop :=
  ∀ i, ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators T ob y i).1) (cost i) ∧
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators T ob y i).2) (cost i)

/-- The four ordered products contributing to an individual signed
coefficient have the same bound. A half factor from the trigonometric
product cancels the two contractions at each selected resonance. -/
def forcingResonancePrice {I : Type*} [Fintype I] (N : ℕ) (k : I → Label)
    (p q : I → ℝ) (m : Label) : ℝ :=
  ∑ i, ∑ j, ((if k i-k j = m then (2:ℝ)^N*p i*q j else 0) +
    (if k i+k j = m then (2:ℝ)^N*p i*q j else 0))

def integerGramSourcePrice {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (N : ℕ) (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (m : Label) : ℝ :=
  forcingResonancePrice N (jointVelocityLabels ka kb) (Sum.elim a (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 0) b) m

private theorem halfResonance {N : ℕ} {ell : Pos} {U Z : Set X} (ho : IsOpen U) (hz : Z ⊆ U)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {C : ℝ}
    (test : Prop) [Decidable test] (raw : ForcingJet N ell U Z f (C+C)) :
    ForcingJet N ell U Z (fun y ↦ if test then (1/2:ℝ) • f y else 0) (if test then C else 0) := by
  by_cases h : test
  · simp only [if_pos h]
    have result := ForcingJet.scale ho hz (1/2) raw
    have fee : |(1/2:ℝ)| *(C+C) = C := by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring
    rw [fee] at result
    exact result
  · simp only [if_neg h]
    exact ForcingJet.zero

/-- Produce one original Fourier coefficient in the full bilinear norm.
A pair contributes only at its actual sum or difference. The two input
slot lists retain their physical multiplicities. -/
theorem integerGramBinary_jet {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (ob : OpenPartialHomeomorph M X)
    (N : ℕ) (ell : Pos) (U Z : Set X) (ho : IsOpen U) (hz : Z ⊆ U)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ)
    (left : FullVelocityJetTable pa ob N ell U Z a) (right : FullVelocityJetTable pb ob N ell U Z b) (m : Label) :
    let H := fun y ↦ integerGramBinary ka kb ob y m
    let cost := integerGramSourcePrice ka kb N a b m
    ForcingJet N ell U Z (fun y ↦ (H y).1) cost ∧ ForcingJet N ell U Z (fun y ↦ (H y).2) cost := by
  classical
  intro H cost
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let label := jointVelocityLabels ka kb
  let l : I → ℝ := Sum.elim a (fun _ ↦ 0)
  let r : I → ℝ := Sum.elim (fun _ ↦ 0) b
  let L (i : I) (x : X) : Op × Op := Sum.elim (fullIntegerVelocityOperators pa ob x) (fun _ ↦ 0) i
  let R (j : I) (x : X) : Op × Op := Sum.elim (fun _ ↦ 0) (fullIntegerVelocityOperators pb ob x) j
  have lr (i : I) : ForcingJet N ell U Z (fun x ↦ (L i x).1) (l i) ∧
      ForcingJet N ell U Z (fun x ↦ (L i x).2) (l i) := by
    cases i with
    | inl t => exact left t
    | inr _ => exact ⟨ForcingJet.zero,ForcingJet.zero⟩
  have rr (j : I) : ForcingJet N ell U Z (fun x ↦ (R j x).1) (r j) ∧
      ForcingJet N ell U Z (fun x ↦ (R j x).2) (r j) := by
    cases j with
    | inl _ => exact ⟨ForcingJet.zero,ForcingJet.zero⟩
    | inr t => exact right t
  let times (f g : X → Op) : X → Form := fun y : X ↦ forcingGramReader (f y) (g y)
  let xR (i j : I) := times (fun y ↦ (L i y).1) (fun y ↦ (R j y).1)
  let yI (i j : I) := times (fun y ↦ (L i y).2) (fun y ↦ (R j y).2)
  let yR (i j : I) := times (fun y ↦ (L i y).2) (fun y ↦ (R j y).1)
  let xI (i j : I) := times (fun y ↦ (L i y).1) (fun y ↦ (R j y).2)
  let fee (i j : I) := (2:ℝ)^N*l i*r j
  let sumFee (i j : I) := (if label i-label j = m then fee i j else 0)+(if label i+label j = m then fee i j else 0)
  let half (p : Prop) [Decidable p] (f : X → Form) : X → Form := fun y : X ↦ if p then (1/2:ℝ) • f y else 0
  let cosRow (i j : I) := half (label i-label j=m) (xR i j+yI i j)+half (label i+label j=m) (xR i j-yI i j)
  let sinRow (i j : I) := half (label i-label j=m) (yR i j-xI i j)+half (label i+label j=m) (yR i j+xI i j)
  have rows (i j : I) : ForcingJet N ell U Z (cosRow i j) (sumFee i j) ∧
      ForcingJet N ell U Z (sinRow i j) (sumFee i j) := by
    have ac := ForcingJet.bilinear ho hz forcingGramReader forcingGramReader_norm (lr i).1 (rr j).1
    have bd := ForcingJet.bilinear ho hz forcingGramReader forcingGramReader_norm (lr i).2 (rr j).2
    have bc := ForcingJet.bilinear ho hz forcingGramReader forcingGramReader_norm (lr i).2 (rr j).1
    have ad := ForcingJet.bilinear ho hz forcingGramReader forcingGramReader_norm (lr i).1 (rr j).2
    exact ⟨ForcingJet.add ho hz (halfResonance ho hz _ (ForcingJet.add ho hz ac bd))
      (halfResonance ho hz _ (ForcingJet.sub ho hz ac bd)),
      ForcingJet.add ho hz (halfResonance ho hz _ (ForcingJet.sub ho hz bc ad))
      (halfResonance ho hz _ (ForcingJet.add ho hz bc ad))⟩
  have collect (F : I → I → X → Form) (h : ∀ i j, ForcingJet N ell U Z (F i j) (sumFee i j)) :
      ForcingJet N ell U Z (fun y ↦ ∑ i, ∑ j, F i j y) cost :=
    ForcingJet.sum ho hz Finset.univ _ _ (fun i _ ↦ ForcingJet.sum ho hz Finset.univ _ _ (fun j _ ↦ h i j))
  let gram (A B : Op) : Form := (innerSL ℝ (E := Y)).bilinearComp A B
  have gram_eq (A B : Op) : gram A B = forcingGramReader A B := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change inner ℝ (A u) (B v) = _
    exact (forcingGramReader_apply A B u v).symm
  constructor
  · apply ForcingJet.congr ho hz (collect cosRow (fun i j ↦ (rows i j).1))
    intro x _
    ext u v
    simp only [H,integerGramBinary,Prod.fst_sum,ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ((if label i - label j = m then
      (1/2 : ℝ) • (gram (L i x).1 (R j x).1 + gram (L i x).2 (R j x).2) else 0) +
      (if label i + label j = m then
      (1/2 : ℝ) • (gram (L i x).1 (R j x).1 - gram (L i x).2 (R j x).2) else 0)) u v = cosRow i j x u v
    by_cases hd : label i - label j = m <;> by_cases hs : label i + label j = m <;>
      simp only [cosRow,half,xR,yI,times,Pi.add_apply,Pi.sub_apply,gram_eq,hd,hs,if_true,if_false]
  · apply ForcingJet.congr ho hz (collect sinRow (fun i j ↦ (rows i j).2))
    intro x _
    ext u v
    simp only [H,integerGramBinary,Prod.snd_sum,ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change ((if label i - label j = m then
      (1/2 : ℝ) • (gram (L i x).2 (R j x).1 - gram (L i x).1 (R j x).2) else 0) +
      (if label i + label j = m then
      (1/2 : ℝ) • (gram (L i x).2 (R j x).1 + gram (L i x).1 (R j x).2) else 0)) u v = sinRow i j x u v
    by_cases hd : label i - label j = m <;> by_cases hs : label i + label j = m <;>
      simp only [sinRow,half,yR,xI,times,Pi.add_apply,Pi.sub_apply,gram_eq,hd,hs,if_true,if_false]

/-- Price the actual lower weights selected by the quartic expansion:
one ordered Gram at weight two, both orderings at weight three and
both orderings plus the second self-Gram at weight four. -/
def quarticSourcePrice {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (N : ℕ) (a : Option (Fin A.count) → ℝ)
    (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ) (m : Label) : Fin 3 → ℝ
  | 0 => integerGramSourcePrice ka ka N a a m
  | 1 => integerGramSourcePrice ka kb N a b m + integerGramSourcePrice kb ka N b a m
  | 2 => integerGramSourcePrice ka kc N a c m + integerGramSourcePrice kc ka N c a m + integerGramSourcePrice kb kb N b b m

theorem quarticIntegerBinary_jet {A B C : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (kc : LiftedWeightCarriers pc Label) (ob : OpenPartialHomeomorph M X)
    (N : ℕ) (ell : Pos) (U Z : Set X) (ho : IsOpen U) (hz : Z ⊆ U)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (m : Label) (stage : Fin 3) (first : FullVelocityJetTable pa ob N ell U Z a)
    (second : 1 ≤ stage.val → FullVelocityJetTable pb ob N ell U Z b)
    (third : 2 ≤ stage.val → FullVelocityJetTable pc ob N ell U Z c) :
    let H := fun y ↦ quarticIntegerBinary ka kb kc ob y m stage
    let p := quarticSourcePrice ka kb kc N a b c m stage
    ForcingJet N ell U Z (fun y ↦ (H y).1) p ∧ ForcingJet N ell U Z (fun y ↦ (H y).2) p := by
  fin_cases stage
  · have aa := integerGramBinary_jet ka ka ob N ell U Z ho hz a a first first m
    exact ⟨ForcingJet.neg ho hz aa.1,ForcingJet.neg ho hz aa.2⟩
  · have ab := integerGramBinary_jet ka kb ob N ell U Z ho hz a b first (second (by decide)) m
    have ba := integerGramBinary_jet kb ka ob N ell U Z ho hz b a (second (by decide)) first m
    exact ⟨ForcingJet.neg ho hz (ForcingJet.add ho hz ab.1 ba.1),
      ForcingJet.neg ho hz (ForcingJet.add ho hz ab.2 ba.2)⟩
  · have ac := integerGramBinary_jet ka kc ob N ell U Z ho hz a c first (third (by decide)) m
    have ca := integerGramBinary_jet kc ka ob N ell U Z ho hz c a (third (by decide)) first m
    have bb := integerGramBinary_jet kb kb ob N ell U Z ho hz b b (second (by decide)) (second (by decide)) m
    exact ⟨ForcingJet.neg ho hz (ForcingJet.add ho hz (ForcingJet.add ho hz ac.1 ca.1) bb.1),
      ForcingJet.neg ho hz (ForcingJet.add ho hz (ForcingJet.add ho hz ac.2 ca.2) bb.2)⟩

/-- A single cap for the exact two-Jacobian transport price across all
required orders. Its sum is independent of the selected forcing label. -/
def forcingTransitionPrice (T : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), packetTransportPrice T k

private theorem packetTransportPrice_nonneg {T : ℝ} (h : 0 ≤ T) (k : ℕ) : 0 ≤ packetTransportPrice T k := by
  unfold packetTransportPrice
  positivity

theorem ForcingJet.pullback {N : ℕ} {ell : Pos} {U O Z : Set X} {G : X → Form} {C : ℝ}
    (openU : IsOpen U) (openO : IsOpen O) (inside : Z ⊆ O) (R : X → X) (reg : ContDiffOn ℝ ∞ R O)
    (maps : MapsTo R O U) (one : (ell:ℝ) ≤ 1) (T : ℝ) (hT : 0 ≤ T)
    (transition : ∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k)
    (h : ForcingJet N ell U (R '' Z) G C) :
    ForcingJet N ell O Z (fun y ↦ (G (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y))
      (forcingTransitionPrice T N*C) := by
  let H := fun y ↦ (G (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y)
  have regH : ContDiffOn ℝ ∞ H O := chartForm_pullback_contDiffOn (h.smooth.comp reg maps)
    (reg.fderiv_of_isOpen openO (by simp))
  have cap0 : 0 ≤ forcingTransitionPrice T N := Finset.sum_nonneg fun i _ ↦ packetTransportPrice_nonneg hT i
  refine ⟨regH,regH.of_le (by simp),mul_nonneg cap0 h.budget.2.1,?_⟩
  intro k hk z hz
  have rz : R z ∈ R '' Z := ⟨z,hz,rfl⟩
  apply weighted_bilinear_jet_norm_le ((regH.contDiffAt (openO.mem_nhds (inside hz))).of_le (by simp))
    ell.property (mul_nonneg cap0 h.budget.2.1)
  intro a b
  have lower (p : ℕ) (hp : p ≤ k) (u v : X) :
      (ell:ℝ)^p*‖iteratedFDeriv ℝ p (fun y ↦ G y u v) (R z)‖ ≤ C*‖u‖*‖v‖ := by
    have regG : ContDiffAt ℝ p G (R z) :=
      (h.smooth.contDiffAt (openU.mem_nhds (maps (inside hz)))).of_le (by simp)
    have slots := bilinear_coefficient_jet_norm_le regG u v
    calc
      _ ≤ (ell:ℝ)^p*(‖iteratedFDeriv ℝ p G (R z)‖*‖u‖*‖v‖) :=
        mul_le_mul_of_nonneg_left slots (pow_nonneg ell.property.le _)
      _ = ((ell:ℝ)^p*‖iteratedFDeriv ℝ p G (R z)‖)*‖u‖*‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h.budget.2.2 p (hp.trans hk) (R z) rz) (norm_nonneg _)) (norm_nonneg _)
  have observed := packetTransport_chart_jet openU openO R reg maps G h.smooth z (inside hz) k ell T C
    ell.property one hT h.budget.2.1 (fun p hp hp' ↦ transition z hz p hp (by omega)) lower a b
  have cmp : packetTransportPrice T k ≤ forcingTransitionPrice T N :=
    Finset.single_le_sum (f := packetTransportPrice T) (fun i _ ↦ packetTransportPrice_nonneg hT i)
      (Finset.mem_range.mpr (by omega))
  exact observed.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmp h.budget.2.1)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))

section Source
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Materialize the full Fourier source of the actual mixed inverse.
Its body is controlled by the spatial mask. The chart transition may
change between the observing chart and the cell assigned to this word. -/
theorem quarticFoldedSourceRows_input
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (e ob : OpenPartialHomeomorph M X) (m : Label) (stage : Fin 3) (mask : X → ℝ)
    (N : ℕ) (ell : Pos) (one : (ell:ℝ) ≤ 1) (U Ω Z K : Set X)
    (openU : IsOpen U) (openΩ : IsOpen Ω) (inside : Z ⊆ Ω)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (T P : ℝ) (positive : 0 ≤ T) (cutoff : ForcingJet N ell Ω Z mask P)
    (off : ∀ y ∈ Ω, y ∉ K → mask y = 0) :
    let R := (ob : M → X) ∘ (e.symm : X → M)
    let Q := quarticSourcePrice ka kb kc N a b c
    let seed := (2:ℝ)^N*P*(@Norm.norm _ (forcingStressReaderNorm (E n) S) (integerFeedbackStressRead j)*
      (forcingTransitionPrice T N*(Q m stage+Q (-m) stage)))
    ContDiffOn ℝ ∞ R Ω → MapsTo R Ω U →
    (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k) →
    FullVelocityJetTable pa ob N ell U (R '' Z) a →
    (1 ≤ stage.val → FullVelocityJetTable pb ob N ell U (R '' Z) b) →
    (2 ≤ stage.val → FullVelocityJetTable pc ob N ell U (R '' Z) c) →
    IntegerReturnInput Ω Z K ell N seed (quarticFoldedSourceRows j ka kb kc e ob m stage mask) := by
  intro R Q seed reg maps transition first second third
  have obs : R '' Z ⊆ U := by rintro _ ⟨z,hz,rfl⟩; exact maps (inside hz)
  have pos := quarticIntegerBinary_jet ka kb kc ob N ell U (R '' Z) openU obs a b c m stage first second third
  have neg := quarticIntegerBinary_jet ka kb kc ob N ell U (R '' Z) openU obs a b c (-m) stage first second third
  let L := integerFeedbackStressRead j
  let pay := fun (G : X → Form) («D» : ℝ) (priced : ForcingJet N ell U (R '' Z) G «D») ↦
    ForcingJet.product openΩ inside cutoff (ForcingJet.linear openΩ inside L
      (ForcingJet.pullback openU openΩ inside R reg maps one T positive transition priced))
  have left := pay _ _ (ForcingJet.add openU obs pos.1 neg.1)
  have right := pay _ _ (ForcingJet.sub openU obs neg.2 pos.2)
  let rows := quarticFoldedSourceRows j ka kb kc e ob m stage mask
  have re : ForcingJet N ell Ω Z rows.1 seed := by
    simpa only [rows,quarticFoldedSourceRows,seed,Q,L,R,Function.comp_apply,Pi.add_apply] using left
  have im : ForcingJet N ell Ω Z rows.2 seed := by
    simpa only [rows,quarticFoldedSourceRows,seed,Q,L,R,Function.comp_apply,Pi.sub_apply,
      add_comm (quarticSourcePrice ka kb kc N a b c (-m) stage)
      (quarticSourcePrice ka kb kc N a b c m stage)] using right
  refine ⟨re.smooth,im.smooth,?_,fun p hp z hz ↦ ⟨re.budget.2.2 p hp z hz,im.budget.2.2 p hp z hz⟩⟩
  intro y hy outside
  simp only [quarticFoldedSourceRows,off y hy outside,zero_smul,and_self]

end Source

section LowerVelocity

/-- The normalized spatial covector of the actual word. Wavelength
ratios and multiplicities are kept in every phase derivative. -/
def forcingWordFrequency (m : Label) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (w : ℝ) (z : X) : StrongDual ℝ X :=
  ∑ l ∈ m.support, ((m l : ℝ)*(w/«λ₀» l)) • fderiv ℝ (φ l) z

theorem ForcingJet.derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {ell : Pos} {U Z : Set X} (openU : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ f U) {«D» : ℝ} (positive : 0 ≤ «D»)
    (jets : ∀ k ≤ N, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) f z‖ ≤ «D») :
    ForcingJet N ell U Z (fderiv ℝ f) D := by
  have reg := smooth.fderiv_of_isOpen openU (m := ∞) (by simp)
  refine ⟨reg,reg.of_le (by simp),positive,?_⟩
  intro k hk z hz
  rw [norm_iteratedFDeriv_fderiv]
  exact jets k hk z hz

theorem forcingWordFrequency_jet (m : Label) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (w : ℝ)
    (N : ℕ) (ell : Pos) (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U)
    (p : κ → ℝ) (raw : ∀ l ∈ m.support, ForcingJet N ell U Z (fderiv ℝ (φ l)) (p l)) :
    ForcingJet N ell U Z (forcingWordFrequency m φ «λ₀» w)
      (∑ l ∈ m.support, |(m l : ℝ)*(w/«λ₀» l)| *p l) := by
  exact ForcingJet.sum openU inside m.support
    (fun l ↦ ((m l : ℝ)*(w/«λ₀» l)) • fderiv ℝ (φ l)) _ (fun l hl ↦ ForcingJet.scale openU inside _ (raw l hl))

private theorem forcingWord_log_derivative (m : Label) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (w : ℝ)
    (hw : 0 < w) (fast : ∀ l ∈ m.support, w ≤ «λ₀» l) (y : X)
    (reg : ∀ l ∈ m.support, ContDiffAt ℝ ∞ (φ l) y) :
    let a := materialIntegerPhase m φ «λ₀»
    DifferentiableAt ℝ a y ∧ ∀ u, (a y)⁻¹*fderiv ℝ a y u =
      Complex.I*((forcingWordFrequency m φ «λ₀» w y u:ℝ):ℂ)/(w:ℂ) := by
  intro a
  let angle := fun z ↦ ∑ l ∈ m.support, (m l : ℝ)*φ l z/«λ₀» l
  have same : a = fun z ↦ Complex.exp (Complex.I*(angle z:ℂ)) :=
    Correction.IntegerCarriers.integer_carrier_product_eq_exp m φ «λ₀»
  have ca : ContDiffAt ℝ ∞ angle y := by
    apply ContDiffAt.sum
    intro l hl
    simp only [div_eq_mul_inv]
    exact (contDiffAt_const.mul (reg l hl)).mul contDiffAt_const
  have da := ca.differentiableAt (by simp)
  have comp : DifferentiableAt ℝ (fun z ↦ (angle z:ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y da
  refine ⟨by rw [same]; exact ((differentiableAt_const Complex.I).mul comp).cexp,?_⟩
  intro u
  have cov := (Correction.IntegerCarriers.normalized_carrier_fderiv_and_jet_bound m φ «λ₀» hw fast 0 y
    (fun l hl ↦ (reg l hl).of_le (by simp))).1
  have read := congrArg (fun L : X →L[ℝ] ℂ ↦ L u) cov
  change (-Complex.I*(w:ℂ)*(Complex.exp (Complex.I*(angle y:ℂ)))⁻¹)*
      (fderiv ℝ (fun z ↦ Complex.exp (Complex.I*(angle z:ℂ))) y u) =
      ((forcingWordFrequency m φ «λ₀» w y u:ℝ):ℂ) at read
  have original : (-Complex.I*(w:ℂ)*(a y)⁻¹)*fderiv ℝ a y u =
      ((forcingWordFrequency m φ «λ₀» w y u:ℝ):ℂ) := by rw [same]; exact read
  apply (eq_div_iff (by exact_mod_cast hw.ne' : (w:ℂ) ≠ 0)).2
  calc
    _ = (Complex.I*(-Complex.I))*((w:ℂ)*(a y)⁻¹*fderiv ℝ a y u) := by
      rw [mul_neg,Complex.I_mul_I,neg_neg,one_mul]; ring
    _ = Complex.I*((-Complex.I*(w:ℂ)*(a y)⁻¹)*fderiv ℝ a y u) := by ring
    _ = _ := by rw [original]

private theorem forcingEnvelope_derivative (P Q : X → Y) (c : Fin (criticalDim n)) (z : X)
    (regP : DifferentiableAt ℝ P z) (regQ : DifferentiableAt ℝ Q z) :
    DifferentiableAt ℝ (integerComplexEnvelope P Q c) z ∧ ∀ u,
      fderiv ℝ (integerComplexEnvelope P Q c) z u =
        (fderiv ℝ P z u c:ℂ)+Complex.I*(fderiv ℝ Q z u c:ℂ) := by
  let coord := Complex.ofRealCLM.comp (EuclideanSpace.proj c : Y →L[ℝ] ℝ)
  have p := coord.hasFDerivAt.comp z regP.hasFDerivAt
  have q := coord.hasFDerivAt.comp z regQ.hasFDerivAt
  have h := p.add (q.const_mul Complex.I)
  exact ⟨h.differentiableAt,fun u ↦ congrArg (fun L : X →L[ℝ] ℂ ↦ L u) h.fderiv⟩

private theorem forcingRankOne_norm :
    @Norm.norm _ (forcingMapOpNorm (StrongDual ℝ X) (Y →L[ℝ] Op))
      (ContinuousLinearMap.smulRightL ℝ X Y) ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖A u • b‖ ≤ 1*‖A‖*‖b‖*‖u‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg b)).trans_eq (by ring)

/-- Original slow material for one placed word. The two amplitude prices
are for its envelope divided by its own wavelength. The derivative
prices come from the next spatial derivative of that actual envelope. -/
structure ForcingEnvelopePrices (N : ℕ) (ell : Pos) (U Z : Set X) (w : ℝ)
    (P Q : X → Y) (amplitude derivative : ℝ) : Prop where
  smoothReal : ContDiffOn ℝ ∞ P U
  smoothImag : ContDiffOn ℝ ∞ Q U
  amplitudeReal : ForcingJet N ell U Z (w⁻¹ • P) amplitude
  amplitudeImag : ForcingJet N ell U Z (w⁻¹ • Q) amplitude
  derivative_nonneg : 0 ≤ derivative
  derivativeReal : ∀ k ≤ N, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) P z‖ ≤ derivative
  derivativeImag : ∀ k ≤ N, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) Q z‖ ≤ derivative

private theorem forcingVelocity_of_chart_germ {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (y u : X) (hy : y ∈ ob.target) (c : Fin (criticalDim n)) (C : X → ℂ)
    (imagChart : DifferentiableAt ℝ (W.imagField i ∘ (ob.symm : X → M)) y)
    (hc : DifferentiableAt ℝ C y) (ha : DifferentiableAt ℝ (T.phase i) y) (nonzero : T.phase i y ≠ 0)
    (placed : (fun z ↦ (W.realField i (ob.symm z) c:ℂ)+Complex.I*(W.imagField i (ob.symm z) c:ℂ))
      =ᶠ[𝓝 y] fun z ↦ T.phase i z*C z) :
    weightFourierVelocity W T.phase ob (some i) y u c =
      fderiv ℝ C y u+((T.phase i y)⁻¹*fderiv ℝ (T.phase i) y u)*C y := by
  have mdImag : MDifferentiableAt IM 𝓘(ℝ,Y) (W.imagField i) (ob.symm y) := by
    have repr : MDifferentiableAt IM 𝓘(ℝ,Y) (W.imagField i ∘ (ob.symm : X → M)) y :=
      imagChart.mdifferentiableAt
    have chart := (contMDiffAt_of_mem_maximalAtlas hob (ob.map_target hy)).mdifferentiableAt (by simp)
    apply (repr.comp_of_eq (ob.symm y) chart (ob.right_inv hy)).congr_of_eventuallyEq
    filter_upwards [ob.open_source.mem_nhds (ob.map_target hy)] with x hx
    change W.imagField i x = W.imagField i (ob.symm (ob x))
    rw [ob.left_inv hx]
  have realChart : DifferentiableAt ℝ (W.realField i ∘ (ob.symm : X → M)) y :=
    (((W.realSmooth i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hob)).contDiffOn.contDiffAt
      (ob.open_target.mem_nhds hy)).differentiableAt (by simp)
  let eval : Y →L[ℝ] ℝ := EuclideanSpace.proj c
  have re := eval.hasFDerivAt.comp y realChart.hasFDerivAt
  have im := eval.hasFDerivAt.comp y imagChart.hasFDerivAt
  have read := full_carrier_velocity_of_placement u ha hc re.differentiableAt im.differentiableAt nonzero placed
  rw [re.fderiv,im.fderiv] at read
  have native : weightFourierVelocity W T.phase ob (some i) y u =
      demodulatedVelocity (T.phase i y) (fderiv ℝ (W.realField i ∘ (ob.symm : X → M)) y u)
        (fderiv ℝ (W.imagField i ∘ (ob.symm : X → M)) y u) := by
    rw [fderiv_chart_repr_apply (W.realField i) ob hob hy ((W.realSmooth i).contMDiffAt.mdifferentiableAt (by simp)),
      fderiv_chart_repr_apply (W.imagField i) ob hob hy mdImag] <;> rfl
  rw [native]
  exact read

/-- Derive both full velocity operators from the two physical position
germs. The amplitude is multiplied by the normalized phase covector
before it is charged. There is no derivative of the fast exponential
in the resulting price. -/
theorem fullIntegerVelocityOperators_of_envelope_germ
    {W : QuarticWeight n M} (T : WeightCarrierTable W) (ob : OpenPartialHomeomorph M X)
    (hob : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (m : Label) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (w : ℝ) (hw : 0 < w)
    (same : T.phase i = materialIntegerPhase m φ «λ₀») (fast : ∀ l ∈ m.support, w ≤ «λ₀» l)
    (N : ℕ) (ell : Pos) (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U) (target : U ⊆ ob.target)
    (P Q : X → Y) (p : κ → ℝ) (A «D» : ℝ) (env : ForcingEnvelopePrices N ell U Z w P Q A «D»)
    (phaseSmooth : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) U)
    (phasePaid : ∀ l ∈ m.support, ForcingJet N ell U Z (fderiv ℝ (φ l)) (p l))
    (placed : ∀ y ∈ U, ∀ c : Fin (criticalDim n),
      (fun z ↦ (W.realField i (ob.symm z) c:ℂ)+Complex.I*(W.imagField i (ob.symm z) c:ℂ))
        =ᶠ[𝓝 y] fun z ↦ T.phase i z*integerComplexEnvelope P Q c z) :
    let fee := «D»+(2:ℝ)^N*(∑ l ∈ m.support, |(m l : ℝ)*(w/«λ₀» l)| *p l)*A
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators T ob y (some i)).1) fee ∧
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators T ob y (some i)).2) fee := by
  intro fee
  let ξ := forcingWordFrequency m φ «λ₀» w
  let rank := ContinuousLinearMap.smulRightL ℝ X Y
  have bx := forcingWordFrequency_jet m φ «λ₀» w N ell U Z openU inside p phasePaid
  have dp := ForcingJet.derivative openU env.smoothReal env.derivative_nonneg env.derivativeReal
  have dq := ForcingJet.derivative openU env.smoothImag env.derivative_nonneg env.derivativeImag
  have rq := ForcingJet.bilinear openU inside rank forcingRankOne_norm bx env.amplitudeImag
  have rp := ForcingJet.bilinear openU inside rank forcingRankOne_norm bx env.amplitudeReal
  let realOp := fderiv ℝ P - fun y ↦ rank (ξ y) ((w⁻¹ • Q) y)
  let imagOp := -(fderiv ℝ Q) - fun y ↦ rank (ξ y) ((w⁻¹ • P) y)
  have re : ForcingJet N ell U Z realOp fee := ForcingJet.sub openU inside dp rq
  have im : ForcingJet N ell U Z imagOp fee := ForcingJet.sub openU inside (ForcingJet.neg openU inside dq) rp
  have eqs (y : X) (hy : y ∈ U) :
      fullIntegerVelocityOperators T ob y (some i) = (realOp y,imagOp y) := by
    have logd := forcingWord_log_derivative m φ «λ₀» w hw fast y
      (fun l hl ↦ (phaseSmooth l hl).contDiffAt (openU.mem_nhds hy))
    have dp' := (env.smoothReal.contDiffAt (openU.mem_nhds hy)).differentiableAt (by simp)
    have dq' := (env.smoothImag.contDiffAt (openU.mem_nhds hy)).differentiableAt (by simp)
    have nonzero : materialIntegerPhase m φ «λ₀» y ≠ 0 := fun zero ↦ by
      have unit := materialIntegerPhase_unit m φ «λ₀» y
      rw [zero,norm_zero] at unit
      exact zero_ne_one unit
    have phaseAt : DifferentiableAt ℝ (T.phase i) y := by rw [same]; exact logd.1
    have imagChart : DifferentiableAt ℝ (W.imagField i ∘ (ob.symm : X → M)) y := by
      have represented : DifferentiableAt ℝ
          (fun z ↦ (T.phase i z).re • Q z + (T.phase i z).im • P z) y :=
        ((Complex.reCLM.differentiableAt.comp y phaseAt).smul dq').add
          ((Complex.imCLM.differentiableAt.comp y phaseAt).smul dp')
      apply represented.congr_of_eventuallyEq
      filter_upwards [openU.mem_nhds hy] with z hz
      ext c
      change W.imagField i (ob.symm z) c = (T.phase i z).re * Q z c + (T.phase i z).im * P z c
      simpa [integerComplexEnvelope,Complex.mul_im,Complex.mul_re] using
        congrArg Complex.im (placed z hz c).eq_of_nhds
    have read (u : X) (c : Fin (criticalDim n)) :
        weightFourierVelocity W T.phase ob (some i) y u c =
        ((fderiv ℝ P y u c:ℂ)+Complex.I*(fderiv ℝ Q y u c:ℂ))+
        (Complex.I*(ξ y u:ℂ)/(w:ℂ))*integerComplexEnvelope P Q c y := by
      have dc := forcingEnvelope_derivative P Q c y dp' dq'
      have deriv := forcingVelocity_of_chart_germ T ob hob i y u (target hy) c
        (integerComplexEnvelope P Q c) imagChart dc.1 phaseAt (by rw [same]; exact nonzero) (placed y hy c)
      rw [deriv,dc.2 u,same,logd.2 u]
    apply Prod.ext <;> ext u c
    · have base := congrArg (fun t : Y × Y ↦ t.1 c) (fullIntegerVelocityOperators_apply T ob y u (some i))
      apply base.trans
      change (weightFourierVelocity W T.phase ob (some i) y u c).re = _
      rw [read]
      simp [integerComplexEnvelope,realOp,rank,div_eq_mul_inv,Complex.mul_re,Complex.mul_im] <;>
        field_simp [hw.ne'] <;> ring
    · have base := congrArg (fun t : Y × Y ↦ t.2 c) (fullIntegerVelocityOperators_apply T ob y u (some i))
      apply base.trans
      change -(weightFourierVelocity W T.phase ob (some i) y u c).im = _
      rw [read]
      simp [integerComplexEnvelope,imagOp,rank,div_eq_mul_inv,Complex.mul_re,Complex.mul_im] <;>
        field_simp [hw.ne'] <;> ring
  exact ⟨ForcingJet.congr openU inside re (fun y hy ↦ congrArg Prod.fst (eqs y hy)),
    ForcingJet.congr openU inside im (fun y hy ↦ congrArg Prod.snd (eqs y hy))⟩

/-- The placed-envelope velocity estimate with the original smooth-field interface. -/
theorem fullIntegerVelocityOperators_of_envelope
    {W : QuarticWeight n M} (T : WeightCarrierTable W) (ob : OpenPartialHomeomorph M X)
    (hob : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count) (hI : ContMDiff IM 𝓘(ℝ,Y) ∞ (W.imagField i))
    (m : Label) (φ : κ → X → ℝ) («λ₀» : κ → ℝ) (w : ℝ) (hw : 0 < w)
    (same : T.phase i = materialIntegerPhase m φ «λ₀») (fast : ∀ l ∈ m.support, w ≤ «λ₀» l)
    (N : ℕ) (ell : Pos) (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U) (target : U ⊆ ob.target)
    (P Q : X → Y) (p : κ → ℝ) (A «D» : ℝ) (env : ForcingEnvelopePrices N ell U Z w P Q A «D»)
    (phaseSmooth : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) U)
    (phasePaid : ∀ l ∈ m.support, ForcingJet N ell U Z (fderiv ℝ (φ l)) (p l))
    (placed : ∀ y ∈ U, ∀ c : Fin (criticalDim n),
      (fun z ↦ (W.realField i (ob.symm z) c:ℂ)+Complex.I*(W.imagField i (ob.symm z) c:ℂ))
        =ᶠ[𝓝 y] fun z ↦ T.phase i z*integerComplexEnvelope P Q c z) :
    let fee := «D»+(2:ℝ)^N*(∑ l ∈ m.support, |(m l : ℝ)*(w/«λ₀» l)| *p l)*A
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators T ob y (some i)).1) fee ∧
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators T ob y (some i)).2) fee :=
  fullIntegerVelocityOperators_of_envelope_germ T ob hob i m φ «λ₀» w hw same fast N ell U Z
    openU inside target P Q p A «D» env phaseSmooth phasePaid placed

namespace FreshTransverse

/-- At each actual carrier the two transverse velocities are just the
two derivatives of the slow fields, with the second sign reversed by the
Fourier convention. This requires neither a price for the position divided
by wavelength nor a uniform price for its fast derivative. -/
theorem velocity_germ {W : QuarticWeight n M}
    (T : WeightCarrierTable W) (ob : OpenPartialHomeomorph M X)
    (hob : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (m : κ →₀ ℤ) (φ : κ → X → ℝ) (wave : κ → ℝ) (w : ℝ) (hw : 0 < w)
    (same : T.phase i = materialIntegerPhase m φ wave) (fast : ∀ l ∈ m.support, w ≤ wave l)
    (y : X) (hy : y ∈ ob.target) (reg : ∀ l ∈ m.support, ContDiffAt ℝ ∞ (φ l) y)
    (P Q : X → Y) (hp : DifferentiableAt ℝ P y) (hq : DifferentiableAt ℝ Q y)
    (placed : ∀ c : Fin (criticalDim n),
      (fun z ↦ (W.realField i (ob.symm z) c:ℂ)+Complex.I*(W.imagField i (ob.symm z) c:ℂ))
        =ᶠ[𝓝 y] fun z ↦ T.phase i z*integerComplexEnvelope P Q c z)
    (u : X) (tangent : forcingWordFrequency m φ wave w y u = 0) :
    realVelocityCoefficients T ob y u (some i) =
      (fderiv ℝ P y u,-fderiv ℝ Q y u) := by
  have logd := forcingWord_log_derivative m φ wave w hw fast y reg
  have phaseAt : DifferentiableAt ℝ (T.phase i) y := by rw [same]; exact logd.1
  have nonzero : T.phase i y ≠ 0 := by
    rw [same]
    intro h
    have unit := materialIntegerPhase_unit m φ wave y
    rw [h,norm_zero] at unit
    exact zero_ne_one unit
  have imagChart : DifferentiableAt ℝ (W.imagField i ∘ (ob.symm : X → M)) y := by
    have represented : DifferentiableAt ℝ
        (fun z ↦ (T.phase i z).re • Q z + (T.phase i z).im • P z) y :=
      ((Complex.reCLM.differentiableAt.comp y phaseAt).smul hq).add
        ((Complex.imCLM.differentiableAt.comp y phaseAt).smul hp)
    apply represented.congr_of_eventuallyEq
    have allC : ∀ᶠ z in 𝓝 y, ∀ c : Fin (criticalDim n),
        (W.realField i (ob.symm z) c:ℂ)+Complex.I*(W.imagField i (ob.symm z) c:ℂ) =
          T.phase i z*integerComplexEnvelope P Q c z :=
      eventually_all.mpr placed
    filter_upwards [allC] with z hz
    ext c
    change W.imagField i (ob.symm z) c = (T.phase i z).re * Q z c + (T.phase i z).im * P z c
    simpa [integerComplexEnvelope,Complex.mul_im,Complex.mul_re] using congrArg Complex.im (hz c)
  have read (c : Fin (criticalDim n)) :
      weightFourierVelocity W T.phase ob (some i) y u c =
      ((fderiv ℝ P y u c:ℂ)+Complex.I*(fderiv ℝ Q y u c:ℂ)) := by
    have dc := forcingEnvelope_derivative P Q c y hp hq
    have deriv := forcingVelocity_of_chart_germ T ob hob i y u hy c (integerComplexEnvelope P Q c)
      imagChart dc.1 phaseAt nonzero (placed c)
    rw [deriv,dc.2 u,same,logd.2 u,tangent,Complex.ofReal_zero,mul_zero,zero_div,zero_mul,add_zero]
  apply Prod.ext <;> ext c
  · change (weightFourierVelocity W T.phase ob (some i) y u c).re = _
    rw [read]
    simp
  · change -(weightFourierVelocity W T.phase ob (some i) y u c).im = -(fderiv ℝ Q y u c)
    rw [read]
    simp

/-- Either sign of a true second harmonic has the same transverse
directions as its single letter, with the original physical wavelength. -/
theorem signed_kernel (l : κ) (m : κ →₀ ℤ)
    (dbl : m = Finsupp.single l 2 ∨ m = -Finsupp.single l 2)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (w : ℝ) (y u : X)
    (perp : forcingWordFrequency m φ wave w y u = 0) :
    forcingWordFrequency (Finsupp.single l 1) φ wave w y u = 0 := by
  have single (k : ℤ) (hk : k ≠ 0) :
      forcingWordFrequency (Finsupp.single l k) φ wave w y u =
      (k:ℝ)*((w/wave l)*fderiv ℝ (φ l) y u) := by
    have support : (Finsupp.single l k).support = {l} := by
      ext t
      rw [Finsupp.mem_support_iff,Finsupp.single_apply]
      by_cases e : l = t
      · simp [e,hk]
      · simp [e,Ne.symm e]
    simp [forcingWordFrequency,support,mul_assoc]
  have nonzero : ∃ k : ℤ, k ≠ 0 ∧ m = Finsupp.single l k := by
    rcases dbl with h|h
    · exact ⟨2,by norm_num,h⟩
    refine ⟨-2,by norm_num,?_⟩
    rw [h]
    ext t
    rw [Finsupp.neg_apply,Finsupp.single_apply,Finsupp.single_apply]
    split <;> norm_num
  obtain ⟨k,hk,hm⟩ := nonzero
  rw [hm,single k hk] at perp
  rw [single 1 one_ne_zero,Int.cast_one,one_mul]
  exact (mul_eq_zero.mp perp).resolve_left (by exact_mod_cast hk)


/-- For a moving frame tangent to the actual signed doubled row the
price is the slow derivative price times the frame price. The latter
may depend on the full chart; the former contains no w⁻¹. -/
theorem doubled_velocity_jet {W : QuarticWeight n M}
    (T : WeightCarrierTable W) (ob : OpenPartialHomeomorph M X)
    (hob : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (l : κ) (m : κ →₀ ℤ)
    (dbl : m = Finsupp.single l 2 ∨ m = -Finsupp.single l 2)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (w : ℝ) (hw : 0 < w)
    (same : T.phase i = materialIntegerPhase (Finsupp.single l 1) φ wave)
    (fast : w ≤ wave l) {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (chart : Ω ⊆ ob.target) (reg : ContDiffOn ℝ ∞ (φ l) Ω)
    (P Q : X → Y) (hp : ContDiffOn ℝ ∞ P Ω) (hq : ContDiffOn ℝ ∞ Q Ω)
    (placed : ∀ y ∈ Ω, ∀ c : Fin (criticalDim n),
      (fun z ↦ (W.realField i (ob.symm z) c:ℂ)+Complex.I*(W.imagField i (ob.symm z) c:ℂ))
        =ᶠ[𝓝 y] fun z ↦ T.phase i z*integerComplexEnvelope P Q c z)
    {N : ℕ} {ell : {r : ℝ // 0 < r}} {a d : ℝ}
    (rp : ForcingJet N ell Ω Z (fderiv ℝ P) d)
    (rq : ForcingJet N ell Ω Z (fderiv ℝ Q) d)
    (V : X → X) (paid : ForcingJet N ell Ω Z V a)
    (perp : ∀ z ∈ Ω, forcingWordFrequency m φ wave w z (V z) = 0) :
    let raw := fun z ↦ realVelocityCoefficients T ob z (V z) (some i)
    ForcingJet N ell Ω Z (fun z ↦ (raw z).1) (2^N*d*a) ∧
    ForcingJet N ell Ω Z (fun z ↦ (raw z).2) (2^N*d*a) := by
  intro raw
  have read (y : X) (hy : y ∈ Ω) : raw y =
      (fderiv ℝ P y (V y), -fderiv ℝ Q y (V y)) := by
    have oneLetter (k : κ) (hk : k ∈ (Finsupp.single l (1 : ℤ)).support) : k = l := by
      rw [Finsupp.mem_support_iff,Finsupp.single_apply] at hk
      by_contra bad
      simp [bad, Ne.symm bad] at hk
    refine velocity_germ T ob hob i (Finsupp.single l 1) φ wave w hw same ?_
      y (chart hy) ?_ P Q ((hp.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
      ((hq.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)) (placed y hy) (V y)
      (signed_kernel l m dbl φ wave w y (V y) (perp y hy))
    · intro k hk; rw [oneLetter k hk]; exact fast
    · intro k hk; rw [oneLetter k hk]; exact reg.contDiffAt (op.mem_nhds hy)
  let pair := ContinuousLinearMap.id ℝ (X →L[ℝ] Y)
  have p := ForcingJet.bilinear op inside pair ContinuousLinearMap.norm_id_le rp paid
  have q := ForcingJet.bilinear op inside pair ContinuousLinearMap.norm_id_le rq paid
  exact ⟨ForcingJet.congr op inside p (fun y hy ↦ congrArg Prod.fst (read y hy)),
    ForcingJet.congr op inside (ForcingJet.neg op inside q) (fun y hy ↦ congrArg Prod.snd (read y hy))⟩

#print axioms velocity_germ
#print axioms signed_kernel
#print axioms doubled_velocity_jet
end FreshTransverse

end LowerVelocity

/-- Convert exactly the N+1 slow envelope rows returned by the physical
mixed solver to its two velocity source prices. In the first price the
divisor is the actual physical wavelength. In the second it is the
slow observation radius. -/
theorem ForcingEnvelopePrices.of_slow_jets {N : ℕ} {ell : Pos} {U Z : Set X}
    (openU : IsOpen U) (inside : Z ⊆ U) {w K : ℝ} (hw : 0 < w)
    {P Q : X → Y} (re : ForcingJet (N+1) ell U Z P K) (im : ForcingJet (N+1) ell U Z Q K) :
    ForcingEnvelopePrices N ell U Z w P Q (w⁻¹*K) ((ell:ℝ)⁻¹*K) := by
  have read (F : X → Y) (h : ForcingJet (N+1) ell U Z F K) :
      ForcingJet N ell U Z (w⁻¹ • F) (w⁻¹*K) ∧
      ∀ k ≤ N, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) F z‖ ≤ (ell:ℝ)⁻¹*K := by
    have lower : ForcingJet N ell U Z F K :=
      ⟨h.smooth,h.smooth.of_le (by simp),h.budget.2.1,fun k hk z hz ↦ h.budget.2.2 k (by omega) z hz⟩
    refine ⟨by simpa only [abs_of_pos (inv_pos.mpr hw)] using ForcingJet.scale openU inside w⁻¹ lower,?_⟩
    intro k hk z hz
    have high := mul_le_mul_of_nonneg_left (h.budget.2.2 (k+1) (by omega) z hz) (inv_nonneg.mpr ell.property.le)
    convert high using 1
    rw [pow_succ]
    field_simp [ell.property.ne'] <;> ring
  have pr := read P re
  have pi := read Q im
  exact ⟨re.smooth,im.smooth,pr.1,pi.1,mul_nonneg (inv_nonneg.mpr ell.property.le) re.budget.2.1,pr.2,pi.2⟩

/-- The true envelope of a combined word is the finite sum of all its
successive envelopes. Its two spatial fees add over feedback applications.
The order used for the derivative price is exactly k+1. -/
theorem ForcingEnvelopePrices.sum {I : Type*} {N : ℕ} {ell : Pos} {U Z : Set X}
    (openU : IsOpen U) (inside : Z ⊆ U) (w : ℝ) (s : Finset I) (P Q : I → X → Y)
    (A «D» : I → ℝ) (raw : ∀ i ∈ s, ForcingEnvelopePrices N ell U Z w (P i) (Q i) (A i) («D» i)) :
    ForcingEnvelopePrices N ell U Z w (∑ i ∈ s, P i) (∑ i ∈ s, Q i) (∑ i ∈ s,A i) (∑ i ∈ s,«D» i) := by
  classical
  have sumOne (F : I → X → Y) (smooth : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) U)
      (amp : ∀ i ∈ s, ForcingJet N ell U Z (w⁻¹ • F i) (A i))
      (der : ∀ i ∈ s, ∀ k ≤ N, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (F i) z‖ ≤ «D» i) :
      ContDiffOn ℝ ∞ (∑ i ∈ s,F i) U ∧
      ForcingJet N ell U Z (w⁻¹ • (∑ i ∈ s,F i)) (∑ i ∈ s,A i) ∧
      ∀ k ≤ N, ∀ z ∈ Z, (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (∑ i ∈ s,F i) z‖ ≤ ∑ i ∈ s,«D» i := by
    have value := ForcingJet.sum openU inside s (fun i ↦ w⁻¹ • F i) A amp
    have sumReg : ContDiffOn ℝ ∞ (fun z ↦ ∑ i ∈ s,F i z) U := ContDiffOn.sum smooth
    have eq : (∑ i ∈ s,F i) = fun x ↦ ∑ i ∈ s,F i x := by funext x; simp only [Finset.sum_apply]
    refine ⟨eq.symm ▸ sumReg,?_,?_⟩
    · apply ForcingJet.congr openU inside value
      intro z _
      simp only [Pi.smul_apply,Finset.sum_apply,Finset.smul_sum]
    · intro k hk z hz
      have atZ (i : I) (hi : i ∈ s) : ContDiffAt ℝ (k+1:ℕ) (F i) z :=
        ((smooth i hi).contDiffAt (openU.mem_nhds (inside hz))).of_le (by simp)
      rw [eq,iteratedFDeriv_fun_sum_apply atZ]
      calc
        _ ≤ (ell:ℝ)^k*(∑ i ∈ s,‖iteratedFDeriv ℝ (k+1) (F i) z‖) :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ell.property.le _)
        _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i hi ↦ der i hi k hk z hz)
  have re := sumOne P (fun i h ↦ (raw i h).smoothReal) (fun i h ↦ (raw i h).amplitudeReal)
    (fun i h ↦ (raw i h).derivativeReal)
  have im := sumOne Q (fun i h ↦ (raw i h).smoothImag) (fun i h ↦ (raw i h).amplitudeImag)
    (fun i h ↦ (raw i h).derivativeImag)
  exact ⟨re.1,im.1,re.2.1,im.2.1,Finset.sum_nonneg (fun i h ↦ (raw i h).derivative_nonneg),re.2.2,im.2.2⟩

namespace PhysicalReturnWordPiece
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} {F : M → (E (criticalDim n))} {e : OpenPartialHomeomorph M (E n)} {m : (κ →₀ ℤ)} {φ : κ → (E n) → ℝ} {«λ₀» : κ → ℝ}

/-- Consume the original source-dependent envelopes of the mixed inverse,
through its last finite feedback. The only spatial inputs are the slower
envelopes and the primary material phases on this very solving chart. -/
theorem full_velocity_jets (p : PhysicalReturnWordPiece S q F e m φ «λ₀») (he : e ∈ maximalAtlas IM ∞ M)
    {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count)
    (realField : W.realField i = p.paid.mode.realField) (imagField : W.imagField i = p.paid.mode.imagField)
    (same : tab.phase i = materialIntegerPhase m φ «λ₀»)
    (positive : 0 < p.geometry.width) (fast : ∀ l ∈ m.support, p.geometry.width ≤ «λ₀» l)
    (N : ℕ) (ell : Pos) (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U) (native : U ⊆ p.domain)
    (phaseCost : κ → ℝ) (phaseSmooth : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) U)
    (phaseJet : ∀ l ∈ m.support, ForcingJet N ell U Z (fderiv ℝ (φ l)) (phaseCost l))
    (amp derivCost : Fin (p.depth+1) → ℝ)
    (raw : ∀ d : Fin (p.depth+1), ForcingEnvelopePrices N ell U Z p.geometry.width
      (p.geometry.envelopes p.firstSource d.val).1 (p.geometry.envelopes p.firstSource d.val).2 (amp d) (derivCost d)) :
    let fee := (∑ d, derivCost d)+(2:ℝ)^N*
      (∑ l ∈ m.support, |(m l : ℝ)*(p.geometry.width/«λ₀» l)| *phaseCost l)*(∑ d, amp d)
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) fee ∧
      ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) fee := by
  let P := fun d : Fin (p.depth+1) ↦ (p.geometry.envelopes p.firstSource d.val).1
  let Q := fun d : Fin (p.depth+1) ↦ (p.geometry.envelopes p.firstSource d.val).2
  have paid := ForcingEnvelopePrices.sum openU inside p.geometry.width Finset.univ P Q amp derivCost (fun d _ ↦ raw d)
  apply fullIntegerVelocityOperators_of_envelope_germ tab e he i
    m φ «λ₀» p.geometry.width positive same fast N ell U Z openU inside (native.trans p.inChart)
    (∑ d, P d) (∑ d,Q d) phaseCost _ _ paid phaseSmooth phaseJet
  intro y hy c
  rw [realField,imagField,same]
  exact p.position_germ y (native hy) c

end PhysicalReturnWordPiece

/-- The nonoscillatory slot is the ordinary derivative of the true mean
position; its sine part vanishes on the chart. -/
theorem fullIntegerVelocityOperators_mean {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (N : ℕ) (ell : Pos)
    (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U) (target : U ⊆ e.target)
    («D» : ℝ) (hD : 0 ≤ «D») (jets : ∀ k ≤ N, ∀ z ∈ Z,
      (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (W.mean ∘ (e.symm : X → M)) z‖ ≤ «D») :
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y none).1) «D» ∧
    ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y none).2) D := by
  have reg : ContDiffOn ℝ ∞ (W.mean ∘ (e.symm : X → M)) U :=
    ((W.meanSmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono target
  have paid := ForcingJet.derivative openU reg hD jets
  have zero := (ForcingJet.zero (V := Op) (N := N) (ell := ell) (U := U) (Z := Z)).increase hD
  have same (y : X) (hy : y ∈ U) : fullIntegerVelocityOperators tab e y none =
      (fderiv ℝ (W.mean ∘ (e.symm : X → M)) y,0) := by
    have imZero : (actualVelocity (I := IM) (0 : M → Y) (e.symm y)).comp (inverseChartTangent e y) = 0 := by
      ext u c
      have eq := fderiv_chart_repr_apply (0 : M → Y) e he (target hy)
        (mdifferentiableAt_const : MDifferentiableAt IM 𝓘(ℝ,Y) (0 : M → Y) (e.symm y)) u
      change fderiv ℝ (fun _ : X ↦ (0:Y)) y u = _ at eq
      rw [fderiv_const_apply] at eq
      exact congrArg (fun v : Y ↦ v c) eq.symm
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro u
      simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
        inv_one,Complex.one_re,Complex.one_im,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        one_smul,zero_smul,neg_zero,sub_zero]
      exact (fderiv_chart_repr_apply W.mean e he (target hy) (W.meanSmooth.contMDiffAt.mdifferentiableAt (by simp)) u).symm
    · apply ContinuousLinearMap.ext
      intro u
      simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
        inv_one,Complex.one_re,Complex.one_im,imZero,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.zero_apply,zero_smul,one_smul,neg_zero,smul_zero,sub_zero]
  exact ⟨ForcingJet.congr openU inside paid (fun y hy ↦ congrArg Prod.fst (same y hy)),
    ForcingJet.congr openU inside zero (fun y hy ↦ congrArg Prod.snd (same y hy))⟩

/-- Install each paid physical slot once, retaining the actual mode count.
A repeated Fourier label can therefore have several different prices. -/
theorem fullVelocityJetTable_of_slots {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (N : ℕ) (ell : Pos) (U Z : Set X) (mean : ℝ) (cost : Fin W.count → ℝ)
    (meanPaid : ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y none).1) mean ∧
      ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y none).2) mean)
    (mode : ∀ i, ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) (cost i) ∧
      ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) (cost i)) :
    FullVelocityJetTable tab e N ell U Z (Option.elim' mean cost) := by
  intro i
  cases i with
  | none => exact meanPaid
  | some i => exact mode i

/-- Every installed quadrature of a zero-mean weight is priced on its
original carrier table. The derivative of its actual mean has zero cost. -/
theorem fullVelocityJetTable_of_zero_mean_modes {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (N : ℕ) (ell : Pos)
    (U Z : Set X) (openU : IsOpen U) (inside : Z ⊆ U) (target : U ⊆ e.target)
    (mean : W.mean = 0) (cost : Fin W.count → ℝ)
    (mode : ∀ i, ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).1) (cost i) ∧
      ForcingJet N ell U Z (fun y ↦ (fullIntegerVelocityOperators tab e y (some i)).2) (cost i)) :
    FullVelocityJetTable tab e N ell U Z (Option.elim' 0 cost) := by
  refine fullVelocityJetTable_of_slots tab e N ell U Z 0 cost ?_ mode
  apply fullIntegerVelocityOperators_mean tab e he N ell U Z openU inside target 0 le_rfl
  intro k _ z _
  rw [mean]
  change (ell:ℝ)^k*‖iteratedFDeriv ℝ (k+1) (fun _ : X ↦ (0:Y)) z‖ ≤ 0
  rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:Y),Pi.zero_apply,norm_zero,mul_zero]

section MixedSource
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
variable {«ι» J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Word" => MixedIntegerWord κ «ι» S V n q
local notation "Rows" => (X → StrongDual ℝ S) × (X → StrongDual ℝ S)

set_option backward.isDefEq.respectTransparency false in
/-- Prepay the unit source at the specified grade. Each subsequent actual
feedback row is normalized on its own open guard, fed to the very physical
mixed-carrier P/Q solver, then restored by homogeneity on that guard.
The two fees are the slow envelope price divided by w and ell respectively. -/
theorem exists_mixedWord_forcingEnvelope_prices
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (g : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V₀) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ Ct Cn : ℝ, 0 ≤ Ct ∧ 0 ≤ Cn ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X),
      e ∈ maximalAtlas IM ∞ M → ∀ (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h : ℝ) (hh : 0 < h), 0 < «D».determinant → h^«D».exponent ≤ 1 →
      «D».Raw j β basis e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ (g+1) →
      ∀ (T : Rows) (s : ℝ), 0 < s →
      let w := h^«D».exponent
      let ell : Pos := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh «D».exponent)⟩
      let geo := «D».geometry j e G μ h
      let pq := integerCarrierEnvelopes j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w T
      let Epacket := |μ| *w*Ct+Cn
      let price := s*(Epacket/«D».determinant)
      IntegerReturnInput «D».domain «D».samples «D».outerBody ell (g+1) s T →
      ForcingEnvelopePrices g ell «D».domain «D».samples w pq.1 pq.2 (w⁻¹*price) ((ell:ℝ)⁻¹*price) := by
  classical
  obtain ⟨shape,_,select⟩ := mixed_integer_carrier_physical_packet_weighted_position_velocity
    («ι» := κ) (F := V) (J := J) (p := criticalDim n) (k := q) j
  obtain ⟨adj,_,_,book⟩ := select β basis g P₀ P₁ R₀ V₀ R_B 1 F₀ E₀ cG G₀
    hP₀ hP₁ hR₀ hV hR zero_le_one hF hE hcG hG₀
  let N := g+1
  let Kj := ‖contractionKernelCovectorOperator j.toLinearMap‖
  let K₀ := 4*Kj*P₀
  let M₀ := 4*Kj*P₁+shape*R₀
  let W := ∑ l, ‖β l‖
  let L := W*(Fintype.card J : ℝ)*adj*V₀
  let b := max L (R_B*(K₀*L+1))
  let tan := (2:ℝ)^N*GlobalEmbedding.Continuation.slowInverseMajorant 1 (b*M₀) N*b*1
  let nor := (2:ℝ)^N*F₀*((2:ℝ)^N*E₀*tan)
  let gram := (2:ℝ)^N*G₀*GlobalEmbedding.Continuation.slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
  let ct := (2:ℝ)^N*gram*tan
  refine ⟨|ct|,|nor|,abs_nonneg _,abs_nonneg _,?_⟩
  intro «D» e he G smoothG μ h hh hΔ w1 raw T s hs w ell geo pq Epacket price input
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have small : w ≤ (ell:ℝ) := by
    change w ≤ Real.sqrt w
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg w,mul_nonneg hw.le (sub_nonneg.mpr w1)]
  let unitT := s⁻¹ • T
  let unitPQ := integerCarrierEnvelopes j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w unitT
  have normalized := input.normalize raw.openDomain raw.sample hs
  have actual := book (ell:ℝ) «D».determinant ell.property hΔ raw.determinant_le_one
    «D».domain «D».samples raw.openDomain raw.sample «D».label «D».phase «D».wavelength w hw small
    raw.fastest raw.mass raw.phaseSmooth raw.phaseValue raw.phaseJet geo.reference μ «D».H «D».B
    unitT.1 unitT.2 «D».frame «D».strength
    (((smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono raw.inChart)
    raw.immersion raw.reserve raw.position raw.positive raw.surj raw.shape raw.rowSmooth raw.rowJet
    normalized.1 normalized.2.1 raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel
    raw.det raw.kernelValue raw.inverseValue
    (fun k hk z hz ↦ ⟨(normalized.2.2.2 k hk z hz).1,(normalized.2.2.2 k hk z hz).2,raw.frameJet k hk z hz⟩)
  have env (P : X → Y) (smooth : ContDiffOn ℝ ∞ P «D».domain)
      (hjet : ∀ k ≤ g+1, ∀ z ∈ «D».samples, (ell:ℝ)^k*‖iteratedFDeriv ℝ k P z‖ ≤ (|μ| *w*ct+nor)/«D».determinant) :
      ForcingJet (g+1) ell «D».domain «D».samples P (Epacket/«D».determinant) := by
    have fee0 : 0 ≤ Epacket := add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hw.le) (abs_nonneg _)) (abs_nonneg _)
    refine ⟨smooth,smooth.of_le (by simp),div_nonneg fee0 hΔ.le,?_⟩
    intro k hk z hz
    exact (hjet k hk z hz).trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (le_abs_self ct) (mul_nonneg (abs_nonneg _) hw.le)) (le_abs_self nor)) hΔ.le)
  have negativeRow (A : StrongDual ℝ S) : (-1 : ℝ) • A = -A := by
    ext x
    change (-1 : ℝ) * A x = -(A x)
    ring
  have core : ForcingJet (g+1) ell «D».domain «D».samples unitPQ.1 (Epacket/«D».determinant) ∧
      ForcingJet (g+1) ell «D».domain «D».samples unitPQ.2 (Epacket/«D».determinant) := by
    constructor
    · apply env
      · simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using actual.1
      · intro k hk z hz
        simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using (actual.2.2.2.2.1 k hk z hz).1
    · apply env
      · simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using actual.2.1
      · intro k hk z hz
        simpa only [unitPQ,integerCarrierEnvelopes,integerCarrierEnvelopeAt,integerReturnCovectors,
          MixedIntegerWord.xi,LinearIsometryEquiv.apply_symm_apply,negativeRow,one_smul] using (actual.2.2.2.2.1 k hk z hz).2.1
  have invert (z : X) (hz : z ∈ «D».domain) : Function.Bijective (geo.mixed z) := by
    apply integerFeedback_bijective_of_reading β basis («D».kernel.fiberEquiv z (raw.inKernel hz)) (geo.mixed z)
    have same : (fun i l ↦ geo.mixed z (β l) («D».kernel.fiberEquiv z (raw.inKernel hz) (basis i)) : Matrix J J ℝ) =
        fun i l ↦ coordinatePencilOperator j («D».xi w z) (ContinuousLinearMap.id ℝ S) (β l) («D».kernel.inclusion z (basis i)) := by
      funext i l
      change mixedStressCovector j («D».xi w z) (β l) («D».kernel.fiberEquiv z (raw.inKernel hz) (basis i) : S) =
        mixedStressCovector j («D».xi w z) (β l) («D».kernel.inclusion z (basis i))
      rw [«D».kernel.inclusion_eq z (raw.inKernel hz) (basis i)]
    have detEq := congrArg (fun A : Matrix J J ℝ ↦ A.det) same
    exact fun zero ↦ (abs_pos.mp (hΔ.trans_le (raw.det z hz))) (detEq.symm.trans zero)
  have restore : s • unitT = T := by
    dsimp only [unitT]; rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have same (z : X) (hz : z ∈ «D».domain) : pq.1 z = s • unitPQ.1 z ∧ pq.2 z = s • unitPQ.2 z := by
    have h := integerCarrierEnvelopes_source_smul j («D».xi w) «D».H «D».B «D».frame «D».strength geo.reference μ w unitT s (invert z hz)
    rw [restore] at h
    exact h
  have re := ForcingJet.scale raw.openDomain raw.sample s core.1
  have im := ForcingJet.scale raw.openDomain raw.sample s core.2
  rw [abs_of_pos hs] at re im
  exact ForcingEnvelopePrices.of_slow_jets raw.openDomain raw.sample hw
    (ForcingJet.congr raw.openDomain raw.sample re (fun z hz ↦ (same z hz).1))
    (ForcingJet.congr raw.openDomain raw.sample im (fun z hz ↦ (same z hz).2))

/-- Restrict only the derivative order in a previously realized word.
The reference, both rows, guard, chart and sampling body remain the
actual ones in the original geometry. -/
theorem MixedIntegerWord.Raw.forcingOrder {«D» : Word} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ V}
    {e : OpenPartialHomeomorph M X} {G : M → Y} {μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ}
    {k N : ℕ} (raw : «D».Raw j β basis e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ N) (hk : k ≤ N) :
    «D».Raw j β basis e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ k :=
  { raw with
    phaseJet := fun i hi h ↦ raw.phaseJet i hi (h.trans hk)
    position := fun i h ↦ raw.position i (h.trans hk)
    rowJet := fun i hi h ↦ raw.rowJet i hi (h.trans hk)
    frameJet := fun i h ↦ raw.frameJet i (h.trans hk)
    input := ⟨raw.input.1,raw.input.2.1,raw.input.2.2.1,fun i h ↦ raw.input.2.2.2 i (h.trans hk)⟩ }

/-- Each feedback at the original base grade m supplies all slow velocity
rows through m+2. The LC recurrence itself supplies the decreasing source
grade and its original geometric gain; the completed word is not asked
to provide its own next forcing estimate. -/
theorem exists_mixedWord_feedback_forcing_envelopes
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ V)
    (m L : ℕ) (P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ : ℝ)
    (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V₀) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ gain Ct Cn : ℝ, 1 ≤ gain ∧ 0 ≤ Ct ∧ 0 ≤ Cn ∧
      ∀ («D» : Word) (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
      ∀ (G : M → Y), ContMDiff IM 𝓘(ℝ,Y) ∞ G → ∀ (μ h : ℝ) (hh : 0 < h),
      0 < «D».determinant → h^«D».exponent ≤ 1 →
      «D».Raw j β basis e G μ h P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ (m+3+L) →
      let w := h^«D».exponent
      let ell : Pos := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh «D».exponent)⟩
      let geo := «D».geometry j e G μ h
      let ep := (|μ| *w*Ct+Cn)/«D».determinant
      ∀ d : Fin (L+1), let p := (gain*(w/((ell:ℝ)*«D».determinant)))^d.val*«D».seed*ep
      ForcingEnvelopePrices (m+2) ell «D».domain «D».samples w
        (geo.envelopes «D».forcing d.val).1 (geo.envelopes «D».forcing d.val).2 (w⁻¹*p) ((ell:ℝ)⁻¹*p) := by
  obtain ⟨gain,hgain,ledger⟩ := exists_integerReturn_geometry_budget («ι» := κ) (k := q) j β basis m L
    P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  obtain ⟨Ct,Cn,ht,hn,buy⟩ := exists_mixedWord_forcingEnvelope_prices (M := M) (κ := κ) («ι» := «ι») (q := q)
    j β basis (m+2) P₀ P₁ R₀ V₀ R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  refine ⟨gain,Ct,Cn,hgain,ht,hn,?_⟩
  intro «D» e he G smoothG μ h hh hΔ w1 raw w ell geo ep d p
  have reg : ContDiffOn ℝ ∞ geo.reference «D».domain :=
    (((smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono raw.inChart)
  have hw : 0 < w := Real.rpow_pos_of_pos hh _
  have small : w ≤ (ell:ℝ) := by
    change w ≤ Real.sqrt w
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg w,mul_nonneg hw.le (sub_nonneg.mpr w1)]
  have source := ledger (ell:ℝ) «D».determinant ell.property hΔ raw.determinant_le_one
    «D».domain «D».samples raw.openDomain raw.sample «D».label «D».phase «D».wavelength w hw small
    raw.fastest raw.mass raw.phaseSmooth raw.phaseValue raw.phaseJet geo.reference μ «D».H «D».B «D».frame
    «D».strength reg raw.immersion raw.reserve raw.position raw.positive raw.surj raw.shape raw.rowSmooth
    raw.rowJet raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel raw.det raw.kernelValue
    raw.inverseValue raw.frameJet «D».outerBody raw.compact.isClosed «D».forcing «D».seed raw.seed_pos raw.input
    d.val (Nat.le_of_lt_succ d.isLt)
  let s := (gain*(w/((ell:ℝ)*«D».determinant)))^d.val*«D».seed
  have hs : 0 < s := mul_pos (pow_pos (mul_pos (zero_lt_one.trans_le hgain)
    (div_pos hw (mul_pos ell.property hΔ))) _) raw.seed_pos
  have incoming : IntegerReturnInput «D».domain «D».samples «D».outerBody ell (m+2+1) s (geo.rows «D».forcing d.val) :=
    ⟨source.1,source.2.1,source.2.2.1,fun k hk ↦ source.2.2.2 k (by omega)⟩
  exact buy «D» e he G smoothG μ h hh hΔ w1 (raw.forcingOrder (by omega))
    (geo.rows «D».forcing d.val) s hs incoming

end MixedSource

/-- Moving a paid row to the sampling width of a different word has
an explicit cost even when the faster primary cancels. Only a decrease
of observation width is automatically free. -/
theorem ForcingJet.change_width {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N k : ℕ} {ell v : Pos} {U Z U' Z' : Set X} {f : X → V} {C : ℝ}
    (h : ForcingJet N ell U Z f C) (grade : k ≤ N) (domain : U' ⊆ U) (sample : Z' ⊆ Z) :
    ForcingJet k v U' Z' f ((max 1 ((v:ℝ)/(ell:ℝ)))^k*C) := by
  let r := max 1 ((v:ℝ)/(ell:ℝ))
  have r1 : 1 ≤ r := le_max_left _ _
  have rat0 := div_nonneg v.property.le ell.property.le
  refine ⟨h.smooth.mono domain,(h.smooth.mono domain).of_le (by simp),
    mul_nonneg (pow_nonneg (zero_le_one.trans r1) _) h.budget.2.1,?_⟩
  intro p hp z hz
  have fac : ((v:ℝ)/(ell:ℝ))^p ≤ r^k := (pow_le_pow_left₀ rat0 (le_max_right _ _) p).trans
    (pow_le_pow_right₀ r1 hp)
  calc
    _ = ((v:ℝ)/(ell:ℝ))^p*((ell:ℝ)^p*‖iteratedFDeriv ℝ p f z‖) := by
      rw [div_pow]; field_simp [ell.property.ne'] <;> ring
    _ ≤ _ := mul_le_mul fac (h.budget.2.2 p (hp.trans grade) z (sample hz))
      (mul_nonneg (pow_nonneg ell.property.le _) (norm_nonneg _)) (pow_nonneg (zero_le_one.trans r1) _)

/-- The grade paid by an earlier mixed weight covers the new source grade.
The exact ratio between the two observation widths is retained per physical
slot in the new ledger. -/
theorem fullVelocityJetTable_earlier_stage {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (m L : ℕ) (i k : Fin 3) (earlier : i < k)
    {ell v : Pos} {U Z O Z' : Set X} {c : Option (Fin W.count) → ℝ}
    (h : FullVelocityJetTable T e (m+(2-i.val)*(L+1)+2) ell U Z c)
    (domain : O ⊆ U) (sample : Z' ⊆ Z) :
    FullVelocityJetTable T e (m+(2-k.val)*(L+1)+3+L) v O Z'
      (fun l ↦ (max 1 ((v:ℝ)/(ell:ℝ)))^(m+(2-k.val)*(L+1)+3+L)*c l) := by
  have order : m+(2-k.val)*(L+1)+3+L ≤ m+(2-i.val)*(L+1)+2 := by
    rcases i with ⟨i,hi⟩
    rcases k with ⟨k,hk⟩
    change i < k at earlier
    have pairs : (i=0 ∧ k=1) ∨ (i=0 ∧ k=2) ∨ (i=1 ∧ k=2) := by omega
    rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
  intro l
  exact ⟨(h l).1.change_width order domain sample,(h l).2.change_width order domain sample⟩

/-- Count resonant physical pairs, retaining a repeated carrier each time
it has a distinct nonzero physical slot. A simultaneous sum and difference
resonance contributes twice, as in the underlying trigonometric formula. -/
def forcingResonanceCount {I : Type*} [Fintype I] (k : I → Label) (p q : I → ℝ) (m : Label) : ℕ :=
  ∑ i, ((Finset.univ.filter (fun j ↦ p i ≠ 0 ∧ q j ≠ 0 ∧ k i-k j = m)).card+
        (Finset.univ.filter (fun j ↦ p i ≠ 0 ∧ q j ≠ 0 ∧ k i+k j = m)).card)

theorem forcingResonancePrice_le_count {I : Type*} [Fintype I] (N : ℕ) (k : I → Label)
    (p q : I → ℝ) (m : Label) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ i, p i ≤ P) (hq : ∀ j, 0 ≤ q j ∧ q j ≤ Q) :
    forcingResonancePrice N k p q m ≤ (forcingResonanceCount k p q m : ℝ)*((2:ℝ)^N*P*Q) := by
  classical
  let fee := (2:ℝ)^N*P*Q
  have one (i j : I) (test : Prop) [Decidable test] :
      (if test then (2:ℝ)^N*p i*q j else 0) ≤
      (if p i ≠ 0 ∧ q j ≠ 0 ∧ test then fee else 0) := by
    by_cases a : p i = 0
    · simp [a]
    by_cases b : q j = 0
    · simp [b]
    by_cases t : test
    · simp only [a,b,t,ne_eq,not_false_eq_true,true_and,if_true]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hp i) (by positivity)) (hq j).2
        (hq j).1 (mul_nonneg (by positivity) hP)
    · simp [t]
  unfold forcingResonancePrice forcingResonanceCount
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_add_distrib,add_mul]
  apply add_le_add
  · apply (Finset.sum_le_sum fun j _ ↦ one i j (k i-k j=m)).trans_eq
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,fee]
  · apply (Finset.sum_le_sum fun j _ ↦ one i j (k i+k j=m)).trans_eq
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,fee]

/-- A genuinely active received pair has a positive seed. Entirely
vanishing pairs can be omitted from the next finite inverse. -/
theorem integerReturnInput_zero_or_positive {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {Ω Z K : Set X} {ell u : ℝ} {N : ℕ}
    {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)} (body : K ⊆ Z)
    (paid : IntegerReturnInput Ω Z K ell N u T) :
    (∀ y ∈ Ω, T.1 y = 0 ∧ T.2 y = 0) ∨ 0 < u := by
  by_cases positive : 0 < u
  · exact Or.inr positive
  left
  intro y hy
  by_cases hit : y ∈ K
  · have lower := paid.2.2.2 0 (Nat.zero_le _) y (body hit)
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero] at lower
    exact ⟨norm_le_zero_iff.mp (lower.1.trans (le_of_not_gt positive)),
      norm_le_zero_iff.mp (lower.2.trans (le_of_not_gt positive))⟩
  · exact paid.2.2.1 y hy hit

/-- Apply the real and imaginary incoming stress rows to the actual test fields
on the solving chart. The original rows already contain their spatial mask. -/
def integerReturnTestedSource {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (Ω : Set X) (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    (p q : X → S) (R I : ℝ →L[ℝ] ℂ) : X → ℂ := by
  classical
  exact Ω.indicator (fun x ↦ R (T.1 x (p x)) + I (T.2 x (q x)))

/-- Pay the physical scalar source read at the oscillator radius. Its zero
extension is smooth, and its support lies in the original closed source body.
The first estimate retains the cost of each derivative order. The second
supplies the common finite-order price for a Schwartz seminorm rectangle. -/
theorem integerReturnInput_tested_source_jets {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (Ω Z K : Set X) (opened : IsOpen Ω) (inside : Z ⊆ Ω) (closed : IsClosed K) (body : K ⊆ Z)
    (ell d : Pos) (N : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) (paid : IntegerReturnInput Ω Z K ell N u T)
    (p q : X → S) (R I : ℝ →L[ℝ] ℂ) (P Q : ℝ)
    (jp : ForcingJet N ell Ω Z p P) (jq : ForcingJet N ell Ω Z q Q) :
    let source := integerReturnTestedSource Ω T p q R I
    let price := ‖R‖*((2:ℝ)^N*u*P) + ‖I‖*((2:ℝ)^N*u*Q)
    ContDiff ℝ ∞ source ∧ tsupport source ⊆ K ∧
      (∀ j ≤ N, ∀ x ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source x‖ ≤
        ((d:ℝ)/(ell:ℝ))^j*price) ∧
      (∀ j ≤ N, ∀ x ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source x‖ ≤
        (max 1 ((d:ℝ)/(ell:ℝ)))^N*price) := by
  classical
  intro source price
  have left : ForcingJet N ell Ω Z T.1 u :=
    ⟨paid.1,paid.1.of_le (by simp),hu,fun j hj x hx ↦ (paid.2.2.2 j hj x hx).1⟩
  have right : ForcingJet N ell Ω Z T.2 u :=
    ⟨paid.2.1,paid.2.1.of_le (by simp),hu,fun j hj x hx ↦ (paid.2.2.2 j hj x hx).2⟩
  let ev : StrongDual ℝ S →L[ℝ] S →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (StrongDual ℝ S)
  have one : ‖ev‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    change ‖t‖ ≤ 1*‖t‖
    rw [one_mul]
  have measured := ForcingJet.add opened inside
    (ForcingJet.linear opened inside R (ForcingJet.bilinear opened inside ev one left jp))
    (ForcingJet.linear opened inside I (ForcingJet.bilinear opened inside ev one right jq))
  have charged : ForcingJet N ell Ω Z source price := by
    apply ForcingJet.congr opened inside measured
    intro x hx
    change Ω.indicator (fun y ↦ R (T.1 y (p y)) + I (T.2 y (q y))) x = _
    exact Set.indicator_of_mem hx _
  have supported : tsupport source ⊆ K := by
    apply closure_minimal _ closed
    intro x nonzero
    by_contra hx
    apply nonzero
    by_cases here : x ∈ Ω
    · obtain ⟨re,im⟩ := paid.2.2.1 x here hx
      simp [source,integerReturnTestedSource,here,re,im]
    · simp [source,integerReturnTestedSource,here]
  have smooth : ContDiff ℝ ∞ source := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases here : x ∈ Ω
    · exact charged.smooth.contDiffAt (opened.mem_nhds here)
    · have exterior : x ∉ tsupport source := fun hx ↦ here (inside (body (supported hx)))
      have zero : ContDiffAt ℝ ∞ (0 : X → ℂ) x := contDiffAt_const
      exact zero.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp exterior)
  refine ⟨smooth,supported,?_,?_⟩
  · intro j hj x hx
    calc
      _ = ((d:ℝ)/(ell:ℝ))^j*((ell:ℝ)^j*‖iteratedFDeriv ℝ j source x‖) := by
        rw [div_pow]
        field_simp [ell.property.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (charged.budget.2.2 j hj x (body (supported hx)))
        (pow_nonneg (div_nonneg d.property.le ell.property.le) _)
  · have moved : ForcingJet N d Ω Z source ((max 1 ((d:ℝ)/(ell:ℝ)))^N*price) :=
      charged.change_width le_rfl Subset.rfl Subset.rfl
    exact fun j hj x hx ↦ moved.budget.2.2 j hj x (body (supported hx))

/-- Evaluate the two purchased dual rows on fixed stress directions before
extending their complex reading by zero. -/
theorem integerReturnInput_fixed_test_jets {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (Ω Z K : Set X) (opened : IsOpen Ω) (inside : Z ⊆ Ω) (closed : IsClosed K) (body : K ⊆ Z)
    (ell d : Pos) (N : ℕ) (seed : ℝ) (positive : 0 ≤ seed)
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) (paid : IntegerReturnInput Ω Z K ell N seed T)
    (u v : S) (R I : ℝ →L[ℝ] ℂ) :
    let source := integerReturnTestedSource Ω T (fun _ ↦ u) (fun _ ↦ v) R I
    let price := ‖R‖*((2:ℝ)^N*seed*‖u‖)+‖I‖*((2:ℝ)^N*seed*‖v‖)
    ContDiff ℝ ∞ source ∧ tsupport source ⊆ K ∧
      (∀ j ≤ N, ∀ x ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source x‖ ≤
        ((d:ℝ)/(ell:ℝ))^j*price) ∧
      (∀ j ≤ N, ∀ x ∈ tsupport source, (d:ℝ)^j*‖iteratedFDeriv ℝ j source x‖ ≤
        (max 1 ((d:ℝ)/(ell:ℝ)))^N*price) :=
  integerReturnInput_tested_source_jets Ω Z K opened inside closed body ell d N seed positive T paid
    (fun _ ↦ u) (fun _ ↦ v) R I ‖u‖ ‖v‖ (ForcingJet.const u) (ForcingJet.const v)

/-- The Schwartz function of the actual affine read of a smooth compact source.
The read is pointwise, including outside the rescaled support. -/
def rescaledSchwartzOfCompactSource (source : X → ℂ) (smooth : ContDiff ℝ ∞ source)
    (compact : HasCompactSupport source) (c : X) (d : Pos) :
    {f : SchwartzMap X ℂ // ∀ y, f y = source (c+(d:ℝ) • y)} := by
  let affine : X ≃ₜ X :=
    (Homeomorph.smulOfNeZero (d:ℝ) d.property.ne').trans (Homeomorph.addLeft c)
  have comp : HasCompactSupport (fun y : X ↦ source (c+(d:ℝ) • y)) :=
    compact.comp_homeomorph affine
  have reg : ContDiff ℝ ∞ (fun y : X ↦ source (c+(d:ℝ) • y)) :=
    smooth.comp (contDiff_const.add (contDiff_id.const_smul (d:ℝ)))
  exact ⟨comp.toSchwartzMap reg,fun _ ↦ rfl⟩

/-- Construct the oscillator source from the two paid physical rows and their
actual compact outer body, with no independent rescaled function to select. -/
def integerReturnInput_rescaledSchwartz {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {Ω Z K : Set X} (opened : IsOpen Ω) (inside : Z ⊆ Ω) (compact : IsCompact K) (body : K ⊆ Z)
    {ell : Pos} {N : ℕ} {u : ℝ} (hu : 0 ≤ u) {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (paid : IntegerReturnInput Ω Z K ell N u T)
    {p q : X → S} (R I : ℝ →L[ℝ] ℂ) {P Q : ℝ}
    (jp : ForcingJet N ell Ω Z p P) (jq : ForcingJet N ell Ω Z q Q) (c : X) (d : Pos) :
    {f : SchwartzMap X ℂ // ∀ y, f y = integerReturnTestedSource Ω T p q R I (c+(d:ℝ) • y)} := by
  let source := integerReturnTestedSource Ω T p q R I
  have receipt := integerReturnInput_tested_source_jets Ω Z K opened inside compact.isClosed body
    ell d N u hu T paid p q R I P Q jp jq
  have supported : HasCompactSupport source :=
    compact.of_isClosed_subset (isClosed_tsupport _) receipt.2.1
  exact rescaledSchwartzOfCompactSource source receipt.1 supported c d

/-- The Schwartz profile of the original real and imaginary rows evaluated
on the two fixed directions, including points outside the physical body. -/
def integerReturnInput_fixed_rescaledSchwartz {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {Ω Z K : Set X} (opened : IsOpen Ω) (inside : Z ⊆ Ω) (compact : IsCompact K) (body : K ⊆ Z)
    {ell : Pos} {N : ℕ} {seed : ℝ} (positive : 0 ≤ seed) {T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)}
    (paid : IntegerReturnInput Ω Z K ell N seed T) (u v : S) (R I : ℝ →L[ℝ] ℂ) (c : X) (d : Pos) :
    {f : SchwartzMap X ℂ // ∀ y, f y =
      integerReturnTestedSource Ω T (fun _ ↦ u) (fun _ ↦ v) R I (c+(d:ℝ) • y)} :=
  integerReturnInput_rescaledSchwartz opened inside compact body positive paid R I
    (ForcingJet.const u) (ForcingJet.const v) c d

/-- The zero coefficient of an ordered Gram on its original left and right slots. -/
private theorem gramMean_slots {A B : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label)
    (ob : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients ka kb ob z u v) =
      ∑ i, ∑ j,
        let L := realVelocityCoefficients pa ob z u i
        let R := realVelocityCoefficients pb ob z v j
        (if ka.slotLabel i = kb.slotLabel j then (inner ℝ L.1 R.1 + inner ℝ L.2 R.2)/2 else 0) +
        (if ka.slotLabel i + kb.slotLabel j = 0 then (inner ℝ L.1 R.1 - inner ℝ L.2 R.2)/2 else 0) := by
  classical
  rw [physicalGramCoefficients_mean]
  simp [Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity] <;>
    congr! 24 <;> first | exact Subsingleton.elim _ _ | rfl

/-- Changing the third mean preserves the real fourth zero coefficient.
The primary mean has zero velocity and every primary mode has a nonzero label. -/
theorem quarticFourth_zero_mean_independent {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (ob : OpenPartialHomeomorph M X) (he : ob ∈ maximalAtlas IM ∞ M) (z : X) (hz : z ∈ ob.target)
    (primaryMean : A.mean = 0) (nonzero : ∀ i, ka.label i ≠ 0)
    (mean : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ mean) :
    let C' : QuarticWeight n M := {C with mean := mean, meanSmooth := smooth}
    let pc' : WeightCarrierTable C' := ⟨pc.phase,pc.unit⟩
    let kc' : LiftedWeightCarriers pc' Label := ⟨kc.label,kc.angle,kc.reads⟩
    (quarticIntegerBinary ka kb kc ob z 0 2).1 = (quarticIntegerBinary ka kb kc' ob z 0 2).1 := by
  classical
  intro C' pc' kc'
  have primaryZero (t : X) : realVelocityCoefficients pa ob z t none = (0,0) := by
    have deriv := fderiv_chart_repr_apply (0 : M → Y) ob he hz
      (mdifferentiableAt_const : MDifferentiableAt IM 𝓘(ℝ,Y) (0 : M → Y) (ob.symm z)) t
    change fderiv ℝ (fun _ : X ↦ (0 : Y)) z t = weightChartVelocity ob (0 : M → Y) z t at deriv
    have vanishes : weightChartVelocity ob (0 : M → Y) z t = 0 := by
      simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply] using deriv.symm
    apply Prod.ext <;> ext k <;>
      simp [realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
        primaryMean,vanishes,demodulatedVelocity]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let gAC := physicalGramCoefficients ka kc ob z u v
  let gCA := physicalGramCoefficients kc ka ob z u v
  let gAC' := physicalGramCoefficients ka kc' ob z u v
  let gCA' := physicalGramCoefficients kc' ka ob z u v
  have fromZero (i : Fin A.count) : (0 : Label) ≠ ka.label i := (nonzero i).symm
  have cross : formalTrigMean gAC = formalTrigMean gAC' ∧ formalTrigMean gCA = formalTrigMean gCA' := by
    dsimp only [gAC,gCA,gAC',gCA']
    constructor <;> rw [gramMean_slots,gramMean_slots] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;> intro j _ <;>
      cases i <;> cases j <;> first | rfl | simp [LiftedWeightCarriers.slotLabel,primaryZero,nonzero,fromZero]
  rw [(quarticIntegerBinary_apply ka kb kc ob z u v 0 2).1,
    (quarticIntegerBinary_apply ka kb kc' ob z u v 0 2).1]
  let gBB := physicalGramCoefficients kb kb ob z u v
  change (-(gAC+gCA+gBB)).1 0 = (-(gAC'+gCA'+gBB)).1 0
  simp only [Prod.fst_neg,Prod.fst_add,Finsupp.neg_apply,Finsupp.add_apply]
  change -(formalTrigMean gAC + formalTrigMean gCA + formalTrigMean gBB) =
    -(formalTrigMean gAC' + formalTrigMean gCA' + formalTrigMean gBB)
  rw [cross.1,cross.2]

/-- The original fourth source with the third velocity priced on the installed modes alone. -/
theorem quarticFourth_zero_mode_jet {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (ob : OpenPartialHomeomorph M X) (he : ob ∈ maximalAtlas IM ∞ M) (N : ℕ) (ell : Pos)
    (U Z : Set X) (ho : IsOpen U) (hz : Z ⊆ U) (inside : U ⊆ ob.target)
    (primaryMean : A.mean = 0) (nonzero : ∀ i, ka.label i ≠ 0)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Fin C.count → ℝ)
    (first : FullVelocityJetTable pa ob N ell U Z a) (second : FullVelocityJetTable pb ob N ell U Z b)
    (modes : ∀ i, ForcingJet N ell U Z (fun z ↦ (fullIntegerVelocityOperators pc ob z (some i)).1) (c i) ∧
      ForcingJet N ell U Z (fun z ↦ (fullIntegerVelocityOperators pc ob z (some i)).2) (c i)) :
    ForcingJet N ell U Z (fun z ↦ (quarticIntegerBinary ka kb kc ob z 0 2).1)
      (quarticSourcePrice ka kb kc N a b (Option.elim' 0 c) 0 2) := by
  let C' : QuarticWeight n M := {C with mean := 0, meanSmooth := contMDiff_const}
  let pc' : WeightCarrierTable C' := ⟨pc.phase,pc.unit⟩
  let kc' : LiftedWeightCarriers pc' Label := ⟨kc.label,kc.angle,kc.reads⟩
  have paid := fullVelocityJetTable_of_zero_mean_modes pc' ob he N ell U Z ho hz inside rfl c
    (fun i ↦ modes i)
  have ac : jointVelocityLabels ka kc' = jointVelocityLabels ka kc := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => cases j <;> rfl
  have ca : jointVelocityLabels kc' ka = jointVelocityLabels kc ka := by
    funext i
    cases i with
    | inl j => cases j <;> rfl
    | inr j => rfl
  have fee : quarticSourcePrice ka kb kc' N a b (Option.elim' 0 c) 0 2 =
      quarticSourcePrice ka kb kc N a b (Option.elim' 0 c) 0 2 := by
    let c₀ : Option (Fin C.count) → ℝ := Option.elim' 0 c
    let priceAC (labels : (Option (Fin A.count) ⊕ Option (Fin C.count)) → Label) :=
      forcingResonancePrice N labels (Sum.elim a (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 0) c₀) 0
    let priceCA (labels : (Option (Fin C.count) ⊕ Option (Fin A.count)) → Label) :=
      forcingResonancePrice N labels (Sum.elim c₀ (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 0) a) 0
    let priceBB := integerGramSourcePrice kb kb N b b 0
    dsimp only [quarticSourcePrice,integerGramSourcePrice]
    have same := congrArg₂ (fun x y : ℝ ↦ x + y + priceBB) (congrArg priceAC ac) (congrArg priceCA ca)
    convert same using 1 <;> rfl'
  rw [← fee]
  apply ForcingJet.congr ho hz
    (quarticIntegerBinary_jet ka kb kc' ob N ell U Z ho hz a b (Option.elim' 0 c) 0 2
      first (fun _ ↦ second) (fun _ ↦ paid)).1
  intro z h
  exact quarticFourth_zero_mean_independent ka kb kc ob he z (inside h) primaryMean nonzero 0 contMDiff_const

#print axioms exists_mixedWord_feedback_forcing_envelopes
#print axioms integerReturnInput_tested_source_jets
#print axioms integerReturnInput_rescaledSchwartz
#print axioms integerReturnInput_fixed_test_jets
#print axioms integerReturnInput_fixed_rescaledSchwartz
#print axioms exists_mixedWord_forcingEnvelope_prices
#print axioms fullVelocityJetTable_earlier_stage
#print axioms forcingResonancePrice_le_count
#print axioms integerGramBinary_jet
#print axioms quarticFoldedSourceRows_input
#print axioms fullIntegerVelocityOperators_of_envelope_germ
#print axioms fullIntegerVelocityOperators_of_envelope
#print axioms PhysicalReturnWordPiece.full_velocity_jets
#print axioms fullVelocityJetTable_of_slots
#print axioms fullVelocityJetTable_of_zero_mean_modes

end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Filter Metric
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence

section MetricValuePrices

open CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- All surjective rows share a projection price fixed by the stress metric. -/
theorem exists_metricKernelProjection_value_price (met : V ≃L[ℝ] StrongDual ℝ V)
    (positive : ∀ v : V, v ≠ 0 → 0 < met v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : V →L[ℝ] W, Surjective B → ‖metricKernelProjection met B‖ ≤ C := by
  obtain ⟨t,ht,bound⟩ := SignedPencils.P03.exists_uniform_inverse_riesz_block_norm_bound (W := W) met positive
  let J : V ≃L[ℝ] StrongDual ℝ V := (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv
  let L : V →L[ℝ] V := J.symm.toContinuousLinearMap.comp met.toContinuousLinearMap
  refine ⟨t*‖L‖,mul_nonneg ht.le (norm_nonneg _),?_⟩
  intro B onto
  let P := metricKernelProjection J B
  let H := P.comp (L.comp P) + (ContinuousLinearMap.id ℝ V - P)
  have factor : metricKernelProjection met B = H.inverse.comp (P.comp L) :=
    (SignedPencils.P03.metricKernelProjection_eq_inverse_riesz_block met positive B onto).2
  have one : ‖P‖ ≤ 1 := by
    have star : P = B.ker.starProjection := metricKernelProjection_eq_starProjection J (fun _ _ ↦ rfl) B onto
    rw [star]
    exact B.ker.starProjection_norm_le
  have innerBound : ‖P.comp L‖ ≤ ‖L‖ := (P.opNorm_comp_le L).trans
    ((mul_le_mul_of_nonneg_right one (norm_nonneg L)).trans_eq (one_mul _))
  rw [factor]
  exact (H.inverse.opNorm_comp_le _).trans
    (mul_le_mul (bound B onto) innerBound (norm_nonneg _) ht.le)

/-- Transfer the norm of any right inverse to the one in the fixed stress
metric. The same metric constant pays for every later choice of row. -/
theorem exists_metricRowRightInverse_transfer_price (met : V ≃L[ℝ] StrongDual ℝ V)
    (positive : ∀ v : V, v ≠ 0 → 0 < met v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : V →L[ℝ] W) (R : W →L[ℝ] V), RightInverse R B →
      ‖metricKernelProjection met B‖ ≤ C ∧
      metricRowRightInverse met B = (ContinuousLinearMap.id ℝ V - metricKernelProjection met B).comp R ∧
      ‖metricRowRightInverse met B‖ ≤ (1+C)*‖R‖ := by
  obtain ⟨C,nonnegative,price⟩ := exists_metricKernelProjection_value_price (W := W) met positive
  refine ⟨C,nonnegative,?_⟩
  intro B R right
  let P := metricKernelProjection met B
  have paid : ‖P‖ ≤ C := price B right.surjective
  have difference (v : V) : (ContinuousLinearMap.id ℝ V - P) v = metricRowRightInverse met B (B v) := by
    change v - (v - met.symm (metricRowTranspose B ((metricRowGram met B).inverse (B v)))) =
      met.symm (metricRowTranspose B ((metricRowGram met B).inverse (B v)))
    exact sub_sub_cancel _ _
  have transfer : metricRowRightInverse met B = (ContinuousLinearMap.id ℝ V - P).comp R := by
    apply ContinuousLinearMap.ext
    intro w
    change metricRowRightInverse met B w = (ContinuousLinearMap.id ℝ V - P) (R w)
    rw [difference,right w]
  have one : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp
  refine ⟨paid,transfer,?_⟩
  rw [transfer]
  exact ((ContinuousLinearMap.id ℝ V - P).opNorm_comp_le R).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add one paid)) (norm_nonneg R))

end MetricValuePrices

section CompactProjection

open CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- With the stress metric fixed, an operator cap and a positive lower bound on
the adjoint buy all derivatives of the kernel projection through the requested
order, before a physical row is chosen. -/
theorem exists_metricKernelProjection_derivative_price (met : V ≃L[ℝ] StrongDual ℝ V)
    (positive : ∀ v : V, v ≠ 0 → 0 < met v v) (B₀ ρ : ℝ) (floor : 0 < ρ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : V →L[ℝ] W, ‖B‖ ≤ B₀ → (∀ w : W, ρ*‖w‖ ≤ ‖B.adjoint w‖) →
      ContDiffAt ℝ ∞ (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B ∧
        ∀ k ≤ N, ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖ ≤ C := by
  classical
  let K : Set (V →L[ℝ] W) := closedBall 0 B₀ ∩ ⋂ w : W, {B : V →L[ℝ] W | ρ*‖w‖ ≤ ‖B.adjoint w‖}
  have compact : IsCompact K := by
    apply (isCompact_closedBall (0 : V →L[ℝ] W) B₀).of_isClosed_subset
    · apply isClosed_closedBall.inter
      apply isClosed_iInter
      intro w
      have read : Continuous (fun B : V →L[ℝ] W ↦ B.adjoint w) :=
        (ContinuousLinearMap.apply ℝ V w).continuous.comp
          (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).continuous
      exact isClosed_le continuous_const read.norm
    · exact fun _ h ↦ h.1
  have onto (B : V →L[ℝ] W) (h : B ∈ K) : Surjective B := by
    have inj : Injective B.adjoint := by
      apply (injective_iff_map_eq_zero B.adjoint).2
      intro w zero
      have small : ρ*‖w‖ ≤ ‖B.adjoint w‖ := Set.mem_iInter.1 h.2 w
      rw [zero,norm_zero] at small
      by_contra ne
      exact (not_lt_of_ge small) (mul_pos floor (norm_pos_iff.mpr ne))
    let T := (B.comp B.adjoint).toLinearMap
    have injective : Injective T := B.self_comp_adjoint_injective_iff.2 inj
    have surjective := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) rfl).1 injective
    intro w
    obtain ⟨z,hz⟩ := surjective w
    exact ⟨B.adjoint z,hz⟩
  have smooth (B : V →L[ℝ] W) (hB : B ∈ K) :
      ContDiffAt ℝ ∞ (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B := by
    have transposed : ContDiffAt ℝ ∞ (metricRowTranspose : (V →L[ℝ] W) → _) B :=
      contDiff_metricRowTranspose.contDiffAt
    have gram : ContDiffAt ℝ ∞ (metricRowGram met : (V →L[ℝ] W) → _) B := by
      change ContDiffAt ℝ ∞ (fun «D» : V →L[ℝ] W ↦ «D».comp
        (met.symm.toContinuousLinearMap.comp (metricRowTranspose «D»))) B
      exact contDiffAt_id.clm_comp (contDiffAt_const.clm_comp transposed)
    have inv : ContDiffAt ℝ ∞ (fun «D» : V →L[ℝ] W ↦ (metricRowGram met «D»).inverse) B :=
      ((metricRowGram_isInvertible met positive B (onto B hB)).contDiffAt_map_inverse (n := ∞)).comp B gram
    change ContDiffAt ℝ ∞ (fun «D» : V →L[ℝ] W ↦ ContinuousLinearMap.id ℝ V -
      met.symm.toContinuousLinearMap.comp ((metricRowTranspose «D»).comp ((metricRowGram met «D»).inverse.comp «D»))) B
    exact contDiffAt_const.sub
      (contDiffAt_const.clm_comp (transposed.clm_comp (inv.clm_comp contDiffAt_id)))
  have bounded (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K,
      ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖ ≤ C := by
    let jet := iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V))
    have regular : ContinuousOn jet K :=
      fun B hB ↦ ((smooth B hB).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    have scalar : ContinuousOn (fun B ↦ ‖jet B‖) K := by
      with_unfolding_all
        exact ContinuousOn.norm (f := jet) (s := K) regular
    obtain ⟨C,bound⟩ := compact.bddAbove_image (f := fun B ↦ ‖jet B‖) scalar
    exact ⟨max 0 C,le_max_left _ _,fun B hB ↦ (bound ⟨B,hB,rfl⟩).trans (le_max_right _ _)⟩
  choose price nonnegative paid using bounded
  refine ⟨∑ k ∈ Finset.range (N+1), price k,Finset.sum_nonneg (fun k _ ↦ nonnegative k),?_⟩
  intro B size lower
  have hB : B ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using size,Set.mem_iInter.2 lower⟩
  exact ⟨smooth B hB,fun k hk ↦ (paid k B hB).trans
    (Finset.single_le_sum (fun l _ ↦ nonnegative l) (Finset.mem_range.mpr (by omega)))⟩

end CompactProjection

section RowNormalization

open scoped InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Normalize the row at one sample by a change of coordinates in its target.
The norm of that change is paid by the supplied right inverse. -/
theorem exists_row_left_normalization (B : V →L[ℝ] W) (R : W →L[ℝ] V)
    (right : B.comp R = ContinuousLinearMap.id ℝ W) :
    ∃ T : W ≃L[ℝ] W, ‖T.toContinuousLinearMap‖ ≤ ‖R‖ ∧
      ‖T.toContinuousLinearMap.comp B‖ ≤ 1 ∧
      ∀ w : W, ‖w‖ ≤ ‖(T.toContinuousLinearMap.comp B).adjoint w‖ := by
  classical
  let K : Submodule ℝ V := B.ker
  have solve (w : W) : B (R w) = w := DFunLike.congr_fun right w
  have onto : Surjective B := fun w ↦ ⟨R w,solve w⟩
  have dim : Module.finrank ℝ Kᗮ = Module.finrank ℝ W := by
    apply Submodule.finrank_add_finrank_orthogonal' (K := K)
    have rankNull := B.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top] at rankNull
    simpa only [K,add_comm] using rankNull
  let J : Kᗮ ≃ₗᵢ[ℝ] W :=
    (stdOrthonormalBasis ℝ Kᗮ).equiv (stdOrthonormalBasis ℝ W) (finCongr dim)
  let P : V →L[ℝ] Kᗮ := (Kᗮ).orthogonalProjectionOnto
  let U := J.toContinuousLinearEquiv.toContinuousLinearMap.comp (P.comp R)
  let H := (Kᗮ).subtypeL.comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have normalized (v : V) : U (B v) = J (P v) := by
    have mem : R (B v) - v ∈ K := by
      change B (R (B v) - v) = 0
      rw [map_sub,solve,sub_self]
    have killed : P (R (B v) - v) = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (K.le_orthogonal_orthogonal mem)
    rw [map_sub] at killed
    exact congrArg J (sub_eq_zero.mp killed)
  have lift (w : W) : U (B (H w)) = w := by
    rw [normalized]
    change J ((Kᗮ).orthogonalProjectionOnto ((J.symm w : Kᗮ) : V)) = w
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,J.apply_symm_apply]
  have ontoU : Surjective U := fun w ↦ ⟨B (H w),lift w⟩
  have oneToOne : Injective U :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := U.toLinearMap) rfl).2 ontoU
  let T := (LinearEquiv.ofBijective U.toLinearMap ⟨oneToOne,ontoU⟩).toContinuousLinearEquiv
  have same : T.toContinuousLinearMap = U := by
    apply ContinuousLinearMap.ext
    intro w
    rfl
  refine ⟨T,?_⟩
  rw [same]
  refine ⟨?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
    intro w
    calc
      ‖U w‖ = ‖P (R w)‖ := J.norm_map _
      _ ≤ ‖R w‖ := (Kᗮ).norm_orthogonalProjectionOnto_apply_le _
      _ ≤ ‖R‖*‖w‖ := R.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖U (B v)‖ ≤ 1*‖v‖
    rw [normalized,J.norm_map,one_mul]
    exact (Kᗮ).norm_orthogonalProjectionOnto_apply_le _
  · have contract : ‖H‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      change ‖J.symm w‖ ≤ 1*‖w‖
      rw [J.symm.norm_map,one_mul]
    have rightU : (U.comp B).comp H = ContinuousLinearMap.id ℝ W := by
      apply ContinuousLinearMap.ext
      exact lift
    have left := congrArg (fun Q : W →L[ℝ] W ↦ Q.adjoint) rightU
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at left
    intro w
    calc
      ‖w‖ = ‖H.adjoint ((U.comp B).adjoint w)‖ :=
        (congrArg norm (DFunLike.congr_fun left w)).symm
      _ ≤ ‖H.adjoint‖*‖(U.comp B).adjoint w‖ := H.adjoint.le_opNorm _
      _ ≤ 1*‖(U.comp B).adjoint w‖ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.adjoint.norm_map H).le.trans contract) (norm_nonneg _)
      _ = _ := one_mul _

end RowNormalization

section NormalizedProjectionPrice

open CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A bound on a right inverse pays all row derivatives of the fixed-metric kernel
projection. At each row a single change of target coordinates is held fixed on
an open neighborhood while differentiating. -/
theorem exists_metricKernelProjection_derivative_price_of_rightInverse
    (met : V ≃L[ℝ] StrongDual ℝ V) (positive : ∀ v : V, v ≠ 0 → 0 < met v v)
    (R_B : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : V →L[ℝ] W) (R : W →L[ℝ] V),
      B.comp R = ContinuousLinearMap.id ℝ W → ‖R‖ ≤ R_B →
      ContDiffAt ℝ ∞ (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B ∧
        ∀ k ≤ N, ‖iteratedFDeriv ℝ k (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V)) B‖ ≤ C := by
  classical
  obtain ⟨A,hA,buy⟩ := exists_metricKernelProjection_derivative_price
    (W := W) met positive 1 1 zero_lt_one N
  let «D» := max 1 R_B
  have one : 1 ≤ D := le_max_left _ _
  have nonnegative : 0 ≤ D := zero_le_one.trans one
  refine ⟨A*«D»^N,mul_nonneg hA (pow_nonneg nonnegative _),?_⟩
  intro B R right paid
  obtain ⟨T,changeCost,normalized,lower⟩ := exists_row_left_normalization B R right
  let g : (V →L[ℝ] W) →L[ℝ] (V →L[ℝ] W) := ContinuousLinearMap.compL ℝ V W W T.toContinuousLinearMap
  have cost : ‖g‖ ≤ D := by
    apply g.opNorm_le_bound nonnegative
    intro S
    exact (T.toContinuousLinearMap.opNorm_comp_le S).trans (mul_le_mul_of_nonneg_right
      (changeCost.trans (paid.trans (le_max_right _ _))) (norm_nonneg _))
  let proj := (metricKernelProjection met : (V →L[ℝ] W) → (V →L[ℝ] V))
  have gB : g B = T.toContinuousLinearMap.comp B := rfl
  have known := buy (g B) normalized (fun w ↦ by
    rw [one_mul,gB]
    exact lower w)
  have inv : (B.comp R).IsInvertible := by
    rw [right]
    exact ⟨ContinuousLinearEquiv.refl ℝ W,rfl⟩
  have around : Continuous (fun S : V →L[ℝ] W ↦ S.comp R) := continuous_id.clm_comp_const R
  have near : ∀ᶠ S : V →L[ℝ] W in 𝓝 B, (S.comp R).IsInvertible :=
    around.continuousAt.preimage_mem_nhds inv.eventually_nhds
  have same : proj =ᶠ[𝓝 B] proj ∘ g := by
    filter_upwards [near] with S hS
    have onto : Surjective S := fun w ↦ ⟨R ((S.comp R).inverse w),hS.self_apply_inverse w⟩
    have onto' : Surjective (g S) := T.surjective.comp onto
    apply ContinuousLinearMap.ext
    intro v
    exact metricKernelProjection_change met met positive positive S (g S) onto onto'
      (ContinuousLinearEquiv.refl ℝ V) T (fun _ _ ↦ rfl) (fun _ ↦ rfl) v
  refine ⟨(known.1.comp B g.contDiff.contDiffAt).congr_of_eventuallyEq same,?_⟩
  intro k hk
  obtain ⟨nbhd,nearby,reg⟩ := known.1.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := _root_.mem_nhds_iff.mp nearby
  have openU := openO.preimage g.continuous
  have pointU : B ∈ g ⁻¹' O := pointO
  have chain := g.iteratedFDerivWithin_comp_right (reg.mono hO) openO.uniqueDiffOn
    openU.uniqueDiffOn pointO (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k openU pointU,
    iteratedFDerivWithin_of_isOpen k openO pointO] at chain
  change ‖iteratedFDeriv ℝ k proj B‖ ≤ A*«D»^N
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds,chain]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k proj (g B)‖*‖g‖^k := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ k proj (g B)).norm_compContinuousLinearMap_le (fun _ : Fin k ↦ g)
    _ ≤ A*«D»^N := mul_le_mul (known.2 k hk)
      ((pow_le_pow_left₀ g.opNorm_nonneg cost k).trans (pow_le_pow_right₀ one hk))
      (pow_nonneg g.opNorm_nonneg k) hA

end NormalizedProjectionPrice

section ProjectionFieldJets
open CriticalEmbedding.Phase1
variable {S : Type*} {n : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}

/-- Sampled outer derivative bounds and the positive weighted derivatives of
the inner field pay for the composition at the same width. -/
theorem ForcingJet.exists_weighted_composition_price {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : V → H)
    (N : ℕ) (A Mrow : ℝ) (hA : 0 ≤ A) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X) (row : X → V),
    IsOpen Ω → Z ⊆ Ω → ContDiffOn ℝ ∞ row Ω → ContDiffOn ℝ ∞ (f ∘ row) Ω →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, (ell : ℝ)^i * ‖iteratedFDeriv ℝ i row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ContDiffAt ℝ ∞ f (row x) ∧ ∀ i ≤ N, ‖iteratedFDeriv ℝ i f (row x)‖ ≤ A) →
    ForcingJet N ell Ω Z (f ∘ row) fee := by
  classical
  let m₀ := max 1 Mrow
  have one : (1 : ℝ) ≤ m₀ := le_max_left _ _
  have nonneg : 0 ≤ m₀ := zero_le_one.trans one
  let price := ∑ k ∈ Finset.range (N+1), (k.factorial : ℝ)*A*m₀^k
  have debit (k : ℕ) : 0 ≤ (k.factorial : ℝ)*A*m₀^k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) (pow_nonneg nonneg _)
  refine ⟨price,Finset.sum_nonneg (fun k _ ↦ debit k),?_⟩
  intro ell Ω Z row opened inside smoothRow smooth inner operator
  refine ⟨smooth,smooth.of_le (by simp),Finset.sum_nonneg (fun k _ ↦ debit k),?_⟩
  intro k hk x hx
  have inDomain := inside hx
  obtain ⟨regular,outer⟩ := operator x hx
  obtain ⟨nbhd,near,reg⟩ := regular.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,hO,openO,pointO⟩ := _root_.mem_nhds_iff.mp near
  have nearU : Ω ∩ row ⁻¹' O ∈ 𝓝 x := inter_mem (opened.mem_nhds inDomain)
    ((smoothRow.continuousOn.continuousAt (opened.mem_nhds inDomain)).preimage_mem_nhds
      (openO.mem_nhds pointO))
  obtain ⟨U,hU,openU,pointU⟩ := _root_.mem_nhds_iff.mp nearU
  have smoothU : ContDiffOn ℝ (k : ℕ∞ω) row U :=
    (smoothRow.mono (fun z hz ↦ (hU hz).1)).of_le (by simp)
  have maps : MapsTo row U O := fun z hz ↦ (hU hz).2
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono hO)
    smoothU (n := k) le_rfl openO.uniqueDiffOn openU.uniqueDiffOn maps pointU
    (C := A) (D := m₀/(ell:ℝ))
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openO pointO]
      exact outer i (hi.trans hk))
    (fun i hi hik ↦ by
      rw [iteratedFDerivWithin_of_isOpen i openU pointU,div_pow]
      apply (le_div_iff₀ (pow_pos ell.property i)).2
      rw [mul_comm]
      have power : m₀ ≤ m₀^i := by simpa only [pow_one] using pow_le_pow_right₀ one hi
      exact (inner i hi (hik.trans hk) x hx).trans ((le_max_right 1 Mrow).trans power))
  rw [iteratedFDerivWithin_of_isOpen k openU pointU] at chain
  calc
    _ ≤ (ell:ℝ)^k*((k.factorial:ℝ)*A*(m₀/(ell:ℝ))^k) :=
      mul_le_mul_of_nonneg_left chain (pow_nonneg ell.property.le _)
    _ = (k.factorial:ℝ)*A*m₀^k := by
      rw [div_pow]
      field_simp [ell.property.ne'] <;> ring
    _ ≤ price := Finset.single_le_sum (fun l _ ↦ debit l) (Finset.mem_range.mpr (by omega))

/-- A smooth, surjective row on the solving domain has a smooth metric
kernel projection there. Positive derivatives of the row and bounded
right inverses at the sampling points pay for the projection's finite jet. -/
theorem exists_metricKernelProjection_field_jet_price {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (R_B Mrow : ℝ) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X) (row : X → S →L[ℝ] W),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (ell : ℝ)^k * ‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ∃ R : W →L[ℝ] S, (row x).comp R = ContinuousLinearMap.id ℝ W ∧ ‖R‖ ≤ R_B) →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection met (row x)) fee := by
  obtain ⟨A,hA,outer⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W := W) met positive R_B N
  obtain ⟨fee,hfee,pay⟩ := ForcingJet.exists_weighted_composition_price (n := n)
    (metricKernelProjection met : (S →L[ℝ] W) → (S →L[ℝ] S)) N A Mrow hA
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z row opened inside onto smooth inner sections
  apply pay ell Ω Z row opened inside smooth
    (contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const smooth (fun _ _ ↦ positive) onto) inner
  intro x hx
  obtain ⟨R,right,paid⟩ := sections x hx
  exact outer (row x) R right paid

section VaryingMetricProjection
local notation "EndS" => (S →L[ℝ] S)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The jets of the Riesz projection and the actual metric control their joint
reconstruction. The lower bound on the metric is needed only on the samples. -/
theorem exists_varying_metricKernelProjection_jet_price [FiniteDimensional ℝ W]
    (Mproj Mmetric c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X)
      (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, ∀ v : S, v ≠ 0 → 0 < met x v v) →
    (∀ x ∈ Ω, Surjective (row x)) → (∀ x ∈ Z, ∀ v : S, c * ‖v‖^2 ≤ met x v v) →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection
      (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (row x)) Mproj →
    ForcingJet N ell Ω Z (fun x ↦ (met x).toContinuousLinearMap) Mmetric →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection (met x) (row x)) fee := by
  classical
  let J₀ := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let lowerMetric : (S →L[ℝ] StrongDual ℝ S) →L[ℝ] EndS :=
    ContinuousLinearMap.compL ℝ S (StrongDual ℝ S) S J₀.symm.toContinuousLinearMap
  let left := ContinuousLinearMap.inl ℝ EndS EndS
  let right := ContinuousLinearMap.inr ℝ EndS EndS
  let ML := @Norm.norm _ (forcingMapOpNorm (S →L[ℝ] StrongDual ℝ S) EndS) lowerMetric * Mmetric
  let Mpair := ‖left‖ * Mproj + ‖right‖ * ML
  let H := fun z : EndS × EndS ↦ z.1.comp (z.2.comp z.1) + (ContinuousLinearMap.id ℝ S - z.1)
  let Fblock := fun z : EndS × EndS ↦ (H z).inverse.comp (z.1.comp z.2)
  obtain ⟨A,hA,outer⟩ := SignedPencils.P03.exists_uniform_inverse_riesz_block_jet_bound
    (V := S) Mproj ML (min c 1)⁻¹ N
  obtain ⟨fee,hfee,pay⟩ := ForcingJet.exists_weighted_composition_price (n := n) Fblock N A Mpair hA.le
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z met row opened inside positive onto coercive projection metric
  let P := fun x ↦ metricKernelProjection J₀ (row x)
  let L := fun x ↦ lowerMetric (met x).toContinuousLinearMap
  let pair := fun x ↦ (P x,L x)
  have lj : ForcingJet N ell Ω Z L ML := by
    dsimp only [L,ML]
    with_unfolding_all
      exact ForcingJet.linear (V := S →L[ℝ] StrongDual ℝ S) (P := EndS)
        (f := fun x ↦ (met x).toContinuousLinearMap) opened inside lowerMetric metric
  have paired : ForcingJet N ell Ω Z pair Mpair := by
    apply ForcingJet.congr opened inside (ForcingJet.add opened inside
      (ForcingJet.linear opened inside left projection) (ForcingJet.linear opened inside right lj))
    intro x _
    change (P x,L x) = (P x,0) + (0,L x)
    simp
  have invertible (x : X) (hx : x ∈ Ω) : (H (pair x)).IsInvertible :=
    (SignedPencils.P03.metricKernelProjection_eq_inverse_riesz_block
      (met x) (positive x hx) (row x) (onto x hx)).1
  have smoothP : ContDiff ℝ ∞ (Prod.fst : EndS × EndS → EndS) := contDiff_fst
  have smoothL : ContDiff ℝ ∞ (Prod.snd : EndS × EndS → EndS) := contDiff_snd
  have smoothH : ContDiff ℝ ∞ H :=
    (smoothP.clm_comp (smoothL.clm_comp smoothP)).add (contDiff_const.sub smoothP)
  have regular (x : X) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ Fblock (pair x) :=
    (((invertible x hx).contDiffAt_map_inverse (n := ∞)).comp (pair x) smoothH.contDiffAt).clm_comp
      (smoothP.clm_comp smoothL).contDiffAt
  apply ForcingJet.congr opened inside (f := Fblock ∘ pair)
  · apply pay ell Ω Z pair opened inside paired.smooth
      (fun x hx ↦ ((regular x hx).comp x (paired.smooth.contDiffAt (opened.mem_nhds hx))).contDiffWithinAt)
      (fun k _ hk ↦ paired.budget.2.2 k hk)
    intro x hx
    refine ⟨regular x (inside hx),?_⟩
    intro k hk
    have pbound : ‖P x‖ ≤ Mproj := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        projection.budget.2.2 0 (Nat.zero_le _) x hx
    have lbound : ‖L x‖ ≤ ML := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using lj.budget.2.2 0 (Nat.zero_le _) x hx
    have inv := invertible x (inside hx)
    apply outer k hk (P x) (L x) (H (pair x)).inverse pbound lbound
      (SignedPencils.P03.inverse_riesz_block_norm_bound_of_coercivity
        (met x) hc (coercive x hx) (row x) (onto x (inside hx)))
    · exact ContinuousLinearMap.ext (fun v ↦ inv.self_apply_inverse v)
    · exact ContinuousLinearMap.ext (fun v ↦ inv.inverse_apply_self v)
  · intro x hx
    exact (SignedPencils.P03.metricKernelProjection_eq_inverse_riesz_block
      (met x) (positive x hx) (row x) (onto x hx)).2

/-- Buy the variable-metric projection price before the row and metric fields
are chosen. The row supplies only positive derivative bounds and sampled
right inverses. The metric supplies its own jet and lower quadratic bound. -/
theorem exists_varying_metricKernelProjection_field_jet_price {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (R_B Mrow Mmetric c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (ell : Pos) (Ω Z : Set X)
      (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, ∀ v : S, v ≠ 0 → 0 < met x v v) →
    (∀ x ∈ Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (ell : ℝ)^k * ‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
    (∀ x ∈ Z, ∃ R : W →L[ℝ] S, (row x).comp R = ContinuousLinearMap.id ℝ W ∧ ‖R‖ ≤ R_B) →
    (∀ x ∈ Z, ∀ v : S, c * ‖v‖^2 ≤ met x v v) →
    ForcingJet N ell Ω Z (fun x ↦ (met x).toContinuousLinearMap) Mmetric →
    ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection (met x) (row x)) fee := by
  let J₀ := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have jpos (v : S) (hv : v ≠ 0) : 0 < J₀ v v := real_inner_self_pos.mpr hv
  obtain ⟨Mproj,_,price⟩ := exists_metricKernelProjection_field_jet_price
    (W := W) (n := n) J₀ jpos R_B Mrow N
  obtain ⟨fee,hfee,pay⟩ := exists_varying_metricKernelProjection_jet_price
    (S := S) (W := W) (n := n) Mproj Mmetric c hc N
  refine ⟨fee,hfee,?_⟩
  intro ell Ω Z met row opened inside positive onto smooth inner sections coercive metric
  exact pay ell Ω Z met row opened inside positive onto coercive
    (price ell Ω Z row opened inside onto smooth inner sections) metric

end VaryingMetricProjection

end ProjectionFieldJets

#print axioms exists_metricKernelProjection_value_price
#print axioms exists_metricRowRightInverse_transfer_price
#print axioms exists_metricKernelProjection_derivative_price
#print axioms exists_row_left_normalization
#print axioms exists_metricKernelProjection_derivative_price_of_rightInverse
#print axioms exists_metricKernelProjection_field_jet_price
#print axioms exists_varying_metricKernelProjection_jet_price
#print axioms exists_varying_metricKernelProjection_field_jet_price

section CompactMetricMenu
open CriticalEmbedding.Phase1
variable {n : ℕ} {H S : Type*} [Fintype H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "MetricOp" => S →L[ℝ] StrongDual ℝ S
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem metricMenu_jet_norm_smul {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (r : ℝ) (T : U [×k]→L[ℝ] V) : ‖r • T‖ = |r| * ‖T‖ := by
  rw [norm_smul,Real.norm_eq_abs]

/-- A finite menu of physical metric fields pays for every later affine
observation. Smoothness uses the entire selected open chart, while the common
coercivity and all derivative bounds use only the original compact samples. -/
theorem exists_compact_metric_menu_pullback_price (N : ℕ) (U K : H → Set X)
    (openU : ∀ h, IsOpen (U h)) (compact : ∀ h, IsCompact (K h)) (body : ∀ h, K h ⊆ U h)
    (met : H → X → S ≃L[ℝ] StrongDual ℝ S)
    (smooth : ∀ h, ContDiffOn ℝ ∞ (fun x ↦ (met h x).toContinuousLinearMap) (U h))
    (positive : ∀ h x, x ∈ U h → ∀ v : S, v ≠ 0 → 0 < met h x v v) :
    ∃ Mmetric : ℝ, 0 ≤ Mmetric ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (h : H) (center : X) (s ell : Pos) (Ω Z : Set X)
        (chosen : X → S ≃L[ℝ] StrongDual ℝ S),
      (ell : ℝ)*(s : ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω →
      MapsTo (fun x ↦ center+(s : ℝ) • x) Ω (U h) →
      MapsTo (fun x ↦ center+(s : ℝ) • x) Z (K h) →
      EqOn (fun x ↦ (chosen x).toContinuousLinearMap)
        (fun x ↦ (met h (center+(s : ℝ) • x)).toContinuousLinearMap) Ω →
      ForcingJet N ell Ω Z (fun x ↦ (chosen x).toContinuousLinearMap) Mmetric ∧
        (∀ x ∈ Ω, ∀ v : S, v ≠ 0 → 0 < chosen x v v) ∧
        (∀ x ∈ Z, ∀ v : S, c*‖v‖^2 ≤ chosen x v v) := by
  classical
  let op := fun (h : H) (x : X) ↦ (met h x).toContinuousLinearMap
  obtain ⟨Mmetric,hM,orderBound⟩ := exists_compact_coefficient_jet_price K compact op
    (fun h x hx ↦ (smooth h).contDiffAt ((openU h).mem_nhds (body h hx))) 0 N
  let models : Set MetricOp := ⋃ h, op h '' K h
  have modelCompact : IsCompact models := isCompact_iUnion (fun h ↦
    (compact h).image_of_continuousOn ((smooth h).continuousOn.mono (body h)))
  let score := fun z : MetricOp × S ↦ z.1 z.2 z.2
  have continuous : Continuous score := (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
  let tests := models ×ˢ Metric.sphere (0 : S) 1
  have testCompact : IsCompact tests := modelCompact.prod (isCompact_sphere _ _)
  have strict (z : MetricOp × S) (hz : z ∈ tests) : 0 < score z := by
    obtain ⟨h,y,hy,equal⟩ := mem_iUnion.mp hz.1
    have unit : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    have nz : z.2 ≠ 0 := by
      intro zero
      exact zero_ne_one (by simpa only [zero,norm_zero] using unit)
    change 0 < z.1 z.2 z.2
    rw [← equal]
    exact positive h y (body h hy) z.2 nz
  obtain ⟨c,hc,unitBound⟩ := testCompact.exists_forall_le' continuous.continuousOn strict
  have floor (T : MetricOp) (hT : T ∈ models) (v : S) : c*‖v‖^2 ≤ T v v := by
    by_cases hv : v = 0
    · simp [hv]
    let u := ‖v‖⁻¹ • v
    have unit : ‖u‖ = 1 := norm_smul_inv_norm hv
    have recover : ‖v‖ • u = v := by
      simp only [u,smul_smul,mul_inv_cancel₀ (norm_pos_iff.mpr hv).ne',one_smul]
    have atUnit : c ≤ T u u := unitBound (T,u)
      ⟨hT,by simpa only [Metric.mem_sphere,dist_zero_right] using unit⟩
    calc
      c*‖v‖^2 ≤ T u u * ‖v‖^2 := mul_le_mul_of_nonneg_right atUnit (sq_nonneg _)
      _ = T (‖v‖ • u) (‖v‖ • u) := by
        simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,pow_two]
        ring
      _ = T v v := by rw [recover]
  refine ⟨Mmetric,hM,c,hc,?_⟩
  intro h center s ell Ω Z chosen scale opened inside maps samples same
  let aff := fun x : X ↦ center+(s : ℝ) • x
  have affine : ContDiff ℝ ∞ aff := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have regular : ContDiffOn ℝ ∞ (op h ∘ aff) Ω := (smooth h).comp affine.contDiffOn maps
  have paid : ForcingJet N ell Ω Z (op h ∘ aff) Mmetric := by
    refine ⟨regular,regular.of_le (by simp),hM,?_⟩
    intro k hk x hx
    have bound : ‖iteratedFDeriv ℝ k (op h) (aff x)‖ ≤ Mmetric :=
      by simpa only [Nat.add_zero] using orderBound h k hk (aff x) (samples hx)
    have scaling := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      (op h) center (inv_ne_zero s.property.ne') k x
    simp only [inv_inv] at scaling
    change (ell : ℝ)^k * ‖iteratedFDeriv ℝ k (fun y ↦ op h (center+(s : ℝ) • y)) x‖ ≤ Mmetric
    rw [scaling,metricMenu_jet_norm_smul (U := X) (V := MetricOp),
      abs_of_nonneg (pow_nonneg s.property.le _),
      ← mul_assoc,← mul_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (mul_nonneg ell.property.le s.property.le) scale)).trans bound
  have read (x : X) (hx : x ∈ Ω) (v : S) : chosen x v v = met h (aff x) v v :=
    congrArg (fun T : MetricOp ↦ T v v) (same hx)
  refine ⟨ForcingJet.congr opened inside paid same,?_,?_⟩
  · intro x hx v hv
    rw [read x hx v]
    exact positive h _ (maps hx) v hv
  · intro x hx v
    rw [read x (inside hx) v]
    exact floor (op h (aff x)) (mem_iUnion.mpr ⟨h,aff x,samples hx,rfl⟩) v

/-- On the selected physical chart the same purchased metric pays for the
varying projection once the actual row jets and right inverses are provided. -/
theorem exists_compact_metric_menu_projection_jet_price {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (R_B Mrow : ℝ) (N : ℕ) (U K : H → Set X)
    (openU : ∀ h, IsOpen (U h)) (compact : ∀ h, IsCompact (K h)) (body : ∀ h, K h ⊆ U h)
    (met : H → X → S ≃L[ℝ] StrongDual ℝ S)
    (smooth : ∀ h, ContDiffOn ℝ ∞ (fun x ↦ (met h x).toContinuousLinearMap) (U h))
    (positive : ∀ h x, x ∈ U h → ∀ v : S, v ≠ 0 → 0 < met h x v v) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (h : H) (center : X) (s ell : Pos) (Ω Z : Set X)
      (chosen : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] W),
      (ell : ℝ)*(s : ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω →
      MapsTo (fun x ↦ center+(s : ℝ) • x) Ω (U h) →
      MapsTo (fun x ↦ center+(s : ℝ) • x) Z (K h) →
      EqOn (fun x ↦ (chosen x).toContinuousLinearMap)
        (fun x ↦ (met h (center+(s : ℝ) • x)).toContinuousLinearMap) Ω →
      (∀ x ∈ Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (ell : ℝ)^k*‖iteratedFDeriv ℝ k row x‖ ≤ Mrow) →
      (∀ x ∈ Z, ∃ R : W →L[ℝ] S, (row x).comp R = ContinuousLinearMap.id ℝ W ∧ ‖R‖ ≤ R_B) →
      ForcingJet N ell Ω Z (fun x ↦ metricKernelProjection (chosen x) (row x)) fee := by
  obtain ⟨Mmetric,_,c,hc,buy⟩ :=
    exists_compact_metric_menu_pullback_price N U K openU compact body met smooth positive
  obtain ⟨fee,hfee,project⟩ :=
    exists_varying_metricKernelProjection_field_jet_price (n := n) (S := S) (W := W) R_B Mrow Mmetric c hc N
  refine ⟨fee,hfee,?_⟩
  intro h center s ell Ω Z chosen row scale opened inside maps samples same onto regular jets sections
  obtain ⟨metric,pos,coercive⟩ := buy h center s ell Ω Z chosen scale opened inside maps samples same
  exact project ell Ω Z chosen row opened inside pos onto regular jets sections coercive metric

end CompactMetricMenu

#print axioms exists_compact_metric_menu_pullback_price
#print axioms exists_compact_metric_menu_projection_jet_price

end CriticalEmbedding.Convergence
end
