import CriticalEmbedding.Feedback.ActualClockPrices
import CriticalEmbedding.Feedback.ActualBilledLattice
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

section RegisteredVisitGram
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

/-- A single spatial derivative costs one whole input width.
Any smaller output width, including half the input width, is free. -/
theorem registered_visit_position_derivative
    {m J : ℕ} {ell w : Pos} {O : Set X} {f : X → Y} {speed : ℝ}
    (op : IsOpen O) (order : m+1 ≤ J) (narrow : (w:ℝ) ≤ ell)
    (pos : ForcingJet J ell O O f ((ell:ℝ)*speed)) :
    ForcingJet m w O O (fderiv ℝ f) speed := by
  have nn : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ ell.property
    rw [mul_zero]
    exact pos.budget.2.1
  apply ForcingJet.derivative op pos.smooth nn
  intro j hj x hx
  apply le_of_mul_le_mul_left _ ell.property
  have small := pow_le_pow_left₀ w.property.le narrow j
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    ell.property.le).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact pos.budget.2.2 (j+1) ((Nat.succ_le_succ hj).trans order) x hx

/-- Retain both ordered products before reading the stress. The
coefficient of the large factor is linear in the velocity difference. -/
theorem registered_visit_clock_difference
    {m : ℕ} {w : Pos} {O : Set X} (op : IsOpen O)
    (A B : X → RegisteredClockPair n) {b r : ℝ}
    (base : RegisteredClockJet m w O A b)
    (tail : RegisteredClockJet m w O (B-A) r) :
    ForcingJet m w O O (fun y => registeredClockForm (B y) (B y) -
      registeredClockForm (A y) (A y)) (2^m*((2*b+r)*r)) := by
  have sum : RegisteredClockJet m w O (A+(B-A)) (b+r) :=
    ⟨ForcingJet.add op Subset.rfl base.1 tail.1,ForcingJet.add op Subset.rfl base.2 tail.2⟩
  rw [show A+(B-A) = B by abel] at sum
  have jet := ForcingJet.add op Subset.rfl
    (registered_clock_form_jet m w O op (B-A) B r (b+r) tail sum)
    (registered_clock_form_jet m w O op A (B-A) b r base tail)
  rw [show (2:ℝ)^m*r*(b+r) + 2^m*b*r = 2^m*((2*b+r)*r) by ring] at jet
  apply ForcingJet.congr op Subset.rfl jet
  intro y _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ)*(inner ℝ ((B y).1 u) ((B y).1 v) + inner ℝ ((B y).2 u) ((B y).2 v)) -
    (1/2:ℝ)*(inner ℝ ((A y).1 u) ((A y).1 v) + inner ℝ ((A y).2 u) ((A y).2 v)) =
    (1/2:ℝ)*(inner ℝ ((B y).1 u - (A y).1 u) ((B y).1 v) +
      inner ℝ ((B y).2 u - (A y).2 u) ((B y).2 v)) +
    (1/2:ℝ)*(inner ℝ ((A y).1 u) ((B y).1 v - (A y).1 v) +
      inner ℝ ((A y).2 u) ((B y).2 v - (A y).2 v))
  rw [inner_sub_left,inner_sub_left,inner_sub_right,inner_sub_right]
  ring

/-- The two unrotated differentials of the real installed fields. -/
def registeredVisitVelocity (ob : OpenPartialHomeomorph M X) (F H : M → Y) :
    X → RegisteredClockPair n :=
  fun z => (fderiv ℝ (F ∘ (ob.symm : X → M)) z, fderiv ℝ (H ∘ (ob.symm : X → M)) z)

private theorem registered_visit_chart_form
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F H : M → Y)
    (sf : ContDiffOn ℝ ∞ (F ∘ (ob.symm : X → M)) ob.target)
    (sh : ContDiffOn ℝ ∞ (H ∘ (ob.symm : X → M)) ob.target)
    (y : X) (hy : y ∈ ob.target) :
    chartTensorField ob (physicalHermitianMeanTensor F H).val y =
      registeredClockForm (registeredVisitVelocity ob F H y) (registeredVisitVelocity ob F H y) := by
  have same (P : M → Y) (sp : ContDiffOn ℝ ∞ (P ∘ (ob.symm : X → M)) ob.target)
      (u : X) : weightChartVelocity ob P y u = fderiv ℝ (P ∘ (ob.symm : X → M)) y u := by
    have repr : MDifferentiableAt IM 𝓘(ℝ,Y) (P ∘ (ob.symm : X → M)) y :=
      ((sp.contDiffAt (ob.open_target.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
    have chart := (contMDiffAt_of_mem_maximalAtlas hob (ob.map_target hy)).mdifferentiableAt (by simp)
    have md : MDifferentiableAt IM 𝓘(ℝ,Y) P (ob.symm y) := by
      apply (repr.comp_of_eq (ob.symm y) chart (ob.right_inv hy)).congr_of_eventuallyEq
      filter_upwards [ob.open_source.mem_nhds (ob.map_target hy)] with x hx
      change P x = P (ob.symm (ob x))
      rw [ob.left_inv hx]
    exact (fderiv_chart_repr_apply P ob hob hy md u).symm
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity ob F y u) (weightChartVelocity ob F y v) +
      inner ℝ (weightChartVelocity ob H y u) (weightChartVelocity ob H y v)) = _
  rw [same F sf u,same F sf v,same H sh u,same H sh v]
  <;> rfl

/-- True chart Gram difference, for one slot or for sums assembled
before taking the Gram. No smoothness of the demodulating phase is used. -/
theorem registered_visit_gram_of_positions
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F H A B : M → Y) {m J : ℕ} {ell w : Pos} {b r : ℝ}
    (order : m+1 ≤ J) (narrow : (w:ℝ) ≤ ell)
    (base : ForcingJet J ell ob.target ob.target (A ∘ (ob.symm : X → M)) ((ell:ℝ)*b) ∧
      ForcingJet J ell ob.target ob.target (B ∘ (ob.symm : X → M)) ((ell:ℝ)*b))
    (tail : ForcingJet J ell ob.target ob.target ((F-A) ∘ (ob.symm : X → M)) ((ell:ℝ)*r) ∧
      ForcingJet J ell ob.target ob.target ((H-B) ∘ (ob.symm : X → M)) ((ell:ℝ)*r)) :
    RegisteredClockJet m w ob.target
      (registeredVisitVelocity ob F H - registeredVisitVelocity ob A B) r ∧
    ForcingJet m w ob.target ob.target
      (chartTensorField ob (physicalHermitianMeanTensor F H).val -
        chartTensorField ob (physicalHermitianMeanTensor A B).val) (2^m*((2*b+r)*r)) := by
  have op := ob.open_target
  have read (f a : X → Y)
      (p : ForcingJet J ell ob.target ob.target a ((ell:ℝ)*b))
      (q : ForcingJet J ell ob.target ob.target (f-a) ((ell:ℝ)*r)) :
      ContDiffOn ℝ ∞ f ob.target ∧
      ForcingJet m w ob.target ob.target (fderiv ℝ f - fderiv ℝ a) r := by
    have reg := q.smooth.add p.smooth
    rw [sub_add_cancel] at reg
    refine ⟨reg,ForcingJet.congr op Subset.rfl
      (registered_visit_position_derivative op order narrow q) ?_⟩
    intro y hy
    exact (fderiv_sub ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
      ((p.smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))).symm
  have re := read (F ∘ (ob.symm : X → M)) (A ∘ (ob.symm : X → M)) base.1 tail.1
  have im := read (H ∘ (ob.symm : X → M)) (B ∘ (ob.symm : X → M)) base.2 tail.2
  have first : RegisteredClockJet m w ob.target (registeredVisitVelocity ob A B) b :=
    ⟨registered_visit_position_derivative op order narrow base.1,
      registered_visit_position_derivative op order narrow base.2⟩
  have rest : RegisteredClockJet m w ob.target
      (registeredVisitVelocity ob F H - registeredVisitVelocity ob A B) r := ⟨re.2,im.2⟩
  refine ⟨rest,ForcingJet.congr op Subset.rfl (registered_visit_clock_difference op
    (registeredVisitVelocity ob A B) (registeredVisitVelocity ob F H) first rest) ?_⟩
  intro y hy
  rw [Pi.sub_apply,registered_visit_chart_form ob hob F H re.1 im.1 y hy,
    registered_visit_chart_form ob hob A B base.1.smooth base.2.smooth y hy]

#print axioms registered_visit_gram_of_positions

/-- On the actual table compare the sum with its own first visit.
The terms of U and V are the representatives retained by positions37.
The same scalar is used on each whole real and imaginary field. -/
theorem registered_visit_actual_gram {L₀ J m : ℕ}
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (d : Pos) (U V : ℕ → M → Y) (bill : Fin (L₀+1) → ℝ)
    (price amp err : ℝ) (np : 0 ≤ price)
    (positions : ∀ p : Fin (L₀+1),
      let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
      let amount := price*(bill p/(d:ℝ))
      ForcingJet J ell ob.target ob.target (U p.val ∘ (ob.symm : X → M)) amount ∧
      ForcingJet J ell ob.target ob.target (V p.val ∘ (ob.symm : X → M)) amount)
    (bought : (d:ℝ)*bill 0 + (∑ p : Fin (L₀+1) with 0 < p.val, bill p) ≤ (d:ℝ)^3*err)
    (order : m+1 ≤ J) (w : Pos) (narrow : (w:ℝ) ≤ (d:ℝ)^2) :
    let b := |amp|*price*(bill 0/(d:ℝ)^3)
    let r := |amp|*price*err
    let full := fun A : ℕ → M → Y => amp • (∑ i ∈ Finset.range (L₀+1), A i)
    let first := fun A : ℕ → M → Y => amp • (A 0)
    RegisteredClockJet m w ob.target
      (registeredVisitVelocity ob (full U) (full V) -
        registeredVisitVelocity ob (first U) (first V)) r ∧
    ForcingJet m w ob.target ob.target
      (chartTensorField ob (physicalHermitianMeanTensor (full U) (full V)).val -
        chartTensorField ob (physicalHermitianMeanTensor (first U) (first V)).val)
      (2^m*((2*b+r)*r)) := by
  intro b r full first
  let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
  let I := (Finset.range (L₀+1)).erase 0
  let T := ∑ p : Fin (L₀+1) with 0 < p.val, bill p
  have initial := positions 0
  have left (A : ℕ → M → Y)
      (a : ForcingJet J ell ob.target ob.target (A 0 ∘ (ob.symm : X → M))
        (price*(bill 0/(d:ℝ)))) :
      ForcingJet J ell ob.target ob.target (first A ∘ (ob.symm : X → M)) ((ell:ℝ)*b) := by
    have eq : (ell:ℝ)*b = |amp|*(price*(bill 0/(d:ℝ))) := by
      change (d:ℝ)^2*(|amp|*price*(bill 0/(d:ℝ)^3)) = _
      field_simp [d.property.ne'] <;> ring
    rw [eq]
    exact ForcingJet.scale ob.open_target Subset.rfl amp a
  have head : 0 ≤ price*((d:ℝ)*bill 0) := by
    have eq : price*((d:ℝ)*bill 0) = (d:ℝ)^2*(price*(bill 0/(d:ℝ))) := by
      field_simp [d.property.ne'] <;> ring
    rw [eq]
    exact mul_nonneg (sq_nonneg _) initial.1.budget.2.1
  have paid : price*T ≤ price*((d:ℝ)^3*err) := by
    have cap := mul_le_mul_of_nonneg_left bought np
    rw [mul_add] at cap
    exact (le_add_of_nonneg_left head).trans cap
  have fit : |amp|*(price*(T/(d:ℝ))) ≤ (ell:ℝ)*r := by
    calc
      _ = |amp|*(price*T/(d:ℝ)) := by rw [mul_div_assoc]
      _ ≤ |amp|*(price*((d:ℝ)^3*err)/(d:ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right paid d.property.le) (abs_nonneg _)
      _ = _ := by
        change _ = (d:ℝ)^2*(|amp|*price*err)
        field_simp [d.property.ne'] <;> ring
  have later := registered_visit_later_positions ob d U V bill J price positions amp
  have right (A : ℕ → M → Y)
      (a : ForcingJet J ell ob.target ob.target
        (fun x => amp • (∑ i ∈ I, A i (ob.symm x))) (|amp|*(price*(T/(d:ℝ))))) :
      ForcingJet J ell ob.target ob.target ((full A - first A) ∘ (ob.symm : X → M))
        ((ell:ℝ)*r) := by
    refine ForcingJet.congr ob.open_target Subset.rfl (a.increase fit) ?_
    intro x _
    have eq := Finset.add_sum_erase (Finset.range (L₀+1)) (fun i => A i (ob.symm x))
      (Finset.mem_range.mpr (Nat.succ_pos L₀))
    change amp • ((∑ i ∈ Finset.range (L₀+1), A i) (ob.symm x)) - amp • (A 0 (ob.symm x)) = _
    rw [Finset.sum_apply,← eq,smul_add,add_sub_cancel_left] <;> rfl
  exact registered_visit_gram_of_positions ob hob (full U) (full V) (first U) (first V)
    (ell:=ell) (w:=w) (b:=b) (r:=r) order narrow
    ⟨left U initial.1,left V initial.2⟩ ⟨right U later.1,right V later.2.1⟩

#print axioms registered_visit_actual_gram

end RegisteredVisitGram
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
