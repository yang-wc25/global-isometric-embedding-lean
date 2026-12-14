import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.NewBatch09.GramOperators

/-! Sum and differentiate the slow representatives using the same double carrier. -/

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)

/-- All visits share the same physical clock. Sum the unmodulated
positions at width d₀ before differentiating either column. -/
theorem registered_fine_slow_sum {ℓ J : ℕ}
    (e : OpenPartialHomeomorph M X) (U V : ℕ → M → Y) (d₀ : Pos)
    (carrier : X → ℂ) (bill : Fin (ℓ+1) → ℝ) (P : ℝ)
    {O : Set X} (op : IsOpen O)
    (rows : ∀ i : Fin (ℓ+1),
      let fee := P*(d₀:ℝ)^2*bill i
      ∃ re im : X → Y, ForcingJet J d₀ O O re fee ∧ ForcingJet J d₀ O O im fee ∧
        ∀ x ∈ O,
          U i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
          V i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) :
    let speed := P*∑ i, bill i
    let fee := (d₀:ℝ)^2*speed
    0 ≤ speed ∧ ∃ re im : X → Y,
      ForcingJet J d₀ O O re fee ∧ ForcingJet J d₀ O O im fee ∧
      ∀ x ∈ O,
        (∑ i ∈ Finset.range (ℓ+1), U i) (e.symm x) =
          (carrier x).re • re x + (-(carrier x).im) • im x ∧
        (∑ i ∈ Finset.range (ℓ+1), V i) (e.symm x) =
          (carrier x).im • re x + (carrier x).re • im x := by
  intro speed fee
  choose re im paid using rows
  have both (f : Fin (ℓ+1) → X → Y)
      (jets : ∀ i, ForcingJet J d₀ O O (f i) (P*(d₀:ℝ)^2*bill i)) :
      ForcingJet J d₀ O O (∑ i, f i) fee := by
    have bound := ForcingJet.sum op Subset.rfl Finset.univ f
      (fun i => P*(d₀:ℝ)^2*bill i) (fun i _ => jets i)
    rw [← Finset.mul_sum,mul_comm P ((d₀:ℝ)^2),mul_assoc] at bound
    apply ForcingJet.congr op Subset.rfl bound
    intro x _
    simp only [Finset.sum_apply] <;> rfl
  have r := both re (fun i => (paid i).1)
  have s := both im (fun i => (paid i).2.1)
  refine ⟨?_,∑ i, re i,∑ i, im i,r,s,?_⟩
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos d₀.2)
    rw [mul_zero]
    exact r.budget.2.1
  intro x hx
  have eq (f : ℕ → M → Y) (u v : ℝ)
      (given : ∀ i : Fin (ℓ+1), f i.val (e.symm x) = u • re i x + v • im i x) :
      (∑ i ∈ Finset.range (ℓ+1), f i) (e.symm x) =
        u • (∑ i, re i) x + v • (∑ i, im i) x := by
    simp only [Finset.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
    let term := fun i => f i (e.symm x)
    have toRange : (∑ i : Fin (ℓ+1), term i.val) = ∑ i ∈ Finset.range (ℓ+1), term i := by
      rw [Fin.sum_univ_eq_sum_range]
    exact toRange.symm.trans (Finset.sum_congr rfl fun i _ => given i)
  exact ⟨eq U _ _ (fun i => ((paid i).2.2 x hx).1),
    eq V _ _ (fun i => ((paid i).2.2 x hx).2)⟩

#print axioms registered_fine_slow_sum

/-- Demodulate the actual velocity of the two given fields. Only the
carrier on the cell is used, allowing any smooth extension elsewhere.
The inverse square in the phase derivative is cancelled by the same
squared width in the position bound. -/
theorem registered_fine_slow_table {J : ℕ} {W : QuarticWeight n M}
    (tab : WeightCarrierTable W) (e : OpenPartialHomeomorph M X)
    (chart : e ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (c : X) (d₀ : Pos) (ξ : StrongDual ℝ X) {freq speed : ℝ}
    (hf : ‖ξ‖ ≤ freq) (ns : 0 ≤ speed) (small : (d₀:ℝ) ≤ 1)
    {O : Set X} (op : IsOpen O) (target : O ⊆ e.target)
    (re im : X → Y)
    (left : ForcingJet (J+1) d₀ O O re ((d₀:ℝ)^2*speed))
    (right : ForcingJet (J+1) d₀ O O im ((d₀:ℝ)^2*speed)) :
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let m := Finsupp.single () (2:ℤ)
    let carrier := materialIntegerPhase m φ wave
    let fee := (1 + (2:ℝ)^J*(2*freq))*speed
    EqOn (tab.phase i) carrier O →
    (∀ x ∈ O,
      W.realField i (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
      W.imagField i (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
    ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) fee ∧
    ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) fee := by
  intro φ wave m carrier fee same rotate
  let base := WeightCarrierTable.integer W (fun _ => m) φ wave
  let w := (d₀:ℝ)^2
  have positive : 0 < w := pow_pos d₀.property _
  have smooth (l : Unit) (_ : l ∈ m.support) : ContDiffOn ℝ ∞ (φ l) O :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have phase (l : Unit) (_ : l ∈ m.support) :
      ForcingJet J d₀ O O (fderiv ℝ (φ l)) freq := by
    apply ForcingJet.congr op Subset.rfl ((ForcingJet.const ξ).increase hf)
    intro x _
    have eq : φ l = fun y => ξ y - ξ c := funext fun _ => map_sub _ _ _
    rw [eq]
    exact (ξ.hasFDerivAt.sub_const (ξ c)).fderiv
  let raw := (d₀:ℝ)⁻¹*(w*speed) + (2:ℝ)^J*
    (∑ l ∈ m.support, |(m l:ℝ)*(w/wave l)| * freq)*(w⁻¹*(w*speed))
  have bound : raw ≤ fee := by
    have value : (∑ l ∈ m.support, |(m l:ℝ)*(w/wave l)| * freq) = 2*freq := by
      simp [m,wave,w,div_self (pow_ne_zero 2 d₀.2.ne')]
    unfold raw fee
    rw [value,inv_mul_cancel_left₀ positive.ne',add_mul,one_mul]
    exact add_le_add (le_trans
      (le_of_eq (by unfold w; field_simp [d₀.2.ne'] <;> ring :
        (d₀:ℝ)⁻¹*(w*speed) = (d₀:ℝ)*speed)) (mul_le_of_le_one_left ns small)) le_rfl
  have jets :
      ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators base e x (some i)).1) raw ∧
      ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators base e x (some i)).2) raw := by
    refine fullIntegerVelocityOperators_of_envelope_germ base e chart i m φ wave w positive rfl
      (fun _ _ => le_rfl) J d₀ O O op Subset.rfl target re im (fun _ => freq) _ _
      (ForcingEnvelopePrices.of_slow_jets op Subset.rfl positive left right) smooth phase ?_
    intro y hy t
    filter_upwards [op.mem_nhds hy] with x hx
    obtain ⟨ur,vi⟩ := rotate x hx
    change (W.realField i (e.symm x) t:ℂ) + Complex.I*(W.imagField i (e.symm x) t:ℂ) =
      carrier x * integerComplexEnvelope re im t x
    rw [ur,vi]
    apply Complex.ext <;> simp [integerComplexEnvelope,Complex.mul_re,Complex.mul_im,
      PiLp.smul_apply,smul_eq_mul] <;> ring
  have eq (x : X) (hx : x ∈ O) : fullIntegerVelocityOperators tab e x (some i) =
      fullIntegerVelocityOperators base e x (some i) := by
    have seen : tab.phase i x = base.phase i x := same hx
    simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,seen]
  exact ⟨ForcingJet.congr op Subset.rfl (jets.1.increase bound) (fun _ hx => congrArg Prod.fst (eq _ hx)),
    ForcingJet.congr op Subset.rfl (jets.2.increase bound) (fun _ hx => congrArg Prod.snd (eq _ hx))⟩

#print axioms registered_fine_slow_table

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
