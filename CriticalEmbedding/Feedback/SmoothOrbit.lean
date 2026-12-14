import CriticalEmbedding.Feedback.LatticeAction
import CriticalEmbedding.Feedback.SmoothResponse
import CriticalEmbedding.Feedback.AngularDegree

/-!
Finite smooth return orbits. At each step the material derivative budget
is spent backwards. The restriction to the finite sites is made only after
the differential reader is applied to the full signed field.
-/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function MeasureTheory Convergence Endpoint Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped ContDiff Topology BigOperators
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 280000

variable {n J q : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {s : ℝ // 0 < s}

theorem response_depth_mono (n q J : ℕ) :
    Monotone (registeredIntegralDepth n q J) := by
  apply monotone_nat_of_le_succ
  intro j
  change registeredIntegralDepth n q J j ≤
    (registeredIntegralDepth n q J j + q) + (registeredIntegralDepth n q J j + q + n + 1)
  omega

theorem response_depth_left (n q J k : ℕ) : J + (J+n+1) ≤ registeredIntegralDepth n q J k :=
  response_depth_mono n q J (Nat.zero_le k)

theorem shrink_forcing_jet {K : ℕ} {v : Pos} {G : X → V} {p : ℝ}
    (le : J ≤ K) (paid : ForcingJet K v univ univ G p) :
    ForcingJet J v univ univ G p := by
  simpa only [div_self v.property.ne',max_self,one_pow,one_mul] using
    paid.change_width (v:=v) le Subset.rfl Subset.rfl

/-- All admissible smooth centre multipliers act on the same table.
The high derivative loss is the actual doubled grade of the lattice
operator, with no independent differentiability assumption on the gains. -/
def SmoothSignalBound (N : ℕ) (W : X → ℝ) (r d : ℝ) (v : Pos) (S : Finset Ix)
    (F : Ix → X → V) (fee : ℝ) : Prop :=
  ∀ j, j+(j+n+1) ≤ N → ∀ u : X → ℝ, ∀ U : ℝ,
    ForcingJet (j+(j+n+1)) v univ univ u U →
    ForcingJet j v univ univ
      (responseSignal W r d S F (fun i => u (physicalLatticeSite r i.val))) (fee * U)

theorem signed_orbit_smooth (depth : ℕ)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    (r d v : Pos) (thin : (d:ℝ) ≤ v) (S : Finset Ix)
    (F : Ix → X → V) (sf : ∀ i ∈ S, ContDiff ℝ ∞ (F i))
    (B : ↥S → ℝ) (pos : ∀ i, 0 < B i)
    (L : ∀ k : Fin (q+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    (fees : Fin (q+1) → ℝ) (fee : ℝ) (nn : 0 ≤ fee) :
    let N := registeredIntegralDepth n q J depth
    let x := fun i : ↥S => physicalLatticeSite (r:ℝ) i.val
    let R := physicalResponse W r d S F x (fun i k => B i • L k (x i))
    let G := -signedResponse B R
    let C := (2:ℝ)^N * (∑ k, fees k) * fee
    (∀ k, ForcingJet N v univ univ (L k) (fees k)) →
    SmoothSignalBound N W r d v S F fee →
    ∀ (start : ↥S → ℝ) (u₀ : X → ℝ) (U₀ : ℝ), ForcingJet N v univ univ u₀ U₀ →
    (∀ i, u₀ (x i) = start i) → ∀ j ≤ depth,
      (∃ u : X → ℝ, ForcingJet (registeredIntegralDepth n q J (depth-j))
        v univ univ u ((C^j*U₀)) ∧ ∀ i, u (x i) = (G^j) start i) ∧
      ForcingJet J v univ univ (responseSignal W r d S F ((G^j) start)) (fee*(C^j*U₀)) := by
  intro N x R G C rows bound start u₀ U₀ seed matchNodes
  have np₀ := seed.budget.2.1
  have fp : 0 ≤ ∑ k, fees k :=
    Finset.sum_nonneg (fun k _ => (rows k).budget.2.1)
  have np : 0 ≤ C := by unfold C; positivity
  have extend (j : ℕ) (hj : j ≤ depth) :
      ∃ u : X → ℝ, ForcingJet (registeredIntegralDepth n q J (depth-j))
        v univ univ u ((C^j*U₀)) ∧ ∀ i, u (x i) = (G^j) start i := by
    induction j with
    | zero =>
      refine ⟨u₀,?_,fun i => matchNodes i⟩
      simpa only [pow_zero,one_mul,N,Nat.sub_zero] using seed
    | succ j ih =>
      obtain ⟨u,charged,same⟩ := ih (by omega)
      let t := registeredIntegralDepth n q J (depth-(j+1))
      have level : registeredIntegralDepth n q J (depth-j) = (t+q)+(t+q+n+1) := by
        rw [show depth-j = (depth-(j+1))+1 by omega]
        rfl
      have within : (t+q)+(t+q+n+1) ≤ N :=
        level.symm.trans_le (response_depth_mono n q J (Nat.sub_le _ _))
      have le : t ≤ N := by omega
      rw [level] at charged
      have signal := bound (t+q) within u ((C^j*U₀)) charged
      have atNodes : (fun i : ↥S => u (physicalLatticeSite (r:ℝ) i.val)) = (G^j) start :=
        funext same
      rw [atNodes] at signal
      let A := responseSignal W r d S F ((G^j) start)
      refine ⟨appliedResponse d L A,?_,?_⟩
      · have next := response_jet (J:=t) d v thin L fees
          (fun k => shrink_forcing_jet le (rows k)) A _ signal
        apply next.increase
        rw [pow_succ']
        calc
          _ ≤ (2:ℝ)^N * (∑ k, fees k) * (fee*(C^j*U₀)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le) fp)
              (mul_nonneg nn (mul_nonneg (pow_nonneg np _) np₀))
          _ = C * C^j * U₀ := by unfold C; ring
      intro i
      rw [pow_succ',mul_apply_eq_comp]
      exact (signed_response_extension W sw r d S F sf B pos x L ((G^j) start) i).symm
  intro j hj
  have ex := extend j hj
  refine ⟨ex,?_⟩
  obtain ⟨u,charged,same⟩ := ex
  have level := response_depth_left n q J (depth-j)
  have within := level.trans (response_depth_mono n q J (Nat.sub_le _ _))
  have signal := bound J within u ((C^j*U₀)) (shrink_forcing_jet level charged)
  have atNodes : (fun i : ↥S => u (physicalLatticeSite (r:ℝ) i.val)) = (G^j) start :=
    funext same
  rwa [atNodes] at signal

#print axioms signed_orbit_smooth

/-- Every term of the finite prefix is priced by the first normalized
signal, followed by the smooth, signed table action. There are no separate
hypotheses on individual iterates. -/
theorem signed_prefix_price (depth : ℕ)
    (W : X → ℝ) (sw : ContDiff ℝ ∞ W)
    (r d v : Pos) (thin : (d:ℝ) ≤ v) (S : Finset Ix)
    (F : Ix → X → V) (sf : ∀ i ∈ S, ContDiff ℝ ∞ (F i))
    (B : ↥S → ℝ) (pos : ∀ i, 0 < B i)
    (L : ∀ k : Fin (q+1), X → (X [×k.val]→L[ℝ] V) →L[ℝ] ℝ)
    (fees : Fin (q+1) → ℝ) (fee initial : ℝ) (nn : 0 ≤ fee) :
    let N := registeredIntegralDepth n q J depth
    let x := fun i : ↥S => physicalLatticeSite (r:ℝ) i.val
    let R := physicalResponse W r d S F x (fun i k => B i • L k (x i))
    let G := -signedResponse B R
    let C := (2:ℝ)^N * (∑ k, fees k) * fee
    (∀ k, ForcingJet N v univ univ (L k) (fees k)) →
    SmoothSignalBound N W r d v S F fee →
    ForcingJet (N+q) v univ univ (responseSignal W r d S F 1) ((d:ℝ)^2 * initial) →
    ∀ j ≤ depth+1,
      WeightedJetBound J v univ
        (fun z => ∑ i : ↥S, (G^j) 1 i •
          ((((d:ℝ)^2)⁻¹) • physicalColumn W r d i.val (F i.val)) z)
        (C^j * initial) := by
  intro N x R G C rows bound first j hj
  have paid : ForcingJet J v univ univ (responseSignal W r d S F ((G^j) 1))
      ((d:ℝ)^2 * (C^j * initial)) := by
    cases j with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      have left : J+(J+n+1) ≤ N := response_depth_left n q J depth
      exact shrink_forcing_jet (by omega) first
    | succ j =>
      let U := appliedResponse d L (responseSignal W r d S F 1)
      have reg := response_jet d v thin L fees rows _ _ first
      have sample : ∀ i, U (x i) = G 1 i :=
        fun i => (signed_response_extension W sw r d S F sf B pos x L 1 i).symm
      have next := (signed_orbit_smooth (J:=J) depth W sw r d v thin S F sf B pos L fees fee nn
        rows bound (G 1) U _ reg sample j (by omega)).2
      rw [pow_succ, mul_apply_eq_comp, pow_succ]
      apply next.increase
      unfold C
      exact le_of_eq (by ring)
  let u := (G^j) (1 : ↥S → ℝ)
  have scaled := (ForcingJet.scale isOpen_univ (subset_univ _) ((d:ℝ)^2)⁻¹ paid).budget.2
  rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos d.property)), ← mul_assoc,
    inv_mul_cancel₀ (sq_pos_of_pos d.property).ne',one_mul] at scaled
  have equality : ((d:ℝ)^2)⁻¹ • responseSignal W r d S F u =
      (fun z => ∑ i : ↥S, u i • (((d:ℝ)^2)⁻¹ • physicalColumn W r d i.val (F i.val)) z) := by
    funext z
    simp only [Pi.smul_apply, responseSignal,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
  rw [← equality]
  exact scaled

#print axioms signed_prefix_price

variable [CompleteSpace V]

theorem response_signal_eq_freezing (W u : X → ℝ) (r d : ℝ) (S : Finset Ix)
    (H : X × X → V) :
    responseSignal W r d S (fun j y => H (physicalLatticeSite r j,y))
        (fun j => u (physicalLatticeSite r j.val)) =
      freezeDifference S r d W (centreWeighted u H) := by
  funext x
  let z := physicalLatticeSite (n:=n) r
  change (∑ j : ↥S, u (z j.val) • physicalColumn W r d j.val (fun y => H (z j.val,y)) x) = _
  rw [Finset.sum_coe_sort S (fun i => u (z i) • physicalColumn W r d i (fun y => H (z i,y)) x)]
  simp only [freezeDifference,packetLattice,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [physicalColumn,centreWeighted,z,sub_smul]
  module

/-- The same constants cover every observer grade requested by the
backwards derivative schedule. All choices of the smooth function u are
made after the price. -/
theorem smooth_signal_price (N : ℕ) (g : X → ℝ) (hg : Integrable g) {P : ℝ} (hp : 0 ≤ P) :
    ∃ fee ≥ (0:ℝ), ∀ (K : Set X) (compact : IsCompact K) (r d v : Pos),
      (r:ℝ) ≤ d → (d:ℝ) ≤ v → (r:ℝ)/d ≤ (d:ℝ)/v →
    ∀ (H : X × X → V), ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
      (∀ z y, ∀ k ≤ N, ‖iteratedFDeriv ℝ k
        (fun p : X × X => H ((v:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
    ∀ W : X → ℝ, ForcingJet N v univ univ W P →
      let S := physicalLatticeSites K compact r
      SmoothSignalBound N W r d v S (fun j y => H (physicalLatticeSite r j,y)) fee := by
  have purchase (j : ℕ) := smooth_lattice_action (B:=V) j g hg hp
  choose cost nn bill using purchase
  refine ⟨∑ j ∈ Finset.range (N+1), cost j, Finset.sum_nonneg fun j _ => nn j, ?_⟩
  intro K compact r d v rd dv ratio H sm off bound W price S j hj u U input
  rw [response_signal_eq_freezing]
  exact (bill j K compact r d v rd dv ratio H sm off
    (fun z y k hk => bound z y k (hk.trans hj)) W u U (shrink_forcing_jet hj price) input).increase
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=cost) (fun i _ => nn i)
      (Finset.mem_range.mpr (by omega))) input.budget.2.1)

#print axioms response_signal_eq_freezing
#print axioms smooth_signal_price

end CriticalEmbedding.Feedback
