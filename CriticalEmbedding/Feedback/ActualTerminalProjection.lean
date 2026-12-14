import CriticalEmbedding.Feedback.FundedTailInverse
import CriticalEmbedding.Feedback.ActualPrimaryMoment
import CriticalEmbedding.Feedback.ActualPrimaryProjectionPrice
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Metric MeasureTheory
open CriticalEmbedding.Phase1 Convergence Endpoint Installation SignedPencils.P04
open scoped Classical ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

private theorem terminal_inverse (D₀ : S →L[ℝ] S) (small : ‖D₀‖ ≤ 1/2) :
    let T := ContinuousLinearMap.id ℝ S - D₀
    T.IsInvertible ∧ ‖T.inverse‖ ≤ 2 := by
  intro T
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  have unit : IsUnit (1 - D₀) := by
    simpa only [Units.val_oneSub] using
      (Units.oneSub D₀ (small.trans_lt (by norm_num : (1:ℝ)/2 < 1))).isUnit
  obtain ⟨u,hu⟩ := unit
  let V : S →L[ℝ] S := ↑(u⁻¹)
  have left : T.comp V = ContinuousLinearMap.id ℝ S := by
    change (1 - D₀) * V = 1
    rw [← hu]
    exact u.mul_inv
  have right : V.comp T = ContinuousLinearMap.id ℝ S := by
    change V * (1 - D₀) = 1
    rw [← hu]
    exact u.inv_mul
  have inv : T.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse left right
  refine ⟨inv,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro v
  let w := T.inverse v
  have diff : w - D₀ w = v := inv.self_apply_inverse v
  have total := norm_add_le v (D₀ w)
  rw [(sub_eq_iff_eq_add.mp diff).symm] at total
  have half := (D₀.le_opNorm w).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  change ‖w‖ ≤ 2 * ‖v‖
  linarith only [total,half]

/-- The price is bought on the fixed ambient stress space. The kernel,
the solving centre and the physical state can all vary afterwards. -/
def registeredTerminalTestPrice (n : ℕ) (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (J : ℕ) (C : ℝ) : ℝ :=
  C * (ForcingJet.exists_funded_inverse_price (n:=n) (V:=S) (W:=S) J (1+(C+C)) 2).choose

theorem registered_terminal_test_price_nonneg (J : ℕ) {C : ℝ} (paid : 0 ≤ C) :
    0 ≤ registeredTerminalTestPrice n S J C :=
  mul_nonneg paid (ForcingJet.exists_funded_inverse_price
    (n:=n) (V:=S) (W:=S) J (1+(C+C)) 2).choose_spec.1

/-- For the moving projection A and the frozen projection B, the identity
A (I - A + B) = A B gives an exact frozen test. Only the values of the
projection difference have to be small. Derivative prices use the full
purchased bound at the prescribed width. -/
theorem registered_terminal_projection {J : ℕ} {δ : Pos} {U : Set X} (op : IsOpen U)
    (A : X → S →L[ℝ] S) (B : S →L[ℝ] S) (K : Submodule ℝ S)
    (mem : ∀ v, B v ∈ K) (idem : ∀ x ∈ U, ∀ v, A x (A x v) = A x v)
    {C : ℝ} (moving : ForcingJet J δ U U A C) (fixed : ‖B‖ ≤ C)
    (small : ∀ x ∈ U, ‖A x - B‖ ≤ 1/2) (v : S) :
    ∃ q : X → K, ForcingJet J δ U U q (registeredTerminalTestPrice n S J C * ‖v‖) ∧
      ∀ x ∈ U, A x (q x).val = A x v := by
  let T := fun x => ContinuousLinearMap.id ℝ S - (A x - B)
  let back := B.codRestrict K mem
  let ev := ContinuousLinearMap.apply ℝ S v
  have bf : ForcingJet J δ U U (fun _ => B) C := (ForcingJet.const B).increase fixed
  have one : ForcingJet J δ U U (fun _ => ContinuousLinearMap.id ℝ S) 1 :=
    (ForcingJet.const _).increase ContinuousLinearMap.norm_id_le
  have jet : ForcingJet J δ U U T (1+(C+C)) :=
    ForcingJet.sub op Subset.rfl one (ForcingJet.sub op Subset.rfl moving bf)
  have inv (x : X) (hx : x ∈ U) : (T x).IsInvertible ∧ ‖(T x).inverse‖ ≤ 2 :=
    terminal_inverse (A x - B) (small x hx)
  let book := ForcingJet.exists_funded_inverse_price (n:=n) (V:=S) (W:=S) J (1+(C+C)) 2
  have paid := book.choose_spec.2 δ U U T op Subset.rfl jet
    (fun x hx => (inv x hx).1) (fun x hx => (inv x hx).2)
  have ne : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun L => (L.le_opNorm _).trans_eq (mul_comm _ _))
  have nb : ‖back‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ moving.budget.2.1
    intro z
    exact (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right fixed (norm_nonneg _))
  refine ⟨fun x => back ((T x).inverse v),?_,?_⟩
  · apply (ForcingJet.linear op Subset.rfl back (ForcingJet.linear op Subset.rfl ev paid)).increase
    change ‖back‖*(‖ev‖*book.choose) ≤ C*book.choose*‖v‖
    rw [mul_assoc C, mul_comm book.choose]
    exact mul_le_mul nb (mul_le_mul_of_nonneg_right ne book.choose_spec.1)
      (mul_nonneg (norm_nonneg _) book.choose_spec.1) moving.budget.2.1
  · intro x hx
    let y := (T x).inverse v
    have eq : y - (A x y - B y) = v := (inv x hx).1.self_apply_inverse v
    have read := congrArg (A x) eq
    rw [map_sub,map_sub,idem x hx,sub_sub_cancel] at read
    exact read

#print axioms registeredTerminalTestPrice
#print axioms registered_terminal_test_price_nonneg
#print axioms registered_terminal_projection

/-- Use the two original bands with the owner width. The threshold
depends only on the radius comparison and the prepaid projection price. -/
theorem registered_terminal_radius {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {H C : ℝ} (high : 1 ≤ H) (nonneg : 0 ≤ C) :
    let cut := fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2)
    0 < cut ∧ ∀ h : ℝ, 0 < h → h ≤ cut → ∀ (d w : Pos),
      (d:ℝ) ≤ Real.sqrt (h^blockExponent stage) →
      (w:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 →
      C*(H*(d:ℝ)*h^(-par.β)/(w:ℝ)) ≤ 1/2 := by
  intro cut
  have positive : 0 < blockExponent stage/640-par.β := by
    linarith only [par.fine_width,blockExponent_pos stage]
  have price : 0 ≤ C*H*(128/33) := by have := zero_le_one.trans high; positivity
  have spec := fixedSourceThreshold_spec price positive (by norm_num : (0:ℝ) < 1/2)
  refine ⟨spec.1,?_⟩
  intro h hp entered d w fits width
  have cap := spec.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl _ price le_rfl
  rw [one_mul,pow_one] at cap
  have hH := zero_le_one.trans high
  calc
    _ ≤ C*(H*Real.sqrt (h^blockExponent stage)*h^(-par.β)/(w:ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fits hH)
          (Real.rpow_nonneg hp.le _)) w.property.le) nonneg
    _ = h^(blockExponent stage/640-par.β)*(C*H*(128/33)) := by
      have mass : Real.sqrt (h^blockExponent stage)*h^(-par.β) =
          h^(blockExponent stage/2-blockExponent stage/640)*h^(blockExponent stage/640-par.β) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
        congr 1
        ring
      rw [mul_assoc H,mass,width]
      have hn := (Real.rpow_pos_of_pos hp (blockExponent stage/2-blockExponent stage/640)).ne'
      field_simp
      <;> ring
    _ ≤ _ := cap

#print axioms registered_terminal_radius

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

/-- The two endpoints can lie in different small cells. Both belong to
the owner's closed ball, so the segment estimate uses the normal row on
the whole purchased window. Neither the price nor the cut uses the
chosen anchor, lattice centre, mask or test. -/
theorem registered_actual_terminal_projection
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    {ord : ℕ} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J+1 ≤ ord) (w : Pos) (fit : (w:ℝ) ≤ 2*t)
    (scale : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    {A x : ℝ} {c z : X} (moment : RegisteredActualSlotMomentBound site par A x c z)
    (band : Real.sqrt (site.amplitude^x) ≤ Real.sqrt (site.amplitude^blockExponent stage))
    {owner : X} {space : ℝ} (center : c ∈ closedBall owner space)
    (buffer : closedBall owner space ⊆ P.window) :
    let h := site.amplitude
    let mesh := Real.sqrt (h^blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let radius := 2*(A₀*((2*((n:ℝ)+1))*mesh))
    let U := ball z radius
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let C := registeredActualProjectionPrice n (J+1) B I
    let fee := registeredTerminalTestPrice n (StressCoordinateModel n) J C
    let cut := fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2)
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    0 ≤ fee ∧ 0 < cut ∧
      (U ⊆ closedBall owner space → h ≤ cut → ∀ δ : Pos, (δ:ℝ) ≤ w →
        ∀ v : StressCoordinateModel n, ∃ q : X → (N₁.row c).ker,
          ForcingJet J δ U U q (fee * ‖v‖) ∧ ∀ y ∈ U, proj y (q y).val = proj y v) := by
  intro h mesh A₀ factor radius U H C fee cut proj
  let d : Pos := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  have nn : 0 ≤ C := registered_actual_projection_price_nonneg n (J+1) B I
  have high : 1 ≤ H := moment.1
  have reach : radius + dist z c ≤ H*(d:ℝ)*h^(-par.β) := moment.2.1
  have gate := registered_terminal_radius par high nn
  refine ⟨registered_terminal_test_price_nonneg J nn,gate.1,?_⟩
  intro inside entered δ narrow v
  have win : U ⊆ P.window := inside.trans buffer
  have jet : ForcingJet (J+1) w P.window P.window proj C :=
    registered_actual_projection_price site o P metricEq paid (J+1) order w fit
      P.window P.openWindow Subset.rfl
  have moving : ForcingJet J δ U U proj C := by
    simpa only [max_eq_left ((div_le_one w.property).mpr narrow),one_pow,one_mul] using
      jet.change_width (v:=δ) (Nat.le_succ J) win win
  have fixed : ‖proj c‖ ≤ C := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      jet.budget.2.2 0 (Nat.zero_le _) c (buffer center)
  have mem (y : X) (hy : y ∈ P.window) (u : StressCoordinateModel n) :
      proj y u ∈ (N₁.row y).ker :=
    metricKernelProjection_mem _ (N₁.positive y (P.inDomain hy)) _ (N₁.onto y (P.inDomain hy)) u
  have idem (y : X) (hy : y ∈ U) (u : StressCoordinateModel n) : proj y (proj y u) = proj y u :=
    metricKernelProjection_of_mem _ _ _ (mem y (win hy) u)
  apply registered_terminal_projection isOpen_ball proj (proj c) (N₁.row c).ker
    (mem c (buffer center)) idem moving fixed _ v
  intro y hy
  have drift : ‖proj y - proj c‖ ≤ C*(‖y-c‖/(w:ℝ)) := by
    apply spatial_reader_drift (convex_closedBall owner space) _ _ center (inside hy)
    · intro x hx
      exact (jet.smooth.contDiffAt (P.openWindow.mem_nhds (buffer hx))).differentiableAt (by simp)
    · intro x hx
      simpa only [pow_one,norm_iteratedFDeriv_one] using
        jet.budget.2.2 1 (Nat.succ_pos J) x (buffer hx)
  have distBound : ‖y-c‖ ≤ H*(d:ℝ)*h^(-par.β) := by
    rw [← dist_eq_norm]
    exact (dist_triangle y z c).trans ((add_le_add (mem_ball.mp hy).le le_rfl).trans reach)
  exact drift.trans ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right distBound w.property.le) nn).trans
      (gate.2 h site.positive entered d w band scale))

#print axioms registered_actual_terminal_projection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
