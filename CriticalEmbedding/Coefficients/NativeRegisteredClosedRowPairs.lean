import CriticalEmbedding.Coefficients.NativeRegisteredAffineSlopes
import CriticalEmbedding.Coefficients.NativeRegisteredCalibration

/-!
# Closed observation balls from the calibrated affine prices

The radius coefficient is fixed before the smoothing width and before the
measured chart. The same closed ball controls the row and its derivative.
Its positive derivative orders use the extra order in the prepaid row
table; the zeroth order uses the actual central first reading.

The final theorem proves membership in the full-rank domain on this ball.
This discharges the radius condition of the calibrated forcing construction.
-/

noncomputable section

open Set Function Filter Bundle Manifold IsManifold
open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation Installation.TerminalMetricBudget

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_pair_field_motion {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (f : X₀ → Y₀) {O : Set X₀} (opened : IsOpen O) (smooth : ContDiffOn ℝ ∞ f O)
    {y : X₀} {d P : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ P)
    (sub : Metric.closedBall y d ⊆ O)
    (slope : ∀ z ∈ Metric.closedBall y d, ‖fderiv ℝ f z‖ ≤ P)
    (z : X₀) (hz : z ∈ Metric.closedBall y d) :
    ‖f z-f y‖ ≤ P*d := by
  have line := (convex_closedBall y d).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (smooth.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt (by simp))
    slope (Metric.mem_closedBall_self hd) hz
  have distance : ‖z-y‖ ≤ d := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  exact line.trans (mul_le_mul_of_nonneg_left distance hp)

section RowPairs

variable {X₀ Y₀ : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]

/-- Only the prepaid prices and the requested nominal precision determine
the coefficient of the squared smoothing width. In particular the central
map, the derivative order and the reached state are selected later. -/
theorem registered_closed_row_pair_radius
    (P Q δread : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (positive : 0 < δread) :
    ∃ ρ > (0:ℝ), ρ ≤ 1 ∧
    ∀ (J : ℕ) (w : Scale), (w:ℝ) ≤ 1 →
    ∀ (row : X₀ → Y₀) (O : Set X₀), IsOpen O → ContDiffOn ℝ ∞ row O →
    ∀ (y : X₀) (d : ℝ), 0 ≤ d → d ≤ ρ*(w:ℝ)^2 →
      Metric.closedBall y d ⊆ O →
      WeightedJetBound 1 ⟨1,zero_lt_one⟩ O row P →
      WeightedJetBound (max 1 J+1) w O row Q →
    ∀ (nominal : Y₀ × (X₀ →L[ℝ] Y₀)) (firstCost : ℝ),
      _root_.dist (row y,fderiv ℝ row y) nominal < δread/2 →
      ‖fderiv ℝ row y‖ ≤ firstCost →
      (∀ z ∈ Metric.closedBall y d,
        _root_.dist (row z,fderiv ℝ row z) nominal < δread) ∧
      (∀ z ∈ Metric.closedBall y d,
        ‖fderiv ℝ row z-fderiv ℝ row y‖ ≤ δread/2) ∧
      ∀ v : Scale, (v:ℝ) ≤ d →
        WeightedJetBound J v (Metric.closedBall y d) row Q ∧
        WeightedJetBound J v (Metric.closedBall y d) (fderiv ℝ row)
          (max (firstCost+δread) Q) := by
  let total := P+Q+1
  have ht : 0 < total := by dsimp only [total]; positivity
  let ρ := min 1 (δread/(2*total))
  have hp : 0 < ρ := lt_min zero_lt_one (div_pos positive (mul_pos (by norm_num) ht))
  have unit : ρ ≤ 1 := min_le_left _ _
  have paid : total*ρ ≤ δread/2 := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) ht)).mp
      (show ρ ≤ δread/(2*total) from min_le_right _ _)
    nlinarith only [h]
  refine ⟨ρ,hp,unit,?_⟩
  intro J w wu row O opened smooth y d hd short inside low high nominal firstCost center firstAt
  have w2 : 0 < (w:ℝ)^2 := pow_pos w.property 2
  have wsmall : (w:ℝ)^2 ≤ 1 := pow_le_one₀ w.property.le wu
  have dρ : d ≤ ρ := short.trans ((mul_le_of_le_one_right hp.le wsmall))
  have dw : d ≤ w := calc
    d ≤ ρ*(w:ℝ)^2 := short
    _ ≤ (w:ℝ)^2 := mul_le_of_le_one_left w2.le unit
    _ ≤ (w:ℝ) := by simpa only [pow_two] using
      (mul_le_of_le_one_right w.property.le wu : (w:ℝ)*(w:ℝ) ≤ (w:ℝ))
  have payP : P*d ≤ δread/2 := calc
    P*d ≤ total*ρ := mul_le_mul (by dsimp only [total]; linarith) dρ hd ht.le
    _ ≤ δread/2 := paid
  have payQ : (Q/(w:ℝ)^2)*d ≤ δread/2 := calc
    (Q/(w:ℝ)^2)*d = Q*(d/(w:ℝ)^2) := by ring
    _ ≤ Q*ρ := mul_le_mul_of_nonneg_left ((div_le_iff₀ w2).2 short) hQ
    _ ≤ total*ρ := mul_le_mul_of_nonneg_right (by dsimp only [total]; linarith) hp.le
    _ ≤ δread/2 := paid
  have first (z : X₀) (hz : z ∈ Metric.closedBall y d) : ‖fderiv ℝ row z‖ ≤ P := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using low.2 1 le_rfl z (inside hz)
  have second (z : X₀) (hz : z ∈ Metric.closedBall y d) :
      ‖fderiv ℝ (fderiv ℝ row) z‖ ≤ Q/(w:ℝ)^2 := by
    have normEq : ‖fderiv ℝ (fderiv ℝ row) z‖ = ‖iteratedFDeriv ℝ 2 row z‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    rw [normEq]
    apply (le_div_iff₀ w2).2
    have h := high.2 2 (by omega) z (inside hz)
    simpa only [mul_comm] using h
  have derivative := smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  have moveRow (z : X₀) (hz : z ∈ Metric.closedBall y d) :
      ‖row z-row y‖ ≤ δread/2 :=
    (registered_pair_field_motion row opened smooth hd hP inside first z hz).trans payP
  have moveJet (z : X₀) (hz : z ∈ Metric.closedBall y d) :
      ‖fderiv ℝ row z-fderiv ℝ row y‖ ≤ δread/2 :=
    (registered_pair_field_motion (fderiv ℝ row) opened derivative hd
      (div_nonneg hQ w2.le) inside second z hz).trans payQ
  have close (z : X₀) (hz : z ∈ Metric.closedBall y d) :
      _root_.dist (row z,fderiv ℝ row z) nominal < δread := by
    have movement : _root_.dist (row z,fderiv ℝ row z) (row y,fderiv ℝ row y) ≤ δread/2 := by
      change max (_root_.dist (row z) (row y))
        (_root_.dist (fderiv ℝ row z) (fderiv ℝ row y)) ≤ δread/2
      rw [dist_eq_norm,dist_eq_norm]
      exact max_le (moveRow z hz) (moveJet z hz)
    have triangle := dist_triangle (row z,fderiv ℝ row z) (row y,fderiv ℝ row y) nominal
    linarith only [triangle,movement,center]
  refine ⟨close,moveJet,?_⟩
  intro v vd
  have vw : (v:ℝ) ≤ w := vd.trans dw
  have vpaid : (v:ℝ) ≤ ρ*(w:ℝ)^2 := vd.trans short
  refine ⟨⟨hQ,?_⟩,⟨hQ.trans (le_max_right _ _),?_⟩⟩
  · intro k hk z hz
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le vw k)
      (norm_nonneg _)).trans (high.2 k (hk.trans (by omega)) z (inside hz))
  · intro k hk z hz
    cases k with
    | zero =>
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      have triangle : ‖fderiv ℝ row z‖ ≤
          ‖fderiv ℝ row z-fderiv ℝ row y‖+‖fderiv ℝ row y‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (fderiv ℝ row z-fderiv ℝ row y) (fderiv ℝ row y)
      have value : ‖fderiv ℝ row z‖ ≤ firstCost+δread := by
        linarith only [triangle,moveJet z hz,firstAt,positive]
      exact value.trans (le_max_left _ _)
    | succ k =>
      have powers : (v:ℝ)^(k+1) ≤ ρ*(w:ℝ)^((k+1)+1) := calc
        (v:ℝ)^(k+1) = (v:ℝ)^k*(v:ℝ) := pow_succ _ _
        _ ≤ (w:ℝ)^k*(ρ*(w:ℝ)^2) :=
          mul_le_mul (pow_le_pow_left₀ v.property.le vw k) vpaid
            v.property.le (pow_nonneg w.property.le k)
        _ = ρ*(w:ℝ)^((k+1)+1) := by simp only [pow_succ,pow_zero,pow_two,one_mul]; ring
      rw [norm_iteratedFDeriv_fderiv]
      calc
        (v:ℝ)^(k+1)*‖iteratedFDeriv ℝ ((k+1)+1) row z‖ ≤
            (ρ*(w:ℝ)^((k+1)+1))*‖iteratedFDeriv ℝ ((k+1)+1) row z‖ :=
          mul_le_mul_of_nonneg_right powers (norm_nonneg _)
        _ = ρ*((w:ℝ)^((k+1)+1)*‖iteratedFDeriv ℝ ((k+1)+1) row z‖) := by ring
        _ ≤ ρ*Q := mul_le_mul_of_nonneg_left (high.2 _ (by omega) z (inside hz)) hp.le
        _ ≤ Q := mul_le_of_le_one_left hQ unit
        _ ≤ max (firstCost+δread) Q := le_max_right _ _

/-- The central unit frame and its genuine weighted jets give the fixed
price two on every smaller scale. The radius coefficient uses only the
prepaid frame price. -/
theorem registered_closed_unit_frame_radius
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ ρ > (0:ℝ), ρ ≤ 1 ∧
    ∀ (J : ℕ) (w : Scale), (w:ℝ) ≤ 1 →
    ∀ (frame : X₀ → Y₀) (O : Set X₀), IsOpen O → ContDiffOn ℝ ∞ frame O →
    ∀ (y : X₀) (d : ℝ), 0 ≤ d → d ≤ ρ*(w:ℝ)^2 →
      Metric.closedBall y d ⊆ O →
      WeightedJetBound (max 1 J) w O frame C → ‖frame y‖ ≤ 1 →
      (∀ z ∈ Metric.closedBall y d, ‖frame z‖ ≤ 2) ∧
      ∀ v : Scale, (v:ℝ) ≤ d →
        WeightedJetBound J v (Metric.closedBall y d) frame 2 := by
  let ρ := 1/(1+C)
  have den : 0 < 1+C := by positivity
  have hp : 0 < ρ := div_pos zero_lt_one den
  have unit : ρ ≤ 1 := (div_le_one den).mpr (by linarith)
  have paid : C*ρ ≤ 1 := by
    have eq : (1+C)*ρ=1 := by dsimp only [ρ]; field_simp
    nlinarith only [eq,hp]
  refine ⟨ρ,hp,unit,?_⟩
  intro J w wu frame O opened smooth y d hd short inside coarse center
  have w2 : (w:ℝ)^2 ≤ (w:ℝ) := by
    simpa only [pow_two] using
      (mul_le_of_le_one_right w.property.le wu : (w:ℝ)*(w:ℝ) ≤ (w:ℝ))
  have dw : d ≤ ρ*(w:ℝ) :=
    short.trans (mul_le_mul_of_nonneg_left w2 hp.le)
  have fee (z : X₀) (hz : z ∈ Metric.closedBall y d) :
      ‖fderiv ℝ frame z‖ ≤ C/(w:ℝ) := by
    apply (le_div_iff₀ w.property).2
    have h := coarse.2 1 (le_max_left _ _) z (inside hz)
    simpa only [pow_one,norm_iteratedFDeriv_one,mul_comm] using h
  have scale : (C/(w:ℝ))*d ≤ 1 := calc
    (C/(w:ℝ))*d = C*(d/(w:ℝ)) := by ring
    _ ≤ C*ρ := mul_le_mul_of_nonneg_left ((div_le_iff₀ w.property).2 dw) hC
    _ ≤ 1 := paid
  have motion (z : X₀) (hz : z ∈ Metric.closedBall y d) : ‖frame z-frame y‖ ≤ 1 :=
    (registered_pair_field_motion frame opened smooth hd
      (div_nonneg hC w.property.le) inside fee z hz).trans scale
  have value (z : X₀) (hz : z ∈ Metric.closedBall y d) : ‖frame z‖ ≤ 2 := by
    have triangle : ‖frame z‖ ≤ ‖frame z-frame y‖+‖frame y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (frame z-frame y) (frame y)
    linarith only [triangle,motion z hz,center]
  refine ⟨value,?_⟩
  intro v vd
  have ratio : (v:ℝ)/(w:ℝ) ≤ ρ := (div_le_iff₀ w.property).2 (vd.trans dw)
  have nonneg : 0 ≤ (v:ℝ)/(w:ℝ) := div_nonneg v.property.le w.property.le
  refine ⟨by norm_num,?_⟩
  intro k hk z hz
  cases k with
  | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using value z hz
  | succ l =>
    have loss : ((v:ℝ)/(w:ℝ))^(l+1) ≤ (v:ℝ)/(w:ℝ) := by
      simpa only [pow_one] using
        (pow_le_pow_of_le_one nonneg (ratio.trans unit)
          (Nat.succ_le_succ (Nat.zero_le l)))
    calc
      (v:ℝ)^(l+1)*‖iteratedFDeriv ℝ (l+1) frame z‖ =
          ((v:ℝ)/(w:ℝ))^(l+1)*((w:ℝ)^(l+1)*‖iteratedFDeriv ℝ (l+1) frame z‖) := by
        rw [←mul_assoc,←mul_pow,show (v:ℝ)/(w:ℝ)*(w:ℝ)=(v:ℝ) by field_simp [w.property.ne']]
      _ ≤ ((v:ℝ)/(w:ℝ))^(l+1)*C :=
        mul_le_mul_of_nonneg_left (coarse.2 _ (hk.trans (le_max_right _ _)) z (inside hz))
          (pow_nonneg nonneg _)
      _ ≤ ((v:ℝ)/(w:ℝ))*C := mul_le_mul_of_nonneg_right loss hC
      _ ≤ ρ*C := mul_le_mul_of_nonneg_right ratio hC
      _ ≤ 1 := by simpa only [mul_comm] using paid
      _ ≤ 2 := by norm_num

end RowPairs

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {qFrame : ℕ} {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame

/-- The complete nominal pair makes every row on the closed ball
surjective. Hence the calibrated forcing agrees with the same demand
throughout the inner ball, with no assumption that either ball was
already inside the mean-chart domain. -/
theorem registered_closed_mean_chart_radius
    (P Q C δread : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (positive : 0 < δread) :
    ∃ ρ > (0:ℝ), ρ ≤ 1 ∧
    ∀ (J : ℕ) (w : Scale), (w:ℝ) ≤ 1 →
    ∀ (F : M → Target) (e : OpenPartialHomeomorph M Model) (σ : ℝ)
      (N : NormalMeanChart Fibre qFrame F e σ) (O : Set Model),
      IsOpen O → O ⊆ e.target → ContDiffOn ℝ ∞ N.row O → ContDiffOn ℝ ∞ N.frame O →
      N.domain = e.target ∩ {z | Surjective (N.row z)} →
    ∀ (y : Model) (t : Scale), 2*(t:ℝ) ≤ ρ*(w:ℝ)^2 →
      Metric.closedBall y (2*(t:ℝ)) ⊆ O →
      WeightedJetBound 1 ⟨1,zero_lt_one⟩ O N.row P →
      WeightedJetBound (max 1 J+1) w O N.row Q →
      WeightedJetBound (max 1 J) w O N.frame C → ‖N.frame y‖ ≤ 1 →
    ∀ (nominal : (Fibre →L[ℝ] ObsOut) × (Model →L[ℝ] Fibre →L[ℝ] ObsOut))
      (firstCost : ℝ) (demand : Model → StrongDual ℝ Fibre),
      _root_.dist (N.row y,fderiv ℝ N.row y) nominal < δread/2 →
      ‖fderiv ℝ N.row y‖ ≤ firstCost →
      (∀ C : Fibre →L[ℝ] ObsOut, ‖C-nominal.1‖ < δread → Surjective C) →
      (Metric.closedBall y (2*(t:ℝ)) ⊆ N.domain →
        ∀ z ∈ Metric.closedBall y t, N.forcing =ᶠ[𝓝 z] demand) →
      Metric.closedBall y (2*(t:ℝ)) ⊆ N.domain ∧
      EqOn N.forcing demand (Metric.closedBall y t) ∧
      (∀ z ∈ Metric.closedBall y (2*(t:ℝ)),
        _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δread) ∧
      (∀ z ∈ Metric.closedBall y (2*(t:ℝ)),
        ‖fderiv ℝ N.row z-fderiv ℝ N.row y‖ ≤ δread/2) ∧
      (∀ z ∈ Metric.closedBall y (2*(t:ℝ)), ‖N.frame z‖ ≤ 2) ∧
      ∀ v : Scale, (v:ℝ) ≤ 2*(t:ℝ) →
        WeightedJetBound J v (Metric.closedBall y (2*(t:ℝ))) N.row Q ∧
        WeightedJetBound J v (Metric.closedBall y (2*(t:ℝ))) (fderiv ℝ N.row)
          (max (firstCost+δread) Q) ∧
        WeightedJetBound J v (Metric.closedBall y (2*(t:ℝ))) N.frame 2 := by
  obtain ⟨ρ₀,hρ₀,unit₀,control⟩ := registered_closed_row_pair_radius
    (X₀:=Model) (Y₀:=Fibre →L[ℝ] ObsOut) P Q δread hP hQ positive
  obtain ⟨ρ₁,hρ₁,unit₁,frames⟩ := registered_closed_unit_frame_radius
    (X₀:=Model) (Y₀:=ObsOut →L[ℝ] Target) C hC
  let ρ := min ρ₀ ρ₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  refine ⟨ρ,hρ,(min_le_left _ _).trans unit₀,?_⟩
  intro J w wu F e σ N O opened target smooth smoothFrame domain y t short inside low high frameJets centerFrame
    nominal firstCost demand center firstAt onto licensed
  obtain ⟨close,motion,price⟩ := control J w wu N.row O opened smooth y (2*(t:ℝ))
    (by positivity) (short.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    inside low high nominal firstCost center firstAt
  obtain ⟨frameValue,framePrice⟩ := frames J w wu N.frame O opened smoothFrame y (2*(t:ℝ))
    (by positivity) (short.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    inside frameJets centerFrame
  have full : Metric.closedBall y (2*(t:ℝ)) ⊆ N.domain := by
    intro z hz
    rw [domain]
    refine ⟨target (inside hz),onto (N.row z) ?_⟩
    have pair := close z hz
    change max (_root_.dist (N.row z) nominal.1)
      (_root_.dist (fderiv ℝ N.row z) nominal.2) < δread at pair
    simpa only [dist_eq_norm] using (lt_of_le_of_lt (le_max_left _ _) pair)
  exact ⟨full,fun z hz ↦ (licensed full z hz).eq_of_nhds,close,motion,frameValue,
    fun v hv ↦ ⟨(price v hv).1,(price v hv).2,framePrice v hv⟩⟩

#print axioms registered_closed_row_pair_radius
#print axioms registered_closed_unit_frame_radius
#print axioms registered_closed_mean_chart_radius

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
