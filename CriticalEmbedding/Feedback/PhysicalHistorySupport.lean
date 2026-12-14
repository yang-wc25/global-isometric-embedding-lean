import CriticalEmbedding.Feedback.PresentHistory
import CriticalEmbedding.Feedback.PhysicalColumnSum
import CriticalEmbedding.Feedback.BandSchedule

/-! A single centre cutoff, at the original room scale.  The inner
plateau covers every actual offset whose growing cutoff can contribute.
The derivative price is independent of the room, width and history. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1500000

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def flightProfile (n : ℕ) : ContDiffBump (0 : CriticalEmbedding.E n) :=
  ⟨12,16,by norm_num,by norm_num⟩

def flightWindow (c : X) (w : Pos) (x : X) : ℝ :=
  flightProfile n (siteOffset w x c)

theorem flight_window_range (c : X) (w : Pos) (x : X) :
    0 ≤ flightWindow c w x ∧ flightWindow c w x ≤ 1 :=
  ⟨(flightProfile n).nonneg,(flightProfile n).le_one⟩

theorem flight_window_smooth (c : X) (w : Pos) :
    ContDiff ℝ ∞ (flightWindow c w) :=
  (flightProfile n).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem flight_window_support (c : X) (w : Pos) :
    tsupport (flightWindow c w) = closedBall c (16*(w:ℝ)) := by
  have support : Function.support (flightWindow c w) = ball c (16*(w:ℝ)) := by
    ext z
    change (w:ℝ)⁻¹ • (z-c) ∈ Function.support (flightProfile n : X → ℝ) ↔ _
    rw [(flightProfile n).support_eq]
    simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos w.property]
    change (w:ℝ)⁻¹*‖z-c‖ < 16 ↔ dist z c < 16*(w:ℝ)
    rw [← div_eq_inv_mul,div_lt_iff₀ w.property,dist_eq_norm]
  rw [tsupport,support,closure_ball c (mul_pos (by norm_num : (0:ℝ)<16) w.property).ne']

theorem flight_window_compact (c : X) (w : Pos) :
    HasCompactSupport (flightWindow c w) := by
  change IsCompact (tsupport (flightWindow c w))
  rw [flight_window_support]
  exact isCompact_closedBall _ _

theorem flight_window_price (m : ℕ) :
    ∃ U ≥ (0:ℝ), ∀ (c : X) (w : Pos), WeightedJetBound m w univ (flightWindow c w) U := by
  let χ := flightProfile n
  obtain ⟨U,paid⟩ := growingPrimary_cutoff_price χ χ.hasCompactSupport χ.contDiff m
  have bound (y : X) (k : ℕ) (hk : k ≤ m) : ‖iteratedFDeriv ℝ k (χ : X → ℝ) y‖ ≤ U := by
    have cost := (paid 1 (by simp) univ).budget.2.2 k hk y (mem_univ _)
    change (1:ℝ)^k * ‖iteratedFDeriv ℝ k (fun z : X => χ ((1:ℝ) • z)) y‖ ≤ U at cost
    simpa only [one_smul,one_pow,one_mul] using cost
  refine ⟨U,U.2,fun c w => ⟨U.2,?_⟩⟩
  intro k hk x _
  exact (offset_profile_bound (J:=m) χ χ.contDiff w c x U.2 (bound _)).2.2 k hk x rfl

theorem flight_window_one (c : X) (w : Pos) {x : X} (hx : x ∈ closedBall c (12*(w:ℝ))) :
    flightWindow c w x = 1 := by
  apply (flightProfile n).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,siteOffset,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos w.property,← div_eq_inv_mul]
  change ‖x-c‖ / (w:ℝ) ≤ 12
  rw [div_le_iff₀ w.property,← dist_eq_norm]
  exact Metric.mem_closedBall.mp hx

theorem flight_window_plateau (c : X) (w d : Pos) {ρ : ℝ} (pos : 0 < ρ)
    (flight : (d:ℝ)/ρ ≤ 4*(w:ℝ)) {z x : X} (hz : z ∈ closedBall c (4*(w:ℝ)))
    (lit : ρ • siteOffset d z x ∈ closedBall (0:X) 2) : flightWindow c w x = 1 := by
  have back : ((d:ℝ)/ρ) • (ρ • siteOffset d z x) = z-x := by
    rw [smul_smul,div_mul_cancel₀ _ pos.ne',siteOffset,smul_inv_smul₀ d.property.ne']
  have close : dist x z ≤ 4*(w:ℝ) * 2 := by
    rw [dist_comm,dist_eq_norm,← back,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg d.property.le pos.le)]
    exact mul_le_mul flight (by simpa only [Metric.mem_closedBall,dist_zero_right] using lit)
      (norm_nonneg _) (mul_nonneg (by norm_num) w.property.le)
  apply flight_window_one
  exact Metric.mem_closedBall.mpr ((dist_triangle x z c).trans
    ((add_le_add close (Metric.mem_closedBall.mp hz)).trans_eq (by ring)))

/-- Uniform over the entire band, including the first refinement. -/
theorem band_window_flight {stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (l : Fin levels) (d w : Pos) (width : (d:ℝ) = bandWidth par levels h (l.val+1))
    (room : 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (w:ℝ)) :
    (d:ℝ)/h^par.β ≤ 4*(w:ℝ) := by
  let e := blockExponent stage
  have large := (band_range par pos hp small (l.val+1) l.isLt).2.2.1
  have up : (d:ℝ) ≤ h^(e/2) := by
    apply (width.trans_le large).trans_eq
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    congr 1
    unfold e
    ring
  have gap : e/2-e/640 ≤ e/2-par.β := by
    unfold e
    linarith only [par.fine_width,blockExponent_pos stage]
  calc
    _ ≤ h^(e/2) / h^par.β := div_le_div_of_nonneg_right up (Real.rpow_pos_of_pos hp _).le
    _ = h^(e/2-par.β) := by rw [Real.rpow_sub hp]
    _ ≤ h^(e/2-e/640) := Real.rpow_le_rpow_of_exponent_ge hp small gap
    _ ≤ _ := by
      unfold e
      linarith only [room,w.property]

#print axioms flight_window_range
#print axioms flight_window_smooth
#print axioms flight_window_support
#print axioms flight_window_compact
#print axioms flight_window_price
#print axioms flight_window_one
#print axioms flight_window_plateau
#print axioms band_window_flight

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ) (degree : ℕ)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator
local notation "input" => (fun q : Fin (degree+1) ↦ (history (degree-q.val)).2)
variable {τ : Type*} [Fintype τ]
local notation "Ang" => EuclideanSpace ℝ τ

/-- A signed history changes only the density of the original unit
coefficient.  The geometric selector is evaluated on the actual grade. -/
def flightCoefficients (unit : ∀ a, G.Coefficients a unitIntensity)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S)
    (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : «D».domain), H j z.val = (history (degree-j.val)).1 z)
    (j : Fin (degree+1)) (a : I) : G.Coefficients a (input j) := by
  let q := degree-j.val
  apply (unit a).of_unit _ ((geo a).extendedSelected q C (H j))
    ((geo a).extendedSelected_smooth q C (H j) (reg j))
  intro z
  rw [(geo a).extendedSelected_same q C (H j) z,same j z]
  change _ = (history (degree-j.val)).2 z _ _
  rw [constructedMeanGrade_intensity] <;> rfl

theorem flight_coefficients_same (unit : ∀ a, G.Coefficients a unitIntensity)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S)
    (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : «D».domain), H j z.val = (history (degree-j.val)).1 z)
    (j : Fin (degree+1)) (a : I) :
    let E₁ := G.flightCoefficients pol T C degree unit geo H reg same j a
    E₁.buffer = (unit a).buffer ∧ E₁.raw = (unit a).raw ∧
    E₁.compactCenters = (unit a).compactCenters ∧
    ∀ p, E₁.density p = (geo a).extendedSelected (degree-j.val) C (H j) p.2.2 * (unit a).density p :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

private theorem same_buffer_cast (a : I) {s t : MeanIntensityField A} (eqn : s = t)
    (E₁ : G.Coefficients a s) : (eqn ▸ E₁ : G.Coefficients a t).buffer = E₁.buffer := by
  subst t
  rfl

/-- The order reversal in the history sum cannot replace the source
buffer.  The original signed derivatives and the zero-width fields are
read from the same cylinder. -/
theorem grade_buffer (data : ∀ j a, G.Coefficients a (input j))
    (a : I) (j : Fin (degree+1)) :
    (G.gradeData pol T C degree data a j).buffer =
      (data ⟨degree-j.val,by omega⟩ a).buffer := by
  let b : Fin (degree+1) := ⟨degree-j.val,by omega⟩
  have diff : degree-b.val = j.val := by dsimp only [b]; omega
  have tie : input b = (history j.val).2 := by
    change (history (degree-b.val)).2 = _
    rw [diff]
  exact same_buffer_cast G a tie (data b a)

/-- The advance is measured at the actual inverse cutoff radius.
At the chosen band it is at most four room units, so the whole
closed cutoff ball (including its boundary) sees the plateau. -/
def present_flight_history {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (l : Fin levels) (d w : Pos) (width : (d:ℝ) = bandWidth par levels h (l.val+1))
    (room : 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (w:ℝ))
    (c : X) (inner : «D».support ⊆ closedBall c (4*(w:ℝ)))
    (outer : closedBall c (16*(w:ℝ)) ⊆ «D».domain)
    (data : ∀ j a, G.Coefficients a (input j))
    (live : ∀ j a, (data j a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (key : Kθ → Ang) (decode : Ang → P)
    (sd : ContDiff ℝ ∞ decode) (atKey : ∀ θ, decode (key θ) = θ.val)
    (a : I) (radius : G.radius a d = h^par.β)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n) :
    G.PacketPresentation pol T C degree a d key (flightWindow c w) := by
  apply G.present_history pol T C degree data a d key decode sd atKey (flightWindow c w)
  · intro x hx j
    rw [G.grade_buffer,live]
    rw [flight_window_support] at hx
    exact outer hx
  · intro z hz x _ lit
    rw [radius,cut] at lit
    let χ : ContDiffBump (0:X) := ⟨1,2,one_pos,by norm_num⟩
    change h^par.β • siteOffset d z x ∈ tsupport (χ : X → ℝ) at lit
    rw [χ.tsupport_eq] at lit
    exact flight_window_plateau c w d (Real.rpow_pos_of_pos hp par.β)
      (band_window_flight par pos hp small l d w width room) (inner hz) lit

/-- Assemble the original unit marks with signed, selected densities.
All labels use the same angular coordinates and the same centre mask. -/
def present_selected_flight {stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (l : Fin levels) (d w : Pos) (width : (d:ℝ) = bandWidth par levels h (l.val+1))
    (room : 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (w:ℝ))
    (c : X) (inner : «D».support ⊆ closedBall c (4*(w:ℝ)))
    (outer : closedBall c (16*(w:ℝ)) ⊆ «D».domain)
    (unit : ∀ a, G.Coefficients a unitIntensity)
    (tube : ∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (H : Fin (degree+1) → X → StrongDual ℝ S)
    (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : «D».domain), H j z.val = (history (degree-j.val)).1 z)
    (key : Kθ → Ang) (decode : Ang → P)
    (sd : ContDiff ℝ ∞ decode) (atKey : ∀ θ, decode (key θ) = θ.val)
    (radius : ∀ a, G.radius a d = h^par.β)
    (cut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n) :
    ∀ a, G.PacketPresentation pol T C degree a d key (flightWindow c w) :=
  fun a => G.present_flight_history pol T C degree par pos hp small l d w width room c inner outer
    (G.flightCoefficients pol T C degree unit geo H reg same)
    (fun j b => (G.flight_coefficients_same pol T C degree unit geo H reg same j b).1.trans
      (tube b)) key decode sd atKey a (radius a) (cut a)

#print axioms present_selected_flight
#print axioms flightCoefficients
#print axioms flight_coefficients_same
#print axioms grade_buffer
#print axioms present_flight_history

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
