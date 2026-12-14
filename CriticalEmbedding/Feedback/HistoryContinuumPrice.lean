import CriticalEmbedding.Feedback.HistoryCutSource
import CriticalEmbedding.Feedback.HistoryDiagonalRemainder
import CriticalEmbedding.Feedback.FlightCompactRows
import CriticalEmbedding.Feedback.FlightDiagonalIntegral

/-! A continuum price for one original signed grade. All numerical
charges are fixed using the stress tensor, primitive derivative bounds
and angular mass. The positive width and cutoff are picked only after
these charges. Compactness of the observation ball contributes no
factor to this price. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev contMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev contMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev contMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] contMapNorm contMapSeminorm contMapSpace

private abbrev contMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev contMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := contMapNorm A B
  infer_instance

attribute [local instance 2300] contMapOpNorm contMapTopology

private abbrev contDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] contDualSeminorm

private abbrev contFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev contFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] contFormNorm contFormSeminorm

private abbrev contFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] contFormSpace

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]


/-- Pay the single-label continuum charge before any choice of angle
set, Gaussian family, band scales, mark or chart. -/
def continuumGradeFee (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate L mass : ℝ) (hc : 0 < rate) (m q N : ℕ) : ℝ :=
  let depth := m+(q+1)
  let B := flightSourcePrice tensor rate L hc depth
  let T := groundTailFee (flightStressReader tensor) rate L hc depth N
  diagonalHistoryFee q N (rate/2) (B*mass) (T*mass)*normalEnvelopeMass n (((rate/2)/2)/2)

theorem continuum_grade_nonneg (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate L mass : ℝ) (hc : 0 < rate) (hL : 0 ≤ L) (hm : 0 ≤ mass) (m q N : ℕ) :
    0 ≤ continuumGradeFee tensor rate L mass hc m q N :=
  mul_nonneg (diagonal_history_nonneg _ _ _ _ _
    (mul_nonneg (flight_source_price_nonneg tensor rate L hc (m+(q+1)) hL) hm)
    (mul_nonneg (ground_tail_fee_nonneg (flightStressReader tensor) rate L hc (m+(q+1)) N hL) hm))
    (normalEnvelopeMass_nonneg ..)

#print axioms continuum_grade_nonneg

variable {k : ℕ} {«ι» M I P : Type*} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable {G : SpatialGaussianFamily A I} {a : I} {t : MeanIntensityField A}
local notation "Z" => P × (ℝ × X)

/-- Derive the integrated price from the primitive mark and signed
density. Both the angular and spatial integrations use the original
measures. The compact integral rows only justify differentiation. -/
theorem Coefficients.continuum_grade_price (E₀ : G.Coefficients a t)
    (pol : ∀ b, GaussianSourcePlan.EnergyAgreement (G.plan b) (G.measureData b))
    (l : Fin (G.menu a).size) (single : (G.menu a).size = 1)
    (transport : G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (rate D₀ L mass : ℝ) (hc : 0 < rate)
    (law : G.law₀.real univ ≤ mass)
    (cut : (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : (G.menu a).coordinate = (groundParameterMenu n rate L hc).coordinate)
    (grade : (G.menu a).grade = fun _ => 0)
    (powers : (G.menu a).multi = fun _ _ => 0)
    (v w d : Pos) (small : (v:ℝ) ≤ 1) (narrow : (d:ℝ)/(v:ℝ) ≤ 1)
    (cap : (d:ℝ) ≤ (G.plan a).cap) (radius : G.radius a d ∈ Ioc (0:ℝ) 1)
    (flight : (d:ℝ)*(2/G.radius a d) ≤ (w:ℝ))
    (tube : E₀.buffer = (Prod.snd : ℝ × X → X) ⁻¹' «D».domain)
    (centre : X) (inner : «D».support ⊆ closedBall centre (8*(w:ℝ)))
    (outer : closedBall centre (16*(w:ℝ)) ⊆ «D».domain)
    (m ℓ q N : ℕ) (f : X → ℝ) (sf : ContDiff ℝ ∞ f)
    (same : ∀ p : Z, (v:ℝ)^ℓ*E₀.density p = f p.2.2)
    (paid : WeightedJetBound (m+(q+1)) v «D».domain f D₀)
    (germ : ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ᶠ p in 𝓝 (θ.val,(s,x)),
      (E₀.raw p).width = p.2.1 ∧ (E₀.raw p).weight = 1)
    (shape : WeightedJetBound (m+(q+1)) v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ «D».domain}
      (flightRawShape l E₀.raw) L)
    (floor : ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ «D».domain, ∀ y : X,
      rate*‖y‖^2 ≤ (E₀.raw (θ.val,(s,x))).damping y y) :
    let O := ball centre (10*(w:ℝ))
    let mother := G.mother pol a
    let fee := continuumGradeFee «D».stress rate (max (max 1 D₀) L) mass hc m q N
    (∀ z ∈ O, Integrable (fun y => (mother.atNativeCenter z).physicalAmplitude t y d)
      mother.nativeMeasure) ∧
    ForcingJet m v O «D».support (fun x =>
      let src := mother.atNativeCenter x
      (v:ℝ)^ℓ • (src.transport (∫ y, src.physicalAmplitude t y d ∂src.nativeMeasure) -
        ∑ r ∈ Finset.range (q+1), (d:ℝ)^r • src.toTaylor.coefficient t r))
      (fee*(((d:ℝ)/(v:ℝ))^(q+1)+(G.radius a d)^N)) := by
  intro O mother fee
  let depth := m+(q+1)
  let R := max (max 1 D₀) L
  let B := flightSourcePrice «D».stress rate R hc depth
  let T := groundTailFee (flightStressReader «D».stress) rate R hc depth N
  let gain := ((d:ℝ)/(v:ℝ))^(q+1)+(G.radius a d)^N
  have hm : 0 ≤ mass := measureReal_nonneg.trans law
  have nn : 0 ≤ R := zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _))
  have bn : 0 ≤ B := flight_source_price_nonneg _ _ _ _ _ nn
  have tn : 0 ≤ T := ground_tail_fee_nonneg _ _ _ _ _ _ nn
  have ng : 0 ≤ gain := add_nonneg (pow_nonneg (div_nonneg d.property.le v.property.le) _)
    (pow_nonneg radius.1.le _)
  have cover : «D».support ⊆ O := by
    intro z hz
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (inner hz))
      (by linarith only [w.property]))
  have inside : O ⊆ «D».domain := by
    intro x hx
    exact outer (Metric.mem_closedBall.mpr (le_trans (Metric.mem_ball.mp hx).le
      (by linarith only [w.property])))
  have ds := ((div_le_one v.property).mp narrow).trans small
  have narrow_s (s : ℝ) (hs : s ∈ Icc (0:ℝ) (d:ℝ)) : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans ds
  have hd : (d:ℝ) ∈ Icc (0:ℝ) (d:ℝ) := ⟨d.property.le,le_rfl⟩
  have raw (s : ℝ) (hs : s ∈ Icc (0:ℝ) (d:ℝ)) :=
    E₀.ground_source_price l single transport rate D₀ L hc cut coords grade powers
      v small depth ℓ f sf same paid s (narrow_s s hs) (germ s hs) shape (floor s hs)
  have tail := E₀.prior_cut_remainder l single transport rate D₀ L hc cut coords grade powers
    v small depth ℓ f sf same paid d (narrow_s d hd) (germ d hd) shape (floor d hd)
    N law (G.radius a d) radius
  have estimate := E₀.history_diagonal_remainder pol transport v w d narrow cap cut radius.1 flight
    tube centre inner outer ℓ q N m (half_pos hc) bn (mul_nonneg tn hm) law raw
    (fun x hx y b hb => tail x hx y b (hb.trans (Nat.le_add_right m (q+1))))
  have rows := E₀.physical_flight_rows pol w d cap cut radius.1 flight tube centre outer
  have diag := diagonal_history_nonneg q N (rate/2) (B*mass) (T*mass)
    (mul_nonneg bn hm) (mul_nonneg tn hm)
  have final := G.flight_diagonal_integral pol a t E₀ O cover inside v d ℓ m q
    (mul_nonneg diag ng) (half_pos (half_pos (half_pos hc))) rows estimate
  rw [mul_right_comm _ gain (normalEnvelopeMass n (((rate/2)/2)/2))] at final
  exact final

#print axioms Coefficients.continuum_grade_price
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
