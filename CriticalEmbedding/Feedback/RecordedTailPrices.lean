import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-!
# Individual prices for the four quadratic remainder coefficients

Work at an observation of the actual recorded weights. Each coefficient
uses its own pair of movement prices. In particular a zero movement price
removes just the products containing that index.
-/

noncomputable section
open Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {n r : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Tensor" => TensorSection (I:=IM) (M:=M)

private theorem cancel_weight_degree {h β price K : ℝ} (i : Fin 4)
    (hp : 0 < h) (small : h ≤ 1) (width : 2*β ≤ blockExponent r/4096) (nn : 0 ≤ K)
    (paid : |Real.sqrt h|^(i.val+1)*price ≤ K *
      (h^(((i.val:ℝ)+1)/2-1/40)*(h^(blockExponent r+2*β))^(-3*(i.val:ℝ)/2))) :
    price ≤ K*h^(-(1/20):ℝ) := by
  have bound := paid.trans (mul_le_mul_of_nonneg_left
    (quartic_coefficient_power r i hp small width) nn)
  apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr (Real.sqrt_pos.mpr hp).ne') (i.val+1))
  refine bound.trans_eq ?_
  have power : (1/2:ℝ)*((i.val+1:ℕ):ℝ) + -(1/20) = ((i.val:ℝ)+1)/2-1/20 := by
    push_cast
    ring
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le,
    mul_left_comm,← Real.rpow_add hp,power]

/-- Cancel the actual weight factor against the derivative bound on
the native chart. No projection to a replacement field is taken. -/
theorem recorded_velocity_price
    {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ β : ℝ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    {K fee : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights ag c s hs b g Fstar σ r β p K fee W)
    (width : 2*β ≤ blockExponent r/4096)
    (a : idx) (z : X) (hz : z ∈ ag.observationSet c s a) (i : Fin 4) :
    let e := (TransferAtlas.ofBufferedScalarAtlas ag c s hs).chart a
    let Q := QuarticPacketFamily.ofWeights W
    ‖modelVelocity (I:=IM) (Q.field i) (e.symm z) (inverseChartTangent e z)‖ ≤
      (K i:ℝ) * p.amplitude^(-(1/20):ℝ) := by
  intro e Q
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have target : z ∈ e.target := (atlas.regular a).2.2 hz
  have chart : e ∈ IsManifold.maximalAtlas IM ∞ M := atlas.maximal a
  let δ := p.amplitude^(blockExponent r + 2*β)
  obtain ⟨ticket⟩ := paid i a z hz
  have table := (Q.native_bound i e chart z target ((b (r+1)).grade+2)
    δ (Real.rpow_nonneg p.positive.le _) ticket.meanPrice ticket.packetPrice
      ticket.mean ticket.packet).2
  have value := table.2 0 (Nat.zero_le _)
  rw [pow_zero,one_mul,iteratedFDerivWithin_of_isOpen 0 e.open_target target,
    norm_iteratedFDeriv_zero,fderivWithin_of_isOpen e.open_target target] at value
  have literal : modelVelocity (I:=IM) (Q.field i) (e.symm z) (inverseChartTangent e z) =
      fderiv ℝ (Q.field i ∘ (e.symm : X → M)) z := by
    apply ContinuousLinearMap.ext
    intro u
    exact (fderiv_chart_repr_apply (Q.field i) e chart target
      ((Q.field_smooth i).contMDiffAt.mdifferentiableAt (by norm_num)) u).symm
  rw [literal]
  exact value.trans (cancel_weight_degree i p.positive p.small.le width (K i).property ticket.degree)

/-- Coefficients of degrees five through eight in the exact quadratic
remainder of the quartic displacement. -/
def QuarticPacketFamily.observedTail (Q : QuarticPacketFamily n M) : Fin 4 → Tensor :=
  ![metricCrossTerm (I:=IM) (Q.field 0) (Q.field 3) +
      metricCrossTerm (I:=IM) (Q.field 1) (Q.field 2),
    metricCrossTerm (I:=IM) (Q.field 1) (Q.field 3) + inducedMetric (I:=IM) (Q.field 2),
    metricCrossTerm (I:=IM) (Q.field 2) (Q.field 3), inducedMetric (I:=IM) (Q.field 3)]

def quadraticTailPrice (K : Fin 4 → ℝ≥0) : Fin 4 → ℝ :=
  ![2*(K 0:ℝ)*K 3 + 2*(K 1:ℝ)*K 2, 2*(K 1:ℝ)*K 3 + (K 2:ℝ)^2,
    2*(K 2:ℝ)*K 3,(K 3:ℝ)^2]

private theorem observedTail_bound (Q : QuarticPacketFamily n M) (K : Fin 4 → ℝ≥0)
    (x : M) (J : X →L[ℝ] TangentSpace IM x) (u v : X) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (loss : ℝ) (paid : ∀ i, ‖modelVelocity (I:=IM) (Q.field i) x J‖ ≤ (K i:ℝ)*loss)
    (k : Fin 4) :
    |Q.observedTail k x (J u) (J v)| ≤ quadraticTailPrice K k * loss^2 := by
  have cross (i j : Fin 4) :
      |metricCrossTerm (I:=IM) (Q.field i) (Q.field j) x (J u) (J v)| ≤
        (2*(K i:ℝ)*K j) * loss^2 := by
    have cost := abs_metricCrossTerm_apply_le (Q.field i) (Q.field j) x J u v
    rw [hu,hv,mul_one,mul_one] at cost
    have nn := (norm_nonneg _).trans (paid i)
    exact cost.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (paid i) (by norm_num : (0:ℝ) ≤ 2))
      (paid j) (norm_nonneg _) (mul_nonneg (by norm_num) nn)).trans_eq (by ring))
  have gram (i : Fin 4) :
      |inducedMetric (I:=IM) (Q.field i) x (J u) (J v)| ≤ (K i:ℝ)^2 * loss^2 := by
    let T := modelVelocity (I:=IM) (Q.field i) x J
    have first : ‖T u‖ ≤ (K i:ℝ)*loss := (T.le_opNorm u).trans (by rw [hu,mul_one]; exact paid i)
    have second : ‖T v‖ ≤ (K i:ℝ)*loss := (T.le_opNorm v).trans (by rw [hv,mul_one]; exact paid i)
    change |inner ℝ (T u) (T v)| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul first second (norm_nonneg _) ((norm_nonneg _).trans first)).trans_eq (by ring))
  fin_cases k
  · change |metricCrossTerm (I:=IM) (Q.field 0) (Q.field 3) x (J u) (J v) +
        metricCrossTerm (I:=IM) (Q.field 1) (Q.field 2) x (J u) (J v)| ≤
      (2*(K 0:ℝ)*K 3 + 2*(K 1:ℝ)*K 2) * loss^2
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (cross 0 3) (cross 1 2))
  · change |metricCrossTerm (I:=IM) (Q.field 1) (Q.field 3) x (J u) (J v) +
        inducedMetric (I:=IM) (Q.field 2) x (J u) (J v)| ≤
      (2*(K 1:ℝ)*K 3 + (K 2:ℝ)^2) * loss^2
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (cross 1 3) (gram 2))
  · exact cross 2 3
  · exact gram 3

/-- The two paired velocities cost at most a tenth of a power of the
incoming amplitude, with each price still at its original degree. -/
theorem recorded_tail_price
    {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ β : ℝ}
    {p : PhysicalIterationState (n:=n) (M:=M)}
    {K fee : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights ag c s hs b g Fstar σ r β p K fee W)
    (width : 2*β ≤ blockExponent r/4096)
    (a : idx) (z : X) (hz : z ∈ ag.observationSet c s a)
    (u v : X) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : Fin 4) :
    let e := (TransferAtlas.ofBufferedScalarAtlas ag c s hs).chart a
    let Q := QuarticPacketFamily.ofWeights W
    let J := inverseChartTangent e z
    |Q.observedTail k (e.symm z) (J u) (J v)| ≤ quadraticTailPrice K k * p.amplitude^(-(1/10):ℝ) := by
  intro e Q J
  have bound := observedTail_bound Q K (e.symm z) J u v hu hv (p.amplitude^(-(1/20):ℝ))
    (recorded_velocity_price paid width a z hz) k
  rwa [← Real.rpow_mul_natCast p.positive.le,
    show (-(1/20):ℝ)*((2:ℕ):ℝ) = -(1/10) by norm_num] at bound

#print axioms recorded_velocity_price
#print axioms recorded_tail_price
end CriticalEmbedding.Convergence
end
