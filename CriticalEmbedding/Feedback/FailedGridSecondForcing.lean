import CriticalEmbedding.Feedback.FailedPacketTaylorValue
import CriticalEmbedding.Feedback.GridTaylorValue

/-!
# The second forcing at a failed demand

The unpriced state supplies a Taylor point before any lattice is specified.
Each actual grid then supplies one cell and a nonzero diagonal direction.
For every first field at least half of the strict threshold is exceeded
by its Gram contribution or by the remaining second forcing, measured
with the same partition weight in both cases.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance failedGridFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance failedGridFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)

private theorem weighted_half_split {w G demand B : ℝ} (pos : 0 < w) (gram : 0 ≤ G)
    (heavy : B < |w*demand|) :
    B/2 < |w*(demand-G)| ∨ B/2 < w*G := by
  have tri := abs_add_le (w*(demand-G)) (w*G)
  rw [show w*(demand-G)+w*G = w*demand by ring,abs_of_nonneg (mul_nonneg pos.le gram)] at tri
  by_cases large : B/2 < w*G
  · exact Or.inr large
  exact Or.inl (by linarith only [heavy,tri,le_of_not_gt large])

/-- Evaluate the actual second forcing in a fixed direction. The Gram
term is the squared differential of the entire first field, including
its mean and its real modes. -/
theorem second_forcing_split_of_weighted_direction
    (T : SymTensor) (e : OpenPartialHomeomorph M X) (y v : X)
    {w B : ℝ} (pos : 0 < w)
    (heavy : B < |w * quarticPacketComponent e v v T.val y|) (A : QuarticWeight n M) :
    B/2 < |w * quarticPacketComponent e v v (quarticSecondForcing T A) y| ∨
      B/2 < w * ‖mvfderiv IM A.field (e.symm y) (inverseChartTangent e y v)‖^2 := by
  have actual : quarticPacketComponent e v v (quarticSecondForcing T A) y =
      quarticPacketComponent e v v T.val y -
        ‖mvfderiv IM A.field (e.symm y) (inverseChartTangent e y v)‖^2 := by
    exact congrArg (fun a : ℝ ↦ quarticPacketComponent e v v T.val y - a)
      (real_inner_self_eq_norm_sq (mvfderiv IM A.field (e.symm y) (inverseChartTangent e y v)))
  rw [actual]
  exact weighted_half_split pos (sq_nonneg _) heavy

private theorem weighted_demand_direction
    (T : SymTensor) (e : OpenPartialHomeomorph M X) (y : X)
    {w B : ℝ} (nonneg : 0 ≤ B) (heavy : B < ‖w • chartTensorField e T.val y‖) :
    ∃ v : X, v ≠ 0 ∧ B * ‖v‖^2 < |w * quarticPacketComponent e v v T.val y| := by
  let Q := chartComparisonDemand w e T y
  have symmetric (a b : X) : Q a b = Q b a := (chartComparisonDemand_isSymm w e T y).eq a b
  have found : ∃ v : X, B * ‖v‖^2 < |Q v v| := by
    by_contra none
    have quiet (v : X) : |Q v v| ≤ B * ‖v‖^2 := le_of_not_gt (fun loud ↦ none ⟨v,loud⟩)
    exact (not_lt_of_ge (norm_symmetric_bilinear_le_of_diagonal Q symmetric nonneg quiet)) heavy
  obtain ⟨v,loud⟩ := found
  refine ⟨v,?_,loud⟩
  intro zero
  subst v
  simpa only [map_zero,ContinuousLinearMap.zero_apply,norm_zero,
    show (0:ℝ)^2 = 0 by norm_num,mul_zero,abs_zero,lt_self_iff_false] using loud

variable [Fintype idx] [DecidableEq idx]

/-- The point is fixed before the mesh. The cell and direction are fixed
before the first field. The overlap price uses the atlas cardinality. -/
def GridSecondForcingAt (ag : BufferedScalarAtlas idx n M) (c : idx → X) (s : Pos)
    (T : SymTensor) (i : idx) (z : X) (B : ℝ) : Prop :=
  let x := (ag.nativeCharts c s i).symm z
  let L := (Fintype.card idx * 2^n : ℕ)
  let under := B / (ag.activeTaylorPrice^2 * (L:ℝ))
  ∀ (o : idx → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (stencil : ∀ j p, p ∈ tsupport (ag.part j) →
      gridCardinalStencil (nativeChart (ag.nativeCharts c s j) (o j) mesh p) ⊆ box),
    let P := physicalGridPartition ag c s o mesh box stencil
    ∃ a : (Finset.univ ×ˢ box : Finset (idx × (Fin n → ℤ))),
      let j := a.val.1
      let e := ag.nativeCharts c s j
      let y := e x
      let w := P a x
      0 < w ∧ (∀ d, P d x ≤ w) ∧ 1 ≤ (L:ℝ) * w ∧
      x ∈ nativeGridWindow e e.source (o j) mesh a.val.2 ∧ e.symm y = x ∧
      y ∈ physicalGridSourceBody ag c s o mesh j a.val.2 ∧
      Metric.ball y ag.radius ⊆ ag.observationSet c s j ∧
      under < ‖w • chartTensorField e T.val y‖ ∧
      ∃ v : X, v ≠ 0 ∧ under * ‖v‖^2 < |w * quarticPacketComponent e v v T.val y| ∧
        ∀ A : QuarticWeight n M,
          (under * ‖v‖^2)/2 < |w * quarticPacketComponent e v v (quarticSecondForcing T A) y| ∨
          (under * ‖v‖^2)/2 < w * ‖mvfderiv IM A.field (e.symm y) (inverseChartTangent e y v)‖^2

/-- Read a supplied Taylor witness without reselecting its point. -/
theorem grid_second_forcing_of_taylor_value (ag : BufferedScalarAtlas idx n M)
    (c : idx → X) (s : Pos) (hs : (s:ℝ) ≤ 1) (T : SymTensor)
    (i : idx) (z : X) (inside : z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius)
    {B : ℝ} (nonneg : 0 ≤ B)
    (heavy : B < ‖chartTensorField (ag.nativeCharts c s i) T.val z‖) :
    GridSecondForcingAt ag c s T i z B := by
  unfold GridSecondForcingAt
  intro x L under o mesh box stencil P
  obtain ⟨a,pos,maximal,paid,_,room,same,body,ball,tensor,_⟩ :=
    exists_grid_taylor_value ag c s o mesh box stencil hs i z inside
  refine ⟨a,?_⟩
  intro j e y w
  have value : under < ‖w • chartTensorField e T.val y‖ := tensor T.val B heavy
  have live : 0 ≤ under :=
    div_nonneg nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  obtain ⟨v,hv,loud⟩ := weighted_demand_direction T e y live value
  exact ⟨pos,maximal,paid,room,same,body,ball,value,v,hv,loud,
    second_forcing_split_of_weighted_direction T e y v pos loud⟩

variable [T2Space M] {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- The weighted alternative follows from the absence of the four
separately priced fields of the failed state. -/
theorem PhysicalIterationStandard.grid_second_forcing_of_unpriced_weights
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (slot : (ε:ℝ) ≤ (fee 1:ℝ))
    (missing : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee W) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    let B := (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ)
    ∃ i z, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧
      B < ‖chartTensorField (site.chart i) site.demand.val z‖ ∧
      GridSecondForcingAt ag c s site.demand i z B := by
  intro site B
  obtain ⟨i,z,inside,heavy⟩ := PhysicalIterationStandard.taylor_value_of_unpriced_weights
    (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry β positive fine
    windows ε small K fee slot missing
  have nonneg : 0 ≤ B := mul_nonneg (demandValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  exact ⟨i,z,inside,heavy,
    grid_second_forcing_of_taylor_value ag c s hs site.demand i z inside nonneg heavy⟩

/-- The same conclusion for a failed packet with the original comparison
and velocity prices, at its own recorded exponent and amplitude. -/
theorem PhysicalIterationStandard.grid_second_forcing_of_packet_failure
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (slot : (ε:ℝ) ≤ (fee r 1:ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    let B := (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ)
    ∃ i z, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧
      B < ‖chartTensorField (site.chart i) site.demand.val z‖ ∧
      GridSecondForcingAt ag c s site.demand i z B := by
  intro site B
  obtain ⟨i,z,inside,heavy⟩ := PhysicalIterationStandard.taylor_value_of_packet_failure
    (budget:=budget) (hg:=hg) K fee prices smooth hμ hμ₁ std entry β positive fine
    windows ε small slot missing
  have nonneg : 0 ≤ B := mul_nonneg (demandValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  exact ⟨i,z,inside,heavy,
    grid_second_forcing_of_taylor_value ag c s hs site.demand i z inside nonneg heavy⟩

#print axioms second_forcing_split_of_weighted_direction
#print axioms GridSecondForcingAt
#print axioms grid_second_forcing_of_taylor_value
#print axioms PhysicalIterationStandard.grid_second_forcing_of_unpriced_weights
#print axioms PhysicalIterationStandard.grid_second_forcing_of_packet_failure

end CriticalEmbedding.Convergence
end
