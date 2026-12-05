import Initialization.Assembly.AtlasCjNorm
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic

/-! Actual finite-atlas C^j convergence from the same finite family of jet prices.

The norm is the existing pinned export's literal maximum of chart C^j norms.
The index set and the chart domains are fixed independently of j and the
physical iteration. Geometric coverage is supplied by CompactObservationAtlas.
-/

noncomputable section
open Filter Set
open scoped BigOperators Topology

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- A finite sum over the chosen charts and every derivative through order j.
It includes order zero and is zero on an empty atlas. -/
def finiteAtlasJetPrice (b : ι → ℕ → ℕ → ℝ) (j l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), ∑ i, b i k l

theorem finiteAtlasJetPrice_nonneg (b : ι → ℕ → ℕ → ℝ)
    (hb0 : ∀ i k l, 0 ≤ b i k l) (j l : ℕ) :
    0 ≤ finiteAtlasJetPrice b j l := by
  apply Finset.sum_nonneg
  intro k _
  exact Finset.sum_nonneg fun i _ => hb0 i k l

/-- The finite observing atlas is selected once, so each fixed derivative
order has a genuine common scalar bound tending to zero. -/
theorem finiteAtlasJetPrice_tendsto (b : ι → ℕ → ℕ → ℝ)
    (hlim : ∀ i k, Tendsto (b i k) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (finiteAtlasJetPrice b j) atTop (𝓝 0) := by
  have horder (k : ℕ) : Tendsto (fun l => ∑ i, b i k l) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => hlim i k)
  change Tendsto (fun l => ∑ k ∈ Finset.range (j+1), ∑ i, b i k l) atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.range (j+1)) (fun k _ => horder k)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual exported finite-atlas norm is controlled by actual derivative
operator norms on the same domains. No smoothness or nonempty-domain premise
is smuggled into this norm comparison. -/
theorem finiteAtlasCjNorm_le_jet_prices (f : ℕ → ι → E → V)
    (W : ι → Set E) (b : ι → ℕ → ℕ → ℝ)
    (hb0 : ∀ i k l, 0 ≤ b i k l)
    (hjet : ∀ i k l y, y ∈ W i → ‖iteratedFDeriv ℝ k (f l i) y‖ ≤ b i k l)
    (j l : ℕ) :
    GlobalEmbedding.Initialization.finiteAtlasCjNorm j (f l) W ≤ finiteAtlasJetPrice b j l := by
  classical
  apply GlobalEmbedding.Initialization.finiteAtlasCjNorm_le_sum_of_jet_bounds
    j (f l) W (fun k => ∑ i, b i k l)
  · intro k
    exact Finset.sum_nonneg fun i _ => hb0 i k l
  · intro i k _ y hy
    exact (hjet i k l y hy).trans
      (Finset.single_le_sum (fun r _ => hb0 r k l) (Finset.mem_univ i))

/-- A fixed finite family of genuine all-order jet estimates gives convergence
of the literal C^j atlas norm for each j, including j=0. -/
theorem finiteAtlasCjNorm_tendsto_zero_of_jet_prices (f : ℕ → ι → E → V)
    (W : ι → Set E) (b : ι → ℕ → ℕ → ℝ)
    (hb0 : ∀ i k l, 0 ≤ b i k l)
    (hjet : ∀ i k l y, y ∈ W i → ‖iteratedFDeriv ℝ k (f l i) y‖ ≤ b i k l)
    (hlim : ∀ i k, Tendsto (b i k) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun l => GlobalEmbedding.Initialization.finiteAtlasCjNorm j (f l) W)
      atTop (𝓝 0) :=
  squeeze_zero
    (fun l => GlobalEmbedding.Initialization.finiteAtlasCjNorm_nonneg j (f l) W)
    (finiteAtlasCjNorm_le_jet_prices f W b hb0 hjet j)
    (finiteAtlasJetPrice_tendsto b hlim j)

end CriticalEmbedding.NewBatch09
