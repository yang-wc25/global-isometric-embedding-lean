module

public import CriticalEmbedding.NewBatch01.RankClosure
public import CriticalEmbedding.NewBatch01.RankFactorization
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Analytic continuation from an ordinary Schur patch

At a fixed real material mark, multiply two rectangular factors to parametrize the
entire determinantal cone. The inverse image of the centered product of balls is
star-convex. Analytic uniqueness on this parameter domain transports vanishing on
one nonempty ordinary patch to every lower-rank point in the original balls.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Matrix.Norms.Frobenius Topology

namespace CriticalEmbedding.NewBatch01

/-- The matrix block with its free coordinates at a fixed material mark. -/
abbrev SchurPoint (r d : ℕ) := Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)

/-- Both rectangular factors and the unrestricted free coordinates. -/
abbrev SchurFactors (r k d : ℕ) :=
  (Matrix (Fin r) (Fin k) ℝ × Matrix (Fin k) (Fin r) ℝ) × (Fin d → ℝ)

/-- A centered Frobenius ball in the Schur block times a centered ball in the free variables. -/
def schurBall (r d : ℕ) (ρ δ : ℝ) : Set (SchurPoint r d) :=
  {x | ‖x.1‖ < ρ ∧ ‖x.2‖ < δ}

/-- The real factor map retains all free coordinates. -/
def schurFactorMap {r k d : ℕ} (z : SchurFactors r k d) : SchurPoint r d :=
  (z.1.1 * z.1.2, z.2)

theorem isOpen_schurBall (r d : ℕ) (ρ δ : ℝ) : IsOpen (schurBall r d ρ δ) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)

theorem analyticAt_schurFactorMap {r k d : ℕ} (z : SchurFactors r k d) :
    AnalyticAt ℝ (schurFactorMap (r := r) (k := k) (d := d)) z := by
  let B : Matrix (Fin r) (Fin k) ℝ →ₗ[ℝ]
      Matrix (Fin k) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ := mulLinearMap ℝ
  have hB := B.toContinuousBilinearMap.analyticAt_bilinear z.1
  exact (hB.comp (ContinuousLinearMap.fst ℝ _ _ |>.analyticAt z)).prod
    (ContinuousLinearMap.snd ℝ _ _ |>.analyticAt z)

/-- Multiplication is quadratic and the free coordinates are linear under radial
contraction. Both norms decrease along the segment to the origin. -/
theorem starConvex_schurFactorMap_preimage {r k d : ℕ} (ρ δ : ℝ) :
    StarConvex ℝ (0 : SchurFactors r k d) (schurFactorMap ⁻¹' schurBall r d ρ δ) := by
  intro z hz a b ha hb hab
  rw [smul_zero, zero_add]
  have hb1 : b ≤ 1 := by linarith
  have hscale : b * b ≤ 1 := (mul_le_mul hb1 hb1 hb zero_le_one).trans_eq (one_mul 1)
  change ‖(b • z.1.1) * (b • z.1.2)‖ < ρ ∧ ‖b • z.2‖ < δ
  change ‖z.1.1 * z.1.2‖ < ρ ∧ ‖z.2‖ < δ at hz
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hb hb), Real.norm_of_nonneg hb]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hscale).trans_lt hz.1,
    (mul_le_of_le_one_left (norm_nonneg _) hb1).trans_lt hz.2⟩

/-- In the actual centered product of balls, real analyticity and vanishing on a
nonempty relatively open ordinary patch force vanishing on the whole rank cone.
The open set `O` represents the patch in the ambient Schur chart. -/
theorem analytic_zero_on_schurCone_of_ordinary_patch {r d : ℕ} {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (f : SchurPoint r d → ℝ)
    (hf : AnalyticOnNhd ℝ f (schurBall r d ρ δ))
    {O : Set (SchurPoint r d)} (hO : IsOpen O)
    (hne : ∃ x ∈ O ∩ schurBall r d ρ δ, x.1.rank = r - 2)
    (hz : ∀ x ∈ O ∩ schurBall r d ρ δ, x.1.rank = r - 2 → f x = 0) :
    ∀ x ∈ schurBall r d ρ δ, x ∈ schurCone r d → f x = 0 := by
  let T := schurFactorMap (r := r) (k := r - 2) (d := d)
  let D := T ⁻¹' schurBall r d ρ δ
  have hT (z) : AnalyticAt ℝ T z := analyticAt_schurFactorMap z
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun z => (hT z).continuousAt
  have him (z : SchurFactors r (r - 2) d) : T z ∈ schurCone r d := by
    change (z.1.1 * z.1.2).rank ≤ r - 2
    exact (Matrix.rank_mul_le_left _ _).trans (z.1.1.rank_le_width)
  have lift (x : SchurPoint r d) (hx : x ∈ schurCone r d) : ∃ z, T z = x := by
    obtain ⟨U, V, hUV⟩ := exists_rank_factorization x.1 hx
    exact ⟨((U,V),x.2), Prod.ext hUV rfl⟩
  have hlocal (x : SchurPoint r d) (hx : x ∈ O ∩ schurBall r d ρ δ)
      (hr : x ∈ schurCone r d) : f x = 0 := by
    have hc := schurCone_mem_closure_ordinary (hO.inter (isOpen_schurBall r d ρ δ)) hx hr
    exact (hf x hx.2).continuousAt.continuousWithinAt.eq_const_of_mem_closure hc
      (fun y hy => hz y hy.1 hy.2)
  obtain ⟨x₀,hx₀,hr₀⟩ := hne
  obtain ⟨z₀,hz₀⟩ := lift x₀ hr₀.le
  have hzD : z₀ ∈ D := by
    change T z₀ ∈ schurBall r d ρ δ
    exact hz₀.symm ▸ hx₀.2
  have hneigh : f ∘ T =ᶠ[𝓝 z₀] 0 := by
    have hmem : T z₀ ∈ O ∩ schurBall r d ρ δ := hz₀.symm ▸ hx₀
    filter_upwards [(hO.inter (isOpen_schurBall r d ρ δ)).preimage hTc |>.mem_nhds hmem]
      with z hz
    exact hlocal _ hz (him z)
  have ha : AnalyticOnNhd ℝ (f ∘ T) D := fun z h => (hf (T z) h).comp (hT z)
  have hzero : (0 : SchurFactors r (r-2) d) ∈ D := by
    change ‖(0 : Matrix (Fin r) (Fin (r-2)) ℝ) * (0 : Matrix (Fin (r-2)) (Fin r) ℝ)‖ < ρ ∧ ‖(0 : Fin d → ℝ)‖ < δ
    simpa using And.intro hρ hδ
  have hconn : IsPreconnected D :=
    ((starConvex_schurFactorMap_preimage ρ δ).isPathConnected hzero).isConnected.isPreconnected
  have hglobal := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hzD hneigh
  intro x hx hr
  obtain ⟨z,rfl⟩ := lift x hr
  exact hglobal hx

end CriticalEmbedding.NewBatch01
