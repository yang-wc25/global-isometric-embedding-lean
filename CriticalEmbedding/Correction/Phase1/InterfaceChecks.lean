import GlobalEmbedding.Paper.FrameGramInverseIdentities
import GlobalEmbedding.Paper.FreeGramRightInverse
import GlobalEmbedding.Paper.IncrementsGramLinearizedMetric
import GlobalEmbedding.Offline.RepairMetricIdentity
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-!
# Correction: first-stage interface checks

Pinned paper: 60a95780c6dbbfca98a43b67b6837965cf17ff1d, lines 2508–3291.
This file checks actual reusable declarations and candidate definitions only.
It does not assert the finite correction theorem or the global embedding theorem.
The `Offline` source is a reuse candidate pending coordinator review; checking its
proof does not change its upstream acceptance status.

The geometric coefficient class, buffered atlas norms and quantitative smooth
Schwartz inverse still require the public interface freeze described in Phase1.
No result below may be substituted for those obligations.
-/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Manifold
open scoped ContDiff

namespace CriticalEmbedding.Correction.Phase1

universe uE uH uM

variable {E : Type uE} {H : Type uH} {M : Type uM}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Candidate tensor carrier; no assertion of smoothness or symmetry is implicit. -/
abbrev TensorSection := (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)

/-- The forcing in the finite correction is a symmetric tensor, not an arbitrary
bilinear form. The proposed smoothing adapter must preserve this property. -/
def IsSymmetricSection (T : TensorSection (I := I) (M := M)) : Prop :=
  ∀ x : M, (T x).IsSymm

abbrev SymmetricTensorSection :=
  {T : TensorSection (I := I) (M := M) // IsSymmetricSection (I := I) (M := M) T}

/-- The full linearized strain built from the actual map differentials.
This is `2 / μ * G(dF, dV)`, with the canonical target tangent casts.
The meaningful correction statement must separately assume `0 < μ` and smooth maps.
-/
def linearStrain {N : ℕ} (μ : ℝ)
    (F V : M → EuclideanSpace ℝ (Fin N)) : TensorSection (I := I) (M := M) :=
  fun x ↦ μ⁻¹ • GlobalEmbedding.Offline.metricCrossTerm (I := I) F V x

/-- The complete comparison residual in paper lines 2607–2609.
The same actual displacement occurs in both the linear and quadratic terms.
This definition proves no estimate and does not replace a tensor by its readings.
-/
def comparisonResidual {N : ℕ} (h μ : ℝ)
    (D : SymmetricTensorSection (I := I) (M := M))
    (F V : M → EuclideanSpace ℝ (Fin N)) : TensorSection (I := I) (M := M) :=
  h • D.val - linearStrain (I := I) μ F V - GlobalEmbedding.Paper.inducedMetric (I := I) V

/-- Condition (A), imposed only at fixed sampled sites. A smooth parameter family
of inverses is not asserted by this predicate. -/
def DiophantineRatio (ε r : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ i : ℤ, ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * r - (i : ℝ)|

/-- Exact diagonal floor proposed for the shifted Hermite curl.
Deriving it from `DiophantineRatio` also requires `λminus < 0` and the ratio
identity `r = λplus / |λminus|`. It is not supplied as an assumed instance. -/
def ShiftedCurlFloor (ε lambdaPlus lambdaMinus : ℝ) : Prop :=
  ∀ p q : ℕ,
    |lambdaMinus| * ε / ((p : ℝ) + 1) ^ 2 ≤
      |((p : ℝ) + 1) * lambdaPlus + ((q : ℝ) + 1) * lambdaMinus|

#check @GlobalEmbedding.Paper.frame_gram_inverse_identities
#check @GlobalEmbedding.Paper.freeGramRightInverse_spec
#check @GlobalEmbedding.Paper.freeGramRightInverse_contMDiffOn
#check @GlobalEmbedding.Paper.smooth_frame_gram_coefficients
#check @GlobalEmbedding.Paper.increments_gram_linearized_metric
#check @GlobalEmbedding.Offline.inducedMetric_add
#check @GlobalEmbedding.Offline.inducedMetric_actual_update
#check @SchwartzMap.one_add_le_sup_seminorm_apply
#check @AddChar.expect_eq_ite

-- These are proved upstream lemmas, not the unproved main theorem.
#print axioms GlobalEmbedding.Paper.frame_gram_inverse_identities
#print axioms GlobalEmbedding.Paper.freeGramRightInverse_spec
#print axioms GlobalEmbedding.Paper.freeGramRightInverse_contMDiffOn
#print axioms GlobalEmbedding.Paper.smooth_frame_gram_coefficients
#print axioms GlobalEmbedding.Paper.increments_gram_linearized_metric
#print axioms GlobalEmbedding.Offline.inducedMetric_add
#print axioms GlobalEmbedding.Offline.inducedMetric_actual_update
#print axioms SchwartzMap.one_add_le_sup_seminorm_apply
#print axioms AddChar.expect_eq_ite

end CriticalEmbedding.Correction.Phase1
