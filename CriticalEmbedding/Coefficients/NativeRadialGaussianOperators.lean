import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.Convergence.Smoothing.ChartTensorSmoothing

/-!
# Operator norms used by the Gaussian sheet and its two Hessians

Open this scope only where a Gaussian tuple is differentiated.  Both
Hessian slots use the norm of a map into the same strong dual that
occurs in the frequency slot.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativeRadialOperators

open Convergence.Smoothing

variable {d : ℕ}
local notation "X" => CriticalEmbedding.E d

abbrev dualNorm : NormedAddCommGroup (StrongDual ℝ X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂:=RingHom.id ℝ) (E:=X) (F:=ℝ)

abbrev dualSeminorm : SeminormedAddCommGroup (StrongDual ℝ X) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ) (E:=X) (F:=ℝ)

attribute [scoped instance 2300] dualNorm dualSeminorm

abbrev dualSpace : NormedSpace ℝ (StrongDual ℝ X) :=
  ContinuousLinearMap.toNormedSpace (𝕜':=ℝ) (σ₁₂:=RingHom.id ℝ) (E:=X) (F:=ℝ)

attribute [scoped instance 2300] dualSpace

abbrev formNorm : NormedAddCommGroup (ChartForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂:=RingHom.id ℝ) (E:=X) (F:=StrongDual ℝ X)

abbrev formSeminorm : SeminormedAddCommGroup (ChartForm X) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ) (E:=X) (F:=StrongDual ℝ X)

attribute [scoped instance 2300] formNorm formSeminorm

abbrev formSpace : NormedSpace ℝ (ChartForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜':=ℝ) (σ₁₂:=RingHom.id ℝ) (E:=X) (F:=StrongDual ℝ X)

attribute [scoped instance 2300] formSpace

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.NativeRadialOperators
