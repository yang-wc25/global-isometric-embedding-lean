import CriticalEmbedding.Installation.AlgebraAudit
import CriticalEmbedding.Installation.Bridges
import CriticalEmbedding.Installation.IdentityAudit
import CriticalEmbedding.Installation.MetricAudit

/-!
Phase-one checks only. The declarations below are coefficient identities and
candidate interface definitions. This file contains no proved installation or
prescribed-metric endpoint and is not imported by the public theorem entry.
-/

#synth Lean.Grind.CommRing ℝ
#synth Lean.Grind.Field ℝ

#check CriticalEmbedding.Installation.WeightedJetBound
#check CriticalEmbedding.Installation.nativePosition
#check CriticalEmbedding.Installation.originalResidual
#check CriticalEmbedding.Installation.AlgebraAudit.mixedPairPayment (R := ℝ)
#check CriticalEmbedding.Installation.IdentityAudit.terminalIdentity (R := ℝ)

#print axioms CriticalEmbedding.Installation.AlgebraAudit.fourthDifferencePair
#print axioms CriticalEmbedding.Installation.AlgebraAudit.fourthDifferenceSquare
#print axioms CriticalEmbedding.Installation.AlgebraAudit.donorDeterminant
#print axioms CriticalEmbedding.Installation.AlgebraAudit.mixedPairPayment
#print axioms CriticalEmbedding.Installation.MetricAudit.stageSum_mul_left
#print axioms CriticalEmbedding.Installation.MetricAudit.finite_metric_balance
#print axioms CriticalEmbedding.Installation.MetricAudit.original_residual
#print axioms CriticalEmbedding.Installation.MetricAudit.weighted_original_residual
#print axioms CriticalEmbedding.Installation.IdentityAudit.terminalIdentity
