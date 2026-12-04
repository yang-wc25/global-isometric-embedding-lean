import GlobalEmbedding.Offline.ChartSeriesLimit
import GlobalEmbedding.Offline.RepairMetricIdentity
import GlobalEmbedding.Offline.LeastFiniteBlockSchedule
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Phase-one executable reuse check

This file checks the pinned, existing declarations and their transitive axioms.
It does not assert the analytic hypotheses needed by the new manuscript, and it
is not imported by the public theorem entry point. In particular, the existing
series theorem is only available after the actual physical increments, their
chart derivative bounds, and the original metric defect have been constructed.
The pinned export uses legacy imports; the checker uses the same import mode.
-/

#check GlobalEmbedding.Offline.smooth_repair_series_metric_limit
#check GlobalEmbedding.Offline.inducedMetric_actual_update
#check GlobalEmbedding.Offline.leastLegalExit
#check GlobalEmbedding.Offline.leastLegalExit_spec
#check GlobalEmbedding.Offline.leastLegalExit_le
#check GlobalEmbedding.Offline.leastWaitEntries_strictMono
#check summable_partition
#check summable_of_sum_range_le
#check Continuous.isClosedEmbedding
#check Bundle.ContMDiffRiemannianMetric.pos

#print axioms GlobalEmbedding.Offline.smooth_repair_series_metric_limit
#print axioms GlobalEmbedding.Offline.inducedMetric_actual_update
#print axioms GlobalEmbedding.Offline.leastLegalExit_spec
#print axioms GlobalEmbedding.Offline.leastLegalExit_le
#print axioms GlobalEmbedding.Offline.leastWaitEntries_strictMono
#print axioms summable_partition
#print axioms summable_of_sum_range_le
#print axioms Continuous.isClosedEmbedding
