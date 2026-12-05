import CriticalEmbedding.NewBatch04.SphereNormalSymbolCompact
import CriticalEmbedding.SignedPencils.P02.CompactCommutators
import Mathlib.Topology.Sequences

/-! The compact multiplicative defect for arbitrary continuous scalar sphere symbols. -/

noncomputable section

namespace CriticalEmbedding.NewBatch04

open Filter
open scoped Topology

theorem sphereToeplitz_continuous_defect_compact {m : ℕ} (hm : 0 < m)
    (f g : C(ComplexUnitSphere m, ℂ)) :
    IsCompactOperator
      (sphereToeplitz hm f * sphereToeplitz hm g - sphereToeplitz hm (f * g)) := by
  let : CompleteSpace (SphereHardySpace hm) := by
    change CompleteSpace (spherePolynomialLp hm).range.topologicalClosure
    infer_instance
  let P := (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).toSubalgebra.toSubmodule
  have hd : Dense (P : Set C(ComplexUnitSphere m, ℂ)) := by
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    change (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).toSubalgebra.toSubmodule.topologicalClosure = ⊤
    rw [sphereCoordinates_adjoin_eq_span_normalSymbols, sphereNormalSymbolSpan_dense]
  obtain ⟨a, ha, hfa⟩ := mem_closure_iff_seq_limit.mp (hd f)
  obtain ⟨b, hb, hgb⟩ := mem_closure_iff_seq_limit.mp (hd g)
  let T := sphereToeplitz hm
  apply CriticalEmbedding.SignedPencils.P02.compact_multiplicative_defect_of_tendsto
    ((T.continuous.tendsto f).comp hfa)
    ((T.continuous.tendsto g).comp hgb)
    ((T.continuous.tendsto (f * g)).comp (hfa.mul hgb))
  exact Eventually.of_forall (fun n => sphereToeplitz_adjoin_defect_compact hm
    (a n) (b n) (ha n) (hb n))

end CriticalEmbedding.NewBatch04
