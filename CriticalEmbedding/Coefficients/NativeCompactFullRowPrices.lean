import CriticalEmbedding.Coefficients.NativeCompactKernelRecovery
import CriticalEmbedding.Coefficients.NativeCompactMeanReaderPrices
import CriticalEmbedding.Convergence.Smoothing.MetricRowJetPrice

/-! The already purchased closed full-row tube supports every later
finite-order inverse and complete-reader price. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- A price for the complete readers already pays the entire metric right
inverse at the same row and through the same order. Surjectivity supplies
the algebraic right-inverse property; no new operator fee is chosen. -/
theorem FullMeanReaderJetPrice.metric_row_price
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q)
    (order : ℕ) (price : ℝ) (F : S₁ →L[ℝ] N₁) (onto : Surjective F)
    (readerPrice : FullMeanReaderJetPrice metric order price F) :
    FullMetricRowJetPrice metric order price F := by
  have jets (k : ℕ) (hk : k ≤ order) :
      ‖iteratedFDeriv ℝ k (metricRowRightInverse metric :
        (S₁ →L[ℝ] N₁) → N₁ →L[ℝ] S₁) F‖ ≤ price := by
    have bound := readerPrice.2.2.2 k hk
    rw [norm_iteratedFDeriv_completeMeanReaders metric positive F onto k, max_le_iff] at bound
    exact bound.1
  refine ⟨onto, metricRowRightInverse_rightInverse metric positive F onto, ?_, jets⟩
  simpa only [norm_iteratedFDeriv_zero] using jets 0 (Nat.zero_le order)

/-- The entire previously purchased closed row tube keeps all subsequent finite-order prices. -/
theorem compact_full_metric_and_mean_jets_on_paid_tube
    (K : Set (S₁ →L[ℝ] N₁)) (compact : IsCompact K) (δ : ℝ) (_hδ : 0 < δ)
    (fullNear : ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ → Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) :
    ∀ m : ℕ, ∃ price > (0 : ℝ), ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ →
      FullMetricRowJetPrice metric m price F ∧ FullMeanReaderJetPrice metric m price F := by
  let A := S₁ →L[ℝ] N₁
  let tube : Set A := (fun z : A × A => z.1 + z.2) '' (K ×ˢ Metric.closedBall (0:A) δ)
  have kt : IsCompact tube :=
    (compact.prod (isCompact_closedBall (0:A) δ)).image (continuous_fst.add continuous_snd)
  have ontoTube : ∀ F ∈ tube, Surjective F := by
    rintro F ⟨⟨C,P⟩,⟨hC,hP⟩,rfl⟩
    apply fullNear C hC (C+P)
    rw [add_sub_cancel_left]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hP
  intro m
  obtain ⟨price,hprice,pays⟩ := compact_full_row_reader_bounds tube kt ontoTube metric positive m
  refine ⟨price,hprice,?_⟩
  intro C hC F close
  have member : F ∈ tube := by
    refine ⟨(C,F-C),⟨hC,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using close
    · change C+(F-C)=F
      rw [add_comm,sub_add_cancel]
  obtain ⟨jets,readers⟩ := pays F member
  have full := ontoTube F member
  refine ⟨⟨full,metricRowRightInverse_rightInverse metric positive F full,?_,jets⟩,readers⟩
  simpa only [norm_iteratedFDeriv_zero] using jets 0 (Nat.zero_le _)

/-- Fix the closed full-row tube before the positive metric and every later
finite derivative order. All prices apply to that same tube. -/
theorem compact_full_metric_and_mean_jets_all
    (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K) (onto : ∀ C∈K,Surjective C)
    (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∀ (metric : S₁≃L[ℝ] StrongDual ℝ S₁),
      (∀ Q:S₁,Q≠0→0<metric Q Q) → ∀ order : ℕ,∃ price>0,
        ∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
          FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  obtain ⟨d,hd,fullNear⟩ := compact_full_row_rank_radius K compact onto
  let δ₁ := min d early
  have hδ : 0<δ₁ := lt_min hd hearly
  have common : ∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → Surjective F := by
    intro C hC F close
    exact fullNear C hC F (close.trans (min_le_left _ _))
  refine ⟨δ₁,hδ,min_le_right _ _,?_⟩
  intro metric positive
  exact compact_full_metric_and_mean_jets_on_paid_tube K compact δ₁ hδ common metric positive

/-- A closed tube about a compact family of full rows lies entirely in the
surjective locus. On the entire tube the weighted right inverse has one price
through any fixed order, including in directions transverse to the family. -/
theorem compact_full_metric_and_mean_jets (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F := by
  obtain ⟨δ₁,hδ,cap,all⟩ := compact_full_metric_and_mean_jets_all K compact onto early hearly
  exact ⟨δ₁,hδ,cap,all metric positive order⟩

theorem compact_full_metric_row_jets (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (early : ℝ) (hearly : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ →
      FullMetricRowJetPrice metric order price F := by
  obtain ⟨δ₁,hδ,cap,price,hprice,pays⟩ :=
    compact_full_metric_and_mean_jets K compact onto metric positive order early hearly
  exact ⟨δ₁,hδ,cap,price,hprice,fun C hC F hF => (pays C hC F hF).1⟩

#print axioms compact_full_metric_and_mean_jets_on_paid_tube
#print axioms FullMeanReaderJetPrice.metric_row_price
#print axioms compact_full_metric_and_mean_jets_all
#print axioms compact_full_metric_and_mean_jets
#print axioms compact_full_metric_row_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
