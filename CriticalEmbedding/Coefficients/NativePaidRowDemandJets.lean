import CriticalEmbedding.Coefficients.NativeCompactMeanReaderPrices
import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import Mathlib.Topology.MetricSpace.Thickening

/-! Preserve the entire closed surjective tube of actual rows. The tube
precedes the positive metric, the derivative order and the demand. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff Topology

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- A single perturbation radius stays in the open set of surjective shapes
on the whole compact family. It also applies when that family is empty. -/
theorem compact_full_row_rank_radius (K : Set (S₁→L[ℝ] N₁)) (compact : IsCompact K)
    (onto : ∀ C∈K,Surjective C) :
    ∃ δ₁>0,∀ C∈K,∀ F : S₁→L[ℝ] N₁,‖F-C‖≤δ₁ → Surjective F := by
  let U : Set (S₁ →L[ℝ] N₁) := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  obtain ⟨δ₁, hδ, nearRows⟩ :=
    compact.exists_cthickening_subset_open opened (show K ⊆ U from fun C hC => onto C hC)
  refine ⟨δ₁, hδ, ?_⟩
  intro C hC F close
  have inside : F ∈ Metric.closedBall C δ₁ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using close
  exact nearRows (Metric.closedBall_subset_cthickening hC δ₁ inside)

/-- A price for the complete readers already pays the entire metric right
inverse at the same row and through the same order. Surjectivity supplies
the algebraic right-inverse property with the original operator fee. -/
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

/-- Postcomposing a smooth family of complete operators with a fixed
covector costs at most its norm in every derivative order. -/
private theorem fixedDemand_jet_le
    {A B X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (demand : StrongDual ℝ B) (family : X→A→L[ℝ] B) (x : X)
    (smooth : ContDiffAt ℝ ∞ family x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => demand.comp (family z)) x‖ ≤
      ‖demand‖*‖iteratedFDeriv ℝ k family x‖ := by
  let post := (ContinuousLinearMap.compL ℝ A B ℝ) demand
  have normPost : ‖post‖≤‖demand‖ :=
    post.opNorm_le_bound (norm_nonneg demand) (fun L => demand.opNorm_comp_le L)
  change ‖iteratedFDeriv ℝ k (post ∘ family) x‖≤_
  exact (post.norm_iteratedFDeriv_comp_left smooth (by simp : (k:ℕ∞ω)≤∞)).trans
    (mul_le_mul_of_nonneg_right normPost (norm_nonneg _))

/-- The price also bounds the actual two fixed-demand functions at every
order, including nonzero orders. The demand may be supplied after the
price and can have arbitrary norm. -/
theorem FullMeanReaderJetPrice.fixed_demand (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) (inversePrice : FullMetricRowJetPrice metric order price F)
    (readerPrice : FullMeanReaderJetPrice metric order price F) (demand : StrongDual ℝ S₁)
    (k : ℕ) (hk : k≤order) :
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => metricRowCoefficient metric C demand) F‖≤
        price*‖demand‖ ∧
    ‖iteratedFDeriv ℝ k (fun C : S₁→L[ℝ] N₁ => demand.comp (metricKernelProjection metric C)) F‖≤
        price*‖demand‖ := by
  let U := {C : S₁→L[ℝ] N₁ | Surjective C}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have proj : ContDiffOn ℝ ∞ (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) U :=
    contDiffOn_metricKernelProjection (fun _ : S₁→L[ℝ] N₁ => metric) id
      contDiffOn_const contDiff_id.contDiffOn (fun _ _ => positive) (fun _ h => h)
  have regular := proj.contDiffAt (opened.mem_nhds (show F∈U from inversePrice.1))
  rw [mul_comm price]
  exact ⟨(fixedDemand_jet_le demand (metricRowRightInverse metric) F
      (metricRowRightInverse_smooth metric positive F inversePrice.1) k).trans
      (mul_le_mul_of_nonneg_left (inversePrice.2.2.2 k hk) (norm_nonneg _)),
    (fixedDemand_jet_le demand (metricKernelProjection metric) F regular k).trans
      (mul_le_mul_of_nonneg_left (readerPrice.2.1 k hk) (norm_nonneg _))⟩

/-- Every demand is selected after paying for this metric and order.
When differentiating in the row the same covector acts on the whole tube.
The charge for each of the two outputs is the operator price times its norm. -/
theorem compact_full_demand_jets_on_paid_tube
    (K : Set (S₁ →L[ℝ] N₁)) (compact : IsCompact K) (δ : ℝ) (_hδ : 0 < δ)
    (fullNear : ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ → Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) :
    ∀ m : ℕ, ∃ price > (0 : ℝ), ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ →
      FullMetricRowJetPrice metric m price F ∧ FullMeanReaderJetPrice metric m price F ∧
        ∀ d : StrongDual ℝ S₁, ∀ k ≤ m,
          ‖iteratedFDeriv ℝ k (fun A : S₁ →L[ℝ] N₁ => metricRowCoefficient metric A d) F‖ ≤
            price * ‖d‖ ∧
          ‖iteratedFDeriv ℝ k (fun A : S₁ →L[ℝ] N₁ => d.comp (metricKernelProjection metric A)) F‖ ≤
            price * ‖d‖ := by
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
  have readers := (pays F member).2
  have inversePrice := FullMeanReaderJetPrice.metric_row_price metric positive m price F
    (ontoTube F member) readers
  exact ⟨inversePrice,readers,FullMeanReaderJetPrice.fixed_demand metric positive m price F
    inversePrice readers⟩

/-- The entire previously purchased closed row tube keeps all subsequent finite-order prices. -/
theorem compact_full_metric_and_mean_jets_on_paid_tube
    (K : Set (S₁ →L[ℝ] N₁)) (compact : IsCompact K) (δ : ℝ) (_hδ : 0 < δ)
    (fullNear : ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ → Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) :
    ∀ m : ℕ, ∃ price > (0 : ℝ), ∀ C ∈ K, ∀ F : S₁ →L[ℝ] N₁, ‖F-C‖ ≤ δ →
      FullMetricRowJetPrice metric m price F ∧ FullMeanReaderJetPrice metric m price F := by
  intro m
  obtain ⟨price,hprice,paid⟩ :=
    compact_full_demand_jets_on_paid_tube K compact δ _hδ fullNear metric positive m
  refine ⟨price,hprice,?_⟩
  intro C hC F close
  have atRow := paid C hC F close
  exact ⟨atRow.1,atRow.2.1⟩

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

#print axioms compact_full_row_rank_radius
#print axioms FullMeanReaderJetPrice.metric_row_price
#print axioms FullMeanReaderJetPrice.fixed_demand
#print axioms compact_full_demand_jets_on_paid_tube
#print axioms compact_full_metric_and_mean_jets_on_paid_tube
#print axioms compact_full_metric_and_mean_jets_all
#print axioms compact_full_metric_and_mean_jets
#print axioms compact_full_metric_row_jets

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
