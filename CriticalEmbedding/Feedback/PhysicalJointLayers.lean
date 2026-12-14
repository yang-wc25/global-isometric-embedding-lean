import CriticalEmbedding.Feedback.PhysicalLayoutPurchase
import CriticalEmbedding.Feedback.PhysicalPrepaidLayer

/-! Use the jointly elected moment order before the derivative grades, then pay
the actual continuum, sampling and atom prices for every layer.
The room and column realization uses precisely those prices. -/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Topology ContDiff Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Feedback SpatialGaussianFamily PhysicalSampleRoom IsManifold
set_option backward.isDefEq.respectTransparency false

universe uIdx
variable {n stage depth : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))
  {idx : Type uIdx} [Fintype idx] [DecidableEq idx]

local notation "Pos" => {s : ℝ // 0 < s}

/-- No room count, angle sample or local solution occurs in the price
of the next layer. The sheet index used for drawing the joint rules is
small and the Hermite visits may use the singleton index. -/
theorem joint_layer_entry (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < depth) (angle : par.η < blockExponent stage/400000)
    (count arityCap q cap : ℕ) (order : blockExponent stage/640 ≤ stepExponent par depth * (q:ℝ))
    (compact : ∀ k, IsCompact (K k)) (convex : ∀ k, Convex ℝ (K k))
    (inside : ∀ k, (0:Y k) ∈ interior (K k)) :
    ∃ mass ≥ (1:ℝ),
    ∀ (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
      (c : ℝ) (hc : 0 < c) (N₀ : ℕ) (grade degree : Fin depth → ℕ)
      (initial floor R₀ angular spatial Rad cost : Fin depth → ℝ),
      (∀ t, 0 ≤ initial t) → (∀ t, 0 < floor t) → (∀ t, 0 ≤ R₀ t) →
      (∀ t, 0 ≤ Rad t) → (∀ t, 0 ≤ cost t) →
    ∃ total atom : Fin depth → ℝ,
      (∀ t, 0 ≤ total t) ∧ (∀ t, 0 ≤ atom t) ∧
      (∀ t, PreparedLayout.{uIdx,0} (M:=M) μ K par depth count arityCap q mass
        c hc (grade t) N₀ (degree t) tensor (initial t) (floor t) (R₀ t) (angular t)
          (spatial t) (Rad t) (cost t) (total t) (atom t)) ∧
      let m := fun t => max (grade t+q+n+1) (N₀+3)
      let C := fun t => historyPurchaseBase tensor (R₀ t) (initial t) (floor t)
      let fees := fun t => historyPurchaseFee tensor (degree t) (m t) count c (spatial t)
        (R₀ t) mass (initial t) (floor t) hc
      let ratio := fun t => historyPurchaseRatio tensor (degree t) (m t) count c (spatial t)
        (R₀ t) mass (initial t) (floor t) hc
      let error := fun t => bandContinuumFee tensor c (spatial t) (R₀ t) mass (C t) hc
        (fees t) (degree t) (grade t) q count (cost t) + (count:ℝ) * (mass * total t)
      (∀ t, 0 < ratio t ∧ ratio t ≤ 1) ∧ (∀ t, 0 ≤ error t) ∧
      ∀ (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
        (sizes : Fin depth → ℕ) (bill normal fee : Fin depth → ℝ),
        (∀ t, 0 < fee t) → ∀ old : Fin depth → Pos, ∃ limit : Pos,
          EntryForRoomsWith.{0,0,0} atlas win par N₀ grade sizes (fun _ => count) (fun _ => cap)
            bill (fun _ => 2) atom error normal fee ratio old limit ∧
          EntryForRooms.{0,0,0} atlas win par N₀ grade sizes (fun _ => count) (fun _ => cap)
            bill (fun _ => 2) atom error normal fee ratio old limit := by
  obtain ⟨mass,one,book⟩ :=
    prepaid_joint_layouts.{uIdx,0} (M:=M) (S:=S) μ K par positive count arityCap q order compact convex inside
  refine ⟨mass,one,?_⟩
  intro tensor c hc N₀ grade degree initial floor R₀ angular spatial Rad cost hi hf hr nd nc
  choose total nt atom na priced using fun t : Fin depth => book c hc (grade t) N₀ (degree t) tensor
    (initial t) (floor t) (R₀ t) (angular t) (spatial t) (Rad t) (cost t) (hi t) (hf t) (hr t) (nd t) (nc t)
  refine ⟨total,atom,nt,na,priced,?_⟩
  intro m C fees ratio error
  have hm := zero_le_one.trans one
  have good (t : Fin depth) : 0 < ratio t ∧ ratio t ≤ 1 :=
    history_purchase_ratio tensor (degree t) (m t) count c (spatial t)
      (R₀ t) mass (initial t) (floor t) hc (hr t) hm (hi t)
  refine ⟨good,?_,?_⟩
  · intro t
    exact add_nonneg
      (band_continuum_fee_nonneg tensor c (spatial t) (R₀ t) mass (C t) hc hm
        (fees t) (degree t) (grade t) q count (cost t) (nc t))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hm (nt t)))
  · intro atlas win sizes bill normal fee feePos old
    obtain ⟨limit,applyRooms⟩ := prepaid_realize_columns_with.{0,0,0} atlas win par N₀ positive angle grade sizes
      (fun _ => count) (fun _ => cap) bill (fun _ => 2) atom error normal fee ratio
      feePos (fun t => (good t).1) old
    exact ⟨limit,applyRooms,applyRooms.forget⟩

#print axioms joint_layer_entry
end CriticalEmbedding.Endpoint.PhysicalAngles
