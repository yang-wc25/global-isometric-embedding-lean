import CriticalEmbedding.Feedback.PhysicalFixedJointPurchase
import CriticalEmbedding.Feedback.PhysicalProductMass
import CriticalEmbedding.Feedback.PhysicalAngleMarginal

/-! A common scalar purchase for all bounded product layouts. The
sampled density uses the same complementary factors as the projected
law. The given joint order precedes the derivative prices. The total
derivative price precedes the actual room and applies to every submitted
set of moment cells and every admissible tuple in those cells. -/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Topology ContDiff Classical ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Feedback Convergence Installation SpatialGaussianFamily
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000

universe uIdx uSheet
variable {n : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

/-- Uniform conclusions for an arbitrary bounded list of sheets, with
the density renormalized against precisely the sampled product body. -/
def PreparedLayout {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (levels count arityCap q : ℕ) (mass : ℝ)
    (c : ℝ) (hc : 0 < c) (J N₀ degree : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (initial floor R₀ angular spatial Rad cost total atom : ℝ) : Prop :=
    let sampling := J+q+n+1
    let m := max sampling (N₀+3)
    let C := historyPurchaseBase tensor R₀ initial floor
    let fees := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
    let density := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fees j.val)
    let menu := fun B : ℝ => max (max 1 density) (max spatial (angular * B^sampling))
    ∀ s ≤ count, ∀ a : Fin s → ℕ, (∀ i, a i ≤ arityCap) →
      let body := Set.univ.pi fun i => K (a i)
      let laws := Measure.pi fun i => μ (a i)
      let law := compactMaterialHaar body laws
      let B := max 1 ‖(euclidean (∀ i, Y (a i))).symm.toContinuousLinearMap‖
      law.real univ ≤ mass ∧ law.real univ * menu B ≤ atom ∧
      (∀ i, 0 < (productDensity μ K a i : ℝ) ∧ |(productDensity μ K a i : ℝ)| ≤ mass ∧
        law.real univ * (productDensity μ K a i : ℝ) = (μ (a i)).real (K (a i)) ∧
        (law.withDensity (fun _ => (productDensity μ K a i : ℝ≥0∞))).map
          (sheetRead (fun j => K (a j)) i) = compactMaterialHaar (K (a i)) (μ (a i))) ∧
      ∃ price ∈ Icc (0:ℝ) total, FixedJointHaarEstimate.{uIdx,uSheet} (M:=M) levels par q laws body
        c hc J N₀ degree count tensor initial floor R₀ mass angular spatial Rad cost price

theorem prepaid_joint_layouts {stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (count arityCap q : ℕ)
    (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    (compact : ∀ k, IsCompact (K k)) (convex : ∀ k, Convex ℝ (K k))
    (inside : ∀ k, (0:Y k) ∈ interior (K k)) :
    ∃ mass ≥ (1:ℝ),
    ∀ (c : ℝ) (hc : 0 < c) (J N₀ degree : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
      (initial floor R₀ angular spatial Rad cost : ℝ),
      0 ≤ initial → 0 < floor → 0 ≤ R₀ → 0 ≤ Rad → 0 ≤ cost →
    ∃ total ≥ (0:ℝ), ∃ atom ≥ (0:ℝ),
      PreparedLayout.{uIdx,uSheet} (M:=M) μ K par levels count arityCap q mass
        c hc J N₀ degree tensor initial floor R₀ angular spatial Rad cost total atom := by
  obtain ⟨mass,one,charge⟩ := prepaid_product_mass μ K count arityCap
  refine ⟨mass,one,?_⟩
  intro c hc J N₀ degree tensor initial floor R₀ angular spatial Rad cost hi hf hr nr nc
  let sampling := J+q+n+1
  let m := max sampling (N₀+3)
  let C := historyPurchaseBase tensor R₀ initial floor
  let fees := historyPurchaseFee tensor degree m count c spatial R₀ mass initial floor hc
  let density := selectedDensityPrice sampling C R₀ mass (fun j : Fin (degree+1) => fees j.val)
  let menu := fun B : ℝ => max (max 1 density) (max spatial (angular * B^sampling))
  let Layout := Σ s : Fin (count+1), Fin s.val → Fin (arityCap+1)
  let shape := fun l : Layout => fun i : Fin l.1.val => (l.2 i).val
  have interiorBody (l : Layout) :
      (0 : ∀ i, Y (shape l i)) ∈ interior (Set.univ.pi fun i => K (shape l i)) := by
    apply mem_interior_iff_mem_nhds.mpr
    have part (i : Fin l.1.val) : ∀ᶠ x : (∀ j, Y (shape l j)) in 𝓝 0, x i ∈ K (shape l i) :=
      (continuous_apply i).continuousAt.eventually (mem_interior_iff_mem_nhds.mp (inside (shape l i)))
    exact (Filter.eventually_all.mpr part).mono fun x hx i _ => hx i
  choose fee nn paid using fun l : Layout =>
    sample_fixed_joint_purchase.{uIdx,uSheet} (M:=M) par positive q order
      (Measure.pi fun i => μ (shape l i)) (Set.univ.pi fun i => K (shape l i))
      (isCompact_univ_pi fun i => compact _) (convex_pi fun i _ => convex _) (interiorBody l)
      c hc J N₀ degree count tensor initial floor R₀ mass angular spatial Rad cost
      hi hf hr (zero_le_one.trans one) nr nc
  let angle := fun l : Layout => max 1 ‖(euclidean (∀ i, Y (shape l i))).symm.toContinuousLinearMap‖
  have positiveMenu (x : ℝ) : 0 ≤ menu x :=
    (zero_le_one.trans (le_max_left 1 density)).trans (le_max_left _ _)
  have nonnegative (l : Layout) : 0 ≤ mass * menu (angle l) :=
    mul_nonneg (zero_le_one.trans one) (positiveMenu _)
  refine ⟨∑ l, fee l,Finset.sum_nonneg (fun l _ => nn l),
    ∑ l, mass * menu (angle l),Finset.sum_nonneg (fun l _ => nonnegative l),?_⟩
  unfold PreparedLayout
  intro _ _ _ _ _ _ s hs a ha body laws law B
  let l : Layout := ⟨⟨s,Nat.lt_succ_of_le hs⟩,fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩⟩
  have charged := charge s hs a ha (fun i => compact _) (fun i => inside _)
  have upper : law.real univ * menu B ≤ mass * menu (angle l) :=
    mul_le_mul_of_nonneg_right charged.1 (positiveMenu B)
  have atom := upper.trans (Finset.single_le_sum (f:=fun p => mass * menu (angle p))
    (fun p _ => nonnegative p) (Finset.mem_univ l))
  refine ⟨charged.1,atom,?_,fee l,⟨nn l,?_⟩,paid l⟩
  · intro i
    have row := charged.2 i
    exact ⟨row.1,row.2.1,row.2.2,original_sheet_after_density
      (fun j => μ (a j)) (fun j => K (a j)) (fun j => compact _) (fun j => inside _) i⟩
  · exact Finset.single_le_sum (f:=fee) (fun j _ => nn j) (Finset.mem_univ l)

#print axioms prepaid_joint_layouts
end CriticalEmbedding.Endpoint.PhysicalAngles
