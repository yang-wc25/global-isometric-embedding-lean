import CriticalEmbedding.Feedback.PhysicalOriginalAngles
import CriticalEmbedding.Feedback.PhysicalBandAtoms
import CriticalEmbedding.Feedback.StencilOrder

/-! Fix the angular strata on every admissible product body at once.
Their common reserve is an original, unnormalized mass. Nodes may be
selected jointly across all sites, sheets and bands before any weight
is solved for. This includes labels removed later at zero mass. -/

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators Topology Classical ENNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Feedback Convergence Installation
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The nodes are inputs. No position is re-elected by the moment solver. -/
def JointMomentCells (K : Set V) (law : Measure K) (q L : ℕ) (cells : Fin L → Set K) : Prop :=
  let φ := polynomialMoments (polynomialMomentExponent (σ:=Axes V) q) (coords K)
  ∀ node : Fin L → K, (∀ i, node i ∈ cells i) →
    ∃ R : PositiveMomentRule (samplingProbability law) φ L, R.node = node ∧
      Surjective (fun b : Fin L → ℝ => (∑ i, b i, ∑ i, b i • φ (node i))) ∧
      (∑ i, law.real univ * R.weight i) = law.real univ ∧
      (∑ i, (law.real univ * R.weight i) • φ (node i)) = ∫ θ, φ θ ∂law

theorem joint_moment_cells (μ : Measure V) [μ.IsAddHaarMeasure] (K : Set V) (compact : IsCompact K)
    (convex : Convex ℝ K) (inside : (0:V) ∈ interior K) (q : ℕ) :
    let law := compactMaterialHaar K μ
    ∃ L : ℕ, 0 < L ∧ ∃ cells : Fin L → Set K, ∃ reserve > (0:ℝ),
      (∀ i, IsOpen (cells i) ∧ reserve ≤ law.real (cells i)) ∧
      JointMomentCells K law q L cells := by
  intro law
  letI : IsFiniteMeasure law := (compactMaterialHaar_spec K μ compact).1
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp compact
  letI : Nonempty ↥K := ⟨⟨0,interior_subset inside⟩⟩
  obtain ⟨_,prob,live⟩ := original_law μ K compact convex inside
  letI : IsProbabilityMeasure (samplingProbability law) := prob
  letI : (samplingProbability law).IsOpenPosMeasure := live
  obtain ⟨cc,ε,hε,box⟩ := original_coordinate_box K inside
  obtain ⟨L,positive,anchor,cells,opened,draw⟩ :=
    exists_fixed_polynomial_strata (samplingProbability law) (coords K) cc
      (fun _ => -ε) (fun _ => ε) (fun _ => neg_lt_self hε) box q
  have charged (i : Fin L) : 0 < law.real (cells i) := by
    have seen := (opened i).1.measure_ne_zero (samplingProbability law) ⟨anchor i,(opened i).2⟩
    apply ENNReal.toReal_pos _ (measure_ne_top law _)
    intro zero
    apply seen
    change (law univ)⁻¹ * law (cells i) = 0
    rw [zero,mul_zero]
  letI : Nonempty (Fin L) := ⟨⟨0,positive⟩⟩
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ
    (fun i => law.real (cells i)) Finset.univ_nonempty
  refine ⟨L,positive,cells,_,charged i,fun j => ⟨(opened j).1,least j (Finset.mem_univ _)⟩,?_⟩
  unfold JointMomentCells
  intro φ node member
  obtain ⟨R,eq,full⟩ := draw node member
  refine ⟨R,eq,full,?_⟩
  rw [← eq]
  exact R.original_moments

#print axioms joint_moment_cells

section Product
variable {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

private theorem product_origin (inside : ∀ k, (0:Y k) ∈ interior (K k))
    {s : ℕ} (a : Fin s → ℕ) :
    (0 : ∀ i, Y (a i)) ∈ interior (Set.univ.pi fun i => K (a i)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have part (i : Fin s) : ∀ᶠ x : (∀ j, Y (a j)) in 𝓝 0, x i ∈ K (a i) :=
    (continuous_apply i).continuousAt.eventually (mem_interior_iff_mem_nhds.mp (inside (a i)))
  exact (Filter.eventually_all.mpr part).mono fun x hx i _ => hx i

/-- Buy the joint windows at the order already selected by the schedule. -/
theorem joint_product_cells_at (q count arityCap : ℕ)
    (compact : ∀ k, IsCompact (K k)) (convex : ∀ k, Convex ℝ (K k))
    (inside : ∀ k, (0:Y k) ∈ interior (K k)) :
    ∃ cap : ℕ, 0 < cap ∧ ∃ reserve > (0:ℝ), ∀ s ≤ count, ∀ a : Fin s → ℕ, (∀ i, a i ≤ arityCap) →
      let body := Set.univ.pi fun i => K (a i)
      let law := compactMaterialHaar body (Measure.pi fun i => μ (a i))
      ∃ L : ℕ, 0 < L ∧ L ≤ cap ∧ ∃ cells : Fin L → Set body,
        (∀ i, IsOpen (cells i) ∧ reserve ≤ law.real (cells i)) ∧
        JointMomentCells body law q L cells := by
  let Layout := Σ s : Fin (count+1), Fin s.val → Fin (arityCap+1)
  let shape := fun l : Layout => fun i : Fin l.1.val => (l.2 i).val
  letI : Nonempty Layout := ⟨⟨⟨0,Nat.zero_lt_succ _⟩,fun _ => ⟨0,Nat.zero_lt_succ _⟩⟩⟩
  choose size nonzero cells amount live valid exactness using fun l : Layout =>
    joint_moment_cells (Measure.pi fun i => μ (shape l i)) (Set.univ.pi fun i => K (shape l i))
      (isCompact_univ_pi (fun i => compact _)) (convex_pi (fun i _ => convex _))
      (product_origin K inside (shape l)) q
  obtain ⟨p,_,least⟩ := Finset.exists_min_image Finset.univ amount Finset.univ_nonempty
  obtain ⟨t,_,greatest⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  refine ⟨size t,nonzero t,amount p,live p,?_⟩
  intro s hs a ha body law
  let l : Layout := ⟨⟨s,Nat.lt_succ_of_le hs⟩,fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩⟩
  refine ⟨size l,nonzero l,greatest l (Finset.mem_univ _),cells l,?_,exactness l⟩
  exact fun i => ⟨(valid l i).1,(least l (Finset.mem_univ _)).trans (valid l i).2⟩

#print axioms joint_product_cells_at

/-- The caps range over a finite list of possible arities, independent
of the eventual atlas, history, room count and set of charged sites. -/
theorem joint_product_cells {n stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (count arityCap : ℕ)
    (compact : ∀ k, IsCompact (K k)) (convex : ∀ k, Convex ℝ (K k))
    (inside : ∀ k, (0:Y k) ∈ interior (K k)) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) ∧
    ∃ cap : ℕ, 0 < cap ∧ ∃ reserve > (0:ℝ), ∀ s ≤ count, ∀ a : Fin s → ℕ, (∀ i, a i ≤ arityCap) →
      let body := Set.univ.pi fun i => K (a i)
      let law := compactMaterialHaar body (Measure.pi fun i => μ (a i))
      ∃ L : ℕ, 0 < L ∧ L ≤ cap ∧ ∃ cells : Fin L → Set body,
        (∀ i, IsOpen (cells i) ∧ reserve ≤ law.real (cells i)) ∧
        JointMomentCells body law q L cells := by
  obtain ⟨q,hq,order⟩ := stencil_order par positive
  exact ⟨q,hq,order,joint_product_cells_at μ K q count arityCap compact convex inside⟩

#print axioms joint_product_cells
end Product
end CriticalEmbedding.Endpoint.PhysicalAngles
