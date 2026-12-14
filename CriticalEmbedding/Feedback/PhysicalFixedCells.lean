import CriticalEmbedding.Feedback.PhysicalMomentCells

/-! The order is a parameter in this construction. In particular the
same previously selected order can be used for every physical layer. -/

noncomputable section
open Set Function Filter MeasureTheory
open scoped BigOperators Topology Classical ENNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Feedback Convergence Installation
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

section Product
variable {Y : ℕ → Type} [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  [∀ j, FiniteDimensional ℝ (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
  (μ : ∀ j, Measure (Y j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (Y j))

private theorem fixed_product_origin (inside : ∀ k, (0:Y k) ∈ interior (K k))
    {s : ℕ} (a : Fin s → ℕ) :
    (0 : ∀ i, Y (a i)) ∈ interior (Set.univ.pi fun i => K (a i)) := by
  apply mem_interior_iff_mem_nhds.mpr
  have part (i : Fin s) : ∀ᶠ x : (∀ j, Y (a j)) in 𝓝 0, x i ∈ K (a i) :=
    (continuous_apply i).continuousAt.eventually (mem_interior_iff_mem_nhds.mp (inside (a i)))
  exact (Filter.eventually_all.mpr part).mono fun x hx i _ => hx i

/-- One common reserve for the exact degree charged in the material
schedule. The occupancy tests and prices may be chosen afterwards. -/
theorem joint_product_cells_at_order (q count arityCap : ℕ)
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
      (fixed_product_origin K inside (shape l)) q
  obtain ⟨p,_,least⟩ := Finset.exists_min_image Finset.univ amount Finset.univ_nonempty
  obtain ⟨t,_,greatest⟩ := Finset.exists_max_image Finset.univ size Finset.univ_nonempty
  refine ⟨size t,nonzero t,amount p,live p,?_⟩
  intro s hs a ha body law
  let l : Layout := ⟨⟨s,Nat.lt_succ_of_le hs⟩,fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩⟩
  refine ⟨size l,nonzero l,greatest l (Finset.mem_univ _),cells l,?_,exactness l⟩
  exact fun i => ⟨(valid l i).1,(least l (Finset.mem_univ _)).trans (valid l i).2⟩

#print axioms joint_product_cells_at_order
end Product
end CriticalEmbedding.Endpoint.PhysicalAngles
