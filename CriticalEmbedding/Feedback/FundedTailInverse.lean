import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter
open scoped ContDiff Topology

section FundedTailInverse
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
local notation "X" => E n
local notation "PosReal" => {v : ℝ // 0 < v}

/-- The bounded two-sided inverse graph is compact, even if the two
spaces have different norms. All derivatives are priced on its projection. -/
theorem exists_funded_inverse_derivative_bound (N : ℕ) (D C : ℝ) :
    let f := fun L : V →L[ℝ] W ↦ L.inverse
    ∃ A : ℝ, 0 < A ∧ ∀ L : V →L[ℝ] W, L.IsInvertible → ‖L‖ ≤ D → ‖L.inverse‖ ≤ C →
      ∀ k ≤ N, ‖iteratedFDeriv ℝ k f L‖ ≤ A := by
  classical
  intro f
  let S : Set ((V →L[ℝ] W) × (W →L[ℝ] V)) :=
    (Metric.closedBall 0 D).prod (Metric.closedBall 0 C) ∩
      {z | z.1.comp z.2 = ContinuousLinearMap.id ℝ W ∧
           z.2.comp z.1 = ContinuousLinearMap.id ℝ V}
  have p : Continuous (Prod.fst : (V →L[ℝ] W) × (W →L[ℝ] V) → (V →L[ℝ] W)) := continuous_fst
  have q : Continuous (Prod.snd : (V →L[ℝ] W) × (W →L[ℝ] V) → (W →L[ℝ] V)) := continuous_snd
  have closed : IsCompact S :=
    ((isCompact_closedBall _ D).prod (isCompact_closedBall _ C)).inter_right
      ((isClosed_eq (p.clm_comp q) continuous_const).inter
        (isClosed_eq (q.clm_comp p) continuous_const))
  let K := Prod.fst '' S
  have compact : IsCompact K := closed.image p
  have each (k : ℕ) : ∃ b : ℝ, ∀ L ∈ K, ‖iteratedFDeriv ℝ k f L‖ ≤ b := by
    have regular : ContinuousOn (iteratedFDeriv ℝ k f) K := by
      rintro L ⟨z,hz,rfl⟩
      have inv : z.1.IsInvertible :=
        ContinuousLinearMap.IsInvertible.of_inverse hz.2.1 hz.2.2
      have smooth : ContDiffAt ℝ ∞ f z.1 := inv.contDiffAt_map_inverse
      exact (smooth.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    have bounded : ContinuousOn (fun L ↦ ‖iteratedFDeriv ℝ k f L‖) K := by
      with_unfolding_all
        exact ContinuousOn.norm (f := iteratedFDeriv ℝ k f) (s := K) regular
    obtain ⟨b,hb⟩ := compact.bddAbove_image (f := fun L ↦ ‖iteratedFDeriv ℝ k f L‖) bounded
    exact ⟨b,fun L hL ↦ hb ⟨L,hL,rfl⟩⟩
  choose b hb using each
  obtain ⟨A,hA⟩ := (Set.finite_range (fun i : Fin (N+1) ↦ b i.val)).bddAbove
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L inv left right k hk
  have mem : L ∈ K := by
    refine ⟨(L,L.inverse),⟨⟨?_,?_⟩,inv.self_comp_inverse,inv.inverse_comp_self⟩,rfl⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right] using left
    · simpa only [Metric.mem_closedBall,dist_zero_right] using right
  have bound : b k ≤ A := hA ⟨⟨k,Nat.lt_succ_of_le hk⟩,rfl⟩
  exact (hb k L mem).trans (bound.trans (le_max_right _ _))

/-- The inverse jet costs only the coefficient jet price and the sampled
inverse norm. Its spatial scale is the original scale. -/
theorem ForcingJet.exists_funded_inverse_price (N : ℕ) (D C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ell : PosReal) (Ω Z : Set X) (L : X → V →L[ℝ] W),
      IsOpen Ω → Z ⊆ Ω → ForcingJet N ell Ω Z L D →
      (∀ x ∈ Ω, (L x).IsInvertible) → (∀ x ∈ Z, ‖(L x).inverse‖ ≤ C) →
      ForcingJet N ell Ω Z (fun x ↦ (L x).inverse) K := by
  let f := fun T : V →L[ℝ] W ↦ T.inverse
  obtain ⟨A,hA,bound⟩ := exists_funded_inverse_derivative_bound (V:=V) (W:=W) N D C
  obtain ⟨K,hK,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n) f N A D hA.le
  refine ⟨K,hK,?_⟩
  intro ell Ω Z L op inside jet inv price
  have smooth : ContDiffOn ℝ ∞ (f ∘ L) Ω := by
    intro x hx
    have outer : ContDiffAt ℝ ∞ f (L x) := (inv x hx).contDiffAt_map_inverse
    exact (outer.comp x (jet.smooth.contDiffAt (op.mem_nhds hx))).contDiffWithinAt
  refine buy ell Ω Z L op inside jet.smooth smooth (fun i _ hi ↦ jet.budget.2.2 i hi) ?_
  intro x hx
  have normL : ‖L x‖ ≤ D := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      jet.budget.2.2 0 (Nat.zero_le N) x hx
  exact ⟨(inv x (inside hx)).contDiffAt_map_inverse,
    bound (L x) (inv x (inside hx)) normL (price x hx)⟩

/-- Invertibility on the sampling set alone suffices after restricting
the smooth domain to its open invertible locus. -/
theorem ForcingJet.exists_funded_sampled_inverse_price (N : ℕ) (D C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ell : PosReal) (Ω Z : Set X) (L : X → V →L[ℝ] W),
      IsOpen Ω → Z ⊆ Ω → ForcingJet N ell Ω Z L D →
      (∀ x ∈ Z, (L x).IsInvertible) → (∀ x ∈ Z, ‖(L x).inverse‖ ≤ C) →
      ∃ O : Set X, IsOpen O ∧ Z ⊆ O ∧ O ⊆ Ω ∧ (∀ x ∈ O, (L x).IsInvertible) ∧
        ForcingJet N ell O Z (fun x ↦ (L x).inverse) K := by
  obtain ⟨K,hK,buy⟩ := ForcingJet.exists_funded_inverse_price (n:=n) (V:=V) (W:=W) N D C
  refine ⟨K,hK,?_⟩
  intro ell Ω Z L op inside jet inv price
  let O : Set X := Ω ∩ {x | (L x).IsInvertible}
  have openO : IsOpen O := jet.smooth.continuousOn.isOpen_inter_preimage op
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have left : Z ⊆ O := fun x hx ↦ ⟨inside hx,inv x hx⟩
  have right : O ⊆ Ω := fun _ hx ↦ hx.1
  have valid : ∀ x ∈ O, (L x).IsInvertible := fun _ hx ↦ hx.2
  have smaller : ForcingJet N ell O Z L D :=
    ⟨jet.smooth.mono right,(jet.smooth.mono right).of_le (by simp),jet.budget.2.1,jet.budget.2.2⟩
  exact ⟨O,openO,left,right,valid,buy ell O Z L openO left smaller valid price⟩

#print axioms exists_funded_inverse_derivative_bound
#print axioms ForcingJet.exists_funded_inverse_price
#print axioms ForcingJet.exists_funded_sampled_inverse_price

end FundedTailInverse
end CriticalEmbedding.Convergence
end
