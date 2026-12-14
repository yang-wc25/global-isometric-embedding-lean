import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
# Derivatives of the moving normal projection

The row may have a large value. We use only its positive derivatives
and a right inverse at each observed point. Factoring the derivative
of the actual projection through the first derivative of the row saves
one width in every positive order. On a star-shaped sampling region
the centered projection has no zeroth-order projection cost either.
-/

noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Phase1

private abbrev movingProjectionMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev movingProjectionMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev movingProjectionMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] movingProjectionMapNorm movingProjectionMapSeminorm movingProjectionMapSpace

private abbrev movingProjectionMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev movingProjectionMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := movingProjectionMapNorm A B
  infer_instance

attribute [local instance 2300] movingProjectionMapOpNorm movingProjectionMapTopology


variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

namespace ForcingJet

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {ell : {t : ℝ // 0 < t}} {Ω Z : Set (CriticalEmbedding.E n)} {f : CriticalEmbedding.E n → V} {C : ℝ}

/-- The same positive derivative budget applies at every point of
each sampled segment. Its endpoints need not be interior to Z. -/
theorem centered_on_segments (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (smooth : ContDiffOn ℝ ∞ f Ω)
    (jet : ForcingJet N ell Ω Z (fderiv ℝ f) C)
    (center : Model) (body : Set Model) (R : ℝ) (scale : (ell:ℝ) ≤ R)
    (segments : ∀ y ∈ body, segment ℝ center y ⊆ Z)
    (short : ∀ y ∈ body, ‖y-center‖ ≤ R) :
    ForcingJet (N+1) ell Ω body (f - fun _ ↦ f center) (C*R) := by
  have pos := jet.budget.2.1
  have regular : ContDiffOn ℝ ∞ (f - fun _ ↦ f center) Ω :=
    smooth.sub contDiffOn_const
  refine ⟨regular,regular.of_le (by simp),mul_nonneg pos (ell.property.le.trans scale),?_⟩
  intro k order y hy
  have seen := segments y hy
  have hit := right_mem_segment ℝ center y
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.sub_apply]
    have low (x : Model) (hx : x ∈ segment ℝ center y) : ‖fderiv ℝ f x‖ ≤ C := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        jet.budget.2.2 0 (Nat.zero_le N) x (seen hx)
    have bound := (convex_segment center y).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (smooth.contDiffAt (op.mem_nhds (inside (seen hx)))).differentiableAt (by simp))
      low (left_mem_segment ℝ center y) hit
    exact bound.trans (mul_le_mul_of_nonneg_left (short y hy) pos)
  | succ j =>
    have reg : ContDiffAt ℝ (j+1 : ℕ) f y :=
      (smooth.contDiffAt (op.mem_nhds (inside (seen hit)))).of_le (by simp)
    rw [iteratedFDeriv_sub_apply reg contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (f center),Pi.zero_apply,sub_zero]
    have high := jet.budget.2.2 j (Nat.le_of_succ_le_succ order) y (seen hit)
    rw [norm_iteratedFDeriv_fderiv] at high
    rw [pow_succ,mul_right_comm]
    exact mul_le_mul high scale ell.property.le pos

private theorem positive_rows_of_derivative
    (jet : ForcingJet N ell Ω Z (fderiv ℝ f) C)
    (k : ℕ) (positive : 1 ≤ k) (order : k ≤ N+1) (x : Model) (hx : x ∈ Z) :
    (ell:ℝ)^(k-1)*‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  cases k with
  | zero => omega
  | succ j =>
    have paid := jet.budget.2.2 j (Nat.le_of_succ_le_succ order) x hx
    rw [norm_iteratedFDeriv_fderiv] at paid
    exact paid

/-- Pay for the derivative of an actual composition. Only the outside
map's positive derivatives and the inside derivative jet enter the fee. -/
theorem exists_composed_derivative_price (n : ℕ) (g : V → H)
    (J : ℕ) (A B : ℝ) (hA : 0 ≤ A) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (t : Pos), (t:ℝ) ≤ 1 →
    ∀ (O Z₀ : Set (CriticalEmbedding.E n)) (row : CriticalEmbedding.E n → V),
    IsOpen O → Z₀ ⊆ O → ContDiffOn ℝ ∞ row O →
    ForcingJet J t O Z₀ (fderiv ℝ row) B →
    (∀ x ∈ O, ContDiffAt ℝ ∞ g (row x)) →
    (∀ x ∈ Z₀, ∀ j ≤ J, ‖iteratedFDeriv ℝ (j+1) g (row x)‖ ≤ A) →
    ForcingJet J t O Z₀ (fderiv ℝ (g ∘ row)) fee := by
  obtain ⟨price,hprice,buy⟩ :=
    exists_weighted_composition_price (n:=n) (fderiv ℝ g) J A B hA
  refine ⟨(2:ℝ)^J*price*max 0 B,
    mul_nonneg (mul_nonneg (by positivity) hprice) (le_max_left _ _),?_⟩
  intro t unit O Z₀ row op inside smooth jet regular outer
  have derivative (x) (hx : x ∈ O) : ContDiffAt ℝ ∞ (fderiv ℝ g) (row x) :=
    (regular x hx).fderiv_right (by simp)
  have composed : ContDiffOn ℝ ∞ (fderiv ℝ g ∘ row) O := by
    intro x hx
    exact ((derivative x hx).comp x (smooth.contDiffAt (op.mem_nhds hx))).contDiffWithinAt
  have weighted (i : ℕ) (hi : 1 ≤ i) (limit : i ≤ J) (x) (hx : x ∈ Z₀) :
      (t:ℝ)^i * ‖iteratedFDeriv ℝ i row x‖ ≤ B := by
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one t.property.le unit (Nat.sub_le i 1)) (norm_nonneg _)).trans
        (positive_rows_of_derivative jet i hi (Nat.le_succ_of_le limit) x hx)
  have pulled := buy t O Z₀ row op inside smooth composed weighted (by
    intro x hx
    refine ⟨derivative x (inside hx),?_⟩
    intro j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact outer x hx j hj)
  have combined := bilinear op inside (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E n) V H)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) pulled (jet.increase (le_max_right 0 B))
  refine ForcingJet.congr op inside combined ?_
  intro x hx
  exact fderiv_comp x ((regular x hx).differentiableAt (by simp))
    ((smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))

end ForcingJet

variable {S W : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private theorem projection_regular_at_row
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (row : S →L[ℝ] W) (onto : Surjective row) :
    ContDiffAt ℝ ∞ (metricKernelProjection met : (S →L[ℝ] W) → S →L[ℝ] S) row := by
  let R := metricRowRightInverse met row
  have right : row.comp R = ContinuousLinearMap.id ℝ W := by
    apply ContinuousLinearMap.ext
    exact metricRowRightInverse_rightInverse met positive row onto
  obtain ⟨_,_,read⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W:=W) met positive ‖R‖ 0
  exact (read row R right le_rfl).1

/-- The right inverses are measured only on the observation set. The
positive projection rows obey t^(k−1) bounds at that identical width,
even if the row itself has no uniform value bound. -/
theorem exists_metricKernelProjection_slope_jet_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (R_B Mrow : ℝ) (J : ℕ) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ t : Pos, (t:ℝ) ≤ 1 →
      ∀ (O K : Set Model) (row : Model → S →L[ℝ] W),
      IsOpen O → K ⊆ O → (∀ x ∈ O, Surjective (row x)) → ContDiffOn ℝ ∞ row O →
      ForcingJet J t O K (fderiv ℝ row) Mrow →
      (∀ x ∈ K, ∃ R : W →L[ℝ] S,
        (row x).comp R = ContinuousLinearMap.id ℝ W ∧ ‖R‖ ≤ R_B) →
      let P := fun x ↦ metricKernelProjection met (row x)
      ForcingJet J t O K (fderiv ℝ P) fee ∧
      (∀ k, 1 ≤ k → k ≤ J+1 → ∀ x ∈ K, (t:ℝ)^(k-1)*‖iteratedFDeriv ℝ k P x‖ ≤ fee) ∧
      ∀ (center : Model) (body : Set Model) (radius : ℝ), (t:ℝ) ≤ radius →
        (∀ y ∈ body, segment ℝ center y ⊆ K) → (∀ y ∈ body, ‖y-center‖ ≤ radius) →
        ForcingJet (J+1) t O body (P - fun _ ↦ P center) (fee*radius) := by
  let proj := (metricKernelProjection met : (S →L[ℝ] W) → S →L[ℝ] S)
  obtain ⟨A,hA,operator⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W:=W) met positive R_B (J+1)
  obtain ⟨fee,nonneg,buy⟩ := ForcingJet.exists_composed_derivative_price n proj J A Mrow hA
  refine ⟨fee,nonneg,?_⟩
  intro t unit O K row op inside onto smooth jets inverses P
  have regular (x) (hx : x ∈ O) := projection_regular_at_row met positive (row x) (onto x hx)
  have jet : ForcingJet J t O K (fderiv ℝ P) fee := by
    apply buy t unit O K row op inside smooth jets regular
    intro x hx j hj
    obtain ⟨R,right,paid⟩ := inverses x hx
    exact (operator (row x) R right paid).2 (j+1) (Nat.succ_le_succ hj)
  have reg : ContDiffOn ℝ ∞ P O :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const smooth
      (fun _ _ ↦ positive) onto
  exact ⟨jet,ForcingJet.positive_rows_of_derivative jet,
    ForcingJet.centered_on_segments op inside reg jet⟩

#print axioms ForcingJet.centered_on_segments
#print axioms ForcingJet.exists_composed_derivative_price
#print axioms exists_metricKernelProjection_slope_jet_price

end CriticalEmbedding.Convergence
end
