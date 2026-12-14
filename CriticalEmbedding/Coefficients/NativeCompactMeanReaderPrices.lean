import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds
import Mathlib.Analysis.Normed.Module.DoubleDual

/-! Finite-order estimates for the weighted right inverse and both linear
readers on a fixed compact family of surjective rows. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology

/-- Reading an operator against every continuous linear demand preserves
its operator norm, also when either of its spaces is zero. -/
private theorem norm_metricRowTranspose {X S : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] (T : X →L[ℝ] S) :
    ‖metricRowTranspose T‖ = ‖T‖ := by
  apply le_antisymm
  · apply (metricRowTranspose T).opNorm_le_bound (norm_nonneg T)
    intro d
    exact (d.opNorm_comp_le T).trans_eq (mul_comm _ _)
  · apply T.opNorm_le_bound (norm_nonneg (metricRowTranspose T))
    intro x
    apply NormedSpace.norm_le_dual_bound ℝ (T x)
      (mul_nonneg (norm_nonneg (metricRowTranspose T)) (norm_nonneg x))
    intro d
    exact ((metricRowTranspose T d).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right ((metricRowTranspose T).le_opNorm d) (norm_nonneg x)).trans_eq
        (mul_right_comm _ _ _))

/-- Build both isometries in the same ordinary normed-space context as
the derivatives, then identify the supplied pair by its actual values. -/
private theorem isometricFunctionPairAt {A U V Y Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : U → Y) (M : V → Z)
    (addL : ∀ u v, L (u+v) = L u+L v)
    (smulL : ∀ (c : ℝ) u, L (c • u) = c • L u)
    (normL : ∀ u, ‖L u‖ = ‖u‖)
    (addM : ∀ u v, M (u+v) = M u+M v)
    (smulM : ∀ (c : ℝ) u, M (c • u) = c • M u)
    (normM : ∀ u, ‖M u‖ = ‖u‖)
    {R : A → U} {P : A → V} {x : A} (actual : A → Y × Z)
    (same : ∀ t, actual t = (L (R t), M (P t)))
    (dr : ContDiffAt ℝ ∞ R x) (dp : ContDiffAt ℝ ∞ P x) :
    ContDiffAt ℝ ∞ actual x ∧ ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k actual x‖ =
        max ‖iteratedFDeriv ℝ k R x‖ ‖iteratedFDeriv ℝ k P x‖ := by
  let l : U →ₗᵢ[ℝ] Y :=
    { toFun := L, map_add' := addL, map_smul' := smulL, norm_map' := normL }
  let m : V →ₗᵢ[ℝ] Z :=
    { toFun := M, map_add' := addM, map_smul' := smulM, norm_map' := normM }
  have eq : actual = fun t => (L (R t), M (P t)) := funext same
  rw [eq]
  have a : ContDiffAt ℝ ∞ (L ∘ R) x := l.contDiff.comp_contDiffAt x dr
  have b : ContDiffAt ℝ ∞ (M ∘ P) x := m.contDiff.comp_contDiffAt x dp
  refine ⟨a.prodMk b, ?_⟩
  intro k
  have hk : (k : ℕ∞ω) ≤ ∞ := by simp
  have h₁ : ‖iteratedFDeriv ℝ k (L ∘ R) x‖ = ‖iteratedFDeriv ℝ k R x‖ :=
    l.norm_iteratedFDeriv_comp_left dr hk
  have h₂ : ‖iteratedFDeriv ℝ k (M ∘ P) x‖ = ‖iteratedFDeriv ℝ k P x‖ :=
    m.norm_iteratedFDeriv_comp_left dp hk
  exact (congrArg norm (iteratedFDeriv_prodMk a b hk)).trans
    ((ContinuousMultilinearMap.opNorm_prod _ _).trans (congrArg₂ max h₁ h₂))

variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

/-- The two linear operators that act on an arbitrary full stress demand.
The first gives the actual row coefficient. The second restricts the same
demand to the weighted kernel projection. -/
def completeMeanReaders (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁) :
    (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ N₁) × (StrongDual ℝ S₁→L[ℝ] StrongDual ℝ S₁) :=
  ((ContinuousLinearMap.compL ℝ N₁ S₁ ℝ).flip (metricRowRightInverse metric F),
   (ContinuousLinearMap.compL ℝ S₁ S₁ ℝ).flip (metricKernelProjection metric F))

theorem completeMeanReaders_apply (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    (completeMeanReaders metric F).1 demand=metricRowCoefficient metric F demand ∧
    (completeMeanReaders metric F).2 demand=demand.comp (metricKernelProjection metric F) :=
  ⟨rfl,rfl⟩

private theorem completeMeanReaders_at
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q)
    (F : S₁ →L[ℝ] N₁) (onto : Surjective F) :
    ContDiffAt ℝ ∞ (completeMeanReaders metric) F ∧ ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (completeMeanReaders metric) F‖ =
        max ‖iteratedFDeriv ℝ k (metricRowRightInverse metric) F‖
        ‖iteratedFDeriv ℝ k (metricKernelProjection metric) F‖ := by
  let A := S₁ →L[ℝ] N₁
  let U : Set A := {T | Surjective T}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  let R : A → N₁ →L[ℝ] S₁ := metricRowRightInverse metric
  let proj : A → S₁ →L[ℝ] S₁ := metricKernelProjection metric
  have dr : ContDiffAt ℝ ∞ R F := metricRowRightInverse_smooth metric positive F onto
  have sp : ContDiffOn ℝ ∞ proj U :=
    contDiffOn_metricKernelProjection (fun _ : A => metric) id contDiffOn_const contDiff_id.contDiffOn
      (fun _ _ => positive) (fun _ h => h)
  have dp : ContDiffAt ℝ ∞ proj F := sp.contDiffAt (opened.mem_nhds onto)
  have same (T : A) : completeMeanReaders metric T =
      (metricRowTranspose (R T), metricRowTranspose (proj T)) := by
    apply Prod.ext <;> ext demand x <;> rfl
  refine isometricFunctionPairAt
    (fun T : N₁ →L[ℝ] S₁ => metricRowTranspose T)
    (fun T : S₁ →L[ℝ] S₁ => metricRowTranspose T)
    ?_ ?_ (fun T => norm_metricRowTranspose T)
    ?_ ?_ (fun T => norm_metricRowTranspose T)
    (completeMeanReaders metric) same dr dp
  · intro T U
    ext d x
    exact d.map_add _ _
  · intro c T
    ext d x
    exact d.map_smul c (T x)
  · intro T U
    ext d x
    exact d.map_add _ _
  · intro c T
    ext d x
    exact d.map_smul c (T x)

private theorem completeMeanReaders_smooth (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) :
    ContDiffOn ℝ ∞ (completeMeanReaders metric) {F : S₁→L[ℝ] N₁ | Surjective F} :=
  fun F h => (completeMeanReaders_at metric positive F h).1.contDiffWithinAt

/-- In every order the complete readers retain the larger of the two
operator jet norms, since each dual pullback is an isometry. -/
theorem norm_iteratedFDeriv_completeMeanReaders
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁) (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q)
    (F : S₁ →L[ℝ] N₁) (onto : Surjective F) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (completeMeanReaders metric) F‖ =
      max ‖iteratedFDeriv ℝ k (metricRowRightInverse metric) F‖
        ‖iteratedFDeriv ℝ k (metricKernelProjection metric) F‖ :=
  (completeMeanReaders_at metric positive F onto).2 k

/-- A uniform operator price for the two readers automatically applies to
every later demand by multiplication by its norm. -/
def FullMeanReaderJetPrice (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (order : ℕ) (price : ℝ)
    (F : S₁→L[ℝ] N₁) : Prop :=
  ‖metricKernelProjection metric F‖≤price ∧
  (∀ k≤order,‖iteratedFDeriv ℝ k (metricKernelProjection metric : (S₁→L[ℝ] N₁)→S₁→L[ℝ] S₁) F‖≤price) ∧
  (∀ demand : StrongDual ℝ S₁,‖metricRowCoefficient metric F demand‖≤price*‖demand‖ ∧
    ‖demand.comp (metricKernelProjection metric F)‖≤price*‖demand‖) ∧
  ∀ k≤order,‖iteratedFDeriv ℝ k (completeMeanReaders metric : (S₁→L[ℝ] N₁)→_) F‖≤price

/-- Price the complete readers on the fixed compact set at the requested
order. Their dual pullbacks recover the inverse and projection jets at the
same price. The open surjective locus supplies the boundary derivatives. -/
theorem compact_full_row_reader_bounds
    (tube : Set (S₁ →L[ℝ] N₁)) (kt : IsCompact tube)
    (ontoTube : ∀ F ∈ tube, Surjective F)
    (metric : S₁ ≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ Q : S₁, Q ≠ 0 → 0 < metric Q Q) (order : ℕ) :
    ∃ price > (0 : ℝ), ∀ F ∈ tube,
      (∀ k ≤ order, ‖iteratedFDeriv ℝ k
        (metricRowRightInverse metric : (S₁ →L[ℝ] N₁) → N₁ →L[ℝ] S₁) F‖ ≤ price) ∧
      FullMeanReaderJetPrice metric order price F := by
  classical
  let A := S₁ →L[ℝ] N₁
  let U : Set A := {F | Surjective F}
  have opened : IsOpen U := CriticalEmbedding.Stress.isOpen_surjective_finite_target
  have sub : tube ⊆ U := fun F hF => ontoTube F hF
  let readers := completeMeanReaders (N₁:=N₁) metric
  have sm : ContDiffOn ℝ ∞ readers U := completeMeanReaders_smooth (N₁:=N₁) metric positive
  obtain ⟨price,hprice,jets⟩ := compactChartFiniteOrders (I := Unit) (E := A) order (fun _ => readers)
    (fun _ => tube) (fun _ => U) (fun _ => kt) (fun _ => opened) (fun _ => sub)
    (fun _ => sm.of_le (by simp))
  refine ⟨price,hprice,?_⟩
  intro F member
  have priced (k : ℕ) (hk : k ≤ order) :
      ‖iteratedFDeriv ℝ k (completeMeanReaders metric) F‖ ≤ price := jets () k hk F member
  have parts (k : ℕ) (hk : k ≤ order) :
      ‖iteratedFDeriv ℝ k (metricRowRightInverse metric) F‖ ≤ price ∧
      ‖iteratedFDeriv ℝ k (metricKernelProjection metric) F‖ ≤ price := by
    have bound := priced k hk
    rwa [norm_iteratedFDeriv_completeMeanReaders metric positive F (ontoTube F member) k,
      max_le_iff] at bound
  refine ⟨fun k hk => (parts k hk).1, ?_⟩
  refine ⟨?_, fun k hk => (parts k hk).2, ?_, priced⟩
  · simpa only [norm_iteratedFDeriv_zero] using (parts 0 (Nat.zero_le _)).2
  · have b₀ : ‖completeMeanReaders metric F‖≤price := by
      simpa only [norm_iteratedFDeriv_zero] using priced 0 (Nat.zero_le _)
    intro demand
    obtain ⟨coef,res⟩ := completeMeanReaders_apply metric F demand
    rw [←coef,←res]
    change max ‖(completeMeanReaders metric F).1‖ ‖(completeMeanReaders metric F).2‖≤price at b₀
    have first : ‖(completeMeanReaders metric F).1‖≤price := (le_max_left _ _).trans b₀
    have second : ‖(completeMeanReaders metric F).2‖≤price := (le_max_right _ _).trans b₀
    exact ⟨((completeMeanReaders metric F).1.le_opNorm demand).trans
      (mul_le_mul_of_nonneg_right first (norm_nonneg _)),
      ((completeMeanReaders metric F).2.le_opNorm demand).trans
      (mul_le_mul_of_nonneg_right second (norm_nonneg _))⟩

#print axioms completeMeanReaders
#print axioms completeMeanReaders_apply
#print axioms norm_iteratedFDeriv_completeMeanReaders
#print axioms FullMeanReaderJetPrice
#print axioms compact_full_row_reader_bounds

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
