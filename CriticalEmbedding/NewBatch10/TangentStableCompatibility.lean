import CriticalEmbedding.NewBatch10.StableBundleCancellation
import CriticalEmbedding.NewBatch02.TangentCancellation

/-! # The tangent restriction of a fixed two-column trivialization

The same synthesis coordinates identify the tangent image by evaluating the
auxiliary component of the inverse of the original stable isomorphism.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff
open CriticalEmbedding.NewBatch02

namespace CriticalEmbedding.NewBatch10

variable {n N r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]

section FixedCoordinates

variable (e : (x : M) → ((TangentSpace 𝓘(ℝ, E n) x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E N)
  {a b : M → E N} (c : TwoColumnCoordinates (n := n) r a b)

section Fiber

variable (x : M) (ha : ‖a x‖ = 1) (hb : ‖b x‖ = 1) (hab : inner ℝ (a x) (b x) = 0)
  (hspan : Submodule.span ℝ {e x (0, (1, 0)), e x (0, (0, 1))} =
    Submodule.span ℝ {a x, b x})

/-- Restricting the whole fiber equivalence gives B02's analyzed tangent map. -/
theorem tangentAnalysis_eq_cancelledStable_comp_inl :
    (c.tangentAnalysis (fun y : M ↦ (twoNormalProjection (a y) (b y)).comp
      (stableTangentPart (e y)).toContinuousLinearMap) x).toLinearMap =
    (cancelledStableLinearEquiv (n := n) (N := N) (r := r)
      (W := TangentSpace 𝓘(ℝ, E n) x × U x) (e x) c x ha hb hab hspan).toLinearMap.comp
      (LinearMap.inl ℝ (TangentSpace 𝓘(ℝ, E n) x) (U x)) := by
  apply LinearMap.ext
  intro v
  exact (cancelledStableLinearEquiv_apply (e x) c x ha hb hab hspan (v, 0)).symm

/-- Inverting the actual coordinates of a tangent vector recovers precisely its
original vector in the left summand, including its zero auxiliary component. -/
theorem cancelledStable_symm_tangentAnalysis (v : TangentSpace 𝓘(ℝ, E n) x) :
    (cancelledStableLinearEquiv (n := n) (N := N) (r := r)
      (W := TangentSpace 𝓘(ℝ, E n) x × U x) (e x) c x ha hb hab hspan).symm
      (c.tangentAnalysis (fun y : M ↦ (twoNormalProjection (a y) (b y)).comp
        (stableTangentPart (e y)).toContinuousLinearMap) x v) = (v, 0) := by
  let L : (TangentSpace 𝓘(ℝ, E n) x × U x) ≃ₗ[ℝ] E r :=
    cancelledStableLinearEquiv (e x) c x ha hb hab hspan
  exact (congrArg L.symm (LinearMap.congr_fun
    (tangentAnalysis_eq_cancelledStable_comp_inl e c x ha hb hab hspan) v)).trans
    (L.symm_apply_apply (v, 0))

include ha hb hab hspan in
/-- The inverse of the original stable splitting detects exactly the tangent image. -/
theorem mem_tangentAnalysis_range_iff_aux_eq_zero (y : E r) :
    y ∈ (c.tangentAnalysis (fun t : M ↦ (twoNormalProjection (a t) (b t)).comp
      (stableTangentPart (e t)).toContinuousLinearMap) x).range ↔
      ((e x).symm (c.synthesis x y)).1.2 = 0 := by
  let L : (TangentSpace 𝓘(ℝ, E n) x × U x) ≃ₗ[ℝ] E r :=
    cancelledStableLinearEquiv (e x) c x ha hb hab hspan
  constructor
  · rintro ⟨v, rfl⟩
    exact congrArg Prod.snd (cancelledStable_symm_tangentAnalysis e c x ha hb hab hspan v)
  · intro hy
    have hinv : L.symm y = ((e x).symm (c.synthesis x y)).1 :=
      cancelledStableLinearEquiv_symm_apply (e x) c x ha hb hab hspan y
    have hpair : ((L.symm y).1, (0 : U x)) = L.symm y :=
      Prod.ext rfl ((congrArg Prod.snd hinv).trans hy).symm
    refine ⟨(L.symm y).1, ?_⟩
    exact (LinearMap.congr_fun (tangentAnalysis_eq_cancelledStable_comp_inl
      e c x ha hb hab hspan) (L.symm y).1).trans
      ((congrArg L hpair).trans (L.apply_symm_apply y))

end Fiber

variable [IsManifold 𝓘(ℝ, E n) 1 M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F U)]
  [FiberBundle F U]

/-- Evaluation of the given whole-space diffeomorphism on the actual tangent
summand agrees in both base point and fiber coordinate. -/
theorem stableTrivialization_tangent_apply
    (d : Diffeomorph ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n × F)) ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E r))
      (TotalSpace (E n × F) ((TangentSpace 𝓘(ℝ, E n) : M → Type _) ×ᵇ U)) (M × E r) ∞)
    (hd : ∀ z, d z = (z.proj, (c.synthesis z.proj).adjoint
      (twoNormalProjection (a z.proj) (b z.proj) (e z.proj (z.2, 0)))))
    (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) :
    d (TotalSpace.mk' (E n × F) x (v, 0)) = (x,
      c.tangentAnalysis (fun y : M ↦ (twoNormalProjection (a y) (b y)).comp
        (stableTangentPart (e y)).toContinuousLinearMap) x v) :=
  hd (TotalSpace.mk' (E n × F) x (v, 0))

end FixedCoordinates

/-- One critical whole-bundle trivialization and its smooth formal tangent
injection, with their common coordinate formula and an intrinsic image test. -/
theorem exists_critical_stable_trivialization_with_tangent_restriction
    [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M] (hn : 2 ≤ n)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F U)]
    [FiberBundle F U] [VectorBundle ℝ F U]
    (e : (x : M) → ((TangentSpace 𝓘(ℝ, E n) x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E (2 * n + 1))
    (he : ContMDiff ((𝓘(ℝ, E n)).prod 𝓘(ℝ, (E n × F) × (ℝ × ℝ))) 𝓘(ℝ, E (2 * n + 1)) ∞
      (fun z : TotalSpace ((E n × F) × (ℝ × ℝ))
        (((TangentSpace 𝓘(ℝ, E n) : M → Type _) ×ᵇ U) ×ᵇ Bundle.Trivial M (ℝ × ℝ)) ↦ e z.proj z.2)) :
    ∃ (a b : M → E (2 * n + 1))
      (c : TwoColumnCoordinates (n := n) (2 * n - 1) a b)
      (d : Diffeomorph ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n × F)) ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E (2 * n - 1)))
        (TotalSpace (E n × F) ((TangentSpace 𝓘(ℝ, E n) : M → Type _) ×ᵇ U)) (M × E (2 * n - 1)) ∞)
      (G : (x : M) → TangentSpace 𝓘(ℝ, E n) x →L[ℝ] E (2 * n - 1)),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n + 1)) ∞ a ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n + 1)) ∞ b ∧
      (∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0) ∧
      (∀ x, Submodule.span ℝ {e x (0, (1, 0)), e x (0, (0, 1))} =
        Submodule.span ℝ {a x, b x}) ∧
      (∀ x, G x = c.tangentAnalysis (fun y ↦ (twoNormalProjection (a y) (b y)).comp
        (stableTangentPart (e y)).toContinuousLinearMap) x) ∧
      ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E (2 * n - 1)) ∞
        (fun z : TangentBundle 𝓘(ℝ, E n) M ↦ G z.proj z.2) ∧
      (∀ x, Function.Injective (G x)) ∧
      (∀ x v, d (TotalSpace.mk' (E n × F) x (v, 0)) = (x, G x v)) ∧
      (∀ x y, y ∈ (G x).range ↔ ((e x).symm (c.synthesis x y)).1.2 = 0) ∧
      (∀ z, d z = (z.proj, (c.synthesis z.proj).adjoint
        (twoNormalProjection (a z.proj) (b z.proj) (e z.proj (z.2, 0))))) ∧
      (∀ z, d.symm z = TotalSpace.mk' (E n × F) z.1 ((e z.1).symm (c.synthesis z.1 z.2)).1) := by
  obtain ⟨a, b, c, d, ha, hb, hu, hspan, hd, hdInv⟩ :=
    exists_critical_stable_bundle_trivialization hn F U e he
  let A (x : M) := (twoNormalProjection (a x) (b x)).comp
    (stableTangentPart (e x)).toContinuousLinearMap
  let G := c.tangentAnalysis A
  have hA := (smooth_stable_columns_and_tangent e
    (contMDiff_stableTangentRestriction_of_full (n := n) F U e he)).1
  have hπ : ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E n) ∞ (fun z : TangentBundle 𝓘(ℝ, E n) M ↦ z.proj) :=
    Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E n) : M → Type _)
  have hQ := ((contMDiff_twoNormalProjection a b ha hb).comp hπ).clm_apply hA
  refine ⟨a, b, c, d, G, ha, hb, hu, hspan, fun _ ↦ rfl, (c.smooth_analysis.comp hπ).clm_apply hQ,
    ?_, stableTrivialization_tangent_apply e c d hd, ?_, hd, hdInv⟩
  · intro x v w h
    let L := cancelledStableLinearEquiv (e x) c x (hu x).1 (hu x).2.1 (hu x).2.2 (hspan x)
    change L (v, 0) = L (w, 0) at h
    exact congrArg Prod.fst (L.injective h)
  · intro x
    exact mem_tangentAnalysis_range_iff_aux_eq_zero e c x
      (hu x).1 (hu x).2.1 (hu x).2.2 (hspan x)

#print axioms tangentAnalysis_eq_cancelledStable_comp_inl
#print axioms cancelledStable_symm_tangentAnalysis
#print axioms mem_tangentAnalysis_range_iff_aux_eq_zero
#print axioms stableTrivialization_tangent_apply
#print axioms exists_critical_stable_trivialization_with_tangent_restriction

end CriticalEmbedding.NewBatch10
