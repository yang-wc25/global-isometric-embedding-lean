import GlobalEmbedding.Paper.SupportedKernelParametrization

/-!
# Smooth local charts of actual kernels

TeX 772–775 and 2523–2527 use kernels of surjective row maps. At a center
row `b`, the existing kernel graph over `b.ker` gives a forward chart. Its
inverse is the restriction of the fixed orthogonal projection onto `b.ker`.
The neighborhood below is obtained from openness of the invertible right block.
-/

noncomputable section
open GlobalEmbedding.Paper Set
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The first coordinate recovers the center kernel vector from the graph.
This identity holds wherever the totalized graph formula is evaluated. -/
theorem kernelParametrization_leftInverse (b : S →L[ℝ] W) (hb : Function.Surjective b)
    (c : S →L[ℝ] W) :
    Function.LeftInverse b.ker.orthogonalProjectionOnto (supportedKernelParametrization b hb c) := by
  intro u
  let z := supportedRankKernelGraph b hb c u
  change b.ker.orthogonalProjectionOnto ((u : S) + (z : S)) = u
  rw [map_add, b.ker.orthogonalProjectionOnto_mem_subspace_eq_self u,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal z.property, add_zero]

/-- The actual kernel at a nearby row is continuously linearly equivalent
 to the center kernel, via the existing ambient graph and a fixed inverse. -/
theorem kernelParametrization_chart (b : S →L[ℝ] W) (hb : Function.Surjective b)
    (c : S →L[ℝ] W)
    (hinv : (supportedKernelRightBlock (supportedRankKernelChartOperator b hb c)).IsInvertible) :
    ∃ φ : b.ker ≃L[ℝ] c.ker,
      (∀ u, (φ u : S) = supportedKernelParametrization b hb c u) ∧
      ∀ v : c.ker, φ.symm v = b.ker.orthogonalProjectionOnto (v : S) := by
  obtain ⟨e, he⟩ := hinv
  let A := supportedKernelParametrization b hb c
  have hr : A.range = c.ker := supportedKernelParametrization_range b hb c e he.symm
  have hmem (u : b.ker) : A u ∈ c.ker := hr ▸ (show A u ∈ A.range from ⟨u, rfl⟩)
  let f := A.codRestrict c.ker hmem
  have hleft := kernelParametrization_leftInverse b hb c
  have hi : Function.Injective f := fun _ _ h ↦ hleft.injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    intro v
    obtain ⟨u, hu⟩ := (show (v : S) ∈ A.range from hr.symm ▸ v.property)
    exact ⟨u, Subtype.ext hu⟩
  let φ := (LinearEquiv.ofBijective f.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  refine ⟨φ, fun _ ↦ rfl, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := φ.surjective v
  rw [φ.symm_apply_apply]
  exact (hleft u).symm

/-- Over any smooth parameter chart, surjectivity at its center produces an
open local chart for the true kernels. The forward operator family extends to
ambient operators on `X` and is smooth on `U`. The inverse is the restriction
of a single continuous linear map on `S`. -/
theorem exists_local_kernel_chart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O)
    {x₀ : X} (hx₀ : x₀ ∈ O) (honto : Function.Surjective (B x₀)) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ A : X → (B x₀).ker →L[ℝ] S, ContDiffOn ℝ ∞ A U ∧
        ∀ x ∈ U, ∃ φ : (B x₀).ker ≃L[ℝ] (B x).ker,
          (∀ u, (φ u : S) = A x u) ∧
          ∀ v : (B x).ker, φ.symm v = (B x₀).ker.orthogonalProjectionOnto (v : S) := by
  let b := B x₀
  let R : (S →L[ℝ] W) →L[ℝ] (b.kerᗮ →L[ℝ] b.kerᗮ) :=
    supportedKernelRightBlock.comp (supportedRankKernelChartOperator b honto)
  let U := O ∩ (fun x ↦ R (B x)) ⁻¹' {T | T.IsInvertible}
  have hU : IsOpen U := (R.continuous.comp_continuousOn hB.continuousOn).isOpen_inter_preimage
    hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hx : x₀ ∈ U := ⟨hx₀, ContinuousLinearEquiv.refl ℝ b.kerᗮ,
    (supportedRankKernelChartOperator_right b honto).symm⟩
  refine ⟨U, hU, hx, inter_subset_left, fun x ↦ supportedKernelParametrization b honto (B x), ?_, ?_⟩
  · intro x hx
    obtain ⟨e, he⟩ := hx.2
    exact (supportedKernelParametrization_contDiffAt b honto (B x) e he.symm).comp_contDiffWithinAt x
      ((hB.mono (show U ⊆ O from inter_subset_left)) x hx)
  · intro x hx
    exact kernelParametrization_chart b honto (B x) hx.2

/-- The columns of the chart on a basis of the center kernel provide smooth
ambient vector fields that form a basis of the actual kernel at every point
of the same neighborhood. The index type also covers a zero-dimensional kernel. -/
theorem exists_local_kernel_frame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O)
    {x₀ : X} (hx₀ : x₀ ∈ O) (honto : Function.Surjective (B x₀)) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ f : Fin (Module.finrank ℝ (B x₀).ker) → X → S,
        (∀ i, ContDiffOn ℝ ∞ (f i) U) ∧ ∀ x ∈ U,
          ∃ β : Module.Basis (Fin (Module.finrank ℝ (B x₀).ker)) ℝ (B x).ker,
            ∀ i, (β i : S) = f i x := by
  obtain ⟨U, hU, hx, hUO, A, hA, hchart⟩ := exists_local_kernel_chart B hO hB hx₀ honto
  let β₀ := Module.finBasis ℝ (B x₀).ker
  refine ⟨U, hU, hx, hUO, fun i x ↦ A x (β₀ i), fun _ ↦ hA.clm_apply contDiffOn_const, ?_⟩
  intro x hx
  obtain ⟨φ, hφ, _⟩ := hchart x hx
  exact ⟨β₀.map φ.toLinearEquiv, fun i ↦ by
    simpa only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv] using hφ (β₀ i)⟩

/-- The total space of actual kernels, with the subspace topology inherited
from the ambient product, has a base-preserving product chart. Its ambient
fiber formula is smooth and its inverse fiber formula is the fixed center
projection. -/
theorem exists_local_kernel_total_chart {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O)
    {x₀ : X} (hx₀ : x₀ ∈ O) (honto : Function.Surjective (B x₀)) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ (A : X → (B x₀).ker →L[ℝ] S)
        (e : (U × (B x₀).ker) ≃ₜ {p : U × S // B (p.1 : X) p.2 = 0}),
        ContDiffOn ℝ ∞ A U ∧ (∀ p, (e p).val = (p.1, A p.1 p.2)) ∧
        ∀ z, e.symm z = (z.val.1, (B x₀).ker.orthogonalProjectionOnto z.val.2) := by
  obtain ⟨U, hU, hx, hUO, A, hA, hchart⟩ := exists_local_kernel_chart B hO hB hx₀ honto
  let P := (B x₀).ker.orthogonalProjectionOnto
  let e : (U × (B x₀).ker) ≃ₜ {p : U × S // B (p.1 : X) p.2 = 0} := {
    toFun := fun ⟨x, u⟩ ↦ ⟨(x, A x u), by
      obtain ⟨φ, hφ, _⟩ := hchart x x.property
      rw [← hφ u]
      exact (φ u).property⟩
    invFun := fun z ↦ (z.val.1, P z.val.2)
    left_inv := by
      rintro ⟨x, u⟩
      apply Prod.ext
      · rfl
      change P (A x u) = u
      obtain ⟨φ, hφ, hψ⟩ := hchart x x.property
      rw [← hφ u, ← hψ (φ u), φ.symm_apply_apply]
    right_inv := by
      rintro ⟨⟨x, v⟩, hv⟩
      apply Subtype.ext
      apply Prod.ext
      · rfl
      change A x (P v) = v
      let z : (B (x : X)).ker := ⟨v, hv⟩
      obtain ⟨φ, hφ, hψ⟩ := hchart x x.property
      calc A x (P v) = A x (φ.symm z) := congrArg (A x) (hψ z).symm
           _ = (φ (φ.symm z) : S) := (hφ _).symm
           _ = v := congrArg Subtype.val (φ.apply_symm_apply z)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_fst.prodMk ((hA.continuousOn.domRestrict.comp continuous_fst).clm_apply continuous_snd)
    continuous_invFun :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (P.continuous.comp (continuous_snd.comp continuous_subtype_val)) }
  exact ⟨U, hU, hx, hUO, A, e, hA, fun _ ↦ rfl, fun _ ↦ rfl⟩

end CriticalEmbedding.Phase1
