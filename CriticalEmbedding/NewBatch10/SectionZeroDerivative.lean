module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Determinant

/-! # Trivialization independence of the derivative at a zero of a section -/

public section

namespace CriticalEmbedding.NewBatch10

open scoped Topology

open Bundle Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*}
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle 1 F E I]

/-- At a zero, the local derivative of a section returns the same map to its fiber
in either bundle trivialization. -/
theorem sectionVerticalDerivativeAtZero_eq
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (s : (b : B) → E b) {x : B}
    (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet)
    (h0 : s x = 0)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun b ↦ TotalSpace.mk' F b (s b)) x) :
    (e.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) x) =
      (e'.symmL 𝕜 x).comp
        (mvfderiv I (fun b ↦ (e' (TotalSpace.mk' F b (s b))).2) x) := by
  let p : B → F := fun b ↦ (e (TotalSpace.mk' F b (s b))).2
  let p' : B → F := fun b ↦ (e' (TotalSpace.mk' F b (s b))).2
  let A : B → F →L[𝕜] F := fun b ↦ (e.coordChangeL 𝕜 e' b : F →L[𝕜] F)
  have hp : MDifferentiableAt I 𝓘(𝕜, F) p x := (e.mdifferentiableAt_section_iff I s he).mp hs
  have hp' : MDifferentiableAt I 𝓘(𝕜, F) p' x := (e'.mdifferentiableAt_section_iff I s he').mp hs
  have hA : MDifferentiableAt I 𝓘(𝕜, F →L[𝕜] F) A x := mdifferentiableAt_coordChangeL he he'
  have hp0 : p x = 0 := by
    change (e (TotalSpace.mk' F x (s x))).2 = 0
    rw [h0]
    exact congrArg Prod.snd (e.zeroSection 𝕜 he)
  have hchange : p' =ᶠ[𝓝 x] fun b ↦ A b (p b) := by
    filter_upwards [e.open_baseSet.mem_nhds he, e'.open_baseSet.mem_nhds he'] with b hb hb'
    change (e' ⟨b, s b⟩).2 = e.coordChangeL 𝕜 e' b ((e ⟨b, s b⟩).2)
    rw [e.coordChangeL_apply e' ⟨hb, hb'⟩, e.symm_apply_apply_mk hb]
  -- All three derivatives use the same source chart, including at its boundary.
  let φ := extChartAt I x
  have hφx : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hx : φ x ∈ Set.range I := ⟨chartAt HB x x, rfl⟩
  have hlim : Filter.Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    have hc : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
    simpa only [hφx] using hc.tendsto
  have hchart : p' ∘ φ.symm =ᶠ[𝓝[Set.range I] (φ x)] fun z ↦ A (φ.symm z) (p (φ.symm z)) :=
    hchange.comp_tendsto (hlim.mono_left nhdsWithin_le_nhds)
  have hAp : mvfderiv I p' x = (A x).comp (mvfderiv I p x) := by
    rw [hp'.mvfderiv, hp.mvfderiv]
    change fderivWithin 𝕜 (p' ∘ φ.symm) (Set.range I) (φ x) =
      (A x).comp (fderivWithin 𝕜 (p ∘ φ.symm) (Set.range I) (φ x))
    have dA : DifferentiableWithinAt 𝕜 (A ∘ φ.symm) (Set.range I) (φ x) :=
      hA.differentiableWithinAt_writtenInExtChartAt
    have dp : DifferentiableWithinAt 𝕜 (p ∘ φ.symm) (Set.range I) (φ x) :=
      hp.differentiableWithinAt_writtenInExtChartAt
    rw [hchart.fderivWithin_eq_of_mem hx]
    simpa only [Function.comp_apply, hφx, hp0, map_zero, add_zero] using
      (fderivWithin_clm_apply (I.uniqueDiffOn _ hx) dA dp)
  have hreturn (v : F) : e'.symmL 𝕜 x (A x v) = e.symmL 𝕜 x v := by
    change e'.symmL 𝕜 x (e.coordChangeL 𝕜 e' x v) = e.symmL 𝕜 x v
    rw [e.coordChangeL_apply e' ⟨he, he'⟩, e'.symmL_apply he', e'.symm_apply_apply_mk he',
      e.symmL_apply he]
  change (e.symmL 𝕜 x).comp (mvfderiv I p x) = (e'.symmL 𝕜 x).comp (mvfderiv I p' x)
  rw [hAp]
  ext w
  exact (hreturn (mvfderiv I p x w)).symm

#print axioms sectionVerticalDerivativeAtZero_eq

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

open Manifold

/-- If a varying linear map fixes a field, its value at a zero also fixes the derivative
of the field there. -/
theorem mvfderiv_projected_map_at_zero
    {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : M → Y →L[ℝ] Y) (G : M → Y) {x : M}
    (hP : MDifferentiableAt I 𝓘(ℝ, Y →L[ℝ] Y) P x)
    (hG : MDifferentiableAt I 𝓘(ℝ, Y) G x)
    (hPG : ∀ y, P y (G y) = G y) (hzero : G x = 0) :
    mvfderiv I G x = (P x).comp (mvfderiv I G x) := by
  let φ := extChartAt I x
  have hφ : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
  have hx : φ x ∈ Set.range I := ⟨chartAt H x x, rfl⟩
  have dP : DifferentiableWithinAt ℝ (P ∘ φ.symm) (Set.range I) (φ x) :=
    hP.differentiableWithinAt_writtenInExtChartAt
  have dG : DifferentiableWithinAt ℝ (G ∘ φ.symm) (Set.range I) (φ x) :=
    hG.differentiableWithinAt_writtenInExtChartAt
  have hchart : (fun v ↦ (P ∘ φ.symm) v ((G ∘ φ.symm) v)) = G ∘ φ.symm :=
    funext fun v ↦ hPG (φ.symm v)
  have hderiv := fderivWithin_clm_apply (I.uniqueDiffOn _ hx) dP dG
  rw [hchart] at hderiv
  rw [hG.mvfderiv]
  change fderivWithin ℝ (G ∘ φ.symm) (Set.range I) (φ x) =
    (P x).comp (fderivWithin ℝ (G ∘ φ.symm) (Set.range I) (φ x))
  simpa only [Function.comp_apply, hφ, hzero, map_zero, add_zero] using hderiv

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Determinant in the standard ambient coordinates of the columns `A (b j)`
followed by the columns `B (b j)`, using the same material basis for both. -/
noncomputable def relativeZeroDet (b : Module.Basis (Fin n) ℝ V)
    (A B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) : ℝ :=
  let order : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let ambient := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.reindex order.symm
  (LinearMap.toMatrix (b.prod b) ambient (A.coprod B)).det

/-- Integer sign of the relative determinant at a material point. -/
noncomputable def relativeZeroIndex (b : Module.Basis (Fin n) ℝ V)
    (A B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) : ℤ :=
  (SignType.sign (relativeZeroDet b A B) : ℤ)

/-- When the second block spans the normal space of the first, the index is a sign.
Changing the material basis preserves it, and reversing the second block multiplies
it by the parity sign of the material dimension. -/
theorem relativeZeroIndex_properties (b : Module.Basis (Fin n) ℝ V)
    (A B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (hB : B.range = A.rangeᗮ) :
    relativeZeroDet b A B ≠ 0 ∧
    (relativeZeroIndex b A B = 1 ∨ relativeZeroIndex b A B = -1) ∧
    (∀ b' : Module.Basis (Fin n) ℝ V,
      relativeZeroDet b' A B = relativeZeroDet b A B * (b.det b') ^ 2 ∧
      relativeZeroIndex b' A B = relativeZeroIndex b A B) ∧
    relativeZeroDet b A (-B) = (-1 : ℝ) ^ n * relativeZeroDet b A B ∧
    relativeZeroIndex b A (-B) = (-1 : ℤ) ^ n * relativeZeroIndex b A B := by
  classical
  letI : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let order : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let ambient := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.reindex order.symm
  let L := A.coprod B
  have hsur : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    change (A.coprod B).range = ⊤
    rw [LinearMap.range_coprod, hB]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hdim : Module.finrank ℝ (V × V) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) :=
    (Module.finrank_eq_card_basis (b.prod b)).trans (Module.finrank_eq_card_basis ambient).symm
  let e := LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur, hsur⟩
  have hdet : relativeZeroDet b A B ≠ 0 := (e.isUnit_det (b.prod b) ambient).ne_zero
  have hsign : relativeZeroIndex b A B = 1 ∨ relativeZeroIndex b A B = -1 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · right
      simp only [relativeZeroIndex, sign_neg h, SignType.coe_neg_one]
    · left
      simp only [relativeZeroIndex, sign_pos h, SignType.coe_one]
  have hcomp (T : V × V →ₗ[ℝ] V × V) :
      (LinearMap.toMatrix (b.prod b) ambient (L.comp T)).det =
        relativeZeroDet b A B * T.det := by
    change (LinearMap.toMatrix (b.prod b) ambient (L.comp T)).det =
      (LinearMap.toMatrix (b.prod b) ambient L).det * T.det
    rw [LinearMap.toMatrix_comp (b.prod b) (b.prod b) ambient, Matrix.det_mul,
      LinearMap.det_toMatrix]
  have hchange (b' : Module.Basis (Fin n) ℝ V) :
      relativeZeroDet b' A B = relativeZeroDet b A B * (b.det b') ^ 2 := by
    let C := (b.equiv b' (Equiv.refl (Fin n))).toLinearMap
    have hcols : LinearMap.toMatrix (b'.prod b') ambient L =
        LinearMap.toMatrix (b.prod b) ambient (L.comp (C.prodMap C)) := by
      ext i j
      cases j <;> simp [LinearMap.toMatrix_apply, LinearMap.comp_apply,
        LinearMap.prodMap_apply, Module.Basis.prod_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, C]
    change (LinearMap.toMatrix (b'.prod b') ambient L).det = _
    rw [hcols, hcomp, LinearMap.det_prodMap]
    simp only [C, Module.Basis.det_basis, pow_two]
  have hneg : relativeZeroDet b A (-B) = (-1 : ℝ) ^ n * relativeZeroDet b A B := by
    let T := (LinearMap.id : V →ₗ[ℝ] V).prodMap ((-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V))
    have hmap : A.coprod (-B) = L.comp T := by
      apply LinearMap.ext
      intro x
      simp [L, T, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.coprod_apply]
    have hd : Module.finrank ℝ V = n := by simpa using Module.finrank_eq_card_basis b
    have hT : T.det = (-1 : ℝ) ^ n := by
      change LinearMap.det ((LinearMap.id : V →ₗ[ℝ] V).prodMap
        ((-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V))) = _
      simp only [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, hd, one_mul,
        mul_one]
    change (LinearMap.toMatrix (b.prod b) ambient (A.coprod (-B))).det = _
    rw [hmap, hcomp, hT, mul_comm]
  refine ⟨hdet, hsign, ?_, hneg, ?_⟩
  · intro b'
    refine ⟨hchange b', ?_⟩
    have hpos : 0 < (b.det b') ^ 2 := sq_pos_of_ne_zero (b.isUnit_det b').ne_zero
    simp only [relativeZeroIndex, hchange b', sign_mul, sign_pos hpos, mul_one]
  · simp only [relativeZeroIndex, hneg, sign_mul, sign_pow,
      sign_neg (neg_one_lt_zero : (-1 : ℝ) < 0), SignType.coe_mul,
      SignType.coe_pow, SignType.coe_neg_one]

end CriticalEmbedding.NewBatch10
