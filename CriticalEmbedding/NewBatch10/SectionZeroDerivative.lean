module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Sign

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

namespace CriticalEmbedding.NewBatch10

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def relativeKernelAmbientBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℝ (Fin (2 * n))) :=
  let order : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.reindex order.symm

private def relativeKernelMap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (L : ℝ × V →ₗ[ℝ] W) (ell : ℝ × V →ₗ[ℝ] ℝ) :
    ℝ × (V × V) →ₗ[ℝ] ℝ × W :=
  let space := LinearMap.snd ℝ ℝ (V × V)
  let timeFiber := (LinearMap.fst ℝ ℝ (V × V)).prod ((LinearMap.snd ℝ V V).comp space)
  (ell.comp timeFiber).prod (A.comp ((LinearMap.fst ℝ V V).comp space) + L.comp timeFiber)

/-- Determinant of `(s,(v,u)) ↦ (ell (s,u), A v + L (s,u))` in time-first
coordinates, using the same material basis in both spatial slots. -/
noncomputable def relativeKernelDet (b : Module.Basis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (ell : ℝ × V →ₗ[ℝ] ℝ) : ℝ :=
  let time := Module.Basis.singleton Unit ℝ
  (LinearMap.toMatrix (time.prod (b.prod b)) (time.prod (relativeKernelAmbientBasis n))
    (relativeKernelMap A L ell)).det

/-- Sign of the kernel determinant, with its time covector evaluated on the same kernel
direction as the material and normal blocks. -/
noncomputable def relativeKernelIndex (b : Module.Basis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (ell : ℝ × V →ₗ[ℝ] ℝ) : ℤ :=
  (SignType.sign (relativeKernelDet b A L ell) : ℤ)

private theorem timeFirstDet {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (bX : Module.Basis ι ℝ X) (bY : Module.Basis ι ℝ Y)
    (T : ℝ × X →ₗ[ℝ] ℝ × Y) (D : X →ₗ[ℝ] Y) (hD : ∀ p, (T p).2 = D p.2) :
    (LinearMap.toMatrix ((Module.Basis.singleton Unit ℝ).prod bX)
      ((Module.Basis.singleton Unit ℝ).prod bY) T).det =
        (T (1, 0)).1 * (LinearMap.toMatrix bX bY D).det := by
  let time := Module.Basis.singleton Unit ℝ
  let M := LinearMap.toMatrix (time.prod bX) (time.prod bY) T
  have h₁₁ : M.toBlocks₁₁.det = (T (1, 0)).1 := by
    rw [Matrix.det_unique]
    change M (Sum.inl ()) (Sum.inl ()) = _
    simp [M, time, LinearMap.toMatrix_apply, Module.Basis.prod_apply, LinearMap.inl_apply]
  have h₂₁ : M.toBlocks₂₁ = 0 := by
    ext i j
    change M (Sum.inr i) (Sum.inl j) = 0
    simp [M, time, LinearMap.toMatrix_apply, Module.Basis.prod_apply, LinearMap.inl_apply, hD]
  have h₂₂ : M.toBlocks₂₂ = LinearMap.toMatrix bX bY D := by
    ext i j
    change M (Sum.inr i) (Sum.inr j) = _
    simp [M, LinearMap.toMatrix_apply, Module.Basis.prod_apply, LinearMap.inr_apply, hD]
  calc
    M.det = (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).det :=
      congrArg Matrix.det (Matrix.fromBlocks_toBlocks M).symm
    _ = _ := by rw [h₂₁, Matrix.det_fromBlocks_zero₂₁, h₁₁, h₂₂]

/-- The relative orientation sign of a regular kernel line is independent of the material
basis. Its response to a change of covector is determined by that covector on the kernel
line. On a time collar the determinant factors through the section's relative zero index. -/
theorem relativeKernelIndex_properties (b : Module.Basis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (ell : ℝ × V →ₗ[ℝ] ℝ) (τ : ℝ × V)
    (hL : L.range = A.rangeᗮ) (hk : L τ = 0) (hpos : 0 < ell τ) :
    relativeKernelDet b A L ell ≠ 0 ∧
    (relativeKernelIndex b A L ell = 1 ∨ relativeKernelIndex b A L ell = -1) ∧
    (∀ b' : Module.Basis (Fin n) ℝ V,
      relativeKernelDet b' A L ell = relativeKernelDet b A L ell * (b.det b') ^ 2 ∧
      relativeKernelIndex b' A L ell = relativeKernelIndex b A L ell) ∧
    (∀ μ : ℝ × V →ₗ[ℝ] ℝ,
      relativeKernelDet b A L μ = (μ τ / ell τ) * relativeKernelDet b A L ell ∧
      (0 < μ τ → relativeKernelIndex b A L μ = relativeKernelIndex b A L ell) ∧
      (0 < μ (-τ) → relativeKernelIndex b A L μ = -relativeKernelIndex b A L ell)) ∧
    (∀ B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)), (∀ q : ℝ × V, L q = B q.2) →
      relativeKernelDet b A L ell = ell (1, 0) * relativeZeroDet b A B ∧
      ∀ a : ℝ, τ = (a, 0) →
        relativeKernelIndex b A L ell = (SignType.sign a : ℤ) * relativeZeroIndex b A B) := by
  classical
  letI : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let W := EuclideanSpace ℝ (Fin (2 * n))
  let time := Module.Basis.singleton Unit ℝ
  let ambient := relativeKernelAmbientBasis n
  let src := time.prod (b.prod b)
  let dst := time.prod ambient
  let F := relativeKernelMap A L
  have hspan : Function.Surjective (A.coprod L) := by
    apply LinearMap.range_eq_top.mp
    rw [LinearMap.range_coprod, hL]
    exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have hsur : Function.Surjective (F ell) := by
    rintro ⟨r, y⟩
    obtain ⟨⟨v, w⟩, hw⟩ := hspan y
    change A v + L w = y at hw
    let c := (r - ell w) / ell τ
    let w' := w + c • τ
    refine ⟨(w'.1, (v, w'.2)), Prod.ext ?_ ?_⟩
    · change ell (w + c • τ) = r
      rw [map_add, map_smul]
      change ell w + (r - ell w) / ell τ * ell τ = r
      rw [div_mul_cancel₀ _ hpos.ne', add_comm, sub_add_cancel]
    · change A v + L (w + c • τ) = y
      simpa only [map_add, map_smul, hk, smul_zero, add_zero] using hw
  have hdim : Module.finrank ℝ (ℝ × (V × V)) = Module.finrank ℝ (ℝ × W) :=
    (Module.finrank_eq_card_basis src).trans (Module.finrank_eq_card_basis dst).symm
  let e := LinearEquiv.ofBijective (F ell)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur, hsur⟩
  have hdet : relativeKernelDet b A L ell ≠ 0 := (e.isUnit_det src dst).ne_zero
  have hsign : relativeKernelIndex b A L ell = 1 ∨ relativeKernelIndex b A L ell = -1 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · right
      simp only [relativeKernelIndex, sign_neg h, SignType.coe_neg_one]
    · left
      simp only [relativeKernelIndex, sign_pos h, SignType.coe_one]
  have hchange (b' : Module.Basis (Fin n) ℝ V) :
      relativeKernelDet b' A L ell = relativeKernelDet b A L ell * (b.det b') ^ 2 := by
    let C := (b.equiv b' (Equiv.refl (Fin n))).toLinearMap
    let T := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (C.prodMap C)
    have hcols : LinearMap.toMatrix (time.prod (b'.prod b')) dst (F ell) =
        LinearMap.toMatrix src dst ((F ell).comp T) := by
      ext i j
      rcases j with j | (j | j) <;>
        simp [src, T, C, LinearMap.toMatrix_apply, LinearMap.comp_apply,
          LinearMap.prodMap_apply, Module.Basis.prod_apply] <;> rfl
    change (LinearMap.toMatrix (time.prod (b'.prod b')) dst (F ell)).det =
      (LinearMap.toMatrix src dst (F ell)).det * _
    rw [hcols, LinearMap.toMatrix_comp src src dst, Matrix.det_mul, LinearMap.det_toMatrix]
    simp only [T, C, LinearMap.det_prodMap, LinearMap.det_id, one_mul, Module.Basis.det_basis,
      pow_two]
  have hratio (μ : ℝ × V →ₗ[ℝ] ℝ) :
      relativeKernelDet b A L μ = (μ τ / ell τ) * relativeKernelDet b A L ell := by
    let vτ : ℝ × (V × V) := (τ.1, (0, τ.2))
    have heτ : e vτ = (ell τ, 0) := by
      change (ell τ, A 0 + L τ) = _
      rw [map_zero, hk, add_zero]
    have he₁ : e.symm (1, 0) = (ell τ)⁻¹ • vτ := by
      apply e.injective
      rw [e.apply_symm_apply, map_smul, heτ]
      exact Prod.ext (inv_mul_cancel₀ hpos.ne').symm (smul_zero _).symm
    let T := (F μ).comp e.symm.toLinearMap
    have h₁ : (T (1, 0)).1 = μ τ / ell τ := by
      change ((F μ) (e.symm (1, 0))).1 = _
      rw [he₁, map_smul]
      change (ell τ)⁻¹ * μ τ = _
      rw [div_eq_mul_inv, mul_comm]
    have h₂ (p : ℝ × W) : (T p).2 = (LinearMap.id : W →ₗ[ℝ] W) p.2 := by
      have hp := congrArg (fun z : ℝ × W ↦ z.2) (e.apply_symm_apply p)
      change (e (e.symm p)).2 = p.2
      exact hp
    have hT : (LinearMap.toMatrix dst dst T).det = μ τ / ell τ := by
      rw [timeFirstDet ambient ambient T LinearMap.id h₂, h₁,
        LinearMap.det_toMatrix, LinearMap.det_id, mul_one]
    have hmaps : F μ = T.comp (F ell) := by
      apply LinearMap.ext
      intro p
      change F μ p = F μ (e.symm (e p))
      rw [e.symm_apply_apply]
    change (LinearMap.toMatrix src dst (F μ)).det = _ * (LinearMap.toMatrix src dst (F ell)).det
    rw [hmaps, LinearMap.toMatrix_comp src dst dst, Matrix.det_mul, hT]
  refine ⟨hdet, hsign, ?_, ?_, ?_⟩
  · intro b'
    refine ⟨hchange b', ?_⟩
    have hpos' : 0 < (b.det b') ^ 2 := sq_pos_of_ne_zero (b.isUnit_det b').ne_zero
    simp only [relativeKernelIndex, hchange b', sign_mul, sign_pos hpos', mul_one]
  · intro μ
    refine ⟨hratio μ, ?_, ?_⟩
    · intro hμ
      simp only [relativeKernelIndex, hratio μ, sign_mul, sign_pos (div_pos hμ hpos), one_mul]
    · intro hμ
      rw [map_neg, neg_pos] at hμ
      simp only [relativeKernelIndex, hratio μ, sign_mul, sign_neg (div_neg_of_neg_of_pos hμ hpos),
        neg_one_mul, SignType.coe_neg]
  · intro B hB
    have h₂ (p : ℝ × (V × V)) : (F ell p).2 = (A.coprod B) p.2 := by
      change A p.2.1 + L (p.1, p.2.2) = A p.2.1 + B p.2.2
      rw [hB]
    have hcollar : relativeKernelDet b A L ell = ell (1, 0) * relativeZeroDet b A B :=
      timeFirstDet (b.prod b) ambient (F ell) (A.coprod B) h₂
    refine ⟨hcollar, ?_⟩
    intro a ha
    have heval : ell τ = a * ell (1, 0) := by
      rw [ha]
      have hline : (a, (0 : V)) = a • ((1 : ℝ), (0 : V)) := by simp
      rw [hline, map_smul, smul_eq_mul]
    have hs : SignType.sign (ell (1, 0)) = SignType.sign a := by
      have hprod : 0 < a * ell (1, 0) := heval ▸ hpos
      rcases mul_pos_iff.mp hprod with ⟨ha', h₁⟩ | ⟨ha', h₁⟩
      · rw [sign_pos ha', sign_pos h₁]
      · rw [sign_neg ha', sign_neg h₁]
    simp only [relativeKernelIndex, relativeZeroIndex, hcollar, sign_mul, hs, SignType.coe_mul]

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

private noncomputable def relativeKernelCovector (b : Module.Basis (Fin n) ℝ V) (τ : ℝ × V) :
    ℝ × V →ₗ[ℝ] ℝ :=
  τ.1 • LinearMap.fst ℝ ℝ V +
    ∑ j, b.coord j τ.2 • ((b.coord j).comp (LinearMap.snd ℝ ℝ V))

private theorem relativeKernelCovector_apply (b : Module.Basis (Fin n) ℝ V) (τ q : ℝ × V) :
    relativeKernelCovector b τ q = τ.1 * q.1 + ∑ j, b.coord j τ.2 * b.coord j q.2 := by
  simp only [relativeKernelCovector, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    smul_eq_mul]

private theorem relativeKernelCovector_symm (b : Module.Basis (Fin n) ℝ V) (p q : ℝ × V) :
    relativeKernelCovector b p q = relativeKernelCovector b q p := by
  simp only [relativeKernelCovector_apply]
  exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

private theorem relativeKernelCovector_pos (b : Module.Basis (Fin n) ℝ V)
    (τ : ℝ × V) (hτ : τ ≠ 0) : 0 < relativeKernelCovector b τ τ := by
  classical
  rw [relativeKernelCovector_apply]
  by_cases ht : τ.1 = 0
  · have hx : τ.2 ≠ 0 := fun hx ↦ hτ (Prod.ext ht hx)
    have hn : ∃ j, b.coord j τ.2 ≠ 0 := by
      by_contra! hz
      exact hx (b.forall_coord_eq_zero_iff.mp hz)
    obtain ⟨j, hj⟩ := hn
    rw [ht, zero_mul, zero_add]
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ht)
      (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)

/-- Integer orientation of a kernel direction, computed from its time and material
coordinates in the same basis as the two spatial column blocks. -/
noncomputable def relativeKernelOrientation (b : Module.Basis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ × V) : ℤ :=
  relativeKernelIndex b A L (relativeKernelCovector b τ)

/-- A nonzero regular kernel direction selects a basis-independent sign. Scaling
the direction multiplies the index by the scalar's sign, including at zero. -/
theorem relativeKernelOrientation_properties (b : Module.Basis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ × V)
    (hL : L.range = A.rangeᗮ) (hk : L τ = 0) (hτ : τ ≠ 0) :
    (relativeKernelOrientation b A L τ = 1 ∨ relativeKernelOrientation b A L τ = -1) ∧
    (∀ b' : Module.Basis (Fin n) ℝ V,
      relativeKernelOrientation b' A L τ = relativeKernelOrientation b A L τ) ∧
    (∀ a : ℝ, relativeKernelOrientation b A L (a • τ) =
      (SignType.sign a : ℤ) * relativeKernelOrientation b A L τ) ∧
    (∀ ell : ℝ × V →ₗ[ℝ] ℝ, 0 < ell τ →
      relativeKernelIndex b A L ell = relativeKernelOrientation b A L τ) ∧
    (∀ B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)), (∀ q : ℝ × V, L q = B q.2) →
      ∀ a : ℝ, τ = (a, 0) →
        relativeKernelOrientation b A L τ = (SignType.sign a : ℤ) * relativeZeroIndex b A B) := by
  let D := relativeKernelCovector b τ
  have hpos : 0 < D τ := relativeKernelCovector_pos b τ hτ
  obtain ⟨_, hsign, _, hratio, hcollar⟩ := relativeKernelIndex_properties b A L D τ hL hk hpos
  refine ⟨hsign, ?_, ?_, ?_, ?_⟩
  · intro b'
    let D' := relativeKernelCovector b' τ
    have hp' : 0 < D' τ := relativeKernelCovector_pos b' τ hτ
    have hchange := (relativeKernelIndex_properties b A L D' τ hL hk hp').2.2.1 b'
    exact hchange.2.trans ((hratio D').2.1 hp')
  · intro a
    let D' := relativeKernelCovector b (a • τ)
    have heval : D' τ = a * D τ := by
      calc
        D' τ = D (a • τ) := relativeKernelCovector_symm b (a • τ) τ
        _ = a • D τ := D.map_smul a τ
        _ = a * D τ := rfl
    have hdet : relativeKernelDet b A L D' = a * relativeKernelDet b A L D := by
      rw [(hratio D').1, heval, mul_div_cancel_right₀ _ hpos.ne']
    change (SignType.sign (relativeKernelDet b A L D') : ℤ) =
      (SignType.sign a : ℤ) * (SignType.sign (relativeKernelDet b A L D) : ℤ)
    rw [hdet, sign_mul, SignType.coe_mul]
  · exact fun ell h ↦ (hratio ell).2.1 h
  · exact fun B hB a ha ↦ (hcollar B hB).2 a ha

/-- For a fixed material basis, continuity of the time and material columns and of the
kernel direction's coordinates makes the integer orientation constant on each preconnected set. -/
theorem relativeKernelOrientation_continuous {X : Type*} [TopologicalSpace X]
    (b : Module.Basis (Fin n) ℝ V)
    (A : X → V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : X → ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (τ : X → ℝ × V)
    (hτt : Continuous (fun x ↦ (τ x).1))
    (hτu : ∀ j, Continuous (fun x ↦ b.coord j (τ x).2))
    (hLt : Continuous (fun x ↦ L x (1, 0)))
    (hA : ∀ j, Continuous (fun x ↦ A x (b j)))
    (hLu : ∀ j, Continuous (fun x ↦ L x (0, b j)))
    (hr : ∀ x, (L x).range = (A x).rangeᗮ)
    (hk : ∀ x, L x (τ x) = 0) (hτ : ∀ x, τ x ≠ 0) :
    Continuous (fun x ↦ relativeKernelOrientation b (A x) (L x) (τ x)) ∧
    ∀ s : Set X, IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s,
      relativeKernelOrientation b (A x) (L x) (τ x) =
        relativeKernelOrientation b (A y) (L y) (τ y) := by
  classical
  let ell (x : X) := relativeKernelCovector b (τ x)
  have hcov (q : ℝ × V) : Continuous (fun x ↦ ell x q) := by
    simp only [ell, relativeKernelCovector_apply]
    exact (hτt.mul continuous_const).add
      (continuous_finsetSum _ fun j _ ↦ (hτu j).mul continuous_const)
  let time := Module.Basis.singleton Unit ℝ
  let src := time.prod (b.prod b)
  let dst := time.prod (relativeKernelAmbientBasis n)
  let T (x : X) := relativeKernelMap (A x) (L x) (ell x)
  let Mat (x : X) := LinearMap.toMatrix src dst (T x)
  have hcol (j : Unit ⊕ (Fin n ⊕ Fin n)) : Continuous (fun x ↦ T x (src j)) := by
    cases j with
    | inl j =>
      cases j
      have es : src (Sum.inl ()) = ((1 : ℝ), ((0 : V), (0 : V))) := by
        simp [src, time, Module.Basis.prod_apply] <;> rfl
      rw [es]
      change Continuous (fun x ↦ (ell x (1, 0), A x 0 + L x (1, 0)))
      simpa only [map_zero, zero_add] using (hcov (1, 0)).prodMk hLt
    | inr j =>
      cases j with
      | inl j =>
        have es : src (Sum.inr (Sum.inl j)) = ((0 : ℝ), (b j, (0 : V))) := by
          simp [src, Module.Basis.prod_apply] <;> rfl
        rw [es]
        change Continuous (fun x ↦ (ell x (0, 0), A x (b j) + L x ((0 : ℝ), (0 : V))))
        have hz (x : X) : L x ((0 : ℝ), (0 : V)) = 0 := (L x).map_zero
        simpa only [hz, add_zero] using (hcov (0, 0)).prodMk (hA j)
      | inr j =>
        have es : src (Sum.inr (Sum.inr j)) = ((0 : ℝ), ((0 : V), b j)) := by
          simp [src, Module.Basis.prod_apply] <;> rfl
        rw [es]
        change Continuous (fun x ↦ (ell x (0, b j), A x 0 + L x (0, b j)))
        simpa only [map_zero, zero_add] using (hcov (0, b j)).prodMk (hLu j)
  have hM : Continuous Mat := by
    apply continuous_matrix
    intro i j
    simp only [Mat, LinearMap.toMatrix_apply]
    exact (dst.coord i).continuous_of_finiteDimensional.comp (hcol j)
  let d (x : X) := relativeKernelDet b (A x) (L x) (ell x)
  have hd : Continuous d := hM.matrix_det
  have hne (x : X) : d x ≠ 0 :=
    (relativeKernelIndex_properties b (A x) (L x) (ell x) (τ x) (hr x) (hk x)
      (relativeKernelCovector_pos b (τ x) (hτ x))).1
  have hsign : Continuous (fun x : X ↦ SignType.sign (d x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (continuousAt_sign_of_ne_zero (hne x)).comp hd.continuousAt
  have hcast : Continuous (fun v : SignType ↦ (v : ℤ)) := continuous_of_discreteTopology
  refine ⟨hcast.comp hsign, ?_⟩
  intro s hs x hx y hy
  have hsingle := (hs.image (fun z : X ↦ SignType.sign (d z)) hsign.continuousOn).subsingleton
  exact congrArg (fun v : SignType ↦ (v : ℤ)) (hsingle ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

end CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch10

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Transporting both material slots and their common basis through the same linear
equivalence preserves the kernel orientation, even for degenerate data. -/
theorem relativeKernelOrientation_reparametrize {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    (e : V ≃ₗ[ℝ] V') (b : Module.Basis (Fin n) ℝ V)
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)))
    (L : ℝ × V →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ × V) :
    let P := (LinearEquiv.refl ℝ ℝ).prodCongr e
    relativeKernelOrientation (b.map e) (A.comp e.symm.toLinearMap)
      (L.comp P.symm.toLinearMap) (P τ) = relativeKernelOrientation b A L τ := by
  classical
  intro P
  have hcoord (j : Fin n) (u : V) : (b.map e).coord j (e u) = b.coord j u := by
    change b.repr (e.symm (e u)) j = b.repr u j
    rw [e.symm_apply_apply]
  have hcov (q : ℝ × V) :
      relativeKernelCovector (b.map e) (P τ) (P q) = relativeKernelCovector b τ q := by
    simp only [relativeKernelCovector_apply]
    change τ.1 * q.1 + ∑ j, (b.map e).coord j (e τ.2) * (b.map e).coord j (e q.2) = _
    simp only [hcoord]
  let T (p : ℝ × (V × V)) : ℝ × (V' × V') := (p.1, e p.2.1, e p.2.2)
  let F := relativeKernelMap A L (relativeKernelCovector b τ)
  let F' := relativeKernelMap (A.comp e.symm.toLinearMap) (L.comp P.symm.toLinearMap)
    (relativeKernelCovector (b.map e) (P τ))
  have hmap (p : ℝ × (V × V)) : F' (T p) = F p := by
    rcases p with ⟨s, v, u⟩
    change (relativeKernelCovector (b.map e) (P τ) (P (s, u)),
        A (e.symm (e v)) + L (P.symm (P (s, u)))) =
      (relativeKernelCovector b τ (s, u), A v + L (s, u))
    rw [hcov, e.symm_apply_apply, P.symm_apply_apply]
  let time := Module.Basis.singleton Unit ℝ
  let src := time.prod (b.prod b)
  let src' := time.prod ((b.map e).prod (b.map e))
  let dst := time.prod (relativeKernelAmbientBasis n)
  have hcol (j : Unit ⊕ (Fin n ⊕ Fin n)) : src' j = T (src j) := by
    rcases j with j | (j | j) <;>
      simp [src', src, T, Module.Basis.prod_apply, LinearMap.inl_apply,
        LinearMap.inr_apply] <;> rfl
  have hmat : LinearMap.toMatrix src' dst F' = LinearMap.toMatrix src dst F := by
    ext i j
    simp only [LinearMap.toMatrix_apply, hcol, hmap]
  change (SignType.sign (LinearMap.toMatrix src' dst F').det : ℤ) =
    (SignType.sign (LinearMap.toMatrix src dst F).det : ℤ)
  rw [hmat]

end CriticalEmbedding.NewBatch10
