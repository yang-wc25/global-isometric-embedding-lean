import CriticalEmbedding.Stress.ReferenceNormalSpraySubmersion

open Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Stress

universe u v w uY vY wY uι uZ

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Y : Type wY} {ι : Type uι} {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The same tuple of ambient four-column parameters acts on the slow coefficient
field at every point. The spray time is fixed at one. -/
noncomputable def referenceNormalSprayGlobalFamily
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N) (q : ι → Cols N) (y : Y) (i : ι) : Cols N :=
  (referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) (q i) 1 y).toContinuousLinearMap

variable {EY : Type uY} {HY : Type vY} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι]

set_option maxHeartbeats 1000000 in
/-- The global coefficient field is smooth, agrees with the initial field at
zero parameter, and retains its normal values and energy. At each nominated
mark its two normal readings per label have jointly surjective derivative. -/
theorem referenceNormalSprayGlobalFamily_spec
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x))
    (hπ : ContMDiff IY I ∞ π)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i))
    (hAs : ∀ i, ContMDiff IY 𝓘(ℝ, Cols N) ∞ (A i))
    (hn : ∀ y i u, A i y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    {Z : Type uZ} (slow : Z → Y) (r : Z → ι → Fin 2 → D₄)
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z i, χ i (slow z) = 1)
    (hrank : ∀ z i, 3 ≤ Module.finrank ℝ
      (((A i (slow z)).codRestrict (normalSpace (I := I) f (π (slow z)))
        (hn (slow z) i)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := fun y ↦ normalSpace (I := I) f (π y)
    ContMDiff (𝓘(ℝ, ι → Cols N).prod IY) 𝓘(ℝ, ι → Cols N) ∞
        (fun p : (ι → Cols N) × Y ↦ Ω p.1 p.2) ∧
      (∀ y i, Ω 0 y i = A i y) ∧
      (∀ q y i, (∑ k : Fin 4, ‖Ω q y i (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2) ∧
      ∃ hΩ : ∀ q y i u, Ω q y i u ∈ S y, ∀ z,
        let G : (ι → Cols N) → ι → Fin 2 → S (slow z) := fun q i j ↦
          ⟨Ω q (slow z) i (r z i j), hΩ q (slow z) i (r z i j)⟩
        HasFDerivAt G (fderiv ℝ G 0) 0 ∧ Function.Surjective (fderiv ℝ G 0) := by
  classical
  intro Ω S
  let U := ι → Cols N
  have heval (q : U) (y : Y) (i : ι) (u : D₄) :
      Ω q y i u = referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) (q i) 1 y u := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) u
  refine ⟨?_, ?_, ?_, ?_⟩
  · let J := 𝓘(ℝ, U).prod IY
    have hq : ContMDiff J 𝓘(ℝ, U) ∞ (Prod.fst : U × Y → U) := contMDiff_fst
    have hy : ContMDiff J IY ∞ (Prod.snd : U × Y → Y) := contMDiff_snd
    apply contMDiff_pi_module_iff.2
    intro i
    have hqi : ContMDiff J 𝓘(ℝ, Cols N) ∞ (fun p : U × Y ↦ p.1 i) :=
      contMDiff_pi_module_iff.1 hq i
    have ht : ContMDiff J 𝓘(ℝ) ∞ (fun _ : U × Y ↦ (1 : ℝ)) := contMDiff_const
    have harg : ContMDiff J ((𝓘(ℝ).prod 𝓘(ℝ, Cols N)).prod IY) ∞
        (fun p : U × Y ↦ (((1 : ℝ), p.1 i), p.2)) := (ht.prodMk hqi).prodMk hy
    exact (referenceNormalSphereSpray_contMDiff_operator (I := I) (IY := IY)
      f π (R i) (χ i) (A i) hf hinj hπ (hR i) (hRs i) (hχs i) (hAs i)).comp harg
  · intro y i
    have ht : referenceNormalSphereTangent (I := I) f π (R i) (χ i) (A i) 0 y = 0 := by
      simp [referenceNormalSphereTangent, supportedCoefficientTangent]
    have hz : referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) 0 1 y =
        (A i y).toLinearMap := by
      rw [referenceNormalSphereSpray, ht]
      simp [coefficientSpherePath, columnEnergy, energyRadiusFactor,
        Real.sqrt_sq (hR i y).le, (hR i y).ne']
    apply ContinuousLinearMap.ext
    intro u
    rw [heval]
    exact congrArg (fun L : D₄ →ₗ[ℝ] EuclideanSpace ℝ (Fin N) ↦ L u) hz
  · intro q y i
    simpa only [heval] using referenceNormalSphereSpray_energy (I := I)
      f π (R i) (χ i) (A i) (q i) 1 y (hR i y) (henergy y i)
  · have hΩ (q : U) (y : Y) (i : ι) (u : D₄) : Ω q y i u ∈ S y := by
      rw [heval]
      exact referenceNormalSphereSpray_normal (I := I) f π (R i) (χ i) (A i) (q i) 1 y (hn y i) u
    refine ⟨hΩ, ?_⟩
    intro z G
    let P := fun (q : U) (i : ι) ↦
      (referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) (q i) 1 (slow z)).codRestrict
        (S (slow z)) (referenceNormalSphereSpray_normal (I := I)
          f π (R i) (χ i) (A i) (q i) 1 (slow z) (hn (slow z) i))
    let G' := fun (q : U) (i : ι) (j : Fin 2) ↦ P q i (r z i j)
    have heq : G = G' := by
      funext q i j
      apply Subtype.ext
      exact heval q (slow z) i (r z i j)
    rw [heq]
    exact referenceNormalSphereSpray_hasSurjectiveFDerivAt_doubleReadings (I := I)
      f π R χ A (slow z) (hn (slow z)) (fun i ↦ hR i (slow z)) (hplateau z)
      (r z) (hlin z) (hrank z)

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open scoped InnerProductSpace

universe uE vH wM wY' uLabel

variable {E : Type uE} {H : Type vH} {M : Type wM} {Y : Type wY'} {ι : Type uLabel}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- At a plateau of the global family, the raw direction given by a normal
Frobenius-tangent table realizes that entire table as the parameter derivative. -/
theorem referenceNormalSprayGlobalFamily_fderiv_fixes_normal_tangents
    [Fintype ι] (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N) (y : Y) (hR : ∀ i, 0 < R i y) (hχ : ∀ i, χ i y = 1) :
    let F := fun q : ι → Cols N ↦ referenceNormalSprayGlobalFamily (I := I) f π R χ A q y
    HasFDerivAt F (fderiv ℝ F 0) 0 ∧
      ∀ Ht : ι → Cols N,
        (∀ i u, Ht i u ∈ normalSpace (I := I) f (π y)) →
        (∀ i, (∑ j : Fin 4, ⟪A i y (EuclideanSpace.single j 1),
          Ht i (EuclideanSpace.single j 1)⟫_ℝ) = 0) →
        fderiv ℝ F 0 Ht = Ht := by
  classical
  intro F
  let U := ι → Cols N
  choose L hL hT using fun i ↦ referenceNormalSphereSpray_hasFDerivAt_parameter
    (I := I) f π (R i) (χ i) (A i) y (hR i)
  let D : U →L[ℝ] U := ContinuousLinearMap.pi fun i ↦ (L i).comp (ContinuousLinearMap.proj i)
  have hd (i : ι) : HasFDerivAt (fun q : U ↦ F q i)
      ((L i).comp (ContinuousLinearMap.proj i)) 0 := by
    let g := fun b : Cols N ↦
      (referenceNormalSphereSpray (I := I) f π (R i) (χ i) (A i) b 1 y).toContinuousLinearMap
    have hg : HasFDerivAt g (L i) 0 := hL i
    exact HasFDerivAt.comp (f := fun q : U ↦ q i) (g := g) (0 : U) hg
      (ContinuousLinearMap.proj i : U →L[ℝ] Cols N).hasFDerivAt
  have hF : HasFDerivAt F D 0 := hasFDerivAt_pi.2 hd
  refine ⟨hF.differentiableAt.hasFDerivAt, ?_⟩
  intro Ht hn hradial
  rw [hF.fderiv]
  funext i
  change L i (Ht i) = Ht i
  let S := normalSpace (I := I) f (π y)
  have hproj : referenceNormalFourColumns (I := I) f (π y) (Ht i) = Ht i := by
    apply ContinuousLinearMap.ext
    intro u
    exact Submodule.starProjection_mem_subspace_eq_self (⟨Ht i u, hn i u⟩ : S)
  have hr : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ)
      (A i y).toLinearMap (Ht i).toLinearMap = 0 := by
    change (∑ j : Fin 4, ⟪A i y (EuclideanSpace.basisFun (Fin 4) ℝ j),
      Ht i (EuclideanSpace.basisFun (Fin 4) ℝ j)⟫_ℝ) = 0
    simpa only [EuclideanSpace.basisFun_apply] using hradial i
  have ht : referenceNormalSphereTangent (I := I) f π (R i) (χ i) (A i) (Ht i) y =
      (Ht i).toLinearMap := by
    unfold referenceNormalSphereTangent
    rw [hproj]
    unfold supportedCoefficientTangent
    rw [hr, zero_div, zero_smul, sub_zero, hχ i, one_smul]
  calc
    L i (Ht i) = (referenceNormalSphereTangent (I := I) f π
        (R i) (χ i) (A i) (Ht i) y).toContinuousLinearMap := hT i (Ht i)
    _ = (Ht i).toLinearMap.toContinuousLinearMap :=
      congrArg (fun k : D₄ →ₗ[ℝ] EuclideanSpace ℝ (Fin N) ↦ k.toContinuousLinearMap) ht
    _ = Ht i := LinearMap.toContinuousLinearMap.apply_symm_apply (Ht i)

end CriticalEmbedding.Stress
