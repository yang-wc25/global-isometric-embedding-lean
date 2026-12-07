import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Stress.KernelTransport
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.NormalGraphBounds
import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.FourPartMean
import NormalPolar.ConstructionNormalEquiv
import NormalPolar.Smooth
import Mathlib.Geometry.Manifold.Instances.Real

open Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open CriticalEmbedding.Installation CriticalEmbedding.Reference
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Stress

noncomputable section

private theorem initialHeightGraph_coordinates {m q N : ℕ} {M : Type*} (h : m + q = N)
    (u : M → E m) (b : M → E q) (δ : ℝ) :
    initialHeightGraph h δ u b =
      (fun x ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)
        (referenceGraph u b δ x)) := by
  subst N
  funext x
  change graphConcat m q (u x, 0) + graphConcat m q (δ • ((0 : E m), b x)) =
    graphConcat m q (u x, δ • b x)
  rw [← map_add]
  exact congrArg (graphConcat m q) (by ext <;> simp)

private theorem mem_normal_iff {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] (F : M → E k) (x : M) (w : E k) :
    w ∈ normalSpace (I := 𝓘(ℝ,E n)) F x ↔
      ∀ v, inner ℝ (mvfderiv 𝓘(ℝ,E n) F x v) w = 0 := by
  change w ∈ (mvfderiv 𝓘(ℝ,E n) F x).toLinearMap.rangeᗮ ↔ _
  constructor
  · intro hw v
    exact hw _ ⟨v, rfl⟩
  · rintro h _ ⟨v, rfl⟩
    exact h v

/-- For a normal test vector it suffices to test against the vertical columns before projection. -/
private theorem perp_projected_range {a k : ℕ} (N : Submodule ℝ (E k))
    (V : E a →L[ℝ] E k) {w : E k} (hw : w ∈ N) :
    w ∈ ((N.starProjection.comp V).toLinearMap.range)ᗮ ↔
      ∀ t, inner ℝ (V t) w = 0 := by
  have hh (t : E a) : inner ℝ (N.starProjection (V t)) w = inner ℝ (V t) w := by
    rw [N.inner_starProjection_left_eq_right, N.starProjection_eq_self_iff.mpr hw]
  constructor
  · intro h t
    exact (hh t).symm.trans (h _ ⟨t, rfl⟩)
  · rintro h _ ⟨t, rfl⟩
    exact (hh t).trans (h t)

private theorem chart_residual_range {n m q k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] (u : M → E m) (b : M → E q) (δ : ℝ)
    (e : E (m+q) ≃ₗᵢ[ℝ] E k) (F : M → E k)
    (hF : F = fun x ↦ e (referenceGraph u b δ x))
    (hu : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E m) u)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E m) u x))
    (hb : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E q) b)
    (x : M) (S : Submodule ℝ (E m)) (p : S ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,E n)) u x) :
    let N := normalSpace (I := 𝓘(ℝ,E n)) F x
    let V := e.toLinearIsometry.comp (graphRight m q)
    let J := (e.toLinearIsometry.comp (graphLeft m q)).comp
      ((normalSpace (I := 𝓘(ℝ,E n)) u x).subtypeₗᵢ.comp p.toLinearIsometry)
    J.toLinearMap.range = N ⊓ ((N.starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ := by
  intro N V J
  let A := (mvfderiv 𝓘(ℝ,E n) u x).toLinearMap
  let B := (δ • mvfderiv 𝓘(ℝ,E n) b x).toLinearMap
  have hA : Function.Injective A := (NormedSpace.fromTangentSpace (u x)).injective.comp (hi x)
  let t := slopeOfHorizontalInjection A B hA
  let K := (graphTangentPlane t)ᗮ
  have hplane : graphTangentPlane t =
      (mvfderiv 𝓘(ℝ,E n) (referenceGraph u b δ) x).toLinearMap.range :=
    graphTangentPlane_referenceGraph (hu x) (hb x) (hi x) δ
  have hδb : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E q) (fun y ↦ δ • b y) x :=
    (δ • ContinuousLinearMap.id ℝ (E q)).differentiableAt.mdifferentiableAt.comp x (hb x)
  have hg : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E (m+q)) (referenceGraph u b δ) x :=
    (graphConcat m q).toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp x
      ((hu x).prodMk_space hδb)
  have hn (w : E (m+q)) : e w ∈ N ↔ w ∈ K := by
    change e w ∈ normalSpace (I := 𝓘(ℝ,E n)) F x ↔ w ∈ (graphTangentPlane t)ᗮ
    rw [hplane]
    change e w ∈ normalSpace (I := 𝓘(ℝ,E n)) F x ↔
      w ∈ normalSpace (I := 𝓘(ℝ,E n)) (referenceGraph u b δ) x
    rw [mem_normal_iff, mem_normal_iff, hF]
    change (∀ v, inner ℝ (mvfderiv 𝓘(ℝ,E n)
      (e.toContinuousLinearEquiv.toContinuousLinearMap ∘ referenceGraph u b δ) x v) (e w) = 0) ↔ _
    rw [mvfderiv_linear_postcomp _ hg]
    change (∀ v, inner ℝ (e (mvfderiv 𝓘(ℝ,E n) (referenceGraph u b δ) x v)) (e w) = 0) ↔ _
    simp only [LinearIsometryEquiv.inner_map_map]
  apply Submodule.ext
  intro w
  obtain ⟨z, rfl⟩ := e.surjective w
  have hpair :
      e z ∈ N ∧ e z ∈ ((N.starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ ↔
        z ∈ K ∧ z ∈ (graphVerticalNormal t).toLinearMap.rangeᗮ := by
    constructor
    · rintro ⟨hnz,hvz⟩
      refine ⟨(hn z).1 hnz, (perp_projected_range K (graphRight m q).toContinuousLinearMap
        ((hn z).1 hnz)).2 (fun v ↦ ?_)⟩
      have hv := (perp_projected_range N V.toContinuousLinearMap hnz).1 hvz v
      change inner ℝ (e (graphRight m q v)) (e z) = 0 at hv
      simpa only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.inner_map_map] using hv
    · rintro ⟨hnz,hvz⟩
      refine ⟨(hn z).2 hnz, (perp_projected_range N V.toContinuousLinearMap
        ((hn z).2 hnz)).2 (fun v ↦ ?_)⟩
      have hv := (perp_projected_range K (graphRight m q).toContinuousLinearMap hnz).1 hvz v
      change inner ℝ (e (graphRight m q v)) (e z) = 0
      simpa only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.inner_map_map] using hv
  change e z ∈ J.toLinearMap.range ↔ e z ∈ N ∧
    e z ∈ ((N.starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ
  refine Iff.trans ?_ (hpair.trans (normal_orthogonal_to_vertical_iff t z)).symm
  constructor
  · rintro ⟨v,hv⟩
    change e (graphLeft m q (p v : E m)) = e z at hv
    exact ⟨p v, (e.injective hv).symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨a, ha⟩ := p.surjective v
    refine ⟨a, ?_⟩
    change e (graphLeft m q (p a : E m)) = _
    rw [ha]

/-- The one fixed H2 graph receives the transported reference spray in exactly its residual
normal space. The same isometry preserves the coefficient rank, the prescribed energy and
the complete two-slot Fourier polynomial of the decoded family. -/
theorem referenceNormalSprayGlobalFamily_initialCriticalGraph_residual
    {n : ℕ} (hn : 7 ≤ n) {M Pulse Res P O Ax Mode Site : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [Fintype P]
    (fRef u : M → E (2*n-1)) (b : M → E (2*n+1)) (δ : ℝ)
    (hu : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x))
    (hb : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b)
    (hgap : ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
      (normalSpace (I := 𝓘(ℝ,E n)) fRef x).starProjection‖ < 1)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → E 4 →L[ℝ] E (2*n-1))
    (hnA : ∀ y i v, A i y v ∈ normalSpace (I := 𝓘(ℝ,E n)) fRef y.1)
    (hR : ∀ i y, 0 < R i y)
    (hseed : ∀ i y, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    (T : TerminalFourierData P Res Mode M (fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) fRef x))
    (D : SlowDebit.FourPartData O Res Ax Mode Site M) :
    let m := 2*n-1
    let qv := (n-2)*(n-1)/2
    let S := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) fRef x
    let L := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) u x
    let e := criticalGraphCoordinates n hn
    let bq := padHeight (Phase1Check.reference_inventory n hn).2.2.1 b
    let F := initialCriticalGraph hn δ u b
    let N := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) F x
    let V := e.toLinearIsometry.comp (graphRight m qv)
    let J : (x : M) → S x →ₗᵢ[ℝ] E (criticalDim n) := fun x ↦
      (e.toLinearIsometry.comp (graphLeft m qv)).comp
      ((L x).subtypeₗᵢ.comp (actualNormalPolarEquiv (L x) (S x) (hgap x)).toLinearIsometry)
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,E n)) fRef (Prod.fst : M × Pulse → M) R χ A
    F = (fun x ↦ e (referenceGraph u bq δ x)) ∧
      (∀ x, (J x).toLinearMap.range = N x ⊓
        (((N x).starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ) ∧
      ∃ hΩ : ∀ ρ y i v, Ω ρ y i v ∈ S y.1,
        let B : (Res → E 4 →L[ℝ] E m) → (y : M × Pulse) → Res → E 4 →L[ℝ] S y.1 :=
          fun ρ y i ↦ (Ω ρ y i).codRestrict (S y.1) (hΩ ρ y i)
        let actual : (Res → E 4 →L[ℝ] E m) → (M × Pulse) → Res → E 4 →L[ℝ] E (criticalDim n) :=
          fun ρ y i ↦ (J y.1).toContinuousLinearMap.comp (B ρ y i)
        (∀ ρ y i, Module.finrank ℝ (actual ρ y i).toLinearMap.range =
          Module.finrank ℝ (B ρ y i).toLinearMap.range ∧
          (∑ k : Fin 4, ‖actual ρ y i (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2) ∧
        ∀ ρ (d : M → Pulse),
          let C := fun i x (k : Fin 2) ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
            B ρ (x,d x) i (EuclideanSpace.single (![0,2] k) 1)
          let B' := fun i x (k : Fin 2) ↦ (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
            B ρ (x,d x) i (EuclideanSpace.single (![1,3] k) 1)
          let T' := {T with cosAccel := C, sinAccel := B'}
          ∀ a x (v w : TangentSpace 𝓘(ℝ,E n) x),
            trigGramCoefficients (D.residual ×ˢ (Finset.univ : Finset (Fin 2))) T'.harmonicRow
              (fun k ↦ J x (T'.residualCos D a x v k)) (fun k ↦ J x (T'.residualSin D a x v k))
              (fun k ↦ J x (T'.residualCos D a x w k)) (fun k ↦ J x (T'.residualSin D a x w k)) =
              T'.residualGram D a x v w := by
  intro m qv S L e bq F N V J Ω
  have hF : F = fun x ↦ e (referenceGraph u bq δ x) :=
    initialHeightGraph_coordinates (Phase1Check.reference_inventory n hn).1 u bq δ
  have hpad : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E qv) bq := by
    intro x
    dsimp only [bq, padHeight]
    exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt.comp x (hb x)
  refine ⟨hF, fun x ↦ chart_residual_range u bq δ e F hF hu hi hpad x (S x)
    (actualNormalPolarEquiv (L x) (S x) (hgap x)), ?_⟩
  have hev (ρ : Res → E 4 →L[ℝ] E m) (y : M × Pulse) (i : Res) (v : E 4) :
      Ω ρ y i v = referenceNormalSphereSpray (I := 𝓘(ℝ,E n)) fRef Prod.fst
        (R i) (χ i) (A i) (ρ i) 1 y v := by
    with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
  have hΩ (ρ : Res → E 4 →L[ℝ] E m) (y : M × Pulse) (i : Res) (v : E 4) : Ω ρ y i v ∈ S y.1 := by
    rw [hev]
    exact referenceNormalSphereSpray_normal (I := 𝓘(ℝ,E n)) fRef Prod.fst
      (R i) (χ i) (A i) (ρ i) 1 y (hnA y i) v
  refine ⟨hΩ, ?_⟩
  intro B actual
  constructor
  · intro ρ y i
    constructor
    · change Module.finrank ℝ ((J y.1).toLinearMap.comp (B ρ y i).toLinearMap).range = _
      rw [LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective (J y.1).toLinearMap (J y.1).injective
        (B ρ y i).toLinearMap.range).symm.finrank_eq
    · calc
        _ = ∑ k : Fin 4, ‖Ω ρ y i (EuclideanSpace.single k 1)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          exact congrArg (fun t : ℝ ↦ t ^ 2) ((J y.1).norm_map (B ρ y i (EuclideanSpace.single k 1)))
        _ = _ := by
          simp only [hev]
          exact referenceNormalSphereSpray_energy (I := 𝓘(ℝ,E n)) fRef Prod.fst
            (R i) (χ i) (A i) (ρ i) 1 y (hR i y) (hseed i y)
  · intro ρ d C B' T' a x v w
    exact T'.residualGram_isometric_transport D a x v w (J x)

section Transport

open scoped Manifold

local notation "Pulse" => Set.Icc (0 : ℝ) 1
local notation "Cols" k:arg => (E 4 →L[ℝ] E k)
local notation "SlowModel" n:arg => ModelWithCorners.prod 𝓘(ℝ,E n) (𝓡∂ 1)

/-- On the entire closed pulse interval, transporting the coefficient field into the
fixed initial graph is jointly smooth in its raw parameter and slow variables. The
ambient operator restricts to the residual isometry used for this same horizontal map. -/
theorem referenceNormalSprayGlobalFamily_initialCriticalGraph_transport_contMDiff
    {n : ℕ} (hn : 7 ≤ n) {M Res : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype Res]
    (fRef u : M → E (2*n-1))
    (hf : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ fRef)
    (hif : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) fRef x))
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u)
    (hiu : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x))
    (hgap : ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
      (normalSpace (I := 𝓘(ℝ,E n)) fRef x).starProjection‖ < 1)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Cols (2*n-1))
    (hR : ∀ i y, 0 < R i y)
    (hRs : ∀ i, ContMDiff (SlowModel n) 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff (SlowModel n) 𝓘(ℝ) ∞ (χ i))
    (hA : ∀ i, ContMDiff (SlowModel n) 𝓘(ℝ, Cols (2*n-1)) ∞ (A i))
    (hnA : ∀ y i t, A i y t ∈ normalSpace (I := 𝓘(ℝ,E n)) fRef y.1) :
    let m := 2*n-1
    let S := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) fRef x
    let L := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) u x
    let H := (criticalGraphCoordinates n hn).toLinearIsometry.comp (graphLeft m ((n-2)*(n-1)/2))
    let J := fun x ↦ H.comp
      ((L x).subtypeₗᵢ.comp (actualNormalPolarEquiv (L x) (S x) (hgap x)).toLinearIsometry)
    let Jamb := fun x ↦ H.toContinuousLinearMap.comp
      (actualPolarOperator (L x).starProjection (S x).starProjection)
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,E n)) fRef
      (Prod.fst : M × Pulse → M) R χ A
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m →L[ℝ] E (criticalDim n)) ∞ Jamb ∧
      (∀ x, (Jamb x).comp (S x).subtypeL = (J x).toContinuousLinearMap) ∧
      ContMDiff (𝓘(ℝ, Res → Cols m).prod (SlowModel n)) 𝓘(ℝ, Res → Cols (criticalDim n)) ∞
        (fun p : (Res → Cols m) × (M × Pulse) ↦ fun i ↦ (Jamb p.2.1).comp (Ω p.1 p.2 i)) ∧
      ∃ hΩ : ∀ q y i t, Ω q y i t ∈ S y.1, ∀ q y i,
        (Jamb y.1).comp (Ω q y i) = (J y.1).toContinuousLinearMap.comp
          ((Ω q y i).codRestrict (S y.1) (hΩ q y i)) := by
  classical
  intro m S L H J Jamb Ω
  let T := fun x ↦ actualPolarOperator (L x).starProjection (S x).starProjection
  have hT : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m →L[ℝ] E m) ∞ T :=
    contMDiffOn_univ.mp (contMDiffOn_actualPolarOperator 𝓘(ℝ,E n) _ _ Set.univ
      (smooth_immersion_normal_projection (I := 𝓘(ℝ,E n)) u hu hiu).contMDiffOn
      (smooth_immersion_normal_projection (I := 𝓘(ℝ,E n)) fRef hf hif).contMDiffOn
      (fun x _ ↦ hgap x))
  have hJamb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m →L[ℝ] E (criticalDim n)) ∞ Jamb :=
    contMDiff_const.clm_comp hT
  have hrestr (x : M) : (Jamb x).comp (S x).subtypeL = (J x).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change H (actualPolarOperator (L x).starProjection (S x).starProjection (v : E m)) =
      H (actualNormalPolarEquiv (L x) (S x) (hgap x) v : E m)
    apply congrArg (fun w : E m ↦ H w)
    rw [← actualNormalPolarEquiv_operator (L x) (S x) (hgap x)]
    simp [ContinuousLinearMap.comp_apply]
  refine ⟨hJamb, hrestr, ?_, ?_⟩
  · let U := Res → Cols m
    let Y := M × Pulse
    let IY := SlowModel n
    let IQ := 𝓘(ℝ,U).prod IY
    have hq : ContMDiff IQ 𝓘(ℝ,U) ∞ (Prod.fst : U × Y → U) := contMDiff_fst
    have hy : ContMDiff IQ IY ∞ (Prod.snd : U × Y → Y) := contMDiff_snd
    have hx : ContMDiff IY 𝓘(ℝ,E n) ∞ (Prod.fst : Y → M) := contMDiff_fst
    apply contMDiff_pi_module_iff.2
    intro i
    have hqi : ContMDiff IQ 𝓘(ℝ,Cols m) ∞ (fun p : U × Y ↦ p.1 i) :=
      contMDiff_pi_module_iff.1 hq i
    have ht : ContMDiff IQ 𝓘(ℝ) ∞ (fun _ : U × Y ↦ (1 : ℝ)) := contMDiff_const
    have harg : ContMDiff IQ ((𝓘(ℝ).prod 𝓘(ℝ,Cols m)).prod IY) ∞
        (fun p : U × Y ↦ (((1 : ℝ), p.1 i), p.2)) := (ht.prodMk hqi).prodMk hy
    have hΩi : ContMDiff IQ 𝓘(ℝ,Cols m) ∞ (fun p : U × Y ↦ Ω p.1 p.2 i) :=
      (referenceNormalSphereSpray_contMDiff_operator (I := 𝓘(ℝ,E n)) (IY := IY)
        fRef Prod.fst (R i) (χ i) (A i) hf hif hx (hR i) (hRs i) (hχ i) (hA i)).comp harg
    exact (hJamb.comp (hx.comp hy)).clm_comp hΩi
  · have hΩ (q : Res → Cols m) (y : M × Pulse) (i : Res) (t : E 4) :
        Ω q y i t ∈ S y.1 := by
      have heval : Ω q y i t = referenceNormalSphereSpray (I := 𝓘(ℝ,E n)) fRef Prod.fst
          (R i) (χ i) (A i) (q i) 1 y t := by
        with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) t
      rw [heval]
      exact referenceNormalSphereSpray_normal (I := 𝓘(ℝ,E n)) fRef Prod.fst
        (R i) (χ i) (A i) (q i) 1 y (hnA y i) t
    refine ⟨hΩ, ?_⟩
    intro q y i
    apply ContinuousLinearMap.ext
    intro t
    exact congrArg (fun F : S y.1 →L[ℝ] E (criticalDim n) ↦
      F (⟨Ω q y i t, hΩ q y i t⟩ : S y.1)) (hrestr y.1)

end Transport

/-- At the same raw parameter and complete mark, the transported compression takes
values in the residual normal space of the fixed initial graph. Its held kernel and
second readings identify the physical bad set in the original parameter space. -/
theorem referenceNormalSprayGlobalFamily_initialCriticalGraph_signedKernel
    {n k : ℕ} (hn : 7 ≤ n) {M Pulse Res Z : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [Fintype Res]
    (fRef u : M → E (2*n-1)) (b : M → E (2*n+1)) (δ : ℝ)
    (hu : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x))
    (hb : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b)
    (hgap : ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) u x).starProjection -
      (normalSpace (I := 𝓘(ℝ,E n)) fRef x).starProjection‖ < 1)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → E 4 →L[ℝ] E (2*n-1))
    (hnA : ∀ y i v, A i y v ∈ normalSpace (I := 𝓘(ℝ,E n)) fRef y.1)
    {W : M × Pulse → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
    (slow : Z → M × Pulse) (held : (z : Z) → W (slow z) →ₗ[ℝ] (Fin k → ℝ))
    (row : (z : Z) → Res → W (slow z) →ₗ[ℝ] ℝ)
    (angle : Z → Res → Real.Angle) (r r₁ : Res → Real.Angle → E 4) :
    let m := 2*n-1
    let qv := (n-2)*(n-1)/2
    let S := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) fRef x
    let L := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) u x
    let e := criticalGraphCoordinates n hn
    let F := initialCriticalGraph hn δ u b
    let N := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) F x
    let V := e.toLinearIsometry.comp (graphRight m qv)
    let D := fun x ↦ N x ⊓ (((N x).starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ
    let J : (x : M) → S x →ₗᵢ[ℝ] E (criticalDim n) := fun x ↦
      (e.toLinearIsometry.comp (graphLeft m qv)).comp
        ((L x).subtypeₗᵢ.comp (actualNormalPolarEquiv (L x) (S x) (hgap x)).toLinearIsometry)
    let Raw := Res → E 4 →L[ℝ] E m
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,E n)) fRef (Prod.fst : M × Pulse → M) R χ A
    ∃ j : (x : M) → S x ≃ₗᵢ[ℝ] D x, ∃ hj : ∀ x (v : S x), (j x v : E (criticalDim n)) = J x v,
      ∃ hΩ : ∀ q y i v, Ω q y i v ∈ S y.1,
        let B : Raw → (y : M × Pulse) → Res → E 4 →ₗ[ℝ] S y.1 :=
          fun q y i ↦ ((Ω q y i).codRestrict (S y.1) (hΩ q y i)).toLinearMap
        let BF : Raw → (y : M × Pulse) → Res → E 4 →ₗ[ℝ] D y.1 := fun q y i ↦
          ((J y.1).toLinearMap.comp (B q y i)).codRestrict (D y.1)
            (fun v ↦ hj y.1 (B q y i v) ▸ (j y.1 (B q y i v)).property)
        let C := fun q ↦ Phase1.compression («V» := W) (E := fun y ↦ S y.1) slow held row (B q) angle r
        let CF := fun q ↦ Phase1.compression («V» := W) (E := fun y ↦ D y.1) slow held row (BF q) angle r
        let K := fun q ↦ Phase1.signedKernel («V» := W) (E := fun y ↦ S y.1) slow held row (B q) angle r
        let KF := fun q ↦ Phase1.signedKernel («V» := W) (E := fun y ↦ D y.1) slow held row (BF q) angle r
        (∀ q z Q, j (slow z).1 (C q z Q) = CF q z Q) ∧
        (∀ q z, Function.Surjective (C q z) ↔ Function.Surjective (CF q z)) ∧
        (∀ q z, KF q z = K q z) ∧
        (∀ q z i, BF q (slow z) i (r₁ i (angle z i)) =
          j (slow z).1 (B q (slow z) i (r₁ i (angle z i)))) ∧
        ∀ bad : (z : Z) → Submodule ℝ (held z).ker → (Res → D (slow z).1) → Prop,
          {w : Raw × Z | bad w.2 (KF w.1 w.2)
            (fun i ↦ BF w.1 (slow w.2) i (r₁ i (angle w.2 i)))} =
          {w : Raw × Z | bad w.2 (K w.1 w.2)
            (fun i ↦ j (slow w.2).1 (B w.1 (slow w.2) i (r₁ i (angle w.2 i))))} := by
  classical
  intro m qv S L e F N V D J Raw Ω
  let bq := padHeight (Phase1Check.reference_inventory n hn).2.2.1 b
  have hF : F = fun x ↦ e (referenceGraph u bq δ x) :=
    initialHeightGraph_coordinates (Phase1Check.reference_inventory n hn).1 u bq δ
  have hpad : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E qv) bq := by
    intro x
    dsimp only [bq, padHeight]
    exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt.comp x (hb x)
  have hRange (x : M) : (J x).toLinearMap.range = D x :=
    chart_residual_range u bq δ e F hF hu hi hpad x (S x) (actualNormalPolarEquiv (L x) (S x) (hgap x))
  let j (x : M) : S x ≃ₗᵢ[ℝ] D x := (J x).equivRange.trans (LinearIsometryEquiv.ofEq _ _ (hRange x))
  have hj (x : M) (v : S x) : (j x v : E (criticalDim n)) = J x v := rfl
  have hΩ (q : Raw) (y : M × Pulse) (i : Res) (v : E 4) : Ω q y i v ∈ S y.1 := by
    have hev : Ω q y i v = referenceNormalSphereSpray (I := 𝓘(ℝ,E n)) fRef Prod.fst
        (R i) (χ i) (A i) (q i) 1 y v := by
      with_unfolding_all exact congrFun (LinearMap.coe_toContinuousLinearMap' _) v
    rw [hev]
    exact referenceNormalSphereSpray_normal (I := 𝓘(ℝ,E n)) fRef Prod.fst
      (R i) (χ i) (A i) (q i) 1 y (hnA y i) v
  refine ⟨j, hj, hΩ, ?_⟩
  intro B BF C CF K KF
  have hcol (q : Raw) (y : M × Pulse) (i : Res) (d : E 4) :
      j y.1 (B q y i d) = BF q y i d := Subtype.ext (hj y.1 (B q y i d))
  have ht (q : Raw) (z : Z) :=
    compression_transport_at («V» := W) (V' := W) (E := fun y ↦ S y.1) (E' := fun y ↦ D y.1)
      slow held held row row (B q) (BF q) angle r z (LinearEquiv.refl ℝ _) (j (slow z).1).toLinearEquiv
      (fun _ _ ↦ rfl) (hcol q (slow z))
  have hker (q : Raw) (z : Z) : KF q z = K q z := by
    ext Q
    exact ((ht q z).2.2 Q).symm
  have hsecond (q : Raw) (z : Z) (i : Res) :
      BF q (slow z) i (r₁ i (angle z i)) = j (slow z).1 (B q (slow z) i (r₁ i (angle z i))) :=
    (hcol q (slow z) i _).symm
  refine ⟨fun q z ↦ (ht q z).1, fun q z ↦ (ht q z).2.1, hker, hsecond, ?_⟩
  intro bad
  ext w
  change bad w.2 (KF w.1 w.2) _ ↔ bad w.2 (K w.1 w.2) _
  rw [hker w.1 w.2, funext (hsecond w.1 w.2)]

private theorem residualProjection_eq_of_range {m k : ℕ}
    (H : E m →ₗᵢ[ℝ] E k) (L : Submodule ℝ (E m)) (D : Submodule ℝ (E k))
    (hr : (H.comp L.subtypeₗᵢ).toLinearMap.range = D) :
    D.starProjection = H.toContinuousLinearMap.comp
      (L.starProjection.comp H.toContinuousLinearMap.adjoint) := by
  apply ContinuousLinearMap.ext
  intro w
  change D.starProjection w = H (L.starProjection (H.toContinuousLinearMap.adjoint w))
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := D)
  · rw [← hr]
    exact ⟨⟨_, L.starProjection_apply_mem (H.toContinuousLinearMap.adjoint w)⟩, rfl⟩
  · intro z hz
    rw [← hr] at hz
    obtain ⟨v, rfl⟩ := hz
    change inner ℝ (w - H (L.starProjection (H.toContinuousLinearMap.adjoint w))) (H (v : E m)) = 0
    have ha : inner ℝ (H.toContinuousLinearMap.adjoint w) (v : E m) = inner ℝ w (H (v : E m)) :=
      H.toContinuousLinearMap.adjoint_inner_left (v : E m) w
    rw [inner_sub_left, H.inner_map_map, ← ha, ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero (K := L) _ _ v.property

/-- The physical residual projector of the height graph is determined by the horizontal
immersion. Its ambient formula, and hence its smoothness, hold for every height scale
and every differentiable height map. -/
theorem referenceNormalSpray_initialCriticalGraph_residualProjection
    {n : ℕ} (hn : 7 ≤ n) {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (u : M → E (2*n-1)) (b : M → E (2*n+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) u x))
    (hb : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b) :
    let m := 2*n-1
    let qv := (n-2)*(n-1)/2
    let e := criticalGraphCoordinates n hn
    let H := e.toLinearIsometry.comp (graphLeft m qv)
    let V := e.toLinearIsometry.comp (graphRight m qv)
    let F := initialCriticalGraph hn δ u b
    let L := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) u x
    let N := fun x ↦ normalSpace (I := 𝓘(ℝ,E n)) F x
    let D := fun x ↦ N x ⊓ (((N x).starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ
    (∀ x, (D x).starProjection = H.toContinuousLinearMap.comp
      ((L x).starProjection.comp H.toContinuousLinearMap.adjoint)) ∧
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n) →L[ℝ] E (criticalDim n)) ∞
        (fun x ↦ (D x).starProjection) := by
  intro m qv e H V F L N D
  let bq := padHeight (Phase1Check.reference_inventory n hn).2.2.1 b
  have hF : F = fun x ↦ e (referenceGraph u bq δ x) :=
    initialHeightGraph_coordinates (Phase1Check.reference_inventory n hn).1 u bq δ
  have hpad : MDifferentiable 𝓘(ℝ,E n) 𝓘(ℝ,E qv) bq := by
    intro x
    dsimp only [bq, padHeight]
    exact (ContinuousLinearMap.differentiableAt _).mdifferentiableAt.comp x (hb x)
  have hproj (x : M) : (D x).starProjection = H.toContinuousLinearMap.comp
      ((L x).starProjection.comp H.toContinuousLinearMap.adjoint) := by
    apply residualProjection_eq_of_range H (L x) (D x)
    exact chart_residual_range u bq δ e F hF (fun y ↦ (hu y).mdifferentiableAt (by simp))
      hi hpad x (L x) (LinearIsometryEquiv.refl ℝ (L x))
  refine ⟨hproj, ?_⟩
  rw [funext hproj]
  have hL : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m →L[ℝ] E m) ∞ (fun x ↦ (L x).starProjection) :=
    smooth_immersion_normal_projection (I := 𝓘(ℝ,E n)) u hu hi
  exact contMDiff_const.clm_comp (hL.clm_comp contMDiff_const)

end
end CriticalEmbedding.Stress
