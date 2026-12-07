import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.NormalGraphBounds
import CriticalEmbedding.Installation.H2SingleWitness
import CriticalEmbedding.Installation.FourPartMean
import NormalPolar.ConstructionNormalEquiv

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
  ext w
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
      simpa only [LinearIsometryEquiv.inner_map_map] using hv
    · rintro ⟨hnz,hvz⟩
      refine ⟨(hn z).2 hnz, (perp_projected_range N V.toContinuousLinearMap
        ((hn z).2 hnz)).2 (fun v ↦ ?_)⟩
      have hv := (perp_projected_range K (graphRight m q).toContinuousLinearMap hnz).1 hvz v
      change inner ℝ (e (graphRight m q v)) (e z) = 0
      simpa only [LinearIsometryEquiv.inner_map_map] using hv
  change e z ∈ J.toLinearMap.range ↔ e z ∈ N ∧ _
  rw [hpair, normal_orthogonal_to_vertical_iff t z]
  constructor
  · rintro ⟨v,hv⟩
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
    let J := fun x ↦ (e.toLinearIsometry.comp (graphLeft m qv)).comp
      ((L x).subtypeₗᵢ.comp (actualNormalPolarEquiv (L x) (S x) (hgap x)).toLinearIsometry)
    let Ω := referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,E n)) fRef (Prod.fst : M × Pulse → M) R χ A
    F = (fun x ↦ e (referenceGraph u bq δ x)) ∧
      (∀ x, (J x).toLinearMap.range = N x ⊓
        (((N x).starProjection.comp V.toContinuousLinearMap).toLinearMap.range)ᗮ) ∧
      ∃ hΩ : ∀ ρ y i v, Ω ρ y i v ∈ S y.1,
        let B := fun ρ y i ↦ (Ω ρ y i).codRestrict (S y.1) (hΩ ρ y i)
        let actual := fun ρ y i ↦ (J y.1).toContinuousLinearMap.comp (B ρ y i)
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

end
end CriticalEmbedding.Stress
