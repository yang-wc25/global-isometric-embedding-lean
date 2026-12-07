import CriticalEmbedding.Stress.ReferenceNormalSprayUniformSubmersion

open Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace

namespace CriticalEmbedding.Stress

set_option maxHeartbeats 800000 in
private theorem kernelGraph_from_table
    {ι U W V Z : Type*} [Fintype ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (row : ι → W →L[ℝ] ℝ) (hdetect : ∀ w, (∀ i, row i w = 0) → w = 0)
    (G : U → ι → Fin 2 → V) (q : U)
    (hG : HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q)) :
    let C := fun b ↦ ∑ i, (row i).smulRight (G b i 0)
    ∀ (ψ : (W →L[ℝ] V) → Z) (Γ : (W →L[ℝ] V) →L[ℝ] Z),
      HasFDerivAt ψ Γ (C q) → Function.Surjective Γ →
      let F := fun b ↦ (ψ (C b), fun i ↦ G b i 1)
      HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  classical
  intro C ψ Γ hψ hΓ F
  let L := fderiv ℝ G q
  let reading (i : ι) (j : Fin 2) : (ι → Fin 2 → V) →L[ℝ] V :=
    (ContinuousLinearMap.proj j : (Fin 2 → V) →L[ℝ] V).comp
      (ContinuousLinearMap.proj i : (ι → Fin 2 → V) →L[ℝ] (Fin 2 → V))
  let first : (ι → Fin 2 → V) →L[ℝ] (W →L[ℝ] V) :=
    ∑ i, (ContinuousLinearMap.smulRightL ℝ W V (row i)).comp (reading i 0)
  let second : (ι → Fin 2 → V) →L[ℝ] (ι → V) := ContinuousLinearMap.pi fun i ↦
    reading i 1
  have hfirst (x : ι → Fin 2 → V) :
      first x = ∑ i, (row i).smulRight (x i 0) := by
    simp only [first, sum_apply]
    rfl
  have hcomp : C = first ∘ G := funext fun b ↦ (hfirst (G b)).symm
  have hder : HasFDerivAt C (first.comp L) q := by
    rw [hcomp]
    exact first.hasFDerivAt.comp q hG.1
  have hgraph : HasFDerivAt (fun b ↦ ψ (C b))
      (Γ.comp (first.comp L)) q :=
    HasFDerivAt.comp (f := C) (g := ψ) q hψ hder
  have hsecond : HasFDerivAt (fun b ↦ fun i ↦ G b i 1) (second.comp L) q :=
    second.hasFDerivAt.comp q hG.1
  have hF : HasFDerivAt F ((Γ.comp (first.comp L)).prod (second.comp L)) q :=
    HasFDerivAt.prodMk (f₁ := fun b : U ↦ ψ (C b))
      (f₂ := fun b : U ↦ fun i ↦ G b i 1)
      (f₁' := Γ.comp (first.comp L)) (f₂' := second.comp L) hgraph hsecond
  rw [hF.fderiv]
  refine ⟨hF, ?_⟩
  rintro ⟨velocity, s⟩
  obtain ⟨Δ, hΔ⟩ := hΓ velocity
  obtain ⟨v, hv⟩ := exists_tensor_sum_of_detects (fun i ↦ (row i).toLinearMap) hdetect Δ.toLinearMap
  let table : ι → Fin 2 → V := fun i ↦ ![v i, s i]
  have hΔtable : first table = Δ := by
    rw [hfirst]
    apply ContinuousLinearMap.ext
    intro w
    calc
      (∑ i, (row i).smulRight (table i 0)) w = ∑ i, row i w • table i 0 := by
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      _ = Δ w := hv w
  have honto : Function.Surjective L := hG.2
  obtain ⟨a, ha⟩ := honto table
  refine ⟨a, Prod.ext ?_ ?_⟩
  · change Γ (first (L a)) = velocity
    rw [ha, hΔtable, hΔ]
  · change second (L a) = s
    rw [ha]
    rfl

set_option maxHeartbeats 800000 in
private theorem blockGraph_derivative_onto
    {K D : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (X : (K × D) →L[ℝ] D) (e : D ≃L[ℝ] D)
    (hR : supportedKernelRightBlock X = (e : D →L[ℝ] D)) :
    Function.Surjective (fderiv ℝ (supportedKernelBlockGraph (E := K) (F := D)) X) := by
  intro H
  let Δ : (K × D) →L[ℝ] D :=
    -((e : D →L[ℝ] D).comp H).comp (ContinuousLinearMap.fst ℝ K D)
  have hright : supportedKernelRightBlock Δ = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    change -(e (H 0)) = 0
    simp
  have hleft : supportedKernelLeftBlock Δ = -(e : D →L[ℝ] D).comp H := by
    apply ContinuousLinearMap.ext
    intro k
    rfl
  have hline (t : ℝ) : supportedKernelBlockGraph (X + t • Δ) =
      supportedKernelBlockGraph X + t • H := by
    have hr : supportedKernelRightBlock (X + t • Δ) = (e : D →L[ℝ] D) := by
      rw [map_add, map_smul, hright, smul_zero, add_zero, hR]
    have hl : supportedKernelLeftBlock (X + t • Δ) =
        supportedKernelLeftBlock X + t • (-(e : D →L[ℝ] D).comp H) := by
      rw [map_add, map_smul, hleft]
    apply ContinuousLinearMap.ext
    intro k
    change -((supportedKernelRightBlock (X + t • Δ)).inverse
        (supportedKernelLeftBlock (X + t • Δ) k)) =
      -((supportedKernelRightBlock X).inverse (supportedKernelLeftBlock X k)) + t • H k
    simp only [hr, hR, ContinuousLinearMap.inverse_equiv, hl]
    change -(e.symm (supportedKernelLeftBlock X k + t • -(e (H k)))) =
      -(e.symm (supportedKernelLeftBlock X k)) + t • H k
    simp only [map_add, map_smul, map_neg, ContinuousLinearEquiv.symm_apply_apply, smul_neg]
    abel
  have hG := ((supportedKernelBlockGraph_contDiffAt X e hR).differentiableAt
    (by simp)).hasFDerivAt
  have hactual : HasDerivAt (fun t : ℝ ↦ supportedKernelBlockGraph (X + t • Δ))
      (fderiv ℝ (supportedKernelBlockGraph (E := K) (F := D)) X Δ) 0 :=
    hG.hasLineDerivAt Δ
  have hdesired : HasDerivAt (fun t : ℝ ↦ supportedKernelBlockGraph (X + t • Δ)) H 0 := by
    rw [funext hline]
    apply (hasDerivAt_const_add_iff (supportedKernelBlockGraph X)).2
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const H
  exact ⟨Δ, hactual.unique hdesired⟩

set_option maxHeartbeats 800000 in
private theorem fixedKernelGraph_derivative_onto
    {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : W →L[ℝ] V) (hB : Function.Surjective B) (C : W →L[ℝ] V)
    (e : B.kerᗮ ≃L[ℝ] B.kerᗮ)
    (hR : supportedKernelRightBlock (supportedRankKernelChartOperator B hB C) =
      (e : B.kerᗮ →L[ℝ] B.kerᗮ)) :
    Function.Surjective (fderiv ℝ (supportedRankKernelGraph B hB) C) := by
  let T := supportedRankKernelChartOperator B hB
  let k := supportedRankKernelCoordinates B
  let v := supportedRankKernelComplementEquiv B hB
  have hT : Function.Surjective T := by
    intro X
    refine ⟨((v : B.kerᗮ →L[ℝ] V).comp X).comp
      (k.symm : W →L[ℝ] (B.ker × B.kerᗮ)), ?_⟩
    apply ContinuousLinearMap.ext
    intro w
    change v.symm (v (X (k.symm (k w)))) = X w
    rw [k.symm_apply_apply, v.symm_apply_apply]
  let g := supportedKernelBlockGraph (E := B.ker) (F := B.kerᗮ)
  have hd : HasFDerivAt (supportedRankKernelGraph B hB) ((fderiv ℝ g (T C)).comp T) C :=
    HasFDerivAt.comp (f := T) (g := g) C
      ((supportedKernelBlockGraph_contDiffAt (T C) e hR).differentiableAt (by simp)).hasFDerivAt
      T.hasFDerivAt
  rw [hd.fderiv]
  exact (blockGraph_derivative_onto (T C) e hR).comp hT

universe u v w z uW uι

variable {E : Type u} {H : Type v} {M : Type w} {T : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type uW} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type uι} [Fintype ι] {N : ℕ}

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- At a parameter where the full double readings are submersive and the
current compression is onto, its kernel graph and the second readings have
a jointly surjective derivative along the same spray parameters. -/
theorem referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_currentKernelGraph_readings
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : ι → T → ℝ)
    (A : ι → T → Cols N) (y : T) (r : ι → Fin 2 → D₄)
    (row : ι → W →L[ℝ] ℝ) (hdetect : ∀ w, (∀ i, row i w = 0) → w = 0)
    (q : ι → Cols N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := normalSpace (I := I) f (π y)
    ∀ hn : ∀ b i j, Ω b y i (r i j) ∈ S,
      let G := fun (b : ι → Cols N) (i : ι) (j : Fin 2) ↦ (⟨Ω b y i (r i j), hn b i j⟩ : S)
      let C := fun b ↦ ∑ i, (row i).smulRight (G b i 0)
      (HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q)) →
      ∀ hC : Function.Surjective (C q),
        let F := fun b ↦ (supportedRankKernelGraph (C q) hC (C b), fun i ↦ G b i 1)
        HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  intro Ω S hn G C hG hC F
  have hd := supportedRankKernelGraph_hasFDerivAt (C q) hC
  exact kernelGraph_from_table row hdetect G q hG (supportedRankKernelGraph (C q) hC)
    (fderiv ℝ (supportedRankKernelGraph (C q) hC) (C q)) hd.differentiableAt.hasFDerivAt
    (supportedKernelGraph_fderiv_surjective (C q) hC)

/-- On the invertible-right-block domain of a fixed anchor, the same kernel
chart and the second readings of the actual spray have a jointly surjective derivative. -/
theorem referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_fixedKernelGraph_readings
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : ι → T → ℝ)
    (A : ι → T → Cols N) (y : T) (r : ι → Fin 2 → D₄)
    (row : ι → W →L[ℝ] ℝ) (hdetect : ∀ w, (∀ i, row i w = 0) → w = 0)
    (q : ι → Cols N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := normalSpace (I := I) f (π y)
    ∀ hn : ∀ b i j, Ω b y i (r i j) ∈ S,
      let G := fun (b : ι → Cols N) (i : ι) (j : Fin 2) ↦ (⟨Ω b y i (r i j), hn b i j⟩ : S)
      let C := fun b ↦ ∑ i, (row i).smulRight (G b i 0)
      (HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q)) →
      ∀ (B : W →L[ℝ] S) (hB : Function.Surjective B) (e : B.kerᗮ ≃L[ℝ] B.kerᗮ),
        supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C q)) =
          (e : B.kerᗮ →L[ℝ] B.kerᗮ) →
        let F := fun b ↦ (supportedRankKernelGraph B hB (C b), fun i ↦ G b i 1)
        HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  intro Ω S hn G C hG B hB e hR F
  have hd := (supportedKernelGraph_contDiffAt_of_rightBlock B hB (C q) e hR).differentiableAt
    (by simp)
  exact kernelGraph_from_table row hdetect G q hG (supportedRankKernelGraph B hB)
    (fderiv ℝ (supportedRankKernelGraph B hB) (C q)) hd.hasFDerivAt
    (fixedKernelGraph_derivative_onto B hB (C q) e hR)

private theorem doubleReadings_in_coordinates
    {ι U V V₀ : Type*} [Fintype ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (eS : V ≃L[ℝ] V₀) (G : U → ι → Fin 2 → V) (q : U)
    (hG : HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q)) :
    let Gₑ := fun b i j ↦ eS (G b i j)
    HasFDerivAt Gₑ (fderiv ℝ Gₑ q) q ∧ Function.Surjective (fderiv ℝ Gₑ q) := by
  intro Gₑ
  let T : (ι → Fin 2 → V) →L[ℝ] (ι → Fin 2 → V₀) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ((eS : V →L[ℝ] V₀).comp (ContinuousLinearMap.proj j : (Fin 2 → V) →L[ℝ] V)).comp
        (ContinuousLinearMap.proj i : (ι → Fin 2 → V) →L[ℝ] (Fin 2 → V))
  have hT : Function.Surjective T := by
    intro v
    refine ⟨fun i j ↦ eS.symm (v i j), ?_⟩
    funext i j
    exact eS.apply_symm_apply (v i j)
  have hd : HasFDerivAt Gₑ (T.comp (fderiv ℝ G q)) q :=
    HasFDerivAt.comp (f := G) (g := T) q T.hasFDerivAt hG.1
  rw [hd.fderiv]
  exact ⟨hd, hT.comp hG.2⟩

/-- Express the actual normal readings in one fiber coordinate equivalence
and use the right block of the anchor in those same coordinates. -/
theorem referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_fixedKernelGraph_readings_inCoordinates
    {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (f : M → EuclideanSpace ℝ (Fin N)) (π : T → M) (R χ : ι → T → ℝ)
    (A : ι → T → Cols N) (y : T) (r : ι → Fin 2 → D₄)
    (row : ι → W →L[ℝ] ℝ) (hdetect : ∀ w, (∀ i, row i w = 0) → w = 0)
    (q : ι → Cols N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := normalSpace (I := I) f (π y)
    ∀ (hn : ∀ b i j, Ω b y i (r i j) ∈ S) (eS : S ≃L[ℝ] V₀),
      let G := fun (b : ι → Cols N) (i : ι) (j : Fin 2) ↦ (⟨Ω b y i (r i j), hn b i j⟩ : S)
      let Gₑ := fun b i j ↦ eS (G b i j)
      let C := fun b ↦ ∑ i, (row i).smulRight (Gₑ b i 0)
      (HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q)) →
      ∀ (B : W →L[ℝ] V₀) (hB : Function.Surjective B) (e : B.kerᗮ ≃L[ℝ] B.kerᗮ),
        supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C q)) =
          (e : B.kerᗮ →L[ℝ] B.kerᗮ) →
        let F := fun b ↦ (supportedRankKernelGraph B hB (C b), fun i ↦ Gₑ b i 1)
        HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  intro Ω S hn eS G Gₑ C hG B hB e hR F
  have hGₑ := doubleReadings_in_coordinates eS G q hG
  have hd := (supportedKernelGraph_contDiffAt_of_rightBlock B hB (C q) e hR).differentiableAt
    (by simp)
  exact kernelGraph_from_table row hdetect Gₑ q hGₑ (supportedRankKernelGraph B hB)
    (fderiv ℝ (supportedRankKernelGraph B hB) (C q)) hd.hasFDerivAt
    (fixedKernelGraph_derivative_onto B hB (C q) e hR)

end CriticalEmbedding.Stress
