import CriticalEmbedding.Stress.ReferenceNormalSprayUniformSubmersion

open Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace

namespace CriticalEmbedding.Stress

set_option maxHeartbeats 800000 in
private theorem currentKernelGraph_from_table
    {ι U W V : Type*} [Fintype ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (row : ι → W →L[ℝ] ℝ) (hdetect : ∀ w, (∀ i, row i w = 0) → w = 0)
    (G : U → ι → Fin 2 → V) (q : U)
    (hG : HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q)) :
    let C := fun b ↦ ∑ i, (row i).smulRight (G b i 0)
    ∀ hC : Function.Surjective (C q),
      let F := fun b ↦ (supportedRankKernelGraph (C q) hC (C b), fun i ↦ G b i 1)
      HasFDerivAt F (fderiv ℝ F q) q ∧ Function.Surjective (fderiv ℝ F q) := by
  classical
  intro C hC F
  let L := fderiv ℝ G q
  let reading (i : ι) (j : Fin 2) : (ι → Fin 2 → V) →L[ℝ] V :=
    (ContinuousLinearMap.proj j : (Fin 2 → V) →L[ℝ] V).comp
      (ContinuousLinearMap.proj i : (ι → Fin 2 → V) →L[ℝ] (Fin 2 → V))
  let first : (ι → Fin 2 → V) →L[ℝ] (W →L[ℝ] V) :=
    ∑ i, (ContinuousLinearMap.smulRightL ℝ W V (row i)).comp (reading i 0)
  let second : (ι → Fin 2 → V) →L[ℝ] (ι → V) := ContinuousLinearMap.pi fun i ↦
    reading i 1
  let Γ := supportedRankKernelGraphDerivative (C q) hC
  have hfirst (x : ι → Fin 2 → V) :
      first x = ∑ i, (row i).smulRight (x i 0) := by
    simp only [first, sum_apply]
    rfl
  have hcomp : C = first ∘ G := funext fun b ↦ (hfirst (G b)).symm
  have hder : HasFDerivAt C (first.comp L) q := by
    rw [hcomp]
    exact first.hasFDerivAt.comp q hG.1
  have hgraph : HasFDerivAt (fun b ↦ supportedRankKernelGraph (C q) hC (C b))
      (Γ.comp (first.comp L)) q :=
    HasFDerivAt.comp (f := C) (g := supportedRankKernelGraph (C q) hC) q
      (supportedRankKernelGraph_hasFDerivAt (C q) hC) hder
  have hsecond : HasFDerivAt (fun b ↦ fun i ↦ G b i 1) (second.comp L) q :=
    second.hasFDerivAt.comp q hG.1
  have hF : HasFDerivAt F ((Γ.comp (first.comp L)).prod (second.comp L)) q :=
    HasFDerivAt.prodMk (f₁ := fun b : U ↦ supportedRankKernelGraph (C q) hC (C b))
      (f₂ := fun b : U ↦ fun i ↦ G b i 1)
      (f₁' := Γ.comp (first.comp L)) (f₂' := second.comp L) hgraph hsecond
  rw [hF.fderiv]
  refine ⟨hF, ?_⟩
  rintro ⟨velocity, s⟩
  have hΓ : Function.Surjective Γ := by
    simpa only [(supportedRankKernelGraph_hasFDerivAt (C q) hC).fderiv] using
      supportedKernelGraph_fderiv_surjective (C q) hC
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
  exact currentKernelGraph_from_table row hdetect G q hG hC

end CriticalEmbedding.Stress
