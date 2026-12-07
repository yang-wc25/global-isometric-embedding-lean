import CriticalEmbedding.Stress.ReferenceNormalSprayGlobalFamily
import CriticalEmbedding.Stress.QuantitativeKernelSurjectivity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Manifold GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.Stress

universe u v w uY vY wY uι uZ

private theorem continuous_parameter_fderiv
    {U V EY HY Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    [IsManifold IY 1 Y] (Ω : U → Y → V)
    (hΩ : ContMDiff (𝓘(ℝ, U).prod IY) 𝓘(ℝ, V) ∞ (fun p : U × Y ↦ Ω p.1 p.2)) :
    Continuous (fun p : U × Y ↦ fderiv ℝ (fun q ↦ Ω q p.2) p.1) := by
  let J := 𝓘(ℝ, U).prod IY
  let F := fun (p : U × Y) (q : U) ↦ Ω q p.2
  let g := (Prod.fst : U × Y → U)
  have harg : ContMDiff (J.prod 𝓘(ℝ, U)) J ∞
      (fun p : (U × Y) × U ↦ (p.2, p.1.2)) :=
    contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
  have hF : ContMDiff (J.prod 𝓘(ℝ, U)) 𝓘(ℝ, V) ∞ (Function.uncurry F) := hΩ.comp harg
  have hg : ContMDiff J 𝓘(ℝ, U) 0 g := contMDiff_fst
  apply continuous_iff_continuousAt.2
  intro p₀
  have hp := ContMDiffAt.mfderiv (I := 𝓘(ℝ, U)) (I' := 𝓘(ℝ, V)) (J := J)
    (x₀ := p₀) F g hF.contMDiffAt hg.contMDiffAt (by simp)
  let Dm : U × Y → U →L[ℝ] V := fun p ↦ mfderiv 𝓘(ℝ, U) 𝓘(ℝ, V) (F p) (g p)
  have hc := inTangentCoordinates_model_space (I := 𝓘(ℝ, U)) (I' := 𝓘(ℝ, V))
    g (fun p ↦ F p (g p)) Dm p₀
  have hm : ContMDiffAt J 𝓘(ℝ, U →L[ℝ] V) 0 Dm p₀ := by
    rw [← hc]
    exact hp
  have heq : Dm = fun p : U × Y ↦ fderiv ℝ (fun q ↦ Ω q p.2) p.1 := by
    funext p
    dsimp only [Dm]
    rw [mfderiv_eq_fderiv]
    apply ContinuousLinearMap.ext
    intro a
    rfl
  rw [← heq]
  exact hm.continuousAt

private noncomputable def applyReadingTable
    {ι D V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (r : ι → Fin 2 → D) :
    (ι → D →L[ℝ] V) →L[ℝ] (ι → Fin 2 → V) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (ContinuousLinearMap.apply ℝ V (r i j)).comp (ContinuousLinearMap.proj i)

private noncomputable def mapReadingTable
    {ι V V' : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (L : V →L[ℝ] V') :
    (ι → Fin 2 → V) →L[ℝ] (ι → Fin 2 → V') :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (L.comp (ContinuousLinearMap.proj j)).comp (ContinuousLinearMap.proj i)

private theorem exists_ball_projected_range
    {U H Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace Z] [CompactSpace Z] (M : U × Z → U →L[ℝ] H) (P : Z → H →L[ℝ] H)
    (hM : Continuous M) (hP : Continuous P) (hPP : ∀ z v, P z (P z v) = P z v)
    (h₀ : ∀ z v, ∃ a, P z (M (0, z) a) = P z v) :
    ∃ ε > 0, ∀ q ∈ Metric.ball (0 : U) ε, ∀ z v, ∃ a, P z (M (q, z) a) = P z v := by
  let T : U × Z → (U × H) →L[ℝ] H :=
    fun p ↦ ((P p.2).comp (M p)).coprod (ContinuousLinearMap.id ℝ H - P p.2)
  have hT : Continuous T := by
    apply continuous_clm_apply.2
    intro w
    change Continuous (fun p : U × Z ↦ P p.2 (M p w.1) + (w.2 - P p.2 w.2))
    exact ((hP.comp continuous_snd).clm_apply (hM.clm_apply continuous_const)).add
      (continuous_const.sub ((hP.comp continuous_snd).clm_apply continuous_const))
  have hT₀ (z : Z) : Function.Surjective (T (0, z)) := by
    intro v
    obtain ⟨a, ha⟩ := h₀ z v
    refine ⟨(a, v), ?_⟩
    change P z (M (0, z) a) + (v - P z v) = v
    rw [ha]
    abel
  obtain ⟨_, _, hnear⟩ := exists_uniform_preimage_bound_of_compact_marks T (0 : U)
    (fun _ ↦ hT.continuousAt) hT₀
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨ε, hε, ?_⟩
  intro q hq z v
  obtain ⟨w, hw, _⟩ := he q hq z (P z v)
  change P z (M (q, z) w.1) + (w.2 - P z w.2) = P z v at hw
  refine ⟨w.1, ?_⟩
  simpa only [map_add, map_sub, hPP, sub_self, add_zero] using congrArg (P z) hw

set_option maxHeartbeats 800000 in
private theorem exists_ball_fiber_readings
    {ι U V Z : Type*} [Fintype ι] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace Z] [CompactSpace Z] (S : Z → Submodule ℝ V)
    (hS : Continuous (fun z ↦ (S z).starProjection))
    (F : Z → U → ι → Fin 2 → V) (M : U × Z → U →L[ℝ] (ι → Fin 2 → V))
    (hM : Continuous M) (hF : ∀ z q, HasFDerivAt (F z) (M (q, z)) q)
    (hn : ∀ z q i j, F z q i j ∈ S z) :
    let G := fun (z : Z) (q : U) (i : ι) (j : Fin 2) ↦ (⟨F z q i j, hn z q i j⟩ : S z)
    (∀ z, Function.Surjective (fderiv ℝ (G z) 0)) →
    ∃ ε > 0, ∀ q ∈ Metric.ball (0 : U) ε, ∀ z,
      HasFDerivAt (G z) (fderiv ℝ (G z) q) q ∧ Function.Surjective (fderiv ℝ (G z) q) := by
  intro G h₀
  let H := ι → Fin 2 → V
  let P : Z → H →L[ℝ] H := fun z ↦ mapReadingTable (S z).starProjection
  let C : (z : Z) → H →L[ℝ] (ι → Fin 2 → S z) := fun z ↦
    mapReadingTable (S z).orthogonalProjectionOnto
  let J := fun (z : Z) (s : ι → Fin 2 → S z) (i : ι) (j : Fin 2) ↦ (s i j : V)
  have hP : Continuous P := by
    apply continuous_clm_apply.2
    intro v
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      hS.clm_apply (show Continuous (fun _ : Z ↦ v i j) from continuous_const)
  have hCJ (z : Z) (v : ι → Fin 2 → S z) : C z (J z v) = v := by
    funext i j
    exact (S z).orthogonalProjectionOnto_mem_subspace_eq_self (v i j)
  have hJC (z : Z) (v : H) : J z (C z v) = P z v := rfl
  have hPP (z : Z) (v : H) : P z (P z v) = P z v := by
    rw [← hJC z v, ← hJC z (J z (C z v)), hCJ]
  have hd (z : Z) (q : U) : HasFDerivAt (G z) ((C z).comp (M (q, z))) q := by
    have heq : G z = C z ∘ F z := by
      funext b i j
      exact ((S z).orthogonalProjectionOnto_mem_subspace_eq_self (G z b i j)).symm
    rw [heq]
    exact (C z).hasFDerivAt.comp q (hF z q)
  have hbase (z : Z) (v : H) : ∃ a, P z (M (0, z) a) = P z v := by
    obtain ⟨a, ha⟩ := h₀ z (C z v)
    rw [(hd z 0).fderiv] at ha
    exact ⟨a, congrArg (J z) ha⟩
  obtain ⟨ε, hε, he⟩ := exists_ball_projected_range M P hM hP hPP hbase
  refine ⟨ε, hε, ?_⟩
  intro q hq z
  refine ⟨(hd z q).differentiableAt.hasFDerivAt, ?_⟩
  intro v
  obtain ⟨a, ha⟩ := he q hq z (J z v)
  refine ⟨a, ?_⟩
  rw [(hd z q).fderiv]
  change C z (M (q, z) a) = v
  have h := congrArg (C z) ha
  simpa only [← hJC, hCJ] using h

variable {E : Type u} {H : Type v} {M : Type w}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Y : Type wY} {ι : Type uι} {N : ℕ}
  {EY : Type uY} {HY : Type vY} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY 1 Y] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [Fintype ι] {Z : Type uZ} [TopologicalSpace Z] [CompactSpace Z]

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Cols" n:arg => (D₄ →L[ℝ] EuclideanSpace ℝ (Fin n))

set_option maxHeartbeats 1000000 in
/-- A single ball of the global spray parameters keeps all double readings
submersive onto the true normal fibers throughout the compact marked space. -/
theorem referenceNormalSprayGlobalFamily_exists_ball_surjective_doubleReadings
    (f : M → EuclideanSpace ℝ (Fin N)) (π : Y → M) (R χ : ι → Y → ℝ)
    (A : ι → Y → Cols N)
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x))
    (hπ : ContMDiff IY I ∞ π)
    (hR : ∀ i y, 0 < R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hAs : ∀ i, ContMDiff IY 𝓘(ℝ, Cols N) ∞ (A i))
    (hn : ∀ y i u, A i y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖ ^ 2) = R i y ^ 2)
    (slow : Z → Y) (r : Z → ι → Fin 2 → D₄)
    (hslow : Continuous slow) (hrc : ∀ i j, Continuous (fun z ↦ r z i j))
    (hlin : ∀ z i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z i, χ i (slow z) = 1)
    (hrank : ∀ z i, 3 ≤ Module.finrank ℝ
      (((A i (slow z)).codRestrict (normalSpace (I := I) f (π (slow z)))
        (hn (slow z) i)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let S := fun y ↦ normalSpace (I := I) f (π y)
    ∃ hΩ : ∀ q y i u, Ω q y i u ∈ S y,
      ∃ ε > 0, ∀ q ∈ Metric.ball (0 : ι → Cols N) ε, ∀ z,
        let G : (ι → Cols N) → ι → Fin 2 → S (slow z) := fun b i j ↦
          ⟨Ω b (slow z) i (r z i j), hΩ b (slow z) i (r z i j)⟩
        HasFDerivAt G (fderiv ℝ G q) q ∧ Function.Surjective (fderiv ℝ G q) := by
  classical
  intro Ω S
  obtain ⟨hsmooth, _, _, hΩ, hbase⟩ := referenceNormalSprayGlobalFamily_spec
    (I := I) (IY := IY) f π R χ A hf hinj hπ hR hRs hχs hAs hn henergy
    slow r hlin hplateau hrank
  refine ⟨hΩ, ?_⟩
  let U := ι → Cols N
  let V := EuclideanSpace ℝ (Fin N)
  let Htab := ι → Fin 2 → V
  let E₀ : Z → U →L[ℝ] Htab := fun z ↦ applyReadingTable (r z)
  let D : U × Y → U →L[ℝ] U := fun p ↦ fderiv ℝ (fun q ↦ Ω q p.2) p.1
  let L : U × Z → U →L[ℝ] Htab := fun p ↦ (E₀ p.2).comp (D (p.1, slow p.2))
  let F := fun (z : Z) (q : U) ↦ E₀ z (Ω q (slow z))
  have hE : Continuous E₀ := by
    apply continuous_clm_apply.2
    intro a
    exact continuous_pi fun i ↦ continuous_pi fun j ↦ (a i).continuous.comp (hrc i j)
  have hD : Continuous D := continuous_parameter_fderiv (IY := IY) Ω hsmooth
  have hL : Continuous L := by
    apply continuous_clm_apply.2
    intro a
    exact (hE.comp continuous_snd).clm_apply
      ((hD.comp (continuous_fst.prodMk (hslow.comp continuous_snd))).clm_apply
        (show Continuous (fun _ : U × Z ↦ a) from continuous_const))
  have hF (z : Z) (q : U) : HasFDerivAt (F z) (L (q, z)) q := by
    have harg : ContMDiff 𝓘(ℝ, U) (𝓘(ℝ, U).prod IY) ∞ (fun b : U ↦ (b, slow z)) :=
      contMDiff_id.prodMk contMDiff_const
    have hslice : ContDiff ℝ ∞ (fun b : U ↦ Ω b (slow z)) := (hsmooth.comp harg).contDiff
    have hd := (hslice.differentiable (by simp) q).hasFDerivAt
    exact (E₀ z).hasFDerivAt.comp q hd
  have hS : Continuous (fun z ↦ (S (slow z)).starProjection) :=
    (smooth_immersion_normal_projection (I := I) f hf hinj).continuous.comp
      (hπ.continuous.comp hslow)
  exact exists_ball_fiber_readings (fun z ↦ S (slow z)) hS F L hL hF
    (fun z q i j ↦ hΩ q (slow z) i (r z i j)) (fun z ↦ (hbase z).2)

end CriticalEmbedding.Stress
