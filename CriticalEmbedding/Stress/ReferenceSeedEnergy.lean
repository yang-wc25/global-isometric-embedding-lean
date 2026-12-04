import CriticalEmbedding.Stress.ReferenceSeedAvoidance
import CriticalEmbedding.Stress.SpherePaths
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # Prescribed-energy rank-three seed in the actual reference normal fibers

One constant ambient parameter works for every positive smooth radius,
including the separate radii of all labels. The normalization uses the sum
of squared lengths of the four energy columns. -/

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped BigOperators InnerProductSpace ContDiff

private abbrev NAmbient (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev NCols (m : ℕ) := NAmbient 4 →L[ℝ] NAmbient m

variable {N : ℕ}

def seedColumnEnergy (L : NCols N) : ℝ :=
  columnEnergy (fun i : Fin 4 ↦ L (EuclideanSpace.single i 1))

/-- A zero sum of column squares would make the entire operator vanish. -/
theorem seedColumnEnergy_pos (L : NCols N) (h : 0 < Module.finrank ℝ L.toLinearMap.range) :
    0 < seedColumnEnergy L := by
  by_contra! hn
  have hsum : (∑ i : Fin 4, ‖L (EuclideanSpace.single i 1)‖^2) = 0 :=
    le_antisymm hn (columnEnergy_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (i : Fin 4) (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖L (EuclideanSpace.single i 1)‖)).mp hsum
  have he : L.toLinearMap = 0 := by
    apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
    intro i
    change L (EuclideanSpace.basisFun (Fin 4) ℝ i) = 0
    rw [EuclideanSpace.basisFun_apply]
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp (hz i (Finset.mem_univ i))
  rw [he, LinearMap.range_zero] at h
  simp at h

def normalizedSeedColumns (R : ℝ) (L : NCols N) : NCols N :=
  (R / Real.sqrt (seedColumnEnergy L)) • L

theorem normalizedSeedColumns_energy (R : ℝ) (L : NCols N) (hL : 0 < seedColumnEnergy L) :
    seedColumnEnergy (normalizedSeedColumns R L) = R^2 := by
  change columnEnergy (fun i : Fin 4 ↦
    (R / Real.sqrt (seedColumnEnergy L)) • L (EuclideanSpace.single i 1)) = R^2
  rw [columnEnergy_smul]
  change (R / Real.sqrt (seedColumnEnergy L))^2 * seedColumnEnergy L = R^2
  rw [div_pow, Real.sq_sqrt hL.le, div_mul_cancel₀ _ hL.ne']

/-- All image directions survive normalization, including the three
independent directions already selected in each fiber. -/
theorem normalizedSeedColumns_range {R : ℝ} (hR : 0 < R) (L : NCols N)
    (hL : 0 < seedColumnEnergy L) :
    (normalizedSeedColumns R L).toLinearMap.range = L.toLinearMap.range :=
  LinearMap.range_smul _ _ (div_pos hR (Real.sqrt_pos.mpr hL)).ne'

variable {G HY Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ G HY} [TopologicalSpace Y] [ChartedSpace HY Y]

theorem seedColumnEnergy_contMDiff (L : Y → NCols N) (hs : ContMDiff IY 𝓘(ℝ,NCols N) ∞ L) :
    ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ seedColumnEnergy (L y)) := by
  change ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ ∑ i : Fin 4, ‖L y (EuclideanSpace.single i 1)‖^2)
  simp only [← real_inner_self_eq_norm_sq]
  apply ContMDiff.sum
  intro i _
  have hv : ContMDiff IY 𝓘(ℝ,NAmbient N) ∞
      (fun y ↦ L y (EuclideanSpace.single i 1)) := hs.clm_apply contMDiff_const
  exact (contDiff_fst.inner ℝ contDiff_snd).comp_contMDiff (hv.prodMk_space hv)

/-- The one chosen ambient parameter supplies a global smooth normal seed
of the prescribed energy for every slow-dependent positive radius. -/
theorem exists_reference_rank_three_energy_seed {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M]
    {n : ℕ} (hn : 11 ≤ n) (hdim : Module.finrank ℝ E = n)
    (f : M → NAmbient (2*n-1)) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,NAmbient (2*n-1)) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,NAmbient (2*n-1)) f x))
    (π : Y → M) (hπ : ContMDiff IY 𝓘(ℝ,E) ∞ π) :
    ∃ a : NCols (2*n-1), ∀ (R : Y → ℝ), (∀ y, 0 < R y) → ContMDiff IY 𝓘(ℝ) ∞ R →
      let A := fun y ↦ normalizedSeedColumns (R y) (referenceNormalFourColumns (I := 𝓘(ℝ,E)) f (π y) a)
      ContMDiff IY 𝓘(ℝ,NCols (2*n-1)) ∞ A ∧
      (∀ y u, A y u ∈ normalSpace (I := 𝓘(ℝ,E)) f (π y)) ∧
      (∀ y, seedColumnEnergy (A y) = (R y)^2) ∧
      ∀ y, 3 ≤ Module.finrank ℝ (A y).toLinearMap.range := by
  obtain ⟨a, ha⟩ := exists_reference_rank_three_parameter_closed hn hdim f hf hi
  refine ⟨a, fun R hr hrs ↦ ?_⟩
  let L := fun y ↦ referenceNormalFourColumns (I := 𝓘(ℝ,E)) f (π y) a
  have hL : ContMDiff IY 𝓘(ℝ,NCols (2*n-1)) ∞ L :=
    referenceNormalFourColumns_pullback f hf hi π hπ (fun _ ↦ a) contMDiff_const
  have hp (y : Y) : 0 < seedColumnEnergy (L y) := by
    apply seedColumnEnergy_pos
    exact lt_of_lt_of_le (by decide : 0 < 3) (ha (π y))
  have he := seedColumnEnergy_contMDiff L hL
  have hsq : ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (seedColumnEnergy (L y))) :=
    fun y ↦ (Real.contDiffAt_sqrt (hp y).ne').comp_contMDiffAt
      (f := fun z : Y ↦ seedColumnEnergy (L z)) (x := y) (he y)
  refine ⟨(hrs.div₀ hsq fun y ↦ (Real.sqrt_pos.mpr (hp y)).ne').smul hL, ?_,
    fun y ↦ normalizedSeedColumns_energy _ _ (hp y), ?_⟩
  · intro y u
    exact (normalSpace (I := 𝓘(ℝ,E)) f (π y)).smul_mem _
      (referenceNormalFourColumns_mem (I := 𝓘(ℝ,E)) f (π y) a u)
  · intro y
    change 3 ≤ Module.finrank ℝ (normalizedSeedColumns (R y) (L y)).toLinearMap.range
    rw [normalizedSeedColumns_range (hr y) (L y) (hp y)]
    exact ha (π y)

#print axioms seedColumnEnergy_pos
#print axioms normalizedSeedColumns_energy
#print axioms normalizedSeedColumns_range
#print axioms seedColumnEnergy_contMDiff
#print axioms exists_reference_rank_three_energy_seed

end CriticalEmbedding.Stress
