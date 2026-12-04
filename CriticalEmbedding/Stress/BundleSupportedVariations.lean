import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Supported smooth directions in the fibers of a vector bundle

Multiplying an atlas frame by a scalar cutoff with closed support in the chart
gives global smooth sections. On a compact base, finitely many such sections
span every fiber. The neighborhoods restricting their supports can be prescribed
separately at each center. -/

noncomputable section
namespace CriticalEmbedding.Stress

open Bundle Filter Function Set
open scoped Bundle Manifold Topology ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable {ι : Type*} (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
  [MemTrivializationAtlas e] (b : Module.Basis ι ℝ F)

/-- A model basis vector transported through the chosen chart and cut off there. -/
def cutoffAtlasFrame (ψ : M → ℝ) (i : ι) (x : M) : V x :=
  ψ x • e.localFrame b i x

/-- Every point outside the scalar support has zero section value, including its
neighborhood if the point lies outside the closed support. -/
theorem cutoffAtlasFrame_support (ψ : M → ℝ) (i : ι) :
    closure {x : M | cutoffAtlasFrame e b ψ i x ≠ 0} ⊆ tsupport ψ := by
  apply closure_mono
  intro x hx
  change ψ x ≠ 0
  intro hzero
  exact hx (by simp [cutoffAtlasFrame, hzero])

/-- The cutoff is smooth across the boundary of the trivialization domain. -/
theorem cutoffAtlasFrame_contMDiff [ContMDiffVectorBundle ∞ F V I]
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hsupp : tsupport ψ ⊆ e.baseSet)
    (i : ι) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦
      (⟨x, cutoffAtlasFrame e b ψ i x⟩ : TotalSpace F V)) := by
  exact ContMDiffOn.smul_section_of_tsupport hψ.contMDiffOn e.open_baseSet hsupp
    (e.contMDiffOn_localFrame_baseSet (I := I) ∞ b i)

/-- On a cutoff plateau the individual section values are the chart basis. -/
theorem cutoffAtlasFrame_eq_basisAt {ψ : M → ℝ} {x : M} (hx : x ∈ e.baseSet)
    (hψ : ψ x = 1) (i : ι) :
    cutoffAtlasFrame e b ψ i x = e.basisAt b hx i := by
  simp [cutoffAtlasFrame, hψ, hx]

/-- Finite global smooth directions, with chart-supported closed supports and
spanning the true fiber at every point. The open-neighborhood system `U`
can restrict the support of each chart cutoff further. -/
theorem exists_finite_supported_spanning_sections [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (N : ℕ) (c : Fin N → M) (s : Fin N → (x : M) → V x),
      (∀ i, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s i x⟩ : TotalSpace F V))) ∧
      (∀ i, closure {x : M | s i x ≠ 0} ⊆ U (c i) ∩ (trivializationAt F V (c i)).baseSet) ∧
      ∀ x, Submodule.span ℝ (Set.range fun i ↦ s i x) = ⊤ := by
  classical
  let W (x : M) := U x ∩ (trivializationAt F V x).baseSet
  have hW (x : M) (_ : x ∈ (Set.univ : Set M)) : W x ∈ 𝓝 x :=
    inter_mem (hU x) ((trivializationAt F V x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x))
  obtain ⟨J, f, hsub⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ hW
  let : Fintype J := f.fintype
  let b := Module.finBasis ℝ F
  let P := J × Fin (Module.finrank ℝ F)
  let q := Fintype.equivFin P
  let atlas (j : J) := trivializationAt F V (f.c j)
  let s (p : P) := cutoffAtlasFrame (atlas p.1) b (f p.1) p.2
  refine ⟨Fintype.card P, fun i ↦ f.c (q.symm i).1, fun i ↦ s (q.symm i), ?_, ?_, ?_⟩
  · intro i
    let p := q.symm i
    exact cutoffAtlasFrame_contMDiff (atlas p.1) b (f p.1) (f p.1).contMDiff
      (fun x hx ↦ (hsub p.1 hx).2) p.2
  · intro i
    let p := q.symm i
    exact (cutoffAtlasFrame_support (atlas p.1) b (f p.1) p.2).trans (hsub p.1)
  · intro x
    let j := f.ind x (Set.mem_univ x)
    have hplateau : f j x = 1 := f.apply_ind x (Set.mem_univ x)
    have hx : x ∈ (atlas j).baseSet :=
      (hsub.support_subset j (f.mem_support_ind x (Set.mem_univ x))).2
    apply top_unique
    apply ((atlas j).isLocalFrameOn_localFrame_baseSet I ∞ b).generating hx |>.trans
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    refine ⟨q (j, k), ?_⟩
    simp [q.symm_apply_apply, s, cutoffAtlasFrame, hplateau]

#print axioms cutoffAtlasFrame_support
#print axioms cutoffAtlasFrame_contMDiff
#print axioms cutoffAtlasFrame_eq_basisAt
#print axioms exists_finite_supported_spanning_sections

end CriticalEmbedding.Stress
