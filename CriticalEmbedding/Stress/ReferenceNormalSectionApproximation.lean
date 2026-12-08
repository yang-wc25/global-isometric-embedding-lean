import Mathlib.Geometry.Manifold.Instances.Real
import CriticalEmbedding.Stress.ReferenceSeedEnergy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import CriticalEmbedding.Stress.LocalKernelSurjectivity
import CriticalEmbedding.Stress.ReferenceNormalSprayNormalCoordinates
import CriticalEmbedding.Stress.ReferenceNormalVariations
import CriticalEmbedding.Foundations.Phase1.StressBundleCore
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Geometry.Manifold.SmoothApprox
import CriticalEmbedding.NewBatch10.SectionZeroDerivative
import CriticalEmbedding.NewBatch02.NormalImmersionAdapter
import CriticalEmbedding.NewBatch10.StabilizedNormalColumns
import CriticalEmbedding.NewBatch10.LocalImmersionCoercivity
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Connected.PathConnected
import Mathlib.LinearAlgebra.UnitaryGroup
import GlobalEmbedding.Paper.SmoothPositiveMatrixRoot

/-! # Relative smoothing of actual prescribed-energy normal coefficient sections

Starting from a continuous independently indexed admissible table, smooth the
ambient coefficients and then apply the reference immersion's true normal
projection and exact energy normalization. Compact openness retains every
rank-three condition and the compression on the same held kernels at all marks.
This module does not construct the input continuous admissible section.
-/


noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped Topology ContDiff

private abbrev ApproxEu (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev ApproxRaw (N : ℕ) := ApproxEu 4 →L[ℝ] ApproxEu N

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {N : ℕ}
  (fRef : M → ApproxEu N)

private theorem sectionNormalizer_fixed (x : M) (b : ApproxRaw N)
    (hn : ∀ u, b u ∈ normalSpace (I := I) fRef x)
    (r : ℝ) (hr : 0 < r) (hEnergy : seedColumnEnergy b = r ^ 2) :
    normalizedSeedColumns r (referenceNormalFourColumns (I := I) fRef x b) = b := by
  let S := normalSpace (I := I) fRef x
  have hincl : S.subtypeL.comp (b.codRestrict S hn) = b := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have hfix : referenceNormalFourColumns (I := I) fRef x
      (S.subtypeL.comp (b.codRestrict S hn)) = S.subtypeL.comp (b.codRestrict S hn) :=
    referenceNormalFourColumns_fixes (I := I) fRef x (b.codRestrict S hn)
  rw [hincl] at hfix
  rw [hfix, normalizedSeedColumns, hEnergy, Real.sqrt_sq hr.le, div_self hr.ne', one_smul]

private theorem sectionNormalizer_values (x : M) (b : ApproxRaw N) (r : ℝ) :
    let v := referenceNormalFourColumns (I := I) fRef x b
    (∀ u, normalizedSeedColumns r v u ∈ normalSpace (I := I) fRef x) ∧
      (0 < seedColumnEnergy v → seedColumnEnergy (normalizedSeedColumns r v) = r ^ 2) := by
  intro v
  exact ⟨fun u ↦ (normalSpace (I := I) fRef x).smul_mem _
    (referenceNormalFourColumns_mem (I := I) fRef x b u),
    normalizedSeedColumns_energy r v⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]
  (hf : ContMDiff I 𝓘(ℝ, ApproxEu N) ∞ fRef)
  (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, ApproxEu N) fRef x))

include hf hi in
private theorem sectionNormalizer_joint {Y : Type*} [TopologicalSpace Y]
    (π : Y → M) (hπ : Continuous π) (R : Y → ℝ) (hR : Continuous R) :
    let V := fun p : Y × ApproxRaw N ↦ referenceNormalFourColumns (I := I) fRef (π p.1) p.2
    let en := fun p ↦ seedColumnEnergy (V p)
    Continuous en ∧ ∀ p, 0 < en p →
      ContinuousAt (fun z ↦ normalizedSeedColumns (R z.1) (V z)) p := by
  intro V en
  have hv : Continuous V :=
    ((referenceNormalFourColumns_contMDiff (I := I) fRef hf hi).continuous.comp
      (hπ.comp continuous_fst)).clm_apply continuous_snd
  have he₀ : Continuous (fun b : ApproxRaw N ↦ seedColumnEnergy b) :=
    (seedColumnEnergy_contMDiff (IY := 𝓘(ℝ, ApproxRaw N))
      (fun b : ApproxRaw N ↦ b) contMDiff_id).continuous
  have he : Continuous en := he₀.comp hv
  refine ⟨he, fun p hp ↦ ?_⟩
  exact ((hR.comp continuous_fst).continuousAt.div
    (Real.continuous_sqrt.comp he).continuousAt (Real.sqrt_pos.mpr hp).ne').smul hv.continuousAt

include hf hi in
private theorem sectionNormalizer_smooth {EY HY Y : Type*}
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    (π : Y → M) (hπ : ContMDiff IY I ∞ π)
    (R : Y → ℝ) (hR : ContMDiff IY 𝓘(ℝ) ∞ R)
    (b : Y → ApproxRaw N) (hb : ContMDiff IY 𝓘(ℝ, ApproxRaw N) ∞ b)
    (hp : ∀ y, 0 < seedColumnEnergy (referenceNormalFourColumns (I := I) fRef (π y) (b y))) :
    ContMDiff IY 𝓘(ℝ, ApproxRaw N) ∞ (fun y ↦ normalizedSeedColumns (R y)
      (referenceNormalFourColumns (I := I) fRef (π y) (b y))) := by
  let v := fun y ↦ referenceNormalFourColumns (I := I) fRef (π y) (b y)
  have hv : ContMDiff IY 𝓘(ℝ, ApproxRaw N) ∞ v :=
    referenceNormalFourColumns_pullback (I := I) fRef hf hi π hπ b hb
  have he := seedColumnEnergy_contMDiff v hv
  have hs : ContMDiff IY 𝓘(ℝ) ∞ (fun y ↦ Real.sqrt (seedColumnEnergy (v y))) :=
    fun y ↦ (Real.contDiffAt_sqrt (hp y).ne').comp_contMDiffAt
      (f := fun z : Y ↦ seedColumnEnergy (v z)) (x := y) (he y)
  exact (hR.div₀ hs (fun y ↦ (Real.sqrt_pos.mpr (hp y)).ne')).smul hv


open Manifold GlobalEmbedding.Paper Set Filter
open scoped ContDiff Topology

section Approximate

variable {E H M G J Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace J]
  {IY : ModelWithCorners ℝ G J} [TopologicalSpace Y] [ChartedSpace J Y] [CompactSpace Y]
  {N : ℕ}

private theorem normalization_uniform_near_section
    (f : M → ApproxEu N) (hf : ContMDiff I 𝓘(ℝ, ApproxEu N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, ApproxEu N) f x))
    (π : Y → M) (hπ : Continuous π)
    (R : Y → ℝ) (hR : Continuous R) (hpos : ∀ y, 0 < R y)
    (A : Y → ApproxRaw N) (hA : Continuous A)
    (hn : ∀ y u, A y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ y, seedColumnEnergy (A y) = (R y)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y (b : ApproxRaw N), dist b (A y) < δ →
      let V := referenceNormalFourColumns (I := I) f (π y) b
      0 < seedColumnEnergy V ∧ dist (normalizedSeedColumns (R y) V) (A y) < ε := by
  let V (p : Y × ApproxRaw N) := referenceNormalFourColumns (I := I) f (π p.1) p.2
  let W (p : Y × ApproxRaw N) := normalizedSeedColumns (R p.1) (V p)
  let shift (p : ApproxRaw N × Y) : Y × ApproxRaw N := (p.2, p.1 + A p.2)
  have hs : Continuous shift := continuous_snd.prodMk (continuous_fst.add (hA.comp continuous_snd))
  have hshift (y : Y) : shift (0,y) = (y,A y) := by simp [shift]
  have hfix (y : Y) : V (y,A y) = A y := by
    apply ContinuousLinearMap.ext
    intro u
    exact (normalSpace (I := I) f (π y)).starProjection_eq_self_iff.mpr (hn y u)
  have hE : Continuous (fun p : Y × ApproxRaw N ↦ seedColumnEnergy (V p)) ∧
      ∀ p, 0 < seedColumnEnergy (V p) → ContinuousAt W p :=
    sectionNormalizer_joint (I := I) f hf hi π hπ R hR
  have h0 (y : Y) : 0 < seedColumnEnergy (V (y,A y)) := by
    rw [hfix, henergy]
    exact sq_pos_of_pos (hpos y)
  have hW0 (y : Y) : W (y,A y) = A y :=
    sectionNormalizer_fixed (I := I) f (π y) (A y) (hn y) (R y) (hpos y) (henergy y)
  let Good (e : ApproxRaw N) (y : Y) :=
    0 < seedColumnEnergy (V (shift (e,y))) ∧ dist (W (shift (e,y))) (A y) < ε
  have hall : ∀ᶠ e in 𝓝 (0 : ApproxRaw N), ∀ y ∈ (Set.univ : Set Y), Good e y := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    have hp : 0 < seedColumnEnergy (V (shift (0,y))) := by rw [hshift]; exact h0 y
    have hval : W (shift (0,y)) = A y := by rw [hshift]; exact hW0 y
    have hc : ContinuousAt W (shift (0,y)) := hE.2 _ hp
    have hd : ContinuousAt (fun p : ApproxRaw N × Y ↦ dist (W (shift p)) (A p.2)) (0,y) :=
      (hc.comp hs.continuousAt).dist (hA.comp continuous_snd).continuousAt
    refine ((continuousAt_const (y := (0 : ℝ))).eventually_lt
      (hE.1.comp hs).continuousAt hp).and (hd.eventually_lt (continuousAt_const (y := ε)) ?_)
    simpa only [hval, dist_self] using hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨δ, hδ, ?_⟩
  intro y b hnear
  have he : b - A y ∈ Metric.ball (0 : ApproxRaw N) δ := by
    simpa only [Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hnear
  simpa only [Good, shift, sub_add_cancel, W, V] using hb (b-A y) he y (Set.mem_univ y)

/-- A continuous field of normal four-column coefficients on the prescribed
energy spheres admits arbitrarily close smooth fields on the same spheres.
Values on a closed subset are retained whenever the field is smooth nearby. -/
theorem referenceNormalSpray_exists_smooth_normal_section_approximation
    [FiniteDimensional ℝ G] [IsManifold IY ∞ Y] [T2Space Y]
    (f : M → ApproxEu N) (hf : ContMDiff I 𝓘(ℝ, ApproxEu N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, ApproxEu N) f x))
    (π : Y → M) (hπ : ContMDiff IY I ∞ π)
    (R : Y → ℝ) (hR : ContMDiff IY 𝓘(ℝ) ∞ R) (hpos : ∀ y, 0 < R y)
    (A : Y → ApproxRaw N) (hA : Continuous A)
    (hn : ∀ y u, A y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ y, seedColumnEnergy (A y) = (R y)^2)
    {S O : Set Y} (hS : IsClosed S) (hO : O ∈ 𝓝ˢ S)
    (hAO : ContMDiffOn IY 𝓘(ℝ, ApproxRaw N) ∞ A O) (ε : ℝ) (hε : 0 < ε) :
    ∃ A' : Y → ApproxRaw N, ContMDiff IY 𝓘(ℝ, ApproxRaw N) ∞ A' ∧
      (∀ y u, A' y u ∈ normalSpace (I := I) f (π y)) ∧
      (∀ y, seedColumnEnergy (A' y) = (R y)^2) ∧ Set.EqOn A' A S ∧
      ∀ y, dist (A' y) (A y) < ε := by
  obtain ⟨δ, hδ, hnear⟩ := normalization_uniform_near_section (I := I)
    f hf hi π hπ.continuous R hR.continuous hpos A hA hn henergy ε hε
  obtain ⟨g, hg, hgS, _⟩ := hA.exists_contMDiff_approx_and_eqOn IY (⊤ : ℕ∞)
    (ε := fun _ ↦ δ) continuous_const (fun _ ↦ hδ) hS hO hAO
  let V (y : Y) := referenceNormalFourColumns (I := I) f (π y) (g y)
  let A' (y : Y) := normalizedSeedColumns (R y) (V y)
  have hV (y : Y) : 0 < seedColumnEnergy (V y) ∧ dist (A' y) (A y) < ε :=
    hnear y (g y) (hg y)
  refine ⟨A', sectionNormalizer_smooth (I := I) (IY := IY)
    f hf hi π hπ R hR (fun y ↦ g y) g.contMDiff (fun y ↦ (hV y).1), ?_, ?_, ?_, ?_⟩
  · intro y u
    exact (sectionNormalizer_values (I := I) f (π y) (g y) (R y)).1 u
  · intro y
    exact normalizedSeedColumns_energy _ _ (hV y).1
  · intro y hy
    change normalizedSeedColumns (R y) (referenceNormalFourColumns (I := I) f (π y) (g y)) = A y
    rw [hgS hy]
    exact sectionNormalizer_fixed (I := I) f (π y) (A y) (hn y) (R y) (hpos y) (henergy y)
  · intro y
    exact (hV y).2

end Approximate
end CriticalEmbedding.Stress

end


open Filter
open scoped Topology

namespace CriticalEmbedding.Stress

local notation "RankCols" n:arg =>
  (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- A common operator-norm radius preserves rank at least three for all
labels and all slow points of a continuous coefficient table on a compact space. -/
private theorem sectionRank_uniform_near_table {Y Lab : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [Finite Lab] {N : ℕ}
    (A : Lab → Y → RankCols N) (hA : ∀ i, Continuous (A i))
    (hrank : ∀ i y, 3 ≤ Module.finrank ℝ (A i y).toLinearMap.range) :
    ∃ δ > 0, ∀ i y (b : RankCols N), dist b (A i y) < δ →
      3 ≤ Module.finrank ℝ b.toLinearMap.range := by
  classical
  have hopen : IsOpen {L : RankCols N | 3 ≤ Module.finrank ℝ L.toLinearMap.range} := by
    convert isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4))
      (F := EuclideanSpace ℝ (Fin N)) 3 using 1
    ext L
    change 3 ≤ Module.finrank ℝ L.toLinearMap.range ↔
      (3 : Cardinal) ≤ Module.rank ℝ L.toLinearMap.range
    rw [← Module.finrank_eq_rank]
    norm_cast
  have hnear : ∀ᶠ d : RankCols N in 𝓝 0, ∀ y ∈ (Set.univ : Set Y), ∀ i,
      3 ≤ Module.finrank ℝ (d + A i y).toLinearMap.range := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro y _
    apply eventually_all.mpr
    intro i
    have hshift : Continuous (fun p : RankCols N × Y ↦ p.1 + A i p.2) :=
      continuous_fst.add ((hA i).comp continuous_snd)
    apply (hopen.preimage hshift).mem_nhds (x := ((0 : RankCols N), y))
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, zero_add] using hrank i y
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro i y b hb
  have hd : dist (b - A i y) 0 < δ := by
    simpa only [dist_zero_right, dist_eq_norm, sub_zero] using hb
  have hshift : (b - A i y) + A i y = b := sub_add_cancel b (A i y)
  exact (congrArg (fun L : RankCols N ↦ 3 ≤ Module.finrank ℝ L.toLinearMap.range)
    hshift).mp (hball hd y (Set.mem_univ y) i)

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology

/-- Approximate the complete finite table of normal coefficients with one
tolerance, keeping each prescribed radius and the original table on S. -/
theorem referenceNormalSpray_exists_smooth_finite_normal_section_approximation
    {E H M G J Y Lab : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace J] {IY : ModelWithCorners ℝ G J} [TopologicalSpace Y]
    [ChartedSpace J Y] [IsManifold IY ∞ Y] [T2Space Y] [CompactSpace Y] [Fintype Lab]
    (f : M → ApproxEu N) (hf : ContMDiff I 𝓘(ℝ, ApproxEu N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, ApproxEu N) f x))
    (π : Y → M) (hπ : ContMDiff IY I ∞ π)
    (R : Lab → Y → ℝ) (hR : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hpos : ∀ i y, 0 < R i y) (A : Lab → Y → ApproxRaw N)
    (hA : ∀ i, Continuous (A i))
    (hn : ∀ i y u, A i y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ i y, seedColumnEnergy (A i y) = (R i y)^2)
    {S O : Set Y} (hS : IsClosed S) (hO : O ∈ 𝓝ˢ S)
    (hAO : ∀ i, ContMDiffOn IY 𝓘(ℝ, ApproxRaw N) ∞ (A i) O)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A' : Lab → Y → ApproxRaw N,
      ContMDiff IY 𝓘(ℝ, Lab → ApproxRaw N) ∞ (fun y i ↦ A' i y) ∧
      (∀ i y u, A' i y u ∈ normalSpace (I := I) f (π y)) ∧
      (∀ i y, seedColumnEnergy (A' i y) = (R i y)^2) ∧
      Set.EqOn (fun y i ↦ A' i y) (fun y i ↦ A i y) S ∧
      ∀ y, dist (fun i ↦ A' i y) (fun i ↦ A i y) < ε := by
  classical
  choose A' h using fun i ↦
    referenceNormalSpray_exists_smooth_normal_section_approximation (I := I) (IY := IY)
      f hf hi π hπ (R i) (hR i) (hpos i) (A i) (hA i) (hn i) (henergy i)
      hS hO (hAO i) ε hε
  refine ⟨A', contMDiff_pi_module_iff.2 (fun i ↦ (h i).1),
    (fun i ↦ (h i).2.1), (fun i ↦ (h i).2.2.1), ?_, ?_⟩
  · intro y hy
    exact funext fun i ↦ (h i).2.2.2.1 hy
  · intro y
    exact (dist_pi_lt_iff hε).2 fun i ↦ (h i).2.2.2.2 y

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology

/-- A finite table of continuous rank-three-or-higher normal coefficients
can be smoothed at prescribed energy while retaining the entire table on S. -/
theorem referenceNormalSpray_exists_smooth_ranked_finite_normal_section_approximation
    {E H M G J Y Lab : Type*} {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace J] {IY : ModelWithCorners ℝ G J} [TopologicalSpace Y]
    [ChartedSpace J Y] [IsManifold IY ∞ Y] [T2Space Y] [CompactSpace Y] [Fintype Lab]
    (f : M → ApproxEu N) (hf : ContMDiff I 𝓘(ℝ, ApproxEu N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, ApproxEu N) f x))
    (π : Y → M) (hπ : ContMDiff IY I ∞ π)
    (R : Lab → Y → ℝ) (hR : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hpos : ∀ i y, 0 < R i y) (A : Lab → Y → ApproxRaw N)
    (hA : ∀ i, Continuous (A i))
    (hn : ∀ i y u, A i y u ∈ normalSpace (I := I) f (π y))
    (henergy : ∀ i y, seedColumnEnergy (A i y) = (R i y)^2)
    (hrank : ∀ i y, 3 ≤ Module.finrank ℝ (A i y).toLinearMap.range)
    {S O : Set Y} (hS : IsClosed S) (hO : O ∈ 𝓝ˢ S)
    (hAO : ∀ i, ContMDiffOn IY 𝓘(ℝ, ApproxRaw N) ∞ (A i) O)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A' : Lab → Y → ApproxRaw N,
      ContMDiff IY 𝓘(ℝ, Lab → ApproxRaw N) ∞ (fun y i ↦ A' i y) ∧
      (∀ i y u, A' i y u ∈ normalSpace (I := I) f (π y)) ∧
      (∀ i y, seedColumnEnergy (A' i y) = (R i y)^2) ∧
      Set.EqOn (fun y i ↦ A' i y) (fun y i ↦ A i y) S ∧
      (∀ y, dist (fun i ↦ A' i y) (fun i ↦ A i y) < ε) ∧
      ∀ i y, 3 ≤ Module.finrank ℝ (A' i y).toLinearMap.range := by
  obtain ⟨δ, hδ, hkeep⟩ := sectionRank_uniform_near_table A hA hrank
  have hmin : 0 < min ε δ := lt_min hε hδ
  obtain ⟨A', hsmooth, hnormal, hprescribed, hfixed, hclose⟩ :=
    referenceNormalSpray_exists_smooth_finite_normal_section_approximation
      (I := I) (IY := IY) f hf hi π hπ R hR hpos A hA hn henergy hS hO hAO (min ε δ) hmin
  refine ⟨A', hsmooth, hnormal, hprescribed, hfixed, ?_, ?_⟩
  · intro y
    exact (hclose y).trans_le (min_le_left ε δ)
  · intro i y
    have hiClose : dist (A' i y) (A i y) < min ε δ := (dist_pi_lt_iff hmin).1 (hclose y) i
    exact hkeep i y (A' i y) (hiClose.trans_le (min_le_right ε δ))

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress
open Bundle Manifold Set Filter GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Topology ContDiff TensorProduct BigOperators

section BareCompression
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance approximationRelationsClosed {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] :
    IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _

private local instance approximationSquareNorm {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

local notation "En" k:arg => EuclideanSpace ℝ (Fin k)
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (En n) M] [IsManifold (𝓡 n) ∞ M]
local notation "F" => SymmetricSquare (En n)
local notation "V" => VectorBundleCore.Fiber (CriticalEmbedding.Phase1.stressBundleCore (𝓡 n) M)
local notation "HomTo" W:arg => (fun x : M ↦ V x →L[ℝ] (Bundle.Trivial M W) x)
private local instance approximationStressNorm (x : M) : NormedAddCommGroup (V x) :=
  inferInstanceAs (NormedAddCommGroup F)
private local instance approximationStressSpace (x : M) : NormedSpace ℝ (V x) :=
  inferInstanceAs (NormedSpace ℝ F)

private theorem approximationRow_continuousAt {Z W : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (μ : Z → M) (row : (z : Z) → V (μ z) →L[ℝ] W)
    (hc : Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] W) (E := HomTo W) (μ z) (row z))) (a : Z) :
    ContinuousAt (fun z ↦ (row z).comp ((trivializationAt F V (μ a)).symmL ℝ (μ z))) a := by
  have h := hc.continuousAt (x := a)
  simp only [continuousAt_hom_bundle] at h
  simpa only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp] using h.2

/-- A single radius preserves the surjectivity of the true compression on every held
kernel. The reference coefficients need only be continuous. At any mark the comparison
table may be any normal-valued table within this radius at its slow point. -/
theorem referenceNormalSection_exists_bare_compression_radius
    {Y Z Lab : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Z] [Fintype Lab]
    {N k : ℕ} (f : M → En N) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, En N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, En N) f x))
    (baseMap : Y → M) (hbaseMap : Continuous baseMap) (slow : Z → Y) (hslow : Continuous slow)
    (A₀ : Lab → Y → En 4 →L[ℝ] En N) (hA : ∀ i, Continuous (A₀ i))
    (hn₀ : ∀ i y u, A₀ i y u ∈ normalSpace (I := 𝓡 n) f (baseMap y))
    (held : (z : Z) → V (baseMap (slow z)) →L[ℝ] (Fin k → ℝ))
    (row : (z : Z) → Lab → V (baseMap (slow z)) →L[ℝ] ℝ)
    (hh : Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] (Fin k → ℝ)) (E := HomTo (Fin k → ℝ))
      (baseMap (slow z)) (held z)))
    (hrow : ∀ i, Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := HomTo ℝ)
      (baseMap (slow z)) (row z i)))
    (hheld : ∀ z, Function.Surjective (held z))
    (r : Z → Lab → En 4) (hr : ∀ i, Continuous (fun z ↦ r z i)) :
    let S := fun z ↦ normalSpace (I := 𝓡 n) f (baseMap (slow z))
    let C := fun (z : Z) (b : Lab → En 4 →L[ℝ] En N)
        (hn : ∀ i u, b i u ∈ S z) ↦
      ∑ i : Lab, ((row z i).comp (held z).ker.subtypeL).smulRight
        (⟨b i (r z i), hn i (r z i)⟩ : S z)
    (∀ z, Function.Surjective (C z (fun i ↦ A₀ i (slow z)) (fun i ↦ hn₀ i (slow z)))) →
    ∃ δ > 0, ∀ (z : Z) (b : Lab → En 4 →L[ℝ] En N) (hn : ∀ i u, b i u ∈ S z),
      (∀ i, dist (b i) (A₀ i (slow z)) < δ) → Function.Surjective (C z b hn) := by
  classical
  intro S C hseed
  let Raw := Lab → En 4 →L[ℝ] En N
  let μ := baseMap ∘ slow
  have hμ : Continuous μ := hbaseMap.comp hslow
  let mval (p : Raw × Z) := μ p.2
  have hmval : Continuous mval := hμ.comp continuous_snd
  let B (p : Raw × Z) (i : Lab) := A₀ i (slow p.2) +
    referenceNormalFourColumns (I := 𝓡 n) f (μ p.2) (p.1 i)
  have hB (i : Lab) : Continuous (fun p : Raw × Z ↦ B p i) :=
    ((hA i).comp (hslow.comp continuous_snd)).add
      (((referenceNormalFourColumns_contMDiff (I := 𝓡 n) f hf hinj).continuous.comp hmval).clm_apply
        ((continuous_apply i).comp continuous_fst))
  have hBn (p : Raw × Z) (i : Lab) (u : En 4) : B p i u ∈ S p.2 :=
    (S p.2).add_mem (hn₀ i (slow p.2) u) (referenceNormalFourColumns_mem (I := 𝓡 n) f _ _ _)
  let val (p : Raw × Z) (i : Lab) : S p.2 := ⟨B p i (r p.2 i), hBn p i _⟩
  have hval (i : Lab) : Continuous (fun p : Raw × Z ↦ (val p i : En N)) :=
    (hB i).clm_apply ((hr i).comp continuous_snd)
  let L (p : Raw × Z) : V (μ p.2) →L[ℝ] S p.2 :=
    ∑ i : Lab, (row p.2 i).smulRight (val p i)
  have hrestrict (p : Raw × Z) (w : (held p.2).ker) :
      L p w.val = C p.2 (B p) (hBn p) w := by
    simp only [L, C, val, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have congrTable (z : Z) {b b' : Raw} (hb : ∀ i u, b i u ∈ S z)
      (hb' : ∀ i u, b' i u ∈ S z) (h : b = b') : C z b hb = C z b' hb' := by
    subst b'
    rfl
  have hbase (z : Z) : Function.Surjective (((L (0,z)).toLinearMap).domRestrict (held z).ker) := by
    have hzero : B (0,z) = fun i ↦ A₀ i (slow z) := by
      funext i
      change A₀ i (slow z) + referenceNormalFourColumns (I := 𝓡 n) f (μ z)
        (0 : En 4 →L[ℝ] En N) = A₀ i (slow z)
      rw [map_zero, add_zero]
    intro v
    obtain ⟨w, hw⟩ := hseed z v
    refine ⟨w, (hrestrict (0,z) w).trans ?_⟩
    rw [congrTable z (hBn (0,z)) (fun i ↦ hn₀ i (slow z)) hzero]
    exact hw

  let frame (a z : Z) := (trivializationAt F V (μ a)).symmL ℝ (μ z)
  let Hm (a : Z) (p : Raw × Z) := (held p.2).comp (frame a p.2)
  let ν (a : Z) := (S a).orthogonalProjectionOnto
  let Lm (a : Z) (p : Raw × Z) : F →L[ℝ] S a :=
    ∑ i : Lab, ((row p.2 i).comp (frame a p.2)).smulRight (ν a (val p i : En N))
  have hH (a : Z) : ContinuousAt (Hm a) (0,a) := by
    let H₀ := fun z : Z ↦ (held z).comp (frame a z)
    change ContinuousAt (H₀ ∘ (Prod.snd : Raw × Z → Z)) (0,a)
    have hc : ContinuousAt H₀ a := approximationRow_continuousAt μ held hh a
    exact hc.comp continuous_snd.continuousAt
  have hL (a : Z) : ContinuousAt (Lm a) (0,a) := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    have ht : ContinuousAt (fun p : Raw × Z ↦ (row p.2 i).comp (frame a p.2)) (0,a) := by
      let H₀ := fun z : Z ↦ (row z i).comp (frame a z)
      change ContinuousAt (H₀ ∘ (Prod.snd : Raw × Z → Z)) (0,a)
      have hc : ContinuousAt H₀ a := approximationRow_continuousAt μ (fun z ↦ row z i) (hrow i) a
      exact hc.comp continuous_snd.continuousAt
    change ContinuousAt (fun p : Raw × Z ↦
      ((row p.2 i).comp (frame a p.2)).smulRight (ν a (val p i : En N))) (0,a)
    apply continuousAt_clm_apply.2
    intro w
    change ContinuousAt (fun p : Raw × Z ↦
      ((row p.2 i).comp (frame a p.2)) w • ν a (val p i : En N)) (0,a)
    have hcoef : ContinuousAt (fun p : Raw × Z ↦
        ((row p.2 i).comp (frame a p.2)) w) (0,a) :=
      ht.clm_apply (continuousAt_const (y := w))
    have hvec : ContinuousAt (fun p : Raw × Z ↦ ν a (val p i : En N)) (0,a) :=
      ((ν a).continuous.comp (hval i)).continuousAt
    exact hcoef.smul hvec

  have hall := eventually_surjective_on_held_kernel_of_local_coordinates
    («V» := fun p : Raw × Z ↦ V (μ p.2)) (H := fun _ ↦ Fin k → ℝ) (E := fun p ↦ S p.2)
    (Sₘ := fun _ ↦ F) (Hₘ := fun _ ↦ Fin k → ℝ) (Eₘ := fun a ↦ ↥(S a))
    (fun p : Raw × Z ↦ (held p.2).toLinearMap) (fun p ↦ (L p).toLinearMap) Hm Lm
    (0 : Raw) hH hL (by
      intro a
      let tr := trivializationAt F V (μ a)
      obtain ⟨O, hO, haO, _, _, hnormal⟩ :=
        exists_local_referenceNormal_projection_coordinates (I := 𝓡 n) (IX := 𝓡 n)
          f hf hinj (id : M → M) Set.univ isOpen_univ contMDiffOn_id (μ a) (Set.mem_univ _)
      have hs : ∀ᶠ p : Raw × Z in 𝓝 (0,a), mval p ∈ tr.baseSet :=
        hmval.continuousAt (tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (μ a)))
      have ht : ∀ᶠ p : Raw × Z in 𝓝 (0,a), mval p ∈ O :=
        hmval.continuousAt (hO.mem_nhds haO)
      filter_upwards [hs,ht] with p hp hpo
      obtain ⟨eS, heS⟩ := hnormal (mval p) hpo
      let eV := tr.continuousLinearEquivAt ℝ (mval p) hp
      have back (w : V (mval p)) : frame a p.2 (eV w) = w := by
        change tr.symmL ℝ _ ((tr.continuousLinearEquivAt ℝ _ hp) w) = w
        rw [tr.coe_continuousLinearEquivAt_eq (R := ℝ) hp]
        exact tr.symmL_continuousLinearMapAt (R := ℝ) hp w
      refine ⟨eV.toLinearEquiv, LinearEquiv.refl ℝ _, eS.toLinearEquiv, ?_, ?_⟩
      · intro w
        change held p.2 (frame a p.2 (eV w)) = held p.2 w
        rw [back]
      · intro w
        change Lm a p (eV w) = eS (L p w)
        simp only [Lm, L, sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, back, map_sum, map_smul]
        exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun v : S a ↦ row p.2 i w • v) (heS (val p i))))
    (fun z ↦ ⟨hheld z, hbase z⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  refine ⟨δ, hδ, ?_⟩
  intro z b hn hnear
  let e : Raw := fun i ↦ b i - A₀ i (slow z)
  have he : e ∈ Metric.ball (0 : Raw) δ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
    intro i
    change ‖b i - A₀ i (slow z)‖ < δ
    simpa only [dist_eq_norm] using hnear i
  have heq : B (e,z) = b := by
    funext i
    have hfix : referenceNormalFourColumns (I := 𝓡 n) f (μ z) (e i) = e i := by
      apply ContinuousLinearMap.ext
      intro u
      apply (S z).starProjection_eq_self_iff.mpr
      exact (S z).sub_mem (hn i u) (hn₀ i (slow z) u)
    change A₀ i (slow z) + referenceNormalFourColumns (I := 𝓡 n) f (μ z) (e i) = b i
    rw [hfix]
    dsimp only [e]
    abel
  intro v
  obtain ⟨w, hw⟩ := (hball e he z).2 v
  refine ⟨w, ?_⟩
  have hit : C z (B (e,z)) (hBn (e,z)) w = v := (hrestrict (e,z) w).symm.trans hw
  rw [congrTable z (hBn (e,z)) hn heq] at hit
  exact hit

/-- Smooth the actual admissible table on the slow base while preserving the
surjectivity of its bare compression on the held kernel at every marked point. -/
theorem referenceNormalSpray_exists_smooth_admissible_normal_section_approximation
    {G J Y Z Lab : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace J] {IY : ModelWithCorners ℝ G J} [TopologicalSpace Y]
    [ChartedSpace J Y] [IsManifold IY ∞ Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] [Fintype Lab]
    {N k : ℕ} (f : M → En N) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, En N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, En N) f x))
    (baseMap : Y → M) (hbaseMap : ContMDiff IY (𝓡 n) ∞ baseMap)
    (slow : Z → Y) (hslow : Continuous slow)
    (R : Lab → Y → ℝ) (hR : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hpos : ∀ i y, 0 < R i y)
    (A₀ : Lab → Y → En 4 →L[ℝ] En N) (hA : ∀ i, Continuous (A₀ i))
    (hn₀ : ∀ i y u, A₀ i y u ∈ normalSpace (I := 𝓡 n) f (baseMap y))
    (henergy : ∀ i y, seedColumnEnergy (A₀ i y) = (R i y)^2)
    (hrank : ∀ i y, 3 ≤ Module.finrank ℝ (A₀ i y).toLinearMap.range)
    {S₀ O : Set Y} (hS : IsClosed S₀) (hO : O ∈ 𝓝ˢ S₀)
    (hAO : ∀ i, ContMDiffOn IY 𝓘(ℝ, En 4 →L[ℝ] En N) ∞ (A₀ i) O)
    (held : (z : Z) → V (baseMap (slow z)) →L[ℝ] (Fin k → ℝ))
    (row : (z : Z) → Lab → V (baseMap (slow z)) →L[ℝ] ℝ)
    (hh : Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] (Fin k → ℝ)) (E := HomTo (Fin k → ℝ))
      (baseMap (slow z)) (held z)))
    (hrow : ∀ i, Continuous (fun z ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := HomTo ℝ)
      (baseMap (slow z)) (row z i)))
    (hheld : ∀ z, Function.Surjective (held z))
    (r : Z → Lab → En 4) (hr : ∀ i, Continuous (fun z ↦ r z i))
    (ε : ℝ) (hε : 0 < ε) :
    let S := fun z ↦ normalSpace (I := 𝓡 n) f (baseMap (slow z))
    let C := fun (z : Z) (b : Lab → En 4 →L[ℝ] En N)
        (hn : ∀ i u, b i u ∈ S z) ↦
      ∑ i : Lab, ((row z i).comp (held z).ker.subtypeL).smulRight
        (⟨b i (r z i), hn i (r z i)⟩ : S z)
    (∀ z, Function.Surjective (C z (fun i ↦ A₀ i (slow z)) (fun i ↦ hn₀ i (slow z)))) →
    ∃ (A' : Lab → Y → En 4 →L[ℝ] En N)
      (hn' : ∀ i y u, A' i y u ∈ normalSpace (I := 𝓡 n) f (baseMap y)),
      ContMDiff IY 𝓘(ℝ, Lab → En 4 →L[ℝ] En N) ∞ (fun y i ↦ A' i y) ∧
      (∀ i y, seedColumnEnergy (A' i y) = (R i y)^2) ∧
      Set.EqOn (fun y i ↦ A' i y) (fun y i ↦ A₀ i y) S₀ ∧
      (∀ y, dist (fun i ↦ A' i y) (fun i ↦ A₀ i y) < ε) ∧
      (∀ i y, 3 ≤ Module.finrank ℝ (A' i y).toLinearMap.range) ∧
      ∀ z, Function.Surjective (C z (fun i ↦ A' i (slow z)) (fun i ↦ hn' i (slow z))) := by
  intro S C hseed
  obtain ⟨δ, hδ, hstable⟩ := referenceNormalSection_exists_bare_compression_radius
    f hf hinj baseMap hbaseMap.continuous slow hslow A₀ hA hn₀ held row hh hrow hheld r hr hseed
  have hmin : 0 < min ε δ := lt_min hε hδ
  obtain ⟨A', hsmooth, hn', hprescribed, hfixed, hclose, hnewrank⟩ :=
    referenceNormalSpray_exists_smooth_ranked_finite_normal_section_approximation
      (I := 𝓡 n) (IY := IY) f hf hinj baseMap hbaseMap R hR hpos A₀ hA hn₀ henergy hrank
      hS hO hAO (min ε δ) hmin
  refine ⟨A', hn', hsmooth, hprescribed, hfixed,
    (fun y ↦ (hclose y).trans_le (min_le_left ε δ)), hnewrank, ?_⟩
  intro z
  apply hstable z (fun i ↦ A' i (slow z)) (fun i ↦ hn' i (slow z))
  intro i
  have hi : dist (A' i (slow z)) (A₀ i (slow z)) < min ε δ :=
    (dist_pi_lt_iff hmin).1 (hclose (slow z)) i
  exact hi.trans_le (min_le_right ε δ)

end BareCompression
end CriticalEmbedding.Stress

end

noncomputable section
open Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Stress

local notation "NormalEu" n:arg => EuclideanSpace ℝ (Fin n)

/-- Project one constant ambient vector onto the true normal spaces of the immersion
and normalize the resulting nowhere-zero smooth field. -/
theorem exists_smooth_unit_normal_of_immersion {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (NormalEu n) M] [IsManifold 𝓘(ℝ, NormalEu n) ∞ M]
    [SecondCountableTopology M] (b : M → NormalEu (2*n+1))
    (hb : ContMDiff 𝓘(ℝ, NormalEu n) 𝓘(ℝ, NormalEu (2*n+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, NormalEu n) 𝓘(ℝ, NormalEu (2*n+1)) b x)) :
    ∃ N : M → NormalEu (2*n+1), ContMDiff 𝓘(ℝ, NormalEu n) 𝓘(ℝ, NormalEu (2*n+1)) ∞ N ∧
      (∀ x, N x ∈ normalSpace (I := 𝓘(ℝ, NormalEu n)) b x) ∧ ∀ x, ‖N x‖ = 1 := by
  let I := 𝓘(ℝ, NormalEu n)
  let V := NormalEu (2*n+1)
  let S := fun x : M ↦ normalSpace (I := I) b x
  let L (x : M) : V →L[ℝ] V := (S x).starProjection
  have hL : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ L :=
    smooth_immersion_normal_projection (I := I) b hb hi
  have hD : ContMDiff (𝓘(ℝ,V).prod I) 𝓘(ℝ,V) ∞ (fun z : V × M ↦ L z.2 z.1) :=
    (hL.comp contMDiff_snd).clm_apply contMDiff_fst
  have hr (x : M) (_ : x ∈ (Set.univ : Set M)) :
      Module.finrank ℝ (NormalEu n) < Module.finrank ℝ (L x).toLinearMap.range := by
    change Module.finrank ℝ (NormalEu n) < Module.finrank ℝ (S x).starProjection.range
    rw [Submodule.range_starProjection]
    have hrank : Module.finrank ℝ (S x) = 2*n+1 - Module.finrank ℝ (NormalEu n) :=
      immersion_normal_rank (I := I) b x (hi x)
    rw [hrank, finrank_euclideanSpace_fin]
    omega
  obtain ⟨c, hc⟩ := exists_parameter_avoiding_linear_marked_family L Set.univ hD hr
  let s := fun x : M ↦ L x c
  have hs : ContMDiff I 𝓘(ℝ,V) ∞ s := hL.clm_apply contMDiff_const
  have hs0 (x : M) : s x ≠ 0 := hc x (Set.mem_univ x)
  have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ ‖s x‖⁻¹) := by
    intro x
    have h : ContDiffAt ℝ ∞ (fun v : V ↦ ‖v‖⁻¹) (s x) :=
      (contDiffAt_norm ℝ (hs0 x)).inv (norm_ne_zero_iff.mpr (hs0 x))
    exact h.comp_contMDiffAt (f := s) (x := x) (hs x)
  refine ⟨fun x ↦ ‖s x‖⁻¹ • s x, hscalar.smul hs,
    fun x ↦ (S x).smul_mem _ ((S x).starProjection_apply_mem c), ?_⟩
  intro x
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hs0 x))]

end CriticalEmbedding.Stress

open scoped RealInnerProductSpace

namespace CriticalEmbedding.Stress

/-- The projection of a fixed unit axis onto the moving tangent hyperplane
vanishes precisely at the two poles and agrees with the axis on the equator. -/
theorem unit_sphere_pole_section_values {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let s := a - inner ℝ a b • b
    s = (ℝ ∙ b)ᗮ.starProjection a ∧ inner ℝ s b = 0 ∧
      (s = 0 ↔ b = a ∨ b = -a) ∧ (inner ℝ b a = 0 → s = a) := by
  dsimp only
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hb, real_inner_comm b a]
  · simp [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb]
  · intro h
    have hline := sub_eq_zero.mp h
    have hscalar : |inner ℝ a b| = 1 := by
      simpa only [norm_smul, Real.norm_eq_abs, ha, hb, mul_one] using
        (congrArg (fun u : V ↦ ‖u‖) hline).symm
    rcases (abs_eq (zero_le_one : (0 : ℝ) ≤ 1)).mp hscalar with hc | hc
    · exact Or.inl (by simpa only [hc, one_smul] using hline.symm)
    · have hneg : a = -b := by simpa only [hc, neg_one_smul] using hline
      exact Or.inr (by simpa only [neg_neg] using (congrArg (fun u : V ↦ -u) hneg).symm)
  · rintro (hp | hp)
    · simp [hp, real_inner_self_eq_norm_sq, ha]
    · simp [hp, inner_neg_right, real_inner_self_eq_norm_sq, ha]
  · intro h
    rw [real_inner_comm b a, h, zero_smul, sub_zero]

end CriticalEmbedding.Stress

noncomputable section

open Filter
open scoped Topology

namespace CriticalEmbedding.Stress

/-- At either pole of a locally unit sphere map, the derivative of the projected
constant unit vector is the signed derivative of the original map. -/
theorem hasFDerivAt_unit_pole_projection
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : X → V} {«D» : X →L[ℝ] V} {x : X} {a : V} {σ : ℝ}
    (hN : HasFDerivAt N «D» x) (hunit : ∀ᶠ y in 𝓝 x, ‖N y‖ = 1)
    (ha : ‖a‖ = 1) (hp : N x = σ • a) (hs : σ = 1 ∨ σ = -1) :
    HasFDerivAt (fun y ↦ a - inner ℝ a (N y) • N y) ((-σ) • «D») x := by
  have hsq : HasFDerivAt (fun y ↦ ‖N y‖ ^ 2) (0 : X →L[ℝ] ℝ) x := by
    apply (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [hunit] with y hy
    simp [hy]
  have hz := hN.norm_sq.unique hsq
  have hperp (v : X) : inner ℝ (N x) («D» v) = 0 := by
    have hv := DFunLike.congr_fun hz v
    simp only [two_smul, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply] at hv
    linarith
  have hσ : σ ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hlin : (innerSL ℝ a).comp «D» = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change inner ℝ a («D» v) = 0
    have hv := hperp v
    rw [hp, real_inner_smul_left] at hv
    exact (mul_eq_zero.mp hv).resolve_left hσ
  have hscalar : HasFDerivAt (fun y ↦ inner ℝ a (N y)) (0 : X →L[ℝ] ℝ) x := by
    rw [← hlin]
    exact (innerSL ℝ a).hasFDerivAt.comp x hN
  have hc : inner ℝ a (N x) = σ := by
    rw [hp, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]
    simp
  simpa only [Pi.smul_apply', hc, ContinuousLinearMap.zero_smulRight, add_zero, neg_smul]
    using (hscalar.smul hN).const_sub a

end CriticalEmbedding.Stress

open Set Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.Stress

private theorem exists_closedBall_subset_positive_pairing
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : X → V) {O : Set X} (hO : IsOpen O) (x₀ : X) (hx : x₀ ∈ O)
    (hs : ContDiffOn ℝ ∞ s O) (h₀ : s x₀ ≠ 0) :
    ∃ r : ℝ, ∃ χ : ContDiffBump x₀,
      0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧ ‖‖s x₀‖⁻¹ • s x₀‖ = 1 ∧
      Metric.closedBall x₀ r ⊆ O ∩ {y | 0 < inner ℝ (s y) (‖s x₀‖⁻¹ • s x₀)} := by
  let a : V := ‖s x₀‖⁻¹ • s x₀
  have hn : 0 < ‖s x₀‖ := norm_pos_iff.mpr h₀
  have hₐ : ‖a‖ = 1 := by
    dsimp only [a]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  have hcenter : 0 < inner ℝ (s x₀) a := by
    change 0 < inner ℝ (s x₀) (‖s x₀‖⁻¹ • s x₀)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hn) (pow_pos hn 2)
  have hfun : ContinuousAt (fun y ↦ inner ℝ (s y) a) x₀ :=
    (hs.continuousOn.continuousAt (hO.mem_nhds hx)).inner
      (continuousAt_const : ContinuousAt (fun _ : X ↦ a) x₀)
  have hpos : {y | 0 < inner ℝ (s y) a} ∈ 𝓝 x₀ := hfun (Ioi_mem_nhds hcenter)
  obtain ⟨r, hr, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (hO.mem_nhds hx) hpos)
  let χ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨r, χ, hr, rfl, rfl, hₐ, hball⟩

end CriticalEmbedding.Stress

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Stress

/-- Flatten a nonzero value to its unit direction inside one ball. The whole
straight homotopy preserves the zero set, with a common germ for all times
at each original zero. -/
theorem exists_local_unit_section_homotopy
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : X → V) {O : Set X} (hO : IsOpen O) (x₀ : X) (hx : x₀ ∈ O)
    (hs : ContDiffOn ℝ ∞ s O) (h₀ : s x₀ ≠ 0) :
    let a := ‖s x₀‖⁻¹ • s x₀
    ∃ (r : ℝ) (χ : ContDiffBump x₀),
      let H := fun q : ℝ × X ↦ s q.2 + (q.1 * χ q.2) • (a - s q.2)
      0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧ ‖a‖ = 1 ∧
      ContDiff ℝ ∞ (χ : X → ℝ) ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      HasCompactSupport (χ : X → ℝ) ∧ tsupport (χ : X → ℝ) = Metric.closedBall x₀ r ∧
      Metric.closedBall x₀ r ⊆ O ∧ (∀ z ∈ Metric.closedBall x₀ (r / 2), χ z = 1) ∧
      ContDiffOn ℝ ∞ H ((univ : Set ℝ) ×ˢ O) ∧
      (∀ z, H (0, z) = s z) ∧ (∀ z ∈ Metric.closedBall x₀ (r / 2), H (1, z) = a) ∧
      (∀ t z, z ∉ Metric.closedBall x₀ r → H (t, z) = s z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, H (t, z) = 0 ↔ s z = 0) ∧
      ∀ y, s y = 0 → ∀ᶠ z in 𝓝 y, ∀ t : ℝ, H (t, z) = s z := by
  intro a
  obtain ⟨r, χ, hr, hIn, hOut, ha, hgood⟩ :=
    exists_closedBall_subset_positive_pairing s hO x₀ hx hs h₀
  let H := fun q : ℝ × X ↦ s q.2 + (q.1 * χ q.2) • (a - s q.2)
  have hdot (z : X) (hz : z ∈ Metric.closedBall x₀ r) :
      0 < inner ℝ (s z) a := (hgood hz).2
  have hself : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hinner (z : X) (hz : z ∈ Metric.closedBall x₀ (r / 2)) : χ z = 1 :=
    χ.one_of_mem_closedBall (hIn.symm ▸ hz)
  have houtside (t : ℝ) (z : X) (hz : z ∉ Metric.closedBall x₀ r) : H (t, z) = s z := by
    have hd : r < dist z x₀ := lt_of_not_ge (fun h ↦ hz (Metric.mem_closedBall.mpr h))
    have hχ : χ z = 0 := χ.zero_of_le_dist (hOut.symm ▸ hd.le)
    simp [H, hχ]
  have hsnd : ContDiffOn ℝ ∞ (fun q : ℝ × X ↦ s q.2) ((univ : Set ℝ) ×ˢ O) :=
    hs.comp contDiff_snd.contDiffOn (fun _ h ↦ h.2)
  have htime : ContDiff ℝ ∞ (fun q : ℝ × X ↦ q.1 * χ q.2) :=
    contDiff_fst.mul (χ.contDiff.comp contDiff_snd)
  have hH : ContDiffOn ℝ ∞ H ((univ : Set ℝ) ×ˢ O) := by
    have hconst : ContDiffOn ℝ ∞ (fun _ : ℝ × X ↦ a) ((univ : Set ℝ) ×ˢ O) := contDiffOn_const
    simpa only [H, Pi.smul_apply'] using hsnd.add (htime.contDiffOn.smul (hconst.sub hsnd))
  refine ⟨r, χ, hr, hIn, hOut, ha, χ.contDiff, fun z ↦ ⟨χ.nonneg, χ.le_one⟩,
    χ.hasCompactSupport, χ.tsupport_eq.trans (congrArg (Metric.closedBall x₀) hOut),
    fun _ hz ↦ (hgood hz).1, hinner, hH, ?_, ?_, houtside, ?_, ?_⟩
  · intro z
    simp [H]
  · intro z hz
    simp only [H, hinner z hz, one_mul, one_smul]
    abel
  · intro t ht z
    change H (t, z) = 0 ↔ s z = 0
    by_cases hz : z ∈ Metric.closedBall x₀ r
    · have hzpos := hdot z hz
      have hcoeff : 0 ≤ t * χ z := mul_nonneg ht.1 χ.nonneg
      have hle : t * χ z ≤ 1 := calc
        t * χ z ≤ 1 * χ z := mul_le_mul_of_nonneg_right ht.2 χ.nonneg
        _ ≤ 1 := by simpa only [one_mul] using (χ.le_one (x := z))
      have hpos : 0 < inner ℝ (H (t, z)) a := by
        have hrew : inner ℝ (H (t, z)) a =
            (1 - t * χ z) * inner ℝ (s z) a + t * χ z := by
          change inner ℝ (s z + (t * χ z) • (a - s z)) a = _
          rw [inner_add_left, real_inner_smul_left, inner_sub_left, hself]
          ring
        rw [hrew]
        rcases eq_or_lt_of_le hcoeff with h | h
        · simpa only [← h, sub_zero, one_mul, add_zero] using hzpos
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hle) hzpos.le) h
      constructor
      · intro he
        exfalso
        simpa [he] using hpos
      · intro he
        exfalso
        simpa [he] using hzpos
    · rw [houtside t z hz]
  · intro y hy
    have hout : y ∉ Metric.closedBall x₀ r := by
      intro hmem
      simpa [hy] using hdot y hmem
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hout] with z hz
    exact fun t ↦ houtside t z hz

end CriticalEmbedding.Stress

open Set Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.Stress

open Classical in
private theorem smoothOn_glue_closed_support
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O U K : Set X} (hO : IsOpen O) (hU : IsOpen U) (hUO : U ⊆ O)
    (hK : IsClosed K) (hKU : K ⊆ U) (P G : ℝ × X → V)
    (hP : ContDiffOn ℝ ∞ P (univ ×ˢ U))
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ O))
    (hEq : ∀ t x, x ∈ U → x ∉ K → P (t, x) = G (t, x)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × X ↦ if p.2 ∈ U then P p else G p) (univ ×ˢ O) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases hu : p.2 ∈ U
  · have hu' : (univ ×ˢ U : Set (ℝ × X)) ∈ 𝓝 p :=
      (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hu⟩
    apply (hP.contDiffAt hu').congr_of_eventuallyEq
    filter_upwards [hu'] with z hz
    exact if_pos hz.2
  · have hk : (univ ×ˢ Kᶜ : Set (ℝ × X)) ∈ 𝓝 p :=
      (isOpen_univ.prod hK.isOpen_compl).mem_nhds ⟨mem_univ _, fun hx ↦ hu (hKU hx)⟩
    apply (hG.contDiffAt ((isOpen_univ.prod hO).mem_nhds hp)).congr_of_eventuallyEq
    filter_upwards [hk] with z hz
    by_cases hzU : z.2 ∈ U
    · exact (if_pos hzU).trans (hEq z.1 z.2 hzU hz.2)
    · exact if_neg hzU

end CriticalEmbedding.Stress

noncomputable section

open Manifold GlobalEmbedding.Paper Filter Set
open scoped Classical ContDiff Topology

namespace CriticalEmbedding.Stress

variable {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {N : ℕ}

local notation "SectionAmb" => EuclideanSpace ℝ (Fin N)

/-- Near a point where a true normal section is nonzero, make it a constant
unit vector in polar coordinates. The deformation has one closed ball of
support and fixes a common neighborhood of each old zero for all real times. -/
theorem exists_local_unit_normal_section_homotopy (f : M → SectionAmb)
    (hf : ContMDiff I 𝓘(ℝ, SectionAmb) ∞ f)
    (hinj : ∀ m, Function.Injective (mfderiv I 𝓘(ℝ, SectionAmb) f m))
    (a : X → M) (O : Set X) (hO : IsOpen O) (ha : ContMDiffOn 𝓘(ℝ, X) I ∞ a O)
    (A : X → SectionAmb) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := I) f (a x))
    (x₀ : X) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) :
    let S := fun x ↦ normalSpace (I := I) f (a x)
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ (J : X → S x₀ →L[ℝ] SectionAmb) (Q : X → SectionAmb →L[ℝ] S x₀),
        ContDiffOn ℝ ∞ J U ∧ ContDiffOn ℝ ∞ Q U ∧
        (∀ x ∈ U, ∃ e : S x₀ ≃ₗᵢ[ℝ] S x,
          (∀ v : S x₀, J x v = (e v : SectionAmb)) ∧
          ∀ w : S x, Q x (w : SectionAmb) = e.symm w) ∧
        ∃ (r : ℝ) (χ : ContDiffBump x₀),
          let q := fun x ↦ Q x (A x)
          let c := ‖q x₀‖⁻¹ • q x₀
          let H := fun p : ℝ × X ↦ q p.2 + (p.1 * χ p.2) • (c - q p.2)
          let F := fun p : ℝ × X ↦
            @ite SectionAmb (p.2 ∈ U) (Classical.propDecidable _) (J p.2 (H p)) (A p.2)
          0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧
          Metric.closedBall x₀ r ⊆ U ∧ (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧
          ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ O) ∧ (∀ t x, x ∈ O → F (t, x) ∈ S x) ∧
          (∀ x, F (0, x) = A x) ∧ (∀ t x, x ∉ Metric.closedBall x₀ r → F (t, x) = A x) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), F (1, x) = J x c ∧ ‖F (1, x)‖ = 1) ∧
          F (1, x₀) = ‖A x₀‖⁻¹ • A x₀ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F (t, x) = 0 ↔ A x = 0) ∧
          ∀ y, A y = 0 → ∀ᶠ z in 𝓝 y, ∀ t : ℝ, F (t, z) = A z := by
  intro S
  obtain ⟨W, hW, hxW, hWO, J, Q, hJW, hQW, hIso⟩ :=
    exists_local_referenceNormal_isometry_coordinates (I := I) (IX := 𝓘(ℝ, X))
      f hf hinj a O hO ha x₀ hx₀
  let U := W ∩ A ⁻¹' ({0} : Set SectionAmb)ᶜ
  have hU : IsOpen U :=
    (hA.mono hWO).continuousOn.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
  have hxU : x₀ ∈ U := ⟨hxW, h₀⟩
  have hUW : U ⊆ W := inter_subset_left
  have hUO : U ⊆ O := hUW.trans hWO
  have hJU : ContDiffOn ℝ ∞ J U := hJW.contDiffOn.mono hUW
  have hQU : ContDiffOn ℝ ∞ Q U := hQW.contDiffOn.mono hUW
  have hiso (x : X) (hx : x ∈ U) : ∃ e : S x₀ ≃ₗᵢ[ℝ] S x,
      (∀ v : S x₀, J x v = (e v : SectionAmb)) ∧
      ∀ w : S x, Q x (w : SectionAmb) = e.symm w := hIso x (hUW hx)
  let q := fun x ↦ Q x (A x)
  have hq : ContDiffOn ℝ ∞ q U := hQU.clm_apply (hA.mono hUO)
  have hrecover (x : X) (hx : x ∈ U) : J x (q x) = A x := by
    obtain ⟨e, hJ, hQ⟩ := hiso x hx
    let w : S x := ⟨A x, hn x (hUO hx)⟩
    change J x (Q x (w : SectionAmb)) = (w : SectionAmb)
    rw [hQ w, hJ (e.symm w), e.apply_symm_apply]
  have hnorm (x : X) (hx : x ∈ U) (v : S x₀) : ‖J x v‖ = ‖v‖ := by
    obtain ⟨e, hJ, _⟩ := hiso x hx
    rw [hJ v]
    exact e.norm_map v
  have hq₀ : q x₀ ≠ 0 := by
    intro hz
    have h := hrecover x₀ hxU
    rw [hz, map_zero] at h
    exact h₀ h.symm
  let c := ‖q x₀‖⁻¹ • q x₀
  obtain ⟨r, χ, hr, hIn, hOut, hc, _, _, _, _, hKU, _, hH, hH₀, hH₁, hHout, hHz, _⟩ :=
    exists_local_unit_section_homotopy q hU x₀ hxU hq hq₀
  let K := Metric.closedBall x₀ r
  let H := fun p : ℝ × X ↦ q p.2 + (p.1 * χ p.2) • (c - q p.2)
  let B := fun p : ℝ × X ↦ J p.2 (H p)
  let F := fun p : ℝ × X ↦
    @ite SectionAmb (p.2 ∈ U) (Classical.propDecidable _) (J p.2 (H p)) (A p.2)
  have hB : ContDiffOn ℝ ∞ B ((univ : Set ℝ) ×ˢ U) :=
    (hJU.comp contDiff_snd.contDiffOn (fun _ h ↦ h.2)).clm_apply hH
  have hmatch (t : ℝ) (x : X) (hx : x ∈ U) (hk : x ∉ K) : B (t, x) = A x := by
    change J x (H (t, x)) = A x
    exact (congrArg (J x) (hHout t x hk)).trans (hrecover x hx)
  have hF : ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ O) := by
    have hg := smoothOn_glue_closed_support hO hU hUO Metric.isClosed_closedBall hKU B
      (fun p : ℝ × X ↦ A p.2) hB (hA.comp contDiff_snd.contDiffOn (fun _ h ↦ h.2)) hmatch
    apply hg.congr
    intro z _
    by_cases hz : z.2 ∈ U <;> simp [F, B, hz]
  have hFU (t : ℝ) (x : X) (hx : x ∈ U) : F (t, x) = J x (H (t, x)) := by simp [F, hx]
  have hFK (t : ℝ) (x : X) (hx : x ∉ K) : F (t, x) = A x := by
    by_cases hu : x ∈ U
    · exact (hFU t x hu).trans (hmatch t x hu hx)
    · simp [F, hu]
  have hknz (x : X) (hk : x ∈ K) : A x ≠ 0 := (hKU hk).2
  have hinner (x : X) (hx : x ∈ Metric.closedBall x₀ (r / 2)) :
      F (1, x) = J x c ∧ ‖F (1, x)‖ = 1 := by
    have hu := hKU (Metric.closedBall_subset_closedBall (half_le_self hr.le) hx)
    have hval := (hFU 1 x hu).trans (congrArg (J x) (hH₁ x hx))
    exact ⟨hval, (congrArg norm hval).trans ((hnorm x hu c).trans hc)⟩
  refine ⟨U, hU, hxU, hUO, J, Q, hJU, hQU, hiso, r, χ, hr, hIn, hOut, hKU, hknz,
    hF, ?_, ?_, hFK, hinner, ?_, ?_, ?_⟩
  · intro t x hx
    change F (t, x) ∈ S x
    by_cases hu : x ∈ U
    · obtain ⟨e, hJ, _⟩ := hiso x hu
      rw [hFU t x hu, hJ (H (t, x))]
      exact (e (H (t, x))).property
    · simpa [F, hu] using hn x hx
  · intro x
    change F (0, x) = A x
    by_cases hu : x ∈ U
    · exact (hFU 0 x hu).trans ((congrArg (J x) (hH₀ x)).trans (hrecover x hu))
    · simp [F, hu]
  · change F (1, x₀) = ‖A x₀‖⁻¹ • A x₀
    have hcenter := (hinner x₀ (Metric.mem_closedBall_self (half_pos hr).le)).1
    have hqn := (hnorm x₀ hxU (q x₀)).symm.trans (congrArg norm (hrecover x₀ hxU))
    calc
      F (1, x₀) = J x₀ c := hcenter
      _ = ‖q x₀‖⁻¹ • J x₀ (q x₀) := (J x₀).map_smul _ _
      _ = ‖A x₀‖⁻¹ • A x₀ := by rw [hqn, hrecover x₀ hxU]
  · intro t ht x
    change F (t, x) = 0 ↔ A x = 0
    by_cases hu : x ∈ U
    · have hjzero (v : S x₀) : J x v = 0 ↔ v = 0 := by
        constructor
        · intro hz
          apply norm_eq_zero.mp
          rw [← hnorm x hu v, hz, norm_zero]
        · rintro rfl
          exact map_zero _
      calc
        F (t, x) = 0 ↔ J x (H (t, x)) = 0 := by rw [hFU t x hu]
        _ ↔ H (t, x) = 0 := hjzero _
        _ ↔ q x = 0 := hHz t ht x
        _ ↔ J x (q x) = 0 := (hjzero _).symm
        _ ↔ A x = 0 := by rw [hrecover x hu]
    · rw [hFK t x (fun hk ↦ hu (hKU hk))]
  · intro y hy
    have hyK : y ∉ K := fun hk ↦ hknz y hk hy
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyK] with z hz
    exact fun t ↦ hFK t z hz

end CriticalEmbedding.Stress


noncomputable section

open scoped ContDiff

namespace CriticalEmbedding.Stress

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def sphericalBubbleCutoff (V : Type*) [NormedAddCommGroup V] : ContDiffBump (0 : V) :=
  ⟨2, 3, by norm_num, by norm_num⟩

private def sphericalBubbleDenom (x : V) : ℝ := ‖x‖ ^ 2 + (sphericalBubbleCutoff V x) ^ 2

private def sphericalBubbleMap (x : V) : WithLp 2 (V × ℝ) :=
  WithLp.toLp 2 ((sphericalBubbleDenom x)⁻¹ • ((2 * sphericalBubbleCutoff V x) • x),
    (sphericalBubbleDenom x)⁻¹ * (‖x‖ ^ 2 - (sphericalBubbleCutoff V x) ^ 2))

private theorem sphericalBubbleCutoff_one (x : V) (hx : ‖x‖ ≤ 2) :
    sphericalBubbleCutoff V x = 1 := by
  apply (sphericalBubbleCutoff V).one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, dist_zero_right, sphericalBubbleCutoff] using hx

private theorem sphericalBubbleDenom_pos (x : V) : 0 < sphericalBubbleDenom x := by
  by_cases hx : x = 0
  · subst x
    have hχ := sphericalBubbleCutoff_one (0 : V) (by simp)
    simp [sphericalBubbleDenom, hχ]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)

private theorem sphericalBubbleMap_contDiff (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ContDiff ℝ ∞ (sphericalBubbleMap : V → WithLp 2 (V × ℝ)) := by
  have hχ : ContDiff ℝ ∞ (sphericalBubbleCutoff V : V → ℝ) := (sphericalBubbleCutoff V).contDiff
  have hn : ContDiff ℝ ∞ (fun x : V ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hD : ContDiff ℝ ∞ (sphericalBubbleDenom : V → ℝ) := hn.add (hχ.pow 2)
  have hi : ContDiff ℝ ∞ (fun x : V ↦ (sphericalBubbleDenom x)⁻¹) :=
    hD.inv fun x ↦ (sphericalBubbleDenom_pos x).ne'
  have hh : ContDiff ℝ ∞ (fun x : V ↦ (sphericalBubbleDenom x)⁻¹ •
      ((2 * sphericalBubbleCutoff V x) • x)) :=
    hi.smul ((contDiff_const.mul hχ).smul contDiff_id)
  have hv : ContDiff ℝ ∞ (fun x : V ↦ (sphericalBubbleDenom x)⁻¹ *
      (‖x‖ ^ 2 - (sphericalBubbleCutoff V x) ^ 2)) :=
    hi.mul (hn.sub (hχ.pow 2))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.contDiff.comp (hh.prodMk hv)

private theorem sphericalBubbleMap_norm (x : V) : ‖sphericalBubbleMap x‖ = 1 := by
  have hd := (sphericalBubbleDenom_pos x).ne'
  have hs : ‖sphericalBubbleMap x‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(sphericalBubbleDenom x)⁻¹ • ((2 * sphericalBubbleCutoff V x) • x)‖ ^ 2 +
      ‖(sphericalBubbleDenom x)⁻¹ * (‖x‖ ^ 2 - (sphericalBubbleCutoff V x) ^ 2)‖ ^ 2 = 1
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hd]
    simp only [sphericalBubbleDenom]
    ring
  nlinarith [norm_nonneg (sphericalBubbleMap x)]

private theorem sphericalBubbleMap_inside (x : V) (hx : ‖x‖ ≤ 2) :
    sphericalBubbleMap x = WithLp.toLp 2
      ((‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • x), (‖x‖ ^ 2 + 1)⁻¹ * (‖x‖ ^ 2 - 1)) := by
  simp [sphericalBubbleMap, sphericalBubbleDenom, sphericalBubbleCutoff_one x hx]

private theorem sphericalBubbleMap_outside (x : V) (hx : 3 ≤ ‖x‖) :
    sphericalBubbleMap x = WithLp.toLp 2 ((0 : V), (1 : ℝ)) := by
  have hχ : sphericalBubbleCutoff V x = 0 := by
    apply (sphericalBubbleCutoff V).zero_of_le_dist
    simpa only [dist_zero_right, sphericalBubbleCutoff] using hx
  have hn : ‖x‖ ≠ 0 := by linarith
  simp [sphericalBubbleMap, sphericalBubbleDenom, hχ, hn]

private theorem sphericalBubbleMap_on_unit (x : V) (hx : ‖x‖ = 1) :
    sphericalBubbleMap x = WithLp.toLp 2 (x, (0 : ℝ)) := by
  rw [sphericalBubbleMap_inside x (by linarith)]
  norm_num [hx, smul_smul]

private theorem sphericalBubbleMap_equator_iff (a x : V) (ha : ‖a‖ = 1) :
    sphericalBubbleMap x = WithLp.toLp 2 (a, (0 : ℝ)) ↔ x = a := by
  constructor
  · intro h
    have hv : (sphericalBubbleDenom x)⁻¹ * (‖x‖ ^ 2 - (sphericalBubbleCutoff V x) ^ 2) = 0 :=
      congrArg (fun w : WithLp 2 (V × ℝ) ↦ w.snd) h
    have heq := (mul_eq_zero.mp hv).resolve_left (inv_ne_zero (sphericalBubbleDenom_pos x).ne')
    have hlen : ‖x‖ = sphericalBubbleCutoff V x :=
      (sq_eq_sq₀ (norm_nonneg x) (sphericalBubbleCutoff V).nonneg).mp (sub_eq_zero.mp heq)
    have hle : ‖x‖ ≤ 1 := hlen.trans_le (sphericalBubbleCutoff V).le_one
    have hx := hlen.trans (sphericalBubbleCutoff_one x (by linarith))
    rw [sphericalBubbleMap_on_unit x hx] at h
    exact congrArg (fun w : WithLp 2 (V × ℝ) ↦ w.fst) h
  · rintro rfl
    exact sphericalBubbleMap_on_unit _ ha

end CriticalEmbedding.Stress

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Differentiate the identity obtained by multiplying the same bubble by its
nonzero denominator near a unit equatorial preimage. -/
private theorem sphericalBubble_equator_derivative (a : V) (ha : ‖a‖ = 1) :
    ∀ h, fderiv ℝ (sphericalBubbleMap : V → WithLp 2 (V × ℝ)) a h =
      WithLp.toLp 2 (h - inner ℝ a h • a, inner ℝ a h) := by
  let W := WithLp 2 (V × ℝ)
  let L : V × ℝ →L[ℝ] W := (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap
  let d : V →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ a
  let T := fderiv ℝ (sphericalBubbleMap : V → W) a
  have hT : HasFDerivAt (sphericalBubbleMap : V → W) T a :=
    ((sphericalBubbleMap_contDiff V).differentiable (by simp) a).hasFDerivAt
  have hsq : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) d a := by
    simpa only [d, two_smul, two_nsmul] using (hasStrictFDerivAt_norm_sq a).hasFDerivAt
  have hp : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2 + 1) d a := hsq.add_const 1
  have hm : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2 - 1) d a := hsq.sub_const 1
  have hid : HasFDerivAt (fun x : V ↦ (2 : ℝ) • x)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ V) a := (hasFDerivAt_id a).const_smul (2 : ℝ)
  have hR : HasFDerivAt (fun x : V ↦ L ((2 : ℝ) • x, ‖x‖ ^ 2 - 1))
      (L.comp (((2 : ℝ) • ContinuousLinearMap.id ℝ V).prod d)) a := by
    exact L.hasFDerivAt.comp a (hid.prodMk hm)
  have hev : (fun x : V ↦ (‖x‖ ^ 2 + 1) • sphericalBubbleMap x) =ᶠ[𝓝 a]
      (fun x : V ↦ L ((2 : ℝ) • x, ‖x‖ ^ 2 - 1)) := by
    have hn : {x : V | ‖x‖ < 2} ∈ 𝓝 a :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [ha])
    filter_upwards [hn] with x hx
    have hden : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
    rw [sphericalBubbleMap_inside x (le_of_lt hx)]
    apply (WithLp.equiv 2 (V × ℝ)).injective
    apply Prod.ext
    · change (‖x‖ ^ 2 + 1) • ((‖x‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • x)) = (2 : ℝ) • x
      rw [smul_smul, mul_inv_cancel₀ hden, one_smul]
    · change (‖x‖ ^ 2 + 1) * ((‖x‖ ^ 2 + 1)⁻¹ * (‖x‖ ^ 2 - 1)) = ‖x‖ ^ 2 - 1
      rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
  have hleft : HasFDerivAt (fun x : V ↦ (‖x‖ ^ 2 + 1) • sphericalBubbleMap x)
      ((‖a‖ ^ 2 + 1) • T + d.smulRight (sphericalBubbleMap a)) a := hp.smul hT
  have he := hleft.unique (hR.congr_of_eventuallyEq hev)
  have hval := (sphericalBubbleMap_equator_iff a a ha).mpr rfl
  intro h
  let k := inner ℝ a h
  let v : W := WithLp.toLp 2 (h - k • a, k)
  have hd : d h = 2 * k := rfl
  have heh : (2 : ℝ) • T h + (2*k) • WithLp.toLp 2 (a, (0 : ℝ)) = L ((2 : ℝ) • h, 2*k) := by
    have hh := DFunLike.congr_fun he h
    change (‖a‖ ^ 2 + 1) • T h + d h • sphericalBubbleMap a = L ((2 : ℝ) • h, d h) at hh
    rw [ha, show (1 : ℝ)^2+1=2 by norm_num, hval, hd] at hh
    exact hh
  have hcheck : (2 : ℝ) • v + (2*k) • WithLp.toLp 2 (a, (0 : ℝ)) = L ((2 : ℝ) • h, 2*k) := by
    apply (WithLp.equiv 2 (V × ℝ)).injective
    apply Prod.ext
    · change (2 : ℝ) • (h - k • a) + (2*k) • a = (2 : ℝ) • h
      rw [smul_sub, smul_smul, sub_add_cancel]
    · change (2 : ℝ)*k + (2*k)*0 = 2*k
      ring
  have htwice : (2 : ℝ) • T h = (2 : ℝ) • v := add_right_cancel (heh.trans hcheck.symm)
  have hcancel := congrArg (fun w : W ↦ (2 : ℝ)⁻¹ • w) htwice
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using hcancel

/-- A smooth spherical bubble equal to the north pole outside radius three.
Every prescribed equatorial unit vector has exactly one preimage, where the
actual derivative identifies the source isometrically with the tangent hyperplane. -/
theorem exists_smooth_spherical_bubble (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ N : V → WithLp 2 (V × ℝ), ContDiff ℝ ∞ N ∧ (∀ x, ‖N x‖ = 1) ∧
      (∀ x, 3 ≤ ‖x‖ → N x = WithLp.toLp 2 ((0 : V), (1 : ℝ))) ∧
      ∀ a : V, ‖a‖ = 1 →
        (∀ x, N x = WithLp.toLp 2 (a, (0 : ℝ)) ↔ x = a) ∧
        ∃ e : V ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (a, (0 : ℝ)))ᗮ,
          HasFDerivAt N
            ((ℝ ∙ WithLp.toLp 2 (a, (0 : ℝ)))ᗮ.subtypeL.comp
              e.toContinuousLinearEquiv.toContinuousLinearMap) a ∧
          ∀ h, (e h : WithLp 2 (V × ℝ)) =
            WithLp.toLp 2 (h - inner ℝ a h • a, inner ℝ a h) := by
  refine ⟨sphericalBubbleMap, sphericalBubbleMap_contDiff V, sphericalBubbleMap_norm,
    sphericalBubbleMap_outside, ?_⟩
  intro a ha
  refine ⟨fun x ↦ sphericalBubbleMap_equator_iff a x ha, ?_⟩
  let W := WithLp 2 (V × ℝ)
  let S : Submodule ℝ W := (ℝ ∙ WithLp.toLp 2 (a, (0 : ℝ)))ᗮ
  let «D» := fderiv ℝ (sphericalBubbleMap : V → W) a
  have hd := sphericalBubble_equator_derivative a ha
  have hs : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hmem (h : V) : «D» h ∈ S := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [show «D» h = _ from hd h, WithLp.prod_inner_apply]
    change inner ℝ a (h - inner ℝ a h • a) + inner ℝ (0 : ℝ) (inner ℝ a h) = 0
    simp [inner_sub_right, real_inner_smul_right, ha]
  have hnorm (h : V) : ‖«D» h‖ = ‖h‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      show «D» h = _ from hd h, WithLp.prod_inner_apply]
    change inner ℝ (h - inner ℝ a h • a) (h - inner ℝ a h • a) +
      inner ℝ (inner ℝ a h) (inner ℝ a h) = inner ℝ h h
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm h a, hs, Real.inner_apply, mul_one]
    ring
  let j : V →ₗᵢ[ℝ] S :=
    { toLinearMap := «D».toLinearMap.codRestrict S hmem, norm_map' := hnorm }
  have hsurj : Function.Surjective j := by
    rintro ⟨w, hw⟩
    have hor : inner ℝ (WithLp.toLp 2 (a, (0 : ℝ))) w = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    rw [WithLp.prod_inner_apply] at hor
    change inner ℝ a (WithLp.ofLp w).1 + inner ℝ (0 : ℝ) (WithLp.ofLp w).2 = 0 at hor
    simp only [inner_zero_left, add_zero] at hor
    let z := (WithLp.ofLp w).1 + (WithLp.ofLp w).2 • a
    have hi : inner ℝ a z = (WithLp.ofLp w).2 := by
      simp only [z, inner_add_right, real_inner_smul_right, hs, hor, zero_add, mul_one]
    refine ⟨z, Subtype.ext ?_⟩
    change «D» z = w
    rw [show «D» z = _ from hd z, hi]
    apply (WithLp.equiv 2 (V × ℝ)).injective
    apply Prod.ext
    · change ((WithLp.ofLp w).1 + (WithLp.ofLp w).2 • a) - (WithLp.ofLp w).2 • a = _
      abel
    · rfl
  let e := LinearIsometryEquiv.ofSurjective j hsurj
  refine ⟨e, ?_, fun h ↦ hd h⟩
  have hD : S.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap = «D» := by
    apply ContinuousLinearMap.ext
    intro h
    rfl
  rw [hD]
  exact ((sphericalBubbleMap_contDiff V).differentiable (by simp) a).hasFDerivAt

end CriticalEmbedding.Stress


noncomputable section

open scoped ContDiff

namespace CriticalEmbedding.Stress

private theorem sphericalBubblePoleSection_values
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (N : V → WithLp 2 (V × ℝ)) (hN : ContDiff ℝ ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (hout : ∀ x, 3 ≤ ‖x‖ → N x = WithLp.toLp 2 ((0 : V), (1 : ℝ)))
    (hpre : ∀ a : V, ‖a‖ = 1 → ∀ x : V, N x = WithLp.toLp 2 (a, (0 : ℝ)) ↔ x = a)
    (a : V) (ha : ‖a‖ = 1) :
    let u := WithLp.toLp 2 (a, (0 : ℝ))
    let S := fun x : V ↦ u - inner ℝ u (N x) • N x
    ContDiff ℝ ∞ S ∧ (∀ x, inner ℝ (S x) (N x) = 0) ∧
      (∀ x, 3 ≤ ‖x‖ → S x = u) ∧ (∀ x, S x = 0 ↔ x = a ∨ x = -a) := by
  intro u S
  have hu : ‖u‖ = 1 := (WithLp.norm_toLp_fst 2 V ℝ a).trans ha
  have hc : ContDiff ℝ ∞ (fun _ : V ↦ u) := contDiff_const
  have hval (x : V) := unit_sphere_pole_section_values u (N x) hu (hunit x)
  refine ⟨hc.sub ((hc.inner ℝ hN).smul hN), fun x ↦ (hval x).2.1, ?_, ?_⟩
  · intro x hx
    apply (hval x).2.2.2
    rw [hout x hx]
    simp [u, WithLp.prod_inner_apply]
  · intro x
    have hm : WithLp.toLp 2 (-a, (0 : ℝ)) = -u := by
      change WithLp.toLp 2 (-a, (0 : ℝ)) = WithLp.toLp 2 (-a, -(0 : ℝ))
      rw [neg_zero]
    have hminus : N x = -u ↔ x = -a := by
      rw [← hm]
      exact hpre (-a) (by simpa only [norm_neg] using ha) x
    exact (hval x).2.2.1.trans (or_congr (hpre a ha x) hminus)

end CriticalEmbedding.Stress

noncomputable section

open Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

/-- Project an equatorial axis onto the tangent hyperplanes of one smooth spherical
bubble. The two zeros have derivatives isometric onto the same hyperplane. -/
theorem exists_smooth_spherical_bubble_pole_section (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ N : V → WithLp 2 (V × ℝ), ContDiff ℝ ∞ N ∧ (∀ x, ‖N x‖ = 1) ∧
      (∀ x, 3 ≤ ‖x‖ → N x = WithLp.toLp 2 ((0 : V), (1 : ℝ))) ∧
      ∀ a : V, ‖a‖ = 1 →
        let u := WithLp.toLp 2 (a, (0 : ℝ))
        let S := fun x : V ↦ u - inner ℝ u (N x) • N x
        ContDiff ℝ ∞ S ∧ (∀ x, inner ℝ (S x) (N x) = 0) ∧
          (∀ x, 3 ≤ ‖x‖ → S x = u) ∧ (∀ x, S x = 0 ↔ x = a ∨ x = -a) ∧
          ∃ ep em : V ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ,
            HasFDerivAt S ((ℝ ∙ u)ᗮ.subtypeL.comp
              ep.toContinuousLinearEquiv.toContinuousLinearMap) a ∧
            HasFDerivAt S ((ℝ ∙ u)ᗮ.subtypeL.comp
              em.toContinuousLinearEquiv.toContinuousLinearMap) (-a) := by
  obtain ⟨N, hN, hunit, hout, hreg⟩ := exists_smooth_spherical_bubble V
  refine ⟨N, hN, hunit, hout, ?_⟩
  intro a ha u S
  obtain ⟨hs, horth, hconst, hzeros⟩ := sphericalBubblePoleSection_values N hN hunit hout
    (fun b hb ↦ (hreg b hb).1) a ha
  have hma : ‖-a‖ = 1 := (norm_neg a).trans ha
  obtain ⟨hpre, ea, hea, _⟩ := hreg a ha
  obtain ⟨hpre', ea', hea', _⟩ := hreg (-a) hma
  let um := WithLp.toLp 2 (-a, (0 : ℝ))
  let T := (ℝ ∙ u)ᗮ
  let Tm := (ℝ ∙ um)ᗮ
  have hu : ‖u‖ = 1 := (WithLp.norm_toLp_fst 2 V ℝ a).trans ha
  have hum : um = -u := by
    change WithLp.toLp 2 (-a, (0 : ℝ)) = WithLp.toLp 2 (-a, -(0 : ℝ))
    rw [neg_zero]
  have hT : Tm = T := by
    ext w
    change w ∈ (ℝ ∙ um)ᗮ ↔ w ∈ (ℝ ∙ u)ᗮ
    simp only [Submodule.mem_orthogonal_singleton_iff_inner_right, hum, inner_neg_left,
      neg_eq_zero]
  let ep : V ≃ₗᵢ[ℝ] T := ea.trans (LinearIsometryEquiv.neg ℝ)
  let em : V ≃ₗᵢ[ℝ] T := ea'.trans (LinearIsometryEquiv.ofEq Tm T hT)
  let Dp := T.subtypeL.comp ea.toContinuousLinearEquiv.toContinuousLinearMap
  let Dm := Tm.subtypeL.comp ea'.toContinuousLinearEquiv.toContinuousLinearMap
  have hpole : N a = (1 : ℝ) • u := by
    rw [one_smul]
    exact (hpre a).2 rfl
  have hpole' : N (-a) = (-1 : ℝ) • u := by
    rw [neg_one_smul]
    exact ((hpre' (-a)).2 rfl).trans hum
  have hpos : HasFDerivAt S (-Dp) a := by
    simpa only [neg_smul, one_smul] using
      hasFDerivAt_unit_pole_projection hea (Eventually.of_forall hunit) hu hpole (Or.inl rfl)
  have hneg : HasFDerivAt S Dm (-a) := by
    simpa only [neg_neg, one_smul] using
      hasFDerivAt_unit_pole_projection hea' (Eventually.of_forall hunit) hu hpole' (Or.inr rfl)
  have hep : T.subtypeL.comp ep.toContinuousLinearEquiv.toContinuousLinearMap = -Dp := by
    apply ContinuousLinearMap.ext
    intro h
    rfl
  have hem : T.subtypeL.comp em.toContinuousLinearEquiv.toContinuousLinearMap = Dm := by
    apply ContinuousLinearMap.ext
    intro h
    exact LinearIsometryEquiv.coe_ofEq_apply hT (ea' h)
  refine ⟨hs, horth, hconst, hzeros, ep, em, ?_, ?_⟩
  · rw [hep]
    exact hpos
  · rw [hem]
    exact hneg

end CriticalEmbedding.Stress


noncomputable section

open scoped ContDiff

namespace CriticalEmbedding.Stress

variable {X S₀ Amb Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀]
  [NormedAddCommGroup Amb] [InnerProductSpace ℝ Amb]

private def stabilizedNormalChartMap (e : X ≃ₗᵢ[ℝ] S₀) (J : Y → S₀ →L[ℝ] Amb) (y : Y) :
    WithLp 2 (X × ℝ) →L[ℝ] WithLp 2 (Amb × ℝ) :=
  let A := (J y).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := A.prodMap (ContinuousLinearMap.id ℝ ℝ)
  (WithLp.prodContinuousLinearEquiv 2 ℝ Amb ℝ).symm.toContinuousLinearMap.comp
    (B.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).toContinuousLinearMap)

private theorem stabilizedNormalChartMap_apply (e : X ≃ₗᵢ[ℝ] S₀) (J : Y → S₀ →L[ℝ] Amb)
    (y : Y) (w : WithLp 2 (X × ℝ)) :
    stabilizedNormalChartMap e J y w = WithLp.toLp 2 (J y (e w.fst), w.snd) := rfl

private theorem stabilizedNormalChartMap_north (e : X ≃ₗᵢ[ℝ] S₀) (J : Y → S₀ →L[ℝ] Amb)
    (y : Y) : stabilizedNormalChartMap e J y (WithLp.toLp 2 ((0 : X), (1 : ℝ))) =
      WithLp.toLp 2 ((0 : Amb), (1 : ℝ)) := by
  change WithLp.toLp 2 (J y (e 0), (1 : ℝ)) = _
  rw [map_zero, map_zero]

private theorem stabilizedNormalChartMap_horizontal (e : X ≃ₗᵢ[ℝ] S₀)
    (J : Y → S₀ →L[ℝ] Amb) (y : Y) (v : X) :
    stabilizedNormalChartMap e J y (WithLp.toLp 2 (v, (0 : ℝ))) =
      WithLp.toLp 2 (J y (e v), (0 : ℝ)) := rfl

private theorem stabilizedNormalChartMap_spec [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃ₗᵢ[ℝ] S₀) (J : Y → S₀ →L[ℝ] Amb) {U : Set Y}
    (hJ : ContDiffOn ℝ ∞ J U) (S : Y → Submodule ℝ Amb)
    (hIso : ∀ y ∈ U, ∃ k : S₀ ≃ₗᵢ[ℝ] S y, ∀ v, J y v = (k v : Amb)) :
    ContDiffOn ℝ ∞ (stabilizedNormalChartMap e J) U ∧ ∀ y ∈ U,
      (∀ v w, inner ℝ (stabilizedNormalChartMap e J y v) (stabilizedNormalChartMap e J y w) =
        inner ℝ v w) ∧
      (∀ w, ‖stabilizedNormalChartMap e J y w‖ = ‖w‖) ∧
      Function.Injective (stabilizedNormalChartMap e J y) := by
  let A (y : Y) := (J y).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hA : ContDiffOn ℝ ∞ A U := hJ.clm_comp contDiffOn_const
  have hprod : ContDiff ℝ ∞ (ContinuousLinearMap.prodMapL ℝ X Amb ℝ ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := (X →L[ℝ] Amb) × (ℝ →L[ℝ] ℝ)) (F := (X × ℝ) →L[ℝ] (Amb × ℝ))
      (ContinuousLinearMap.prodMapL ℝ X Amb ℝ ℝ)
  have hB : ContDiffOn ℝ ∞ (fun y ↦ (A y).prodMap (ContinuousLinearMap.id ℝ ℝ)) U :=
    hprod.comp_contDiffOn (hA.prodMk (contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ)))
  constructor
  · exact contDiffOn_const.clm_comp (hB.clm_comp contDiffOn_const)
  · intro y hy
    obtain ⟨k, hk⟩ := hIso y hy
    have hi (v w : WithLp 2 (X × ℝ)) :
        inner ℝ (stabilizedNormalChartMap e J y v) (stabilizedNormalChartMap e J y w) =
          inner ℝ v w := by
      change inner ℝ (J y (e v.fst)) (J y (e w.fst)) + inner ℝ v.snd w.snd =
        inner ℝ v.fst w.fst + inner ℝ v.snd w.snd
      rw [hk, hk]
      change inner ℝ (k (e v.fst)) (k (e w.fst)) + inner ℝ v.snd w.snd = _
      rw [k.inner_map_map, e.inner_map_map]
    have hn (w : WithLp 2 (X × ℝ)) : ‖stabilizedNormalChartMap e J y w‖ = ‖w‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa only [real_inner_self_eq_norm_sq] using hi w w
    let T : WithLp 2 (X × ℝ) →ₗᵢ[ℝ] WithLp 2 (Amb × ℝ) :=
      ⟨(stabilizedNormalChartMap e J y).toLinearMap, hn⟩
    exact ⟨hi, hn, T.injective⟩

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

private theorem scaledBubbleCoordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : V) {r : ℝ} (hr : 0 < r) :
    let ℓ := r / 12
    let z := fun x : V ↦ ℓ⁻¹ • (x - x₀)
    0 < ℓ ∧ (∀ x, ‖z x‖ = ℓ⁻¹ * dist x x₀) ∧
      (∀ x, x ∉ Metric.closedBall x₀ (r / 4) → 3 ≤ ‖z x‖) ∧
      (∀ x b, z x = b ↔ x = x₀ + ℓ • b) ∧
      ∀ b : V, ‖b‖ = 1 →
        x₀ + ℓ • b ∈ Metric.ball x₀ (r / 4) ∧
        x₀ - ℓ • b ∈ Metric.ball x₀ (r / 4) ∧ x₀ + ℓ • b ≠ x₀ - ℓ • b := by
  intro ℓ z
  have hℓ : 0 < ℓ := div_pos hr (by norm_num)
  have hn (x : V) : ‖z x‖ = ℓ⁻¹ * dist x x₀ := by
    rw [show z x = ℓ⁻¹ • (x - x₀) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hℓ), dist_eq_norm]
  have hi (x b : V) : z x = b ↔ x = x₀ + ℓ • b := by
    constructor
    · intro h
      calc
        x = x₀ + (x - x₀) := by abel
        _ = x₀ + ℓ • z x :=
          congrArg (x₀ + ·) (smul_inv_smul₀ hℓ.ne' (x - x₀)).symm
        _ = x₀ + ℓ • b := by rw [h]
    · rintro rfl
      change ℓ⁻¹ • ((x₀ + ℓ • b) - x₀) = b
      rw [show x₀ + ℓ • b - x₀ = ℓ • b by abel, inv_smul_smul₀ hℓ.ne']
  refine ⟨hℓ, hn, ?_, hi, ?_⟩
  · intro x hx
    have hd : r / 4 < dist x x₀ := lt_of_not_ge (fun h ↦ hx (Metric.mem_closedBall.mpr h))
    rw [hn, le_inv_mul_iff₀ hℓ]
    dsimp only [ℓ]
    linarith
  · intro b hb
    have hinside (v : V) (hv : ‖v‖ = 1) : x₀ + ℓ • v ∈ Metric.ball x₀ (r / 4) := by
      rw [Metric.mem_ball, dist_eq_norm, show x₀ + ℓ • v - x₀ = ℓ • v by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hℓ, hv, mul_one]
      dsimp only [ℓ]
      linarith
    have he : x₀ - ℓ • b = x₀ + ℓ • (-b) := by rw [smul_neg, sub_eq_add_neg]
    refine ⟨hinside b hb, ?_, ?_⟩
    · rw [he]
      exact hinside (-b) (by simpa only [norm_neg] using hb)
    · intro hh
      have hbp : z (x₀ + ℓ • b) = b := (hi _ _).mpr rfl
      have hbm : z (x₀ - ℓ • b) = -b := (hi _ _).mpr he
      have hbn : b = -b := hbp.symm.trans ((congrArg z hh).trans hbm)
      have htw : (2 : ℝ) • b = 0 := by
        rw [two_smul]
        exact (congrArg (b + ·) hbn).trans (add_neg_cancel b)
      have hzero : b = 0 := (smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0))
        (by simpa only [smul_zero] using htw)
      simpa [hzero] using hb

end CriticalEmbedding.Stress

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace CriticalEmbedding.Stress

private theorem contDiffOn_apply_of_eq_zero_off_closed
    {X W Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {O U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (T : X → W →L[ℝ] Z) (g : X → W)
    (hT : ContDiffOn ℝ ∞ T U) (hg : ContDiffOn ℝ ∞ g U)
    (hzero : ∀ x, x ∉ K → g x = 0) :
    ContDiffOn ℝ ∞ (fun x ↦ T x (g x)) O := by
  intro x _
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : x ∈ U
  · exact (hT.clm_apply hg).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Z))).congr_of_eventuallyEq
    have hk : x ∈ Kᶜ := fun h ↦ hx (hKU h)
    filter_upwards [hK.isOpen_compl.mem_nhds hk] with y hy
    rw [hzero y hy, map_zero]

end CriticalEmbedding.Stress

noncomputable section

open Manifold GlobalEmbedding.Paper Filter Set
open scoped Classical ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

local notation "BubbleEu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "BubbleStab" n:arg => WithLp 2 (BubbleEu n × ℝ)

/-- Replace the last unit section and the flattened horizontal section on one
disk in the stabilized normal bundle of the given immersion. -/
theorem exists_local_stabilized_normal_bubble_sections {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (BubbleEu n) M] [IsManifold 𝓘(ℝ, BubbleEu n) ∞ M]
    (i : M → BubbleEu (2 * n))
    (hi : ContMDiff 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) i m))
    (a : BubbleEu n → M) (O : Set (BubbleEu n)) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu n) ∞ a O)
    (A : BubbleEu n → BubbleEu (2 * n)) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x))
    (x₀ : BubbleEu n) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) :
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x)
    ∃ U : Set (BubbleEu n), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ (J : BubbleEu n → ν x₀ →L[ℝ] BubbleEu (2 * n))
        (Q : BubbleEu n → BubbleEu (2 * n) →L[ℝ] ν x₀),
        ContDiffOn ℝ ∞ J U ∧ ContDiffOn ℝ ∞ Q U ∧
        (∀ x ∈ U, ∃ k : ν x₀ ≃ₗᵢ[ℝ] ν x,
          (∀ v, J x v = (k v : BubbleEu (2 * n))) ∧ ∀ w : ν x, Q x w = k.symm w) ∧
        ∃ (r : ℝ) (χ : ContDiffBump x₀) (e : BubbleEu n ≃ₗᵢ[ℝ] ν x₀)
          (N : BubbleEu n → BubbleStab n),
          let q := fun x ↦ Q x (A x)
          let c := ‖q x₀‖⁻¹ • q x₀
          let α := e.symm c
          let d := r / 12
          let z := fun x ↦ d⁻¹ • (x - x₀)
          let north := WithLp.toLp 2 ((0 : BubbleEu n), (1 : ℝ))
          let last := WithLp.toLp 2 ((0 : BubbleEu (2 * n)), (1 : ℝ))
          let u := WithLp.toLp 2 (α, (0 : ℝ))
          let P := fun w ↦ u - inner ℝ u (N w) • N w
          let T := fun x (w : BubbleStab n) ↦ WithLp.toLp 2 (J x (e w.fst), w.snd)
          let F₁ := fun x ↦ @ite (BubbleEu (2 * n)) (x ∈ U) (Classical.propDecidable _)
            (J x (q x + (1 * χ x) • (c - q x))) (A x)
          let N' := fun x ↦ last + T x (N (z x) - north)
          let S' := fun x ↦ WithLp.toLp 2 (F₁ x, (0 : ℝ)) + T x (P (z x) - u)
          0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧ Metric.closedBall x₀ r ⊆ U ∧
          (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧ ‖α‖ = 1 ∧
          ContDiff ℝ ∞ N ∧ (∀ w, ‖N w‖ = 1) ∧ (∀ w, 3 ≤ ‖w‖ → N w = north) ∧
          (∀ b : BubbleEu n, ‖b‖ = 1 →
            (∀ w, N w = WithLp.toLp 2 (b, (0 : ℝ)) ↔ w = b) ∧
            ∃ k : BubbleEu n ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
              HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
                k.toContinuousLinearEquiv.toContinuousLinearMap) b ∧
              ∀ h, (k h : BubbleStab n) =
                WithLp.toLp 2 (h - inner ℝ b h • b, inner ℝ b h)) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), F₁ x = J x c) ∧
          ContDiffOn ℝ ∞ N' O ∧ ContDiffOn ℝ ∞ S' O ∧ (∀ x, ‖N' x‖ = 1) ∧
          (∀ x ∈ O, (N' x).fst ∈ ν x ∧ (S' x).fst ∈ ν x) ∧
          (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), N' x = T x (N (z x)) ∧ S' x = T x (P (z x))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ (r / 4) →
            N' x = last ∧ S' x = WithLp.toLp 2 (F₁ x, (0 : ℝ))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ r →
            N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          (x₀ + d • α ∈ Metric.ball x₀ (r / 4) ∧ x₀ - d • α ∈ Metric.ball x₀ (r / 4) ∧
            x₀ + d • α ≠ x₀ - d • α) ∧
          (∀ x, S' x = 0 ↔ A x = 0 ∨ x = x₀ + d • α ∨ x = x₀ - d • α) ∧
          ∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ)) := by
  intro ν
  obtain ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, hr, hIn, hOut, hKU, hknz,
    hF, hFn, _, hFout, hFlat, _, hFzero, _⟩ :=
    exists_local_unit_normal_section_homotopy (I := 𝓘(ℝ, BubbleEu n)) i hi hinj
      a O hO ha A hA hn x₀ hx₀ h₀
  have hdim : Module.finrank ℝ (ν x₀) = n := by
    have h := immersion_normal_rank (I := 𝓘(ℝ, BubbleEu n)) i (a x₀) (hinj (a x₀))
    rw [finrank_euclideanSpace_fin] at h
    change Module.finrank ℝ (ν x₀) = 2 * n - n at h
    omega
  obtain ⟨e⟩ : Nonempty (BubbleEu n ≃ₗᵢ[ℝ] ν x₀) :=
    ⟨((stdOrthonormalBasis ℝ (ν x₀)).reindex (finCongr hdim)).repr.symm⟩
  obtain ⟨N, hN, hunit, houtN, hreg⟩ := exists_smooth_spherical_bubble (BubbleEu n)
  refine ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, ?_⟩
  intro q c α d z north last u P T F₁ N' S'
  have hFlat' (x : BubbleEu n) (hx : x ∈ Metric.closedBall x₀ (r / 2)) :
      F₁ x = J x c ∧ ‖F₁ x‖ = 1 := hFlat x hx
  have hc : ‖c‖ = 1 := by
    obtain ⟨k, hk, _⟩ := hIso x₀ hxU
    obtain ⟨heq, hnrm⟩ := hFlat' x₀ (Metric.mem_closedBall_self (half_pos hr).le)
    calc
      ‖c‖ = ‖k c‖ := (k.norm_map c).symm
      _ = ‖J x₀ c‖ := (congrArg norm (hk c)).symm
      _ = ‖F₁ x₀‖ := (congrArg norm heq).symm
      _ = 1 := hnrm
  have hα : ‖α‖ = 1 := (e.symm.norm_map c).trans hc
  have heα : e α = c := e.apply_symm_apply c
  obtain ⟨hP, hPorth, houtP, hPzero⟩ := sphericalBubblePoleSection_values
    N hN hunit houtN (fun v hv ↦ (hreg v hv).1) α hα
  obtain ⟨_, _, hfar, hcoord, hpoints⟩ := scaledBubbleCoordinates x₀ hr
  obtain ⟨hp, hm, hdistinct⟩ := hpoints α hα
  let K := Metric.closedBall x₀ (r / 4)
  let «D» := Metric.closedBall x₀ (r / 2)
  have hKD : K ⊆ «D» := Metric.closedBall_subset_closedBall (by linarith)
  have hDR : «D» ⊆ Metric.closedBall x₀ r :=
    Metric.closedBall_subset_closedBall (half_le_self hr.le)
  have hDU : «D» ⊆ U := hDR.trans hKU
  let Tlin := stabilizedNormalChartMap e J
  obtain ⟨hT, hTv⟩ := stabilizedNormalChartMap_spec e J hJ ν (by
    intro x hx
    obtain ⟨k, hk, _⟩ := hIso x hx
    exact ⟨k, hk⟩)
  have hlast (x : BubbleEu n) : Tlin x north = last := stabilizedNormalChartMap_north e J x
  have hu (x : BubbleEu n) : Tlin x u = WithLp.toLp 2 (J x c, (0 : ℝ)) := by
    exact (stabilizedNormalChartMap_horizontal e J x α).trans
      (congrArg (fun v ↦ WithLp.toLp 2 (J x v, (0 : ℝ))) heα)
  have hNZ (x : BubbleEu n) (hx : x ∉ K) : N (z x) - north = 0 :=
    sub_eq_zero.mpr (houtN _ (hfar x hx))
  have hPZ (x : BubbleEu n) (hx : x ∉ K) : P (z x) - u = 0 :=
    sub_eq_zero.mpr (houtP _ (hfar x hx))
  have houter (x : BubbleEu n) (hx : x ∉ K) :
      N' x = last ∧ S' x = WithLp.toLp 2 (F₁ x, (0 : ℝ)) := by
    change last + Tlin x (N (z x) - north) = last ∧
      WithLp.toLp 2 (F₁ x, (0 : ℝ)) + Tlin x (P (z x) - u) = _
    simp only [hNZ x hx, hPZ x hx, map_zero, add_zero, and_self]
  have hinside (x : BubbleEu n) (hx : x ∈ «D») :
      N' x = Tlin x (N (z x)) ∧ S' x = Tlin x (P (z x)) := by
    change last + Tlin x (N (z x) - north) = _ ∧
      WithLp.toLp 2 (F₁ x, (0 : ℝ)) + Tlin x (P (z x) - u) = _
    rw [map_sub, map_sub, hlast x, (hFlat' x hx).1, hu x]
    constructor <;> abel
  have hF₁ : ContDiffOn ℝ ∞ F₁ O :=
    hF.comp (f := fun x : BubbleEu n ↦ ((1 : ℝ), x))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨Set.mem_univ _, hx⟩)
  have hz : ContDiff ℝ ∞ z := by
    change ContDiff ℝ ∞ (fun x : BubbleEu n ↦ d⁻¹ • (x - x₀))
    have hscalar : ContDiff ℝ ∞ (fun _ : BubbleEu n ↦ d⁻¹) := contDiff_const
    have htranslate : ContDiff ℝ ∞ (fun x : BubbleEu n ↦ x - x₀) :=
      contDiff_id.sub (contDiff_const (c := x₀))
    exact hscalar.smul htranslate
  have hzN : ContDiff ℝ ∞ (fun x ↦ N (z x) - north) := (hN.comp hz).sub contDiff_const
  have hzP : ContDiff ℝ ∞ (fun x ↦ P (z x) - u) := (hP.comp hz).sub contDiff_const
  have hN' : ContDiffOn ℝ ∞ N' O := contDiffOn_const.add
    (contDiffOn_apply_of_eq_zero_off_closed hU Metric.isClosed_closedBall (hKD.trans hDU)
      Tlin _ hT hzN.contDiffOn hNZ)
  have hhor : ContDiffOn ℝ ∞ (fun x ↦ WithLp.toLp 2 (F₁ x, (0 : ℝ))) O :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (BubbleEu (2 * n)) ℝ).symm.contDiff.comp_contDiffOn
      (hF₁.prodMk contDiffOn_const)
  have hS' : ContDiffOn ℝ ∞ S' O := hhor.add
    (contDiffOn_apply_of_eq_zero_off_closed hU Metric.isClosed_closedBall (hKD.trans hDU)
      Tlin _ hT hzP.contDiffOn hPZ)
  have hF₁out (x : BubbleEu n) (hx : x ∉ Metric.closedBall x₀ r) : F₁ x = A x :=
    hFout 1 x hx
  have hfarPair (x : BubbleEu n) (hx : x ∉ Metric.closedBall x₀ r) :
      N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ)) := by
    obtain ⟨hNₓ, hSₓ⟩ := houter x (fun h ↦ hx (hDR (hKD h)))
    exact ⟨hNₓ, hSₓ.trans (congrArg (fun b ↦ WithLp.toLp 2 (b, (0 : ℝ))) (hF₁out x hx))⟩
  have hnormLast : ‖last‖ = 1 := by
    change ‖WithLp.toLp 2 ((0 : BubbleEu (2 * n)), (1 : ℝ))‖ = 1
    rw [WithLp.norm_toLp_snd, norm_one]
  have hmem (x : BubbleEu n) (hx : x ∈ U) (w : BubbleStab n) : (Tlin x w).fst ∈ ν x := by
    obtain ⟨k, hk, _⟩ := hIso x hx
    change J x (e w.fst) ∈ ν x
    rw [hk]
    exact (k (e w.fst)).property
  have hhorZero (b : BubbleEu (2 * n)) : WithLp.toLp 2 (b, (0 : ℝ)) = 0 ↔ b = 0 := by
    constructor
    · intro h
      exact congrArg (fun w : BubbleStab (2 * n) ↦ w.fst) h
    · rintro rfl
      rfl
  refine ⟨hr, hIn, hOut, hKU, hknz, hα, hN, hunit, houtN, hreg,
    fun x hx ↦ (hFlat' x hx).1, hN', hS', ?_, ?_, ?_, hinside, houter, hfarPair,
    ⟨hp, hm, hdistinct⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · rw [(hinside x (hKD hx)).1]
      exact ((hTv x (hDU (hKD hx))).2.1 _).trans (hunit (z x))
    · rw [(houter x hx).1]
      exact hnormLast
  · intro x hxO
    by_cases hx : x ∈ K
    · rw [(hinside x (hKD hx)).1, (hinside x (hKD hx)).2]
      exact ⟨hmem x (hDU (hKD hx)) _, hmem x (hDU (hKD hx)) _⟩
    · rw [(houter x hx).1, (houter x hx).2]
      exact ⟨(ν x).zero_mem, hFn 1 x hxO⟩
  · intro x
    by_cases hx : x ∈ K
    · rw [(hinside x (hKD hx)).1, (hinside x (hKD hx)).2,
        (hTv x (hDU (hKD hx))).1]
      exact hPorth (z x)
    · rw [(houter x hx).1, (houter x hx).2]
      change inner ℝ (F₁ x) 0 + inner ℝ (0 : ℝ) 1 = 0
      rw [inner_zero_right, inner_zero_left, zero_add]
  · intro x
    by_cases hx : x ∈ K
    · have ht := hTv x (hDU (hKD hx))
      have hminus : z x = -α ↔ x = x₀ - d • α := by
        have h : z x = -α ↔ x = x₀ + d • (-α) := hcoord x (-α)
        rw [smul_neg, ← sub_eq_add_neg] at h
        exact h
      calc
        S' x = 0 ↔ Tlin x (P (z x)) = 0 := by rw [(hinside x (hKD hx)).2]
        _ ↔ P (z x) = 0 := by
          constructor
          · intro h
            exact ht.2.2 (h.trans (map_zero (Tlin x)).symm)
          · intro h
            rw [h, map_zero]
        _ ↔ z x = α ∨ z x = -α := hPzero _
        _ ↔ x = x₀ + d • α ∨ x = x₀ - d • α := or_congr (hcoord x α) hminus
        _ ↔ A x = 0 ∨ x = x₀ + d • α ∨ x = x₀ - d • α := by
          simp only [hknz x (hDR (hKD hx)), false_or]
    · have hxP : x ≠ x₀ + d • α := by
        rintro rfl
        exact hx (Metric.ball_subset_closedBall hp)
      have hxM : x ≠ x₀ - d • α := by
        rintro rfl
        exact hx (Metric.ball_subset_closedBall hm)
      have hF₁zero : F₁ x = 0 ↔ A x = 0 := hFzero 1 ⟨zero_le_one, le_rfl⟩ x
      rw [(houter x hx).2, hhorZero, hF₁zero]
      simp only [hxP, hxM, or_false]
  · intro y hy
    have hyK : y ∉ Metric.closedBall x₀ r := fun h ↦ hknz y h hy
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyK] with x hx
    exact hfarPair x hx

end CriticalEmbedding.Stress


namespace CriticalEmbedding.Stress

private theorem signed_scaled_bubble_pole_formula {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (α h : X) (d σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    (-σ) • WithLp.toLp 2
      (d⁻¹ • h - inner ℝ (σ • α) (d⁻¹ • h) • (σ • α), inner ℝ (σ • α) (d⁻¹ • h)) =
      WithLp.toLp 2 ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h) := by
  have hi : inner ℝ (σ • α) (d⁻¹ • h) = σ * (d⁻¹ * inner ℝ α h) := by
    rw [real_inner_smul_left, real_inner_smul_right]
  apply (WithLp.equiv 2 (X × ℝ)).injective
  apply Prod.ext
  · change (-σ) • (d⁻¹ • h - inner ℝ (σ • α) (d⁻¹ • h) • (σ • α)) =
      (-σ * d⁻¹) • (h - inner ℝ α h • α)
    simp only [hi, smul_sub, smul_smul]
    apply congrArg (fun k : ℝ ↦ (-σ * d⁻¹) • h - k • α)
    rcases hσ with rfl | rfl <;> ring
  · change (-σ) * inner ℝ (σ • α) (d⁻¹ • h) = -d⁻¹ * inner ℝ α h
    rw [hi]
    rcases hσ with rfl | rfl <;> ring

end CriticalEmbedding.Stress

noncomputable section

open Filter
open scoped Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

local notation "PoleJetEu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "PoleJetStab" n:arg => WithLp 2 (PoleJetEu n × ℝ)

/-- The derivative at either new zero of the selected stabilized section,
in the original moving horizontal coordinates and disk scale. -/
theorem hasFDerivAt_stabilized_normal_bubble_section_at_pole {n : ℕ}
    (N : PoleJetEu n → PoleJetStab n) (S' : PoleJetEu n → PoleJetStab (2 * n))
    (L : PoleJetEu n → PoleJetEu n →L[ℝ] PoleJetEu (2 * n))
    (x₀ α : PoleJetEu n) (d σ : ℝ) (hd : 0 < d) (hα : ‖α‖ = 1)
    (hσ : σ = 1 ∨ σ = -1) (hunit : ∀ w, ‖N w‖ = 1) :
    let b := σ • α
    let p := x₀ + d • b
    let z := fun x ↦ d⁻¹ • (x - x₀)
    let u := WithLp.toLp 2 (α, (0 : ℝ))
    let P := fun w ↦ u - inner ℝ u (N w) • N w
    let T := fun x (w : PoleJetStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
    N b = WithLp.toLp 2 (b, (0 : ℝ)) →
    (∃ k : PoleJetEu n ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
      HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
        k.toContinuousLinearEquiv.toContinuousLinearMap) b ∧
      ∀ h, (k h : PoleJetStab n) = WithLp.toLp 2 (h - inner ℝ b h • b, inner ℝ b h)) →
    DifferentiableAt ℝ L p → (∀ v, ‖L p v‖ = ‖v‖) →
    S' =ᶠ[𝓝 p] (fun x ↦ T x (P (z x))) →
    HasFDerivAt S' (fderiv ℝ S' p) p ∧
      (∀ h, fderiv ℝ S' p h = T p (WithLp.toLp 2
        ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) ∧
        ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧ Function.Injective (fderiv ℝ S' p) := by
  intro b p z u P T hpole hreg hL hLnorm hgerm
  obtain ⟨k, hDN, hk⟩ := hreg
  let DN := (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
    k.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ‖u‖ = 1 := (WithLp.norm_toLp_fst 2 (PoleJetEu n) ℝ α).trans hα
  have hpole' : N b = σ • u := by
    rw [hpole]
    change WithLp.toLp 2 (σ • α, (0 : ℝ)) = WithLp.toLp 2 (σ • α, σ • (0 : ℝ))
    rw [smul_zero]
  have hPzero : P b = 0 := by
    apply (unit_sphere_pole_section_values u (N b) hu (hunit b)).2.2.1.mpr
    rcases hσ with hs | hs
    · exact Or.inl (by simpa only [hs, one_smul] using hpole')
    · exact Or.inr (by simpa only [hs, neg_one_smul] using hpole')
  have hP : HasFDerivAt P ((-σ) • DN) b :=
    hasFDerivAt_unit_pole_projection hDN (Eventually.of_forall hunit) hu hpole' hσ
  have hzp : z p = b := by
    change d⁻¹ • ((x₀ + d • b) - x₀) = b
    rw [show x₀ + d • b - x₀ = d • b by abel, inv_smul_smul₀ hd.ne']
  let dz : PoleJetEu n →L[ℝ] PoleJetEu n := d⁻¹ • ContinuousLinearMap.id ℝ (PoleJetEu n)
  have hz : HasFDerivAt z dz p :=
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := p) x₀).const_smul d⁻¹
  let «D» := ((-σ) • DN).comp dz
  have hPz : HasFDerivAt (fun x ↦ P (z x)) «D» p := by
    have hb : HasFDerivAt P ((-σ) • DN) (z p) := by rw [hzp]; exact hP
    exact hb.comp p hz
  let «ι» := LinearIsometryEquiv.refl ℝ (PoleJetEu n)
  let Tlin := stabilizedNormalChartMap «ι» L
  have hT : DifferentiableAt ℝ Tlin p := by
    let C := fun x ↦ (L x).comp «ι».toContinuousLinearEquiv.toContinuousLinearMap
    have hC : DifferentiableAt ℝ C p :=
      hL.clm_comp (differentiableAt_const «ι».toContinuousLinearEquiv.toContinuousLinearMap)
    let v := ContinuousLinearMap.prodMapL ℝ (PoleJetEu n) (PoleJetEu (2 * n)) ℝ ℝ
    have hcv : DifferentiableAt ℝ v (C p, ContinuousLinearMap.id ℝ ℝ) := v.differentiableAt
    have hB : DifferentiableAt ℝ (fun y ↦ (C y).prodMap (ContinuousLinearMap.id ℝ ℝ)) p :=
      hcv.comp (f := fun y ↦ (C y, ContinuousLinearMap.id ℝ ℝ)) p
        (hC.prodMk (differentiableAt_const (ContinuousLinearMap.id ℝ ℝ)))
    let pack := (WithLp.prodContinuousLinearEquiv 2 ℝ (PoleJetEu (2 * n)) ℝ).symm.toContinuousLinearMap
    let unpack := (WithLp.prodContinuousLinearEquiv 2 ℝ (PoleJetEu n) ℝ).toContinuousLinearMap
    exact (differentiableAt_const (𝕜 := ℝ) (x := p) pack).clm_comp
      (hB.clm_comp (differentiableAt_const (𝕜 := ℝ) (x := p) unpack))
  have hTotal : HasFDerivAt S' ((Tlin p).comp «D») p := by
    have he := hT.hasFDerivAt.clm_apply hPz
    have hval : P (z p) = 0 := by rw [hzp]; exact hPzero
    change HasFDerivAt (fun x ↦ Tlin x (P (z x)))
      ((Tlin p).comp «D» + (fderiv ℝ Tlin p).flip (P (z p))) p at he
    rw [hval, map_zero, add_zero] at he
    exact he.congr_of_eventuallyEq hgerm
  have hraw (h : PoleJetEu n) : fderiv ℝ S' p h =
      Tlin p ((-σ) • (k (d⁻¹ • h) : PoleJetStab n)) := by
    rw [hTotal.fderiv]
    rfl
  have hTnorm (w : PoleJetStab n) : ‖Tlin p w‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖L p w.fst‖ ^ 2 + ‖w.snd‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2
    rw [hLnorm]
  have hsign : ‖-σ‖ = 1 := by rcases hσ with hs | hs <;> rw [hs] <;> norm_num
  have hnorm (h : PoleJetEu n) : ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖ := by
    rw [hraw, hTnorm, norm_smul, hsign, one_mul]
    change ‖k (d⁻¹ • h)‖ = _
    rw [k.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  refine ⟨hTotal.differentiableAt.hasFDerivAt, fun h ↦ ⟨?_, hnorm h⟩, ?_⟩
  · calc
      fderiv ℝ S' p h = Tlin p ((-σ) • (k (d⁻¹ • h) : PoleJetStab n)) := hraw h
      _ = Tlin p (WithLp.toLp 2
          ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) := by
        apply congrArg (Tlin p)
        rw [hk (d⁻¹ • h)]
        exact signed_scaled_bubble_pole_formula α h d σ hσ
      _ = _ := rfl
  · intro v w hvw
    have hzero : fderiv ℝ S' p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hh := (hnorm (v - w)).symm
    rw [hzero, norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (inv_pos.mpr hd).ne'))

end CriticalEmbedding.Stress

noncomputable section

open Manifold GlobalEmbedding.Paper Filter Set
open scoped Classical ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

local notation "BubbleEu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "BubbleStab" n:arg => WithLp 2 (BubbleEu n × ℝ)

/-- Construct the two stabilized normal sections and compute the derivative of
the same horizontal section at each of its two new zeros. -/
theorem exists_local_stabilized_normal_bubble_sections_with_pole_derivatives {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (BubbleEu n) M] [IsManifold 𝓘(ℝ, BubbleEu n) ∞ M]
    (i : M → BubbleEu (2 * n))
    (hi : ContMDiff 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) i m))
    (a : BubbleEu n → M) (O : Set (BubbleEu n)) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu n) ∞ a O)
    (A : BubbleEu n → BubbleEu (2 * n)) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x))
    (x₀ : BubbleEu n) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) :
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x)
    ∃ U : Set (BubbleEu n), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ (J : BubbleEu n → ν x₀ →L[ℝ] BubbleEu (2 * n))
        (Q : BubbleEu n → BubbleEu (2 * n) →L[ℝ] ν x₀),
        ContDiffOn ℝ ∞ J U ∧ ContDiffOn ℝ ∞ Q U ∧
        (∀ x ∈ U, ∃ k : ν x₀ ≃ₗᵢ[ℝ] ν x,
          (∀ v, J x v = (k v : BubbleEu (2 * n))) ∧ ∀ w : ν x, Q x w = k.symm w) ∧
        ∃ (r : ℝ) (χ : ContDiffBump x₀) (e : BubbleEu n ≃ₗᵢ[ℝ] ν x₀)
          (N : BubbleEu n → BubbleStab n),
          let q := fun x ↦ Q x (A x)
          let c := ‖q x₀‖⁻¹ • q x₀
          let α := e.symm c
          let d := r / 12
          let z := fun x ↦ d⁻¹ • (x - x₀)
          let north := WithLp.toLp 2 ((0 : BubbleEu n), (1 : ℝ))
          let last := WithLp.toLp 2 ((0 : BubbleEu (2 * n)), (1 : ℝ))
          let u := WithLp.toLp 2 (α, (0 : ℝ))
          let P := fun w ↦ u - inner ℝ u (N w) • N w
          let T := fun x (w : BubbleStab n) ↦ WithLp.toLp 2 (J x (e w.fst), w.snd)
          let F₁ := fun x ↦ @ite (BubbleEu (2 * n)) (x ∈ U) (Classical.propDecidable _)
            (J x (q x + (1 * χ x) • (c - q x))) (A x)
          let N' := fun x ↦ last + T x (N (z x) - north)
          let S' := fun x ↦ WithLp.toLp 2 (F₁ x, (0 : ℝ)) + T x (P (z x) - u)
          0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧ Metric.closedBall x₀ r ⊆ U ∧
          (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧ ‖α‖ = 1 ∧
          ContDiff ℝ ∞ N ∧ (∀ w, ‖N w‖ = 1) ∧ (∀ w, 3 ≤ ‖w‖ → N w = north) ∧
          (∀ b : BubbleEu n, ‖b‖ = 1 →
            (∀ w, N w = WithLp.toLp 2 (b, (0 : ℝ)) ↔ w = b) ∧
            ∃ k : BubbleEu n ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
              HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
                k.toContinuousLinearEquiv.toContinuousLinearMap) b ∧
              ∀ h, (k h : BubbleStab n) =
                WithLp.toLp 2 (h - inner ℝ b h • b, inner ℝ b h)) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), F₁ x = J x c) ∧
          ContDiffOn ℝ ∞ N' O ∧ ContDiffOn ℝ ∞ S' O ∧ (∀ x, ‖N' x‖ = 1) ∧
          (∀ x ∈ O, (N' x).fst ∈ ν x ∧ (S' x).fst ∈ ν x) ∧
          (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), N' x = T x (N (z x)) ∧ S' x = T x (P (z x))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ (r / 4) →
            N' x = last ∧ S' x = WithLp.toLp 2 (F₁ x, (0 : ℝ))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ r →
            N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          (x₀ + d • α ∈ Metric.ball x₀ (r / 4) ∧ x₀ - d • α ∈ Metric.ball x₀ (r / 4) ∧
            x₀ + d • α ≠ x₀ - d • α) ∧
          (∀ x, S' x = 0 ↔ A x = 0 ∨ x = x₀ + d • α ∨ x = x₀ - d • α) ∧
          (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
            let p := x₀ + d • (σ • α)
            HasFDerivAt S' (fderiv ℝ S' p) p ∧
              (∀ h, fderiv ℝ S' p h = T p (WithLp.toLp 2
                ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) ∧
                ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧ Function.Injective (fderiv ℝ S' p) := by
  intro ν
  obtain ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, hfields⟩ :=
    exists_local_stabilized_normal_bubble_sections i hi hinj a O hO ha A hA hn x₀ hx₀ h₀
  refine ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, ?_⟩
  intro q c α d z north last u P T F₁ N' S'
  obtain ⟨hr, hIn, hOut, hRU, hknz, hα, hN, hunit, hnorth, hreg, hflat, hN', hS',
    hnorm, hmem, hinner, hdisk, hcollar, houtside, hpoints, hzeros, hfixed⟩ := hfields
  refine ⟨hr, hIn, hOut, hRU, hknz, hα, hN, hunit, hnorth, hreg, hflat, hN', hS',
    hnorm, hmem, hinner, hdisk, hcollar, houtside, hpoints, hzeros, hfixed, ?_⟩
  intro σ hσ p
  have hd : 0 < d := div_pos hr (by norm_num)
  have hb : ‖σ • α‖ = 1 := by
    rcases hσ with hs | hs
    · simpa only [hs, one_smul] using hα
    · simpa only [hs, neg_one_smul, norm_neg] using hα
  have hp : p ∈ Metric.ball x₀ (r / 4) := by
    change x₀ + d • (σ • α) ∈ Metric.ball x₀ (r / 4)
    rcases hσ with hs | hs
    · simpa only [hs, one_smul] using hpoints.1
    · have hminus : x₀ - d • α ∈ Metric.ball x₀ (r / 4) := hpoints.2.1
      simpa only [hs, neg_one_smul, smul_neg, sub_eq_add_neg] using hminus
  have hp₂ : p ∈ Metric.ball x₀ (r / 2) :=
    Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hp
  have hpU : p ∈ U :=
    hRU (Metric.closedBall_subset_closedBall (half_le_self hr.le) (Metric.ball_subset_closedBall hp₂))
  let L := fun x ↦ (J x).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hLs : ContDiffOn ℝ ∞ L U := hJ.clm_comp contDiffOn_const
  have hL : DifferentiableAt ℝ L p := (hLs.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hLnorm (v : BubbleEu n) : ‖L p v‖ = ‖v‖ := by
    obtain ⟨k, hk, _⟩ := hIso p hpU
    change ‖J p (e v)‖ = ‖v‖
    rw [hk (e v)]
    exact (k.norm_map (e v)).trans (e.norm_map v)
  have hgerm : S' =ᶠ[𝓝 p] (fun x ↦ T x (P (z x))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp₂] with x hx
    exact (hdisk x (Metric.ball_subset_closedBall hx)).2
  obtain ⟨hpre, hk⟩ := hreg (σ • α) hb
  exact hasFDerivAt_stabilized_normal_bubble_section_at_pole N S' L x₀ α d σ hd hα hσ
    hunit ((hpre (σ • α)).mpr rfl) hk hL hLnorm hgerm

end CriticalEmbedding.Stress


namespace CriticalEmbedding.Stress

private theorem exists_bubblePole_horizontalFlip (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    ∃ H : WithLp 2 (X × ℝ) ≃ₗ[ℝ] WithLp 2 (X × ℝ),
      (∀ w, H w = WithLp.toLp 2 (-w.fst, w.snd)) ∧
      LinearMap.det H.toLinearMap = (-1 : ℝ) ^ Module.finrank ℝ X := by
  let K := WithLp.linearEquiv 2 ℝ (X × ℝ)
  let H₀ := (LinearEquiv.neg ℝ : X ≃ₗ[ℝ] X).prodCongr (LinearEquiv.refl ℝ ℝ)
  refine ⟨K.trans (H₀.trans K.symm), fun _ ↦ rfl, ?_⟩
  calc
    _ = LinearMap.det H₀.toLinearMap := LinearMap.det_conj H₀.toLinearMap K.symm
    _ = _ := by
      change LinearMap.det ((-(LinearMap.id : X →ₗ[ℝ] X)).prodMap
        (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
      rw [LinearMap.det_prodMap, ← neg_one_smul ℝ (LinearMap.id : X →ₗ[ℝ] X)]
      simp only [LinearMap.det_smul, LinearMap.det_id, mul_one]

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

/-- Complete each pole derivative by its corresponding unit normal column.
In the same model space the two blocks differ by horizontal negation. -/
theorem exists_stabilized_bubble_pole_blocks {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (α : X) (hα : ‖α‖ = 1) (d : ℝ) (hd : 0 < d) :
    let W := WithLp 2 (X × ℝ)
    let P := fun h : X ↦ h - inner ℝ α h • α
    ∃ Cpos Cneg : W ≃ₗ[ℝ] W,
      (∀ (h : X) (t : ℝ), Cpos (WithLp.toLp 2 (h, t)) =
        WithLp.toLp 2 ((-d⁻¹) • P h + t • α, -d⁻¹ * inner ℝ α h)) ∧
      (∀ (h : X) (t : ℝ), Cneg (WithLp.toLp 2 (h, t)) =
        WithLp.toLp 2 (d⁻¹ • P h - t • α, -d⁻¹ * inner ℝ α h)) ∧
      (∀ w : W, Cneg w = WithLp.toLp 2 (-(Cpos w).fst, (Cpos w).snd)) ∧
      (∀ (y : X) (s : ℝ), Cpos.symm (WithLp.toLp 2 (y, s)) =
        WithLp.toLp 2 ((-d) • P y - (d * s) • α, inner ℝ α y)) ∧
      LinearMap.det Cneg.toLinearMap =
        (-1 : ℝ) ^ Module.finrank ℝ X * LinearMap.det Cpos.toLinearMap := by
  intro W P
  let l : X →ₗ[ℝ] ℝ := (innerSL ℝ α).toLinearMap
  let proj : X →ₗ[ℝ] X := LinearMap.id - l.smulRight α
  let C : X × ℝ →ₗ[ℝ] X × ℝ :=
    (((-d⁻¹) • proj).coprod (LinearMap.toSpanSingleton ℝ X α)).prod
      (((-d⁻¹) • l).comp (LinearMap.fst ℝ X ℝ))
  have hC (h : X) (t : ℝ) : C (h, t) =
      ((-d⁻¹) • P h + t • α, -d⁻¹ * inner ℝ α h) := rfl
  have haa : inner ℝ α α = 1 := by rw [real_inner_self_eq_norm_sq, hα, one_pow]
  have hperp (y : X) : inner ℝ α (P y) = 0 := by
    change inner ℝ α (y - inner ℝ α y • α) = 0
    rw [inner_sub_right, real_inner_smul_right, haa, mul_one, sub_self]
  have hinverse (y : X) (s : ℝ) :
      C ((-d) • P y - (d * s) • α, inner ℝ α y) = (y, s) := by
    let v := (-d) • P y - (d * s) • α
    have hv : inner ℝ α v = -(d * s) := by
      change inner ℝ α ((-d) • P y - (d * s) • α) = _
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hperp y, haa,
        mul_zero, mul_one, zero_sub]
    have hPv : P v = (-d) • P y := by
      change v - inner ℝ α v • α = _
      rw [hv, neg_smul]
      change (-d) • P y - (d * s) • α - -((d * s) • α) = _
      abel
    have hscalar : (-d⁻¹) * (-(d * s)) = s := by
      rw [neg_mul_neg, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
    change C (v, inner ℝ α y) = (y, s)
    rw [hC, hPv, hv, smul_smul, neg_mul_neg, inv_mul_cancel₀ hd.ne', one_smul, hscalar]
    exact Prod.ext (sub_add_cancel y (inner ℝ α y • α)) rfl
  have hsurj : Function.Surjective C := by
    rintro ⟨y, s⟩
    exact ⟨((-d) • P y - (d * s) • α, inner ℝ α y), hinverse y s⟩
  let E := WithLp.linearEquiv 2 ℝ (X × ℝ)
  let C₀ : (X × ℝ) ≃ₗ[ℝ] X × ℝ :=
    LinearEquiv.ofBijective C ⟨(LinearMap.injective_iff_surjective (f := C)).mpr hsurj, hsurj⟩
  let Cpos : W ≃ₗ[ℝ] W := (E.trans C₀).trans E.symm
  obtain ⟨H, hH, hdH⟩ := exists_bubblePole_horizontalFlip X
  let Cneg := Cpos.trans H
  have hpos (h : X) (t : ℝ) : Cpos (WithLp.toLp 2 (h, t)) =
      WithLp.toLp 2 ((-d⁻¹) • P h + t • α, -d⁻¹ * inner ℝ α h) := by
    change WithLp.toLp 2 (C (h, t)) = _
    rw [hC]
  refine ⟨Cpos, Cneg, hpos, ?_, fun w ↦ hH (Cpos w), ?_, ?_⟩
  · intro h t
    change H (Cpos (WithLp.toLp 2 (h, t))) = _
    rw [hH, hpos]
    apply congrArg (WithLp.toLp 2)
    apply Prod.ext
    · change -((-d⁻¹) • P h + t • α) = d⁻¹ • P h - t • α
      rw [neg_smul]
      abel
    · rfl
  · intro y s
    apply Cpos.injective
    rw [Cpos.apply_symm_apply]
    exact (congrArg (WithLp.toLp 2) (hinverse y s)).symm
  · change LinearMap.det (H.toLinearMap.comp Cpos.toLinearMap) = _
    rw [LinearMap.det_comp, hdH]

end CriticalEmbedding.Stress


noncomputable section

open Manifold GlobalEmbedding.Paper Filter Set
open scoped Classical ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

local notation "BubbleEu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "BubbleStab" n:arg => WithLp 2 (BubbleEu n × ℝ)

/-- The two model blocks transport to the actual derivative and unit normal columns
of the same pair of stabilized sections at their respective zeros. -/
theorem exists_local_stabilized_normal_bubble_sections_with_pole_blocks {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (BubbleEu n) M] [IsManifold 𝓘(ℝ, BubbleEu n) ∞ M]
    (i : M → BubbleEu (2 * n))
    (hi : ContMDiff 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) i m))
    (a : BubbleEu n → M) (O : Set (BubbleEu n)) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu n) ∞ a O)
    (A : BubbleEu n → BubbleEu (2 * n)) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x))
    (x₀ : BubbleEu n) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) :
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x)
    ∃ U : Set (BubbleEu n), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ (J : BubbleEu n → ν x₀ →L[ℝ] BubbleEu (2 * n))
        (Q : BubbleEu n → BubbleEu (2 * n) →L[ℝ] ν x₀),
        ContDiffOn ℝ ∞ J U ∧ ContDiffOn ℝ ∞ Q U ∧
        (∀ x ∈ U, ∃ k : ν x₀ ≃ₗᵢ[ℝ] ν x,
          (∀ v, J x v = (k v : BubbleEu (2 * n))) ∧ ∀ w : ν x, Q x w = k.symm w) ∧
        ∃ (r : ℝ) (χ : ContDiffBump x₀) (e : BubbleEu n ≃ₗᵢ[ℝ] ν x₀)
          (N : BubbleEu n → BubbleStab n),
          let q := fun x ↦ Q x (A x)
          let c := ‖q x₀‖⁻¹ • q x₀
          let α := e.symm c
          let d := r / 12
          let z := fun x ↦ d⁻¹ • (x - x₀)
          let north := WithLp.toLp 2 ((0 : BubbleEu n), (1 : ℝ))
          let last := WithLp.toLp 2 ((0 : BubbleEu (2 * n)), (1 : ℝ))
          let u := WithLp.toLp 2 (α, (0 : ℝ))
          let P := fun w ↦ u - inner ℝ u (N w) • N w
          let T := fun x (w : BubbleStab n) ↦ WithLp.toLp 2 (J x (e w.fst), w.snd)
          let F₁ := fun x ↦ @ite (BubbleEu (2 * n)) (x ∈ U) (Classical.propDecidable _)
            (J x (q x + (1 * χ x) • (c - q x))) (A x)
          let N' := fun x ↦ last + T x (N (z x) - north)
          let S' := fun x ↦ WithLp.toLp 2 (F₁ x, (0 : ℝ)) + T x (P (z x) - u)
          0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧ Metric.closedBall x₀ r ⊆ U ∧
          (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧ ‖α‖ = 1 ∧
          ContDiff ℝ ∞ N ∧ (∀ w, ‖N w‖ = 1) ∧ (∀ w, 3 ≤ ‖w‖ → N w = north) ∧
          (∀ b : BubbleEu n, ‖b‖ = 1 →
            (∀ w, N w = WithLp.toLp 2 (b, (0 : ℝ)) ↔ w = b) ∧
            ∃ k : BubbleEu n ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
              HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
                k.toContinuousLinearEquiv.toContinuousLinearMap) b ∧
              ∀ h, (k h : BubbleStab n) =
                WithLp.toLp 2 (h - inner ℝ b h • b, inner ℝ b h)) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), F₁ x = J x c) ∧
          ContDiffOn ℝ ∞ N' O ∧ ContDiffOn ℝ ∞ S' O ∧ (∀ x, ‖N' x‖ = 1) ∧
          (∀ x ∈ O, (N' x).fst ∈ ν x ∧ (S' x).fst ∈ ν x) ∧
          (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), N' x = T x (N (z x)) ∧ S' x = T x (P (z x))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ (r / 4) →
            N' x = last ∧ S' x = WithLp.toLp 2 (F₁ x, (0 : ℝ))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ r →
            N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          (x₀ + d • α ∈ Metric.ball x₀ (r / 4) ∧ x₀ - d • α ∈ Metric.ball x₀ (r / 4) ∧
            x₀ + d • α ≠ x₀ - d • α) ∧
          (∀ x, S' x = 0 ↔ A x = 0 ∨ x = x₀ + d • α ∨ x = x₀ - d • α) ∧
          (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
            let p := x₀ + d • (σ • α)
            HasFDerivAt S' (fderiv ℝ S' p) p ∧
              (∀ h, fderiv ℝ S' p h = T p (WithLp.toLp 2
                ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) ∧
                ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧ Function.Injective (fderiv ℝ S' p)) ∧
          ∃ Cpos Cneg : BubbleStab n ≃ₗ[ℝ] BubbleStab n,
            (∀ (h : BubbleEu n) (t : ℝ), Cpos (WithLp.toLp 2 (h, t)) =
              WithLp.toLp 2 ((-d⁻¹) • (h - inner ℝ α h • α) + t • α, -d⁻¹ * inner ℝ α h)) ∧
            (∀ (h : BubbleEu n) (t : ℝ), Cneg (WithLp.toLp 2 (h, t)) =
              WithLp.toLp 2 (d⁻¹ • (h - inner ℝ α h • α) - t • α, -d⁻¹ * inner ℝ α h)) ∧
            (∀ w, Cneg w = WithLp.toLp 2 (-(Cpos w).fst, (Cpos w).snd)) ∧
            (∀ (y : BubbleEu n) (s : ℝ), Cpos.symm (WithLp.toLp 2 (y, s)) =
              WithLp.toLp 2 ((-d) • (y - inner ℝ α y • α) - (d * s) • α, inner ℝ α y)) ∧
            LinearMap.det Cneg.toLinearMap =
              (-1 : ℝ) ^ Module.finrank ℝ (BubbleEu n) * LinearMap.det Cpos.toLinearMap ∧
            (∀ (h : BubbleEu n) (t : ℝ), let p := x₀ + d • α
              T p (Cpos (WithLp.toLp 2 (h, t))) = fderiv ℝ S' p h + t • N' p) ∧
            ∀ (h : BubbleEu n) (t : ℝ), let p := x₀ - d • α
              T p (Cneg (WithLp.toLp 2 (h, t))) = fderiv ℝ S' p h + t • N' p := by
  intro ν
  obtain ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, hfields⟩ :=
    exists_local_stabilized_normal_bubble_sections_with_pole_derivatives i hi hinj a O hO ha
      A hA hn x₀ hx₀ h₀
  refine ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, ?_⟩
  intro q c α d z north last u P T F₁ N' S'
  obtain ⟨hr, hIn, hOut, hRU, hknz, hα, hN, hunit, hnorth, hreg, hflat, hN', hS',
    hnorm, hmem, hinner, hdisk, hcollar, houtside, hpoints, hzeros, hfixed, hjets⟩ := hfields
  refine ⟨hr, hIn, hOut, hRU, hknz, hα, hN, hunit, hnorth, hreg, hflat, hN', hS',
    hnorm, hmem, hinner, hdisk, hcollar, houtside, hpoints, hzeros, hfixed, hjets, ?_⟩
  have hd : 0 < d := div_pos hr (by norm_num)
  obtain ⟨Cpos, Cneg, hpos, hneg, hreflect, hinv, hdet⟩ :=
    exists_stabilized_bubble_pole_blocks α hα d hd
  refine ⟨Cpos, Cneg, hpos, hneg, hreflect, hinv, hdet, ?_⟩
  let pos := x₀ + d • α
  let neg := x₀ - d • α
  have hsub : Metric.ball x₀ (r / 4) ⊆ Metric.closedBall x₀ (r / 2) :=
    (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2)).trans Metric.ball_subset_closedBall
  have hcoord (b : BubbleEu n) : z (x₀ + d • b) = b := by
    change d⁻¹ • (x₀ + d • b - x₀) = b
    rw [show x₀ + d • b - x₀ = d • b by abel, inv_smul_smul₀ hd.ne']
  have hzp : z pos = α := hcoord α
  have hzm : z neg = -α := by
    change z (x₀ - d • α) = -α
    simpa only [smul_neg, sub_eq_add_neg] using hcoord (-α)
  have hread (b x : BubbleEu n) (hb : ‖b‖ = 1) (hx : x ∈ Metric.closedBall x₀ (r / 2))
      (hz : z x = b) : N' x = T x (WithLp.toLp 2 (b, (0 : ℝ))) :=
    ((hdisk x hx).1).trans (congrArg (T x) (((hreg b hb).1 (z x)).mpr hz))
  have hnp : N' pos = T pos (WithLp.toLp 2 (α, (0 : ℝ))) :=
    hread α pos hα (hsub hpoints.1) hzp
  have hnm : N' neg = T neg (WithLp.toLp 2 (-α, (0 : ℝ))) :=
    hread (-α) neg ((norm_neg α).trans hα) (hsub hpoints.2.1) hzm
  have hjet (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (h : BubbleEu n) :
      let p := x₀ + d • (σ • α)
      fderiv ℝ S' p h = T p (WithLp.toLp 2
        ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) :=
    ((hjets σ hσ).2.1 h).1
  have hdp (h : BubbleEu n) : fderiv ℝ S' pos h = T pos (WithLp.toLp 2
      ((-d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) := by
    simpa only [one_smul, neg_one_mul] using hjet 1 (Or.inl rfl) h
  have hdm (h : BubbleEu n) : fderiv ℝ S' neg h = T neg (WithLp.toLp 2
      (d⁻¹ • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) := by
    have hv := hjet (-1) (Or.inr rfl) h
    change fderiv ℝ S' (x₀ + d • ((-1 : ℝ) • α)) h = _ at hv
    simpa only [neg_one_smul, smul_neg, ← sub_eq_add_neg, neg_neg, one_mul] using hv
  have hcol (x y b : BubbleEu n) (s t : ℝ) :
      T x (WithLp.toLp 2 (y + t • b, s)) =
        T x (WithLp.toLp 2 (y, s)) + t • T x (WithLp.toLp 2 (b, (0 : ℝ))) := by
    let L := stabilizedNormalChartMap e J x
    have hpair : WithLp.toLp 2 (y + t • b, s) =
        WithLp.toLp 2 (y, s) + t • WithLp.toLp 2 (b, (0 : ℝ)) := by
      change WithLp.toLp 2 (y + t • b, s) = WithLp.toLp 2 (y + t • b, s + t • (0 : ℝ))
      rw [smul_zero, add_zero]
    change L (WithLp.toLp 2 (y + t • b, s)) =
      L (WithLp.toLp 2 (y, s)) + t • L (WithLp.toLp 2 (b, (0 : ℝ)))
    rw [hpair, map_add, map_smul]
  constructor
  · intro h t
    change T pos (Cpos (WithLp.toLp 2 (h, t))) = fderiv ℝ S' pos h + t • N' pos
    rw [hpos, hdp h, hnp]
    exact hcol pos _ α _ t
  · intro h t
    change T neg (Cneg (WithLp.toLp 2 (h, t))) = fderiv ℝ S' neg h + t • N' neg
    rw [hneg, hdm h, hnm]
    simpa only [smul_neg, sub_eq_add_neg] using
      hcol neg (d⁻¹ • (h - inner ℝ α h • α)) (-α) (-d⁻¹ * inner ℝ α h) t

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

local notation "FrameEu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "FrameTail" k:arg => WithLp 2 (FrameEu k × ℝ)

private def stabilizedTangentNormalFrame {n : ℕ}
    («D» B : FrameEu n →L[ℝ] FrameEu (2 * n)) :
    (FrameEu n × FrameTail n) →L[ℝ] FrameTail (2 * n) :=
  let hor := «D».coprod (B.comp (WithLp.fstL 2 ℝ (FrameEu n) ℝ))
  let ver := (WithLp.sndL 2 ℝ (FrameEu n) ℝ).comp
    (ContinuousLinearMap.snd ℝ (FrameEu n) (FrameTail n))
  (WithLp.prodContinuousLinearEquiv 2 ℝ (FrameEu (2 * n)) ℝ).symm.toContinuousLinearMap.comp
    (hor.prod ver)

private theorem stabilizedTangentNormalFrame_apply {n : ℕ}
    («D» B : FrameEu n →L[ℝ] FrameEu (2 * n)) (z : FrameEu n × FrameTail n) :
    stabilizedTangentNormalFrame «D» B z = WithLp.toLp 2 («D» z.1 + B z.2.fst, z.2.snd) := rfl

private theorem stabilizedTangentNormalFrame_bijective {n : ℕ}
    («D» B : FrameEu n →L[ℝ] FrameEu (2 * n))
    (hrange : B.toLinearMap.range = «D».toLinearMap.rangeᗮ) :
    Function.Bijective (stabilizedTangentNormalFrame «D» B) := by
  have onto : Function.Surjective (stabilizedTangentNormalFrame «D» B) := by
    intro g
    obtain ⟨tv, ht, nv, hn, hd⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := «D».toLinearMap.range) g.fst
    rw [← hrange] at hn
    obtain ⟨v, hv⟩ := ht
    obtain ⟨w, hw⟩ := hn
    change «D» v = tv at hv
    change B w = nv at hw
    refine ⟨(v, WithLp.toLp 2 (w, g.snd)), ?_⟩
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change «D» v + B w = g.fst
      rw [hv, hw]
      exact hd.symm
    · rfl
  have hdim : Module.finrank ℝ (FrameEu n × FrameTail n) =
      Module.finrank ℝ (FrameTail (2 * n)) := by
    rw [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (FrameEu n × ℝ)).finrank_eq,
      (WithLp.linearEquiv 2 ℝ (FrameEu (2 * n) × ℝ)).finrank_eq]
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (stabilizedTangentNormalFrame «D» B).toLinearMap) hdim).mpr onto, onto⟩

private theorem continuousOn_stabilizedTangentNormalFrame {n : ℕ} {P : Type*}
    [TopologicalSpace P] {U : Set P} {«D» B : P → FrameEu n →L[ℝ] FrameEu (2 * n)}
    (hD : ContinuousOn «D» U) (hB : ContinuousOn B U) :
    ContinuousOn (fun x ↦ stabilizedTangentNormalFrame («D» x) (B x)) U := by
  apply continuousOn_clm_apply.mpr
  intro z
  have hsum : ContinuousOn (fun x ↦ «D» x z.1 + B x z.2.fst) U :=
    ((continuousOn_clm_apply.mp hD) z.1).add ((continuousOn_clm_apply.mp hB) z.2.fst)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (FrameEu (2 * n)) ℝ).symm.continuous.comp_continuousOn
    (hsum.prodMk (continuousOn_const (c := z.2.snd)))

end CriticalEmbedding.Stress


noncomputable section

open Manifold GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Stress

local notation "FrameEu" n:arg => EuclideanSpace ℝ (Fin n)

/-- In a fixed chart of the immersed manifold, the actual coordinate differential,
the given normal isometry and the last coordinate together form a continuous
family of bijective linear maps on the specified chart domain. -/
theorem exists_fixed_chart_stabilized_tangent_normal_frame {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (FrameEu n) M]
    [IsManifold 𝓘(ℝ, FrameEu n) ∞ M]
    (i : M → FrameEu (2 * n))
    (hi : ContMDiff 𝓘(ℝ, FrameEu n) 𝓘(ℝ, FrameEu (2 * n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, FrameEu n) 𝓘(ℝ, FrameEu (2 * n)) i m))
    (m₀ : M) (U : Set (FrameEu n)) (hU : IsOpen U)
    (hUt : U ⊆ (extChartAt 𝓘(ℝ, FrameEu n) m₀).target)
    (S₀ : Submodule ℝ (FrameEu (2 * n))) (e : FrameEu n ≃ₗᵢ[ℝ] S₀)
    (J : FrameEu n → S₀ →L[ℝ] FrameEu (2 * n)) (hJ : ContDiffOn ℝ ∞ J U)
    (hk : ∀ z ∈ U, ∃ k : S₀ ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ, FrameEu n)) i
      ((extChartAt 𝓘(ℝ, FrameEu n) m₀).symm z),
      ∀ v : S₀, J z v = (k v : FrameEu (2 * n))) :
    let κ := extChartAt 𝓘(ℝ, FrameEu n) m₀
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let B := fun z ↦ (J z).comp e.toContinuousLinearEquiv.toContinuousLinearMap
    ∃ Φ : FrameEu n → (FrameEu n × WithLp 2 (FrameEu n × ℝ)) →L[ℝ]
          WithLp 2 (FrameEu (2 * n) × ℝ),
      ContinuousOn Φ U ∧
      (∀ z p, Φ z p = WithLp.toLp 2 («D» z p.1 + B z p.2.fst, p.2.snd)) ∧
      ∀ z ∈ U, Function.Injective («D» z) ∧
        (B z).toLinearMap.range = («D» z).toLinearMap.rangeᗮ ∧ Function.Bijective (Φ z) := by
  intro κ «D» B
  have hc : ContDiffOn ℝ ∞ (i ∘ κ.symm) U :=
    ((hi.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)).contDiffOn).mono hUt
  have hD : ContDiffOn ℝ ∞ «D» U := hc.fderiv_of_isOpen hU (by simp)
  have hB : ContDiffOn ℝ ∞ B U := hJ.clm_comp contDiffOn_const
  refine ⟨fun z ↦ stabilizedTangentNormalFrame («D» z) (B z),
    continuousOn_stabilizedTangentNormalFrame hD.continuousOn hB.continuousOn,
    fun z p ↦ stabilizedTangentNormalFrame_apply («D» z) (B z) p, ?_⟩
  intro z hz
  have hdi := hi.mdifferentiable (by simp) (κ.symm z)
  have htrue := normalSpace_eq_fixed_chart_range_orthogonal i m₀ z (hUt hz) hdi
  obtain ⟨k, hkz⟩ := hk z hz
  have hBrange : (B z).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ, FrameEu n)) i (κ.symm z) := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      change J z (e w) ∈ _
      rw [hkz]
      exact (k (e w)).property
    · intro hv
      let v' : normalSpace (I := 𝓘(ℝ, FrameEu n)) i (κ.symm z) := ⟨v, hv⟩
      refine ⟨e.symm (k.symm v'), ?_⟩
      change J z (e (e.symm (k.symm v'))) = v
      rw [e.apply_symm_apply, hkz, k.apply_symm_apply]
  have horth : (B z).toLinearMap.range = («D» z).toLinearMap.rangeᗮ := hBrange.trans htrue
  exact ⟨fixed_chart_derivative_injective i m₀ z (hUt hz) hdi (hinj _), horth,
    stabilizedTangentNormalFrame_bijective («D» z) (B z) horth⟩

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

private theorem exists_positive_connected_frame_reference
    {P Y Z : Type*} [TopologicalSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (s : Set P) (hs : IsPreconnected s) (F : P → Y →L[ℝ] Z)
    (hF : ContinuousOn F s) (hbij : ∀ x ∈ s, Function.Bijective (F x))
    (x₀ : P) (hx₀ : x₀ ∈ s) :
    ∃ E : Y ≃L[ℝ] Z, E.toContinuousLinearMap = F x₀ ∧
      ∀ x ∈ s, 0 < LinearMap.det
        (E.symm.toLinearEquiv.toLinearMap.comp (F x).toLinearMap) := by
  let E := (LinearEquiv.ofBijective (F x₀).toLinearMap (hbij x₀ hx₀)).toContinuousLinearEquiv
  have hE : E.toContinuousLinearMap = F x₀ := by ext v; rfl
  let G : P → Y →L[ℝ] Y := fun x ↦ E.symm.toContinuousLinearMap.comp (F x)
  have hG : ContinuousOn G s := continuousOn_const.clm_comp hF
  have hdet : ContinuousOn (fun x ↦ LinearMap.det (G x).toLinearMap) s :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hG
  have hnz (x : P) (hx : x ∈ s) : LinearMap.det (G x).toLinearMap ≠ 0 := by
    let e := (LinearEquiv.ofBijective (F x).toLinearMap (hbij x hx)).trans E.symm.toLinearEquiv
    exact e.isUnit_det'.ne_zero
  have hG₀ : G x₀ = ContinuousLinearMap.id ℝ Y := by
    ext v
    change E.symm (F x₀ v) = v
    rw [← hE]
    exact E.symm_apply_apply v
  refine ⟨E, hE, ?_⟩
  intro x hx
  exact hs.lt_of_ne hdet hnz ⟨x₀, hx₀, by rw [hG₀]; simp⟩ hx

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

local notation "PoleX" n:arg => EuclideanSpace ℝ (Fin n)
local notation "PoleW" n:arg => WithLp 2 (PoleX n × ℝ)
local notation "PoleY" n:arg => PoleX n × PoleW n

private theorem exists_connected_stabilized_pole_blocks {n : ℕ} {P : Type*}
    [TopologicalSpace P] (K : Set P) (hK : IsPreconnected K)
    (Φ : P → (PoleY n) →L[ℝ] PoleW (2 * n)) (hΦ : ContinuousOn Φ K)
    (hbij : ∀ x ∈ K, Function.Bijective (Φ x)) (ppos pneg : P)
    (hppos : ppos ∈ K) (hpneg : pneg ∈ K) (Cpos Cneg : PoleW n ≃ₗ[ℝ] PoleW n)
    (hdet : LinearMap.det Cneg.toLinearMap = (-1 : ℝ) ^ n * LinearMap.det Cpos.toLinearMap) :
    ∃ (E : (PoleY n) ≃L[ℝ] PoleW (2 * n)) (Fpos Fneg : (PoleY n) ≃ₗ[ℝ] PoleW (2 * n))
        (ρ : ℝ), E.toContinuousLinearMap = Φ ppos ∧
      (∀ (v : PoleX n) (w : PoleW n), Fpos (v, w) = Φ ppos (v, Cpos w)) ∧
      (∀ (v : PoleX n) (w : PoleW n), Fneg (v, w) = Φ pneg (v, Cneg w)) ∧
      0 < ρ ∧
      (E.symm.toLinearEquiv.toLinearMap.comp Fneg.toLinearMap).det =
        ρ * ((-1 : ℝ) ^ n * (E.symm.toLinearEquiv.toLinearMap.comp Fpos.toLinearMap).det) ∧
      (E.symm.toLinearEquiv.toLinearMap.comp Fpos.toLinearMap).det ≠ 0 ∧
      (E.symm.toLinearEquiv.toLinearMap.comp Fneg.toLinearMap).det ≠ 0 := by
  obtain ⟨E, hE, hpositive⟩ := exists_positive_connected_frame_reference K hK Φ hΦ hbij ppos hppos
  let R (x : P) := E.symm.toLinearEquiv.toLinearMap.comp (Φ x).toLinearMap
  let F (x : P) (hx : x ∈ K) (C : PoleW n ≃ₗ[ℝ] PoleW n) :=
    ((LinearEquiv.refl ℝ (PoleX n)).prodCongr C).trans
      (LinearEquiv.ofBijective (Φ x).toLinearMap (hbij x hx))
  have hfactor (x : P) (hx : x ∈ K) (C : PoleW n ≃ₗ[ℝ] PoleW n) :
      (E.symm.toLinearEquiv.toLinearMap.comp (F x hx C).toLinearMap).det =
        (R x).det * C.toLinearMap.det := by
    change LinearMap.det ((R x).comp
      ((LinearMap.id : PoleX n →ₗ[ℝ] PoleX n).prodMap C.toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  have hanchor : R ppos = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change E.symm (Φ ppos v) = v
    rw [← hE]
    exact E.symm_apply_apply v
  have hpos : (E.symm.toLinearEquiv.toLinearMap.comp (F ppos hppos Cpos).toLinearMap).det =
      Cpos.toLinearMap.det := by rw [hfactor ppos hppos Cpos, hanchor, LinearMap.det_id, one_mul]
  refine ⟨E, F ppos hppos Cpos, F pneg hpneg Cneg, (R pneg).det, hE,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, hpositive pneg hpneg, ?_, ?_, ?_⟩
  · rw [hpos, hfactor pneg hpneg Cneg, hdet]
  · rw [hpos]
    exact Cpos.isUnit_det'.ne_zero
  · exact ((F pneg hpneg Cneg).trans E.symm.toLinearEquiv).isUnit_det'.ne_zero

end CriticalEmbedding.Stress


noncomputable section

open Manifold GlobalEmbedding.Paper Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

local notation "ChartPoleEu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "ChartPoleStab" k:arg => WithLp 2 (ChartPoleEu k × ℝ)

/-- In one material chart the two new zeros have full stabilized column determinants
whose ratio has sign determined by the material dimension. -/
theorem exists_fixed_chart_stabilized_normal_bubble_with_pole_determinants {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (ChartPoleEu n) M]
    [IsManifold 𝓘(ℝ, ChartPoleEu n) ∞ M]
    (i : M → ChartPoleEu (2 * n))
    (hi : ContMDiff 𝓘(ℝ, ChartPoleEu n) 𝓘(ℝ, ChartPoleEu (2 * n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, ChartPoleEu n)
      𝓘(ℝ, ChartPoleEu (2 * n)) i m))
    (s : M → ChartPoleEu (2 * n))
    (hs : ContMDiff 𝓘(ℝ, ChartPoleEu n) 𝓘(ℝ, ChartPoleEu (2 * n)) ∞ s)
    (hn : ∀ m, s m ∈ normalSpace (I := 𝓘(ℝ, ChartPoleEu n)) i m)
    (m₀ : M) (hs₀ : s m₀ ≠ 0) :
    let κ := extChartAt 𝓘(ℝ, ChartPoleEu n) m₀
    let x₀ := κ m₀
    let A := s ∘ κ.symm
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let last := WithLp.toLp 2 ((0 : ChartPoleEu (2 * n)), (1 : ℝ))
    ∃ (r : ℝ) (α : ChartPoleEu n) (N' S' : ChartPoleEu n → ChartPoleStab (2 * n)),
      let pos := x₀ + (r / 12) • α
      let neg := x₀ - (r / 12) • α
      0 < r ∧ ‖α‖ = 1 ∧ Metric.closedBall x₀ r ⊆ κ.target ∧
      (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧
      ContDiffOn ℝ ∞ N' κ.target ∧ ContDiffOn ℝ ∞ S' κ.target ∧ (∀ x, ‖N' x‖ = 1) ∧
      (∀ x ∈ κ.target, (N' x).fst ∈ normalSpace (I := 𝓘(ℝ, ChartPoleEu n)) i (κ.symm x) ∧
        (S' x).fst ∈ normalSpace (I := 𝓘(ℝ, ChartPoleEu n)) i (κ.symm x)) ∧
      (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
      (∀ x, x ∉ Metric.closedBall x₀ r → N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
      pos ∈ Metric.ball x₀ (r / 4) ∧ neg ∈ Metric.ball x₀ (r / 4) ∧ pos ≠ neg ∧
      κ.symm pos ≠ κ.symm neg ∧ A pos ≠ 0 ∧ A neg ≠ 0 ∧
      (∀ x, S' x = 0 ↔ A x = 0 ∨ x = pos ∨ x = neg) ∧
      (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
      (HasFDerivAt S' (fderiv ℝ S' pos) pos ∧ Function.Injective (fderiv ℝ S' pos)) ∧
      (HasFDerivAt S' (fderiv ℝ S' neg) neg ∧ Function.Injective (fderiv ℝ S' neg)) ∧
      ∃ (E : (ChartPoleEu n × ChartPoleStab n) ≃L[ℝ] ChartPoleStab (2 * n))
        (Fpos Fneg : (ChartPoleEu n × ChartPoleStab n) ≃ₗ[ℝ] ChartPoleStab (2 * n)) (ρ : ℝ),
        (∀ (v h : ChartPoleEu n) (t : ℝ), Fpos (v, WithLp.toLp 2 (h,t)) =
          WithLp.toLp 2 («D» pos v, (0 : ℝ)) + fderiv ℝ S' pos h + t • N' pos) ∧
        (∀ (v h : ChartPoleEu n) (t : ℝ), Fneg (v, WithLp.toLp 2 (h,t)) =
          WithLp.toLp 2 («D» neg v, (0 : ℝ)) + fderiv ℝ S' neg h + t • N' neg) ∧
        0 < ρ ∧
        (E.symm.toLinearEquiv.toLinearMap.comp Fpos.toLinearMap).det ≠ 0 ∧
        (E.symm.toLinearEquiv.toLinearMap.comp Fneg.toLinearMap).det ≠ 0 ∧
        (E.symm.toLinearEquiv.toLinearMap.comp Fneg.toLinearMap).det =
          ρ * ((-1 : ℝ) ^ n * (E.symm.toLinearEquiv.toLinearMap.comp Fpos.toLinearMap).det) := by
  classical
  intro κ x₀ A «D» last
  have hO : IsOpen κ.target := isOpen_extChartAt_target (I := 𝓘(ℝ, ChartPoleEu n)) m₀
  have ha : ContMDiffOn 𝓘(ℝ, ChartPoleEu n) 𝓘(ℝ, ChartPoleEu n) ∞ κ.symm κ.target :=
    contMDiffOn_extChartAt_symm m₀
  have hA : ContDiffOn ℝ ∞ A κ.target := (hs.comp_contMDiffOn ha).contDiffOn
  have h₀ : A x₀ ≠ 0 := by
    change s ((extChartAt 𝓘(ℝ, ChartPoleEu n) m₀).symm
      (extChartAt 𝓘(ℝ, ChartPoleEu n) m₀ m₀)) ≠ 0
    rwa [extChartAt_to_inv]
  obtain ⟨U, hU, hxU, hUO, J, Q, hJ, _, hIso, r, χ, e, N, hfields⟩ :=
    exists_local_stabilized_normal_bubble_sections_with_pole_blocks i hi hinj κ.symm κ.target hO
      ha A hA (fun x _ ↦ hn (κ.symm x)) x₀ (mem_extChartAt_target m₀) h₀
  let q := fun x ↦ Q x (A x)
  let c := ‖q x₀‖⁻¹ • q x₀
  let α := e.symm c
  let d := r / 12
  let z := fun x : ChartPoleEu n ↦ d⁻¹ • (x - x₀)
  let north := WithLp.toLp 2 ((0 : ChartPoleEu n), (1 : ℝ))
  let u := WithLp.toLp 2 (α, (0 : ℝ))
  let P := fun w ↦ u - inner ℝ u (N w) • N w
  let T := fun x (w : ChartPoleStab n) ↦ WithLp.toLp 2 (J x (e w.fst), w.snd)
  let F₁ := fun x ↦ @ite (ChartPoleEu (2 * n)) (x ∈ U) (Classical.propDecidable _)
    (J x (q x + (1 * χ x) • (c - q x))) (A x)
  let N' := fun x ↦ last + T x (N (z x) - north)
  let S' := fun x ↦ WithLp.toLp 2 (F₁ x, (0 : ℝ)) + T x (P (z x) - u)
  obtain ⟨hr, _, _, hRU, hknz, hα, _, _, _, _, _, hN', hS', hnorm, hmem, hinner, _, _,
    hout, hpoints, hzero, hgerm, hjets, Cpos, Cneg, _, _, _, _, hdet, hCp, hCm⟩ := hfields
  refine ⟨r, α, N', S', ?_⟩
  intro pos neg
  let K := Metric.closedBall x₀ (r / 2)
  have hsmall : Metric.ball x₀ (r / 4) ⊆ K :=
    (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2)).trans Metric.ball_subset_closedBall
  have hKR : K ⊆ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (half_le_self hr.le)
  have hKU : K ⊆ U := hKR.trans hRU
  have hpos : pos ∈ K := hsmall hpoints.1
  have hneg : neg ∈ K := hsmall hpoints.2.1
  have hmaterial : κ.symm pos ≠ κ.symm neg := by
    intro he
    exact hpoints.2.2 ((κ.right_inv (hUO (hKU hpos))).symm.trans
      ((congrArg (fun m ↦ κ m) he).trans (κ.right_inv (hUO (hKU hneg)))))
  have hjet (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      let x := x₀ + d • (σ • α)
      HasFDerivAt S' (fderiv ℝ S' x) x ∧ Function.Injective (fderiv ℝ S' x) :=
    ⟨(hjets σ hσ).1, (hjets σ hσ).2.2⟩
  have hjp : HasFDerivAt S' (fderiv ℝ S' pos) pos ∧ Function.Injective (fderiv ℝ S' pos) := by
    simpa only [one_smul] using hjet 1 (Or.inl rfl)
  have hjm : HasFDerivAt S' (fderiv ℝ S' neg) neg ∧ Function.Injective (fderiv ℝ S' neg) := by
    simpa only [neg_one_smul, smul_neg, ← sub_eq_add_neg] using hjet (-1) (Or.inr rfl)
  refine ⟨hr, hα, hRU.trans hUO, hknz, hN', hS', hnorm, hmem, hinner, hout,
    hpoints.1, hpoints.2.1, hpoints.2.2, hmaterial, hknz pos (hKR hpos), hknz neg (hKR hneg),
    hzero, hgerm, hjp, hjm, ?_⟩
  obtain ⟨Φ, hΦ, hΦval, hΦbij⟩ := exists_fixed_chart_stabilized_tangent_normal_frame
    i hi hinj m₀ U hU hUO (normalSpace (I := 𝓘(ℝ, ChartPoleEu n)) i (κ.symm x₀)) e J hJ
    (by
      intro x hx
      obtain ⟨k, hk, _⟩ := hIso x hx
      exact ⟨k, hk⟩)
  obtain ⟨E, Fpos, Fneg, ρ, _, hFp, hFm, hρ, hfactor, hnzp, hnzm⟩ :=
    exists_connected_stabilized_pole_blocks K (convex_closedBall x₀ (r/2)).isPreconnected
      Φ (hΦ.mono hKU) (fun x hx ↦ (hΦbij x (hKU hx)).2.2) pos neg hpos hneg Cpos Cneg
      (by simpa only [finrank_euclideanSpace_fin] using hdet)
  have hsplit (x v : ChartPoleEu n) (w : ChartPoleStab n) :
      Φ x (v,w) = WithLp.toLp 2 («D» x v, (0 : ℝ)) + T x w := by
    rw [hΦval]
    change WithLp.toLp 2 («D» x v + J x (e w.fst), w.snd) =
      WithLp.toLp 2 («D» x v + J x (e w.fst), (0 : ℝ) + w.snd)
    rw [zero_add]
  have hcolp (h : ChartPoleEu n) (t : ℝ) :
      T pos (Cpos (WithLp.toLp 2 (h,t))) = fderiv ℝ S' pos h + t • N' pos := hCp h t
  have hcolm (h : ChartPoleEu n) (t : ℝ) :
      T neg (Cneg (WithLp.toLp 2 (h,t))) = fderiv ℝ S' neg h + t • N' neg := hCm h t
  refine ⟨E, Fpos, Fneg, ρ, ?_, ?_, hρ, hnzp, hnzm, hfactor⟩
  · intro v h t
    rw [hFp, hsplit, hcolp, add_assoc]
  · intro v h t
    rw [hFm, hsplit, hcolm, add_assoc]

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

private theorem exists_bubblePole_axisSwap {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (α : X) (hα : ‖α‖ = 1) :
    ∃ S : WithLp 2 (X × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (X × ℝ),
      (∀ (h : X) (t : ℝ), S (WithLp.toLp 2 (h,t)) =
        WithLp.toLp 2 (h - inner ℝ α h • α + t • α, inner ℝ α h)) ∧
      S.toLinearMap.det = -1 := by
  let W := WithLp 2 (X × ℝ)
  let v : W := WithLp.toLp 2 (α, (-1 : ℝ))
  have hv : v ≠ 0 := by
    intro he
    have hz := congrArg (fun w : W ↦ w.snd) he
    change (-1 : ℝ) = 0 at hz
    norm_num at hz
  have hnorm : ‖v‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖α‖ ^ 2 + ‖(-1 : ℝ)‖ ^ 2 = 2
    rw [hα]
    norm_num
  have hdouble (b : ℝ) : (2 : ℕ) • ((b / 2) • v) = b • v := by
    rw [two_smul, ← add_smul, show b / 2 + b / 2 = b by ring]
  refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_, ?_⟩
  · intro h t
    have hpair : inner ℝ v (WithLp.toLp 2 (h,t)) = inner ℝ α h - t := by
      change inner ℝ α h + inner ℝ (-1 : ℝ) t = _
      simp [sub_eq_add_neg]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    change -((2 : ℕ) • ((inner ℝ v (WithLp.toLp 2 (h,t)) / ‖v‖ ^ 2) • v) -
      WithLp.toLp 2 (h,t)) = _
    rw [hpair, hnorm, hdouble, neg_sub]
    apply (WithLp.equiv 2 (X × ℝ)).injective
    apply Prod.ext
    · change h - (inner ℝ α h - t) • α = h - inner ℝ α h • α + t • α
      rw [sub_smul]
      abel
    · change t - (inner ℝ α h - t) * (-1) = inner ℝ α h
      ring
  · rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]

/-- The determinant of the given positive-pole block, evaluated in the actual product Hilbert space. -/
theorem stabilized_bubble_positive_pole_block_det {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (α : X) (hα : ‖α‖ = 1) (d : ℝ)
    (Cpos : WithLp 2 (X × ℝ) ≃ₗ[ℝ] WithLp 2 (X × ℝ))
    (hpos : ∀ (h : X) (t : ℝ), Cpos (WithLp.toLp 2 (h,t)) = WithLp.toLp 2
      ((-d⁻¹) • (h - inner ℝ α h • α) + t • α, -d⁻¹ * inner ℝ α h)) :
    Cpos.toLinearMap.det = -((-d⁻¹) ^ Module.finrank ℝ X) := by
  obtain ⟨S, hS, hdetS⟩ := exists_bubblePole_axisSwap α hα
  let c : ℝ := -d⁻¹
  let j := WithLp.linearEquiv 2 ℝ (X × ℝ)
  let D₀ := (c • (LinearMap.id : X →ₗ[ℝ] X)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  let «D» := j.symm.toLinearMap.comp (D₀.comp j.toLinearMap)
  have hdetD : «D».det = c ^ Module.finrank ℝ X := by
    calc
      _ = D₀.det := LinearMap.det_conj D₀ j.symm
      _ = _ := by simp only [D₀, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hC : Cpos.toLinearMap = S.toLinearMap.comp «D» := by
    apply LinearMap.ext
    intro w
    obtain ⟨⟨h,t⟩, rfl⟩ := (WithLp.equiv 2 (X × ℝ)).symm.surjective w
    change Cpos (WithLp.toLp 2 (h,t)) = S (WithLp.toLp 2 (c • h,t))
    rw [hpos, hS]
    simp only [c, real_inner_smul_right, smul_sub, smul_smul]
  rw [hC, LinearMap.det_comp, hdetS, hdetD, neg_one_mul]

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

/-- The two pole blocks and their inverses and reflection data use the same scale
and axis as the two explicit determinants. -/
theorem exists_stabilized_bubble_pole_blocks_with_determinants {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (α : X) (hα : ‖α‖ = 1) (d : ℝ) (hd : 0 < d) :
    let W := WithLp 2 (X × ℝ)
    let P := fun h : X ↦ h - inner ℝ α h • α
    ∃ Cpos Cneg : W ≃ₗ[ℝ] W,
      (∀ (h : X) (t : ℝ), Cpos (WithLp.toLp 2 (h, t)) =
        WithLp.toLp 2 ((-d⁻¹) • P h + t • α, -d⁻¹ * inner ℝ α h)) ∧
      (∀ (h : X) (t : ℝ), Cneg (WithLp.toLp 2 (h, t)) =
        WithLp.toLp 2 (d⁻¹ • P h - t • α, -d⁻¹ * inner ℝ α h)) ∧
      (∀ w : W, Cneg w = WithLp.toLp 2 (-(Cpos w).fst, (Cpos w).snd)) ∧
      (∀ (y : X) (s : ℝ), Cpos.symm (WithLp.toLp 2 (y, s)) =
        WithLp.toLp 2 ((-d) • P y - (d * s) • α, inner ℝ α y)) ∧
      LinearMap.det Cneg.toLinearMap =
        (-1 : ℝ) ^ Module.finrank ℝ X * LinearMap.det Cpos.toLinearMap ∧
      LinearMap.det Cpos.toLinearMap = -((-d⁻¹) ^ Module.finrank ℝ X) ∧
      LinearMap.det Cneg.toLinearMap = -((d⁻¹) ^ Module.finrank ℝ X) := by
  intro W P
  obtain ⟨Cpos, Cneg, hpos, hneg, hflip, hinv, hparity⟩ :=
    exists_stabilized_bubble_pole_blocks α hα d hd
  have hp : LinearMap.det Cpos.toLinearMap = -((-d⁻¹) ^ Module.finrank ℝ X) :=
    stabilized_bubble_positive_pole_block_det α hα d Cpos hpos
  refine ⟨Cpos, Cneg, hpos, hneg, hflip, hinv, hparity, hp, ?_⟩
  rw [hparity, hp, mul_neg, ← mul_pow, neg_mul_neg, one_mul]

end CriticalEmbedding.Stress


noncomputable section

namespace CriticalEmbedding.Stress

/-- Transport the full pole tangent hyperplane by the given isometry on the
horizontal coordinate and the identity on the last coordinate. -/
theorem range_stabilized_normal_derivative_of_isometric_model {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) (L : X ≃ₗᵢ[ℝ] V) (b : WithLp 2 (X × ℝ))
    (k : X ≃ₗᵢ[ℝ] (ℝ ∙ b)ᗮ) (q : ℝ) (hq : q ≠ 0)
    («D» : X →L[ℝ] WithLp 2 (E × ℝ)) :
    let T := fun w : WithLp 2 (X × ℝ) ↦ WithLp.toLp 2 ((L w.fst : E), w.snd)
    (∀ h, «D» h = T (q • (k h : WithLp 2 (X × ℝ)))) →
      «D».toLinearMap.range = V.comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ T b)ᗮ := by
  intro T hD
  have hi (w v : WithLp 2 (X × ℝ)) : inner ℝ (T w) (T v) = inner ℝ w v := by
    change inner ℝ (L w.fst) (L v.fst) + inner ℝ w.snd v.snd =
      inner ℝ w.fst v.fst + inner ℝ w.snd v.snd
    rw [L.inner_map_map]
  ext g
  constructor
  · rintro ⟨h, he⟩
    change «D» h = g at he
    rw [← he, hD h]
    refine ⟨(L _).property, ?_⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [hi]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (((ℝ ∙ b)ᗮ).smul_mem q (k h).property)
  · rintro ⟨hV, hperp⟩
    change g.fst ∈ V at hV
    let w := WithLp.toLp 2 (L.symm (⟨g.fst, hV⟩ : V), g.snd)
    have hw : T w = g := by
      apply (WithLp.equiv 2 (E × ℝ)).injective
      apply Prod.ext
      · change (L (L.symm (⟨g.fst, hV⟩ : V)) : E) = g.fst
        rw [L.apply_symm_apply]
      · rfl
    have hwt : w ∈ (ℝ ∙ b)ᗮ := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [← hi b w, hw]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hperp
    let v : (ℝ ∙ b)ᗮ := ⟨w, hwt⟩
    refine ⟨k.symm (q⁻¹ • v), ?_⟩
    change «D» (k.symm (q⁻¹ • v)) = g
    rw [hD, k.apply_symm_apply]
    change T (q • (q⁻¹ • w)) = g
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul, hw]

end CriticalEmbedding.Stress


noncomputable section

open Manifold GlobalEmbedding.Paper Filter Set
open scoped Classical ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

local notation "BubbleEu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "BubbleStab" n:arg => WithLp 2 (BubbleEu n × ℝ)

/-- The actual derivatives at both new zeros fill the entire normal hyperplane in the
stabilized fiber, and the same two pole blocks have their explicit determinants. -/
theorem exists_local_stabilized_normal_bubble_sections_with_pole_ranges {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (BubbleEu n) M] [IsManifold 𝓘(ℝ, BubbleEu n) ∞ M]
    (i : M → BubbleEu (2 * n))
    (hi : ContMDiff 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu (2 * n)) i m))
    (a : BubbleEu n → M) (O : Set (BubbleEu n)) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, BubbleEu n) 𝓘(ℝ, BubbleEu n) ∞ a O)
    (A : BubbleEu n → BubbleEu (2 * n)) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x))
    (x₀ : BubbleEu n) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) :
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, BubbleEu n)) i (a x)
    ∃ U : Set (BubbleEu n), IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∃ (J : BubbleEu n → ν x₀ →L[ℝ] BubbleEu (2 * n))
        (Q : BubbleEu n → BubbleEu (2 * n) →L[ℝ] ν x₀),
        ContDiffOn ℝ ∞ J U ∧ ContDiffOn ℝ ∞ Q U ∧
        (∀ x ∈ U, ∃ k : ν x₀ ≃ₗᵢ[ℝ] ν x,
          (∀ v, J x v = (k v : BubbleEu (2 * n))) ∧ ∀ w : ν x, Q x w = k.symm w) ∧
        ∃ (r : ℝ) (χ : ContDiffBump x₀) (e : BubbleEu n ≃ₗᵢ[ℝ] ν x₀)
          (N : BubbleEu n → BubbleStab n),
          let q := fun x ↦ Q x (A x)
          let c := ‖q x₀‖⁻¹ • q x₀
          let α := e.symm c
          let d := r / 12
          let z := fun x ↦ d⁻¹ • (x - x₀)
          let north := WithLp.toLp 2 ((0 : BubbleEu n), (1 : ℝ))
          let last := WithLp.toLp 2 ((0 : BubbleEu (2 * n)), (1 : ℝ))
          let u := WithLp.toLp 2 (α, (0 : ℝ))
          let P := fun w ↦ u - inner ℝ u (N w) • N w
          let T := fun x (w : BubbleStab n) ↦ WithLp.toLp 2 (J x (e w.fst), w.snd)
          let F₁ := fun x ↦ @ite (BubbleEu (2 * n)) (x ∈ U) (Classical.propDecidable _)
            (J x (q x + (1 * χ x) • (c - q x))) (A x)
          let N' := fun x ↦ last + T x (N (z x) - north)
          let S' := fun x ↦ WithLp.toLp 2 (F₁ x, (0 : ℝ)) + T x (P (z x) - u)
          0 < r ∧ χ.rIn = r / 2 ∧ χ.rOut = r ∧ Metric.closedBall x₀ r ⊆ U ∧
          (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧ ‖α‖ = 1 ∧
          ContDiff ℝ ∞ N ∧ (∀ w, ‖N w‖ = 1) ∧ (∀ w, 3 ≤ ‖w‖ → N w = north) ∧
          (∀ b : BubbleEu n, ‖b‖ = 1 →
            (∀ w, N w = WithLp.toLp 2 (b, (0 : ℝ)) ↔ w = b) ∧
            ∃ k : BubbleEu n ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
              HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
                k.toContinuousLinearEquiv.toContinuousLinearMap) b ∧
              ∀ h, (k h : BubbleStab n) =
                WithLp.toLp 2 (h - inner ℝ b h • b, inner ℝ b h)) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), F₁ x = J x c) ∧
          ContDiffOn ℝ ∞ N' O ∧ ContDiffOn ℝ ∞ S' O ∧ (∀ x, ‖N' x‖ = 1) ∧
          (∀ x ∈ O, (N' x).fst ∈ ν x ∧ (S' x).fst ∈ ν x) ∧
          (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
          (∀ x ∈ Metric.closedBall x₀ (r / 2), N' x = T x (N (z x)) ∧ S' x = T x (P (z x))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ (r / 4) →
            N' x = last ∧ S' x = WithLp.toLp 2 (F₁ x, (0 : ℝ))) ∧
          (∀ x, x ∉ Metric.closedBall x₀ r →
            N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          (x₀ + d • α ∈ Metric.ball x₀ (r / 4) ∧ x₀ - d • α ∈ Metric.ball x₀ (r / 4) ∧
            x₀ + d • α ≠ x₀ - d • α) ∧
          (∀ x, S' x = 0 ↔ A x = 0 ∨ x = x₀ + d • α ∨ x = x₀ - d • α) ∧
          (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
          (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
            let p := x₀ + d • (σ • α)
            HasFDerivAt S' (fderiv ℝ S' p) p ∧
              (∀ h, fderiv ℝ S' p h = T p (WithLp.toLp 2
                ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) ∧
                ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧ Function.Injective (fderiv ℝ S' p)) ∧
          ∃ Cpos Cneg : BubbleStab n ≃ₗ[ℝ] BubbleStab n,
            (∀ (h : BubbleEu n) (t : ℝ), Cpos (WithLp.toLp 2 (h, t)) =
              WithLp.toLp 2 ((-d⁻¹) • (h - inner ℝ α h • α) + t • α, -d⁻¹ * inner ℝ α h)) ∧
            (∀ (h : BubbleEu n) (t : ℝ), Cneg (WithLp.toLp 2 (h, t)) =
              WithLp.toLp 2 (d⁻¹ • (h - inner ℝ α h • α) - t • α, -d⁻¹ * inner ℝ α h)) ∧
            (∀ w, Cneg w = WithLp.toLp 2 (-(Cpos w).fst, (Cpos w).snd)) ∧
            (∀ (y : BubbleEu n) (s : ℝ), Cpos.symm (WithLp.toLp 2 (y, s)) =
              WithLp.toLp 2 ((-d) • (y - inner ℝ α y • α) - (d * s) • α, inner ℝ α y)) ∧
            LinearMap.det Cneg.toLinearMap =
              (-1 : ℝ) ^ Module.finrank ℝ (BubbleEu n) * LinearMap.det Cpos.toLinearMap ∧
            (∀ (h : BubbleEu n) (t : ℝ), let p := x₀ + d • α
              T p (Cpos (WithLp.toLp 2 (h, t))) = fderiv ℝ S' p h + t • N' p) ∧
            (∀ (h : BubbleEu n) (t : ℝ), let p := x₀ - d • α
              T p (Cneg (WithLp.toLp 2 (h, t))) = fderiv ℝ S' p h + t • N' p) ∧
            LinearMap.det Cpos.toLinearMap = -((-d⁻¹) ^ Module.finrank ℝ (BubbleEu n)) ∧
            LinearMap.det Cneg.toLinearMap = -((d⁻¹) ^ Module.finrank ℝ (BubbleEu n)) ∧
            ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
              let p := x₀ + d • (σ • α)
              (fderiv ℝ S' p).toLinearMap.range =
                (ν p).comap (WithLp.fstL 2 ℝ (BubbleEu (2 * n)) ℝ).toLinearMap ⊓ (ℝ ∙ N' p)ᗮ := by
  intro ν
  obtain ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, hfields⟩ :=
    exists_local_stabilized_normal_bubble_sections_with_pole_blocks i hi hinj a O hO ha
      A hA hn x₀ hx₀ h₀
  refine ⟨U, hU, hxU, hUO, J, Q, hJ, hQ, hIso, r, χ, e, N, ?_⟩
  intro q c α d z north last u P T F₁ N' S'
  obtain ⟨hr, hIn, hOut, hRU, hknz, hα, hN, hunit, hnorth, hreg, hflat, hN', hS',
    hnorm, hmem, hinner, hdisk, hcollar, houtside, hpoints, hzeros, hfixed, hjets,
    Cpos, Cneg, hpos, hneg, hflip, hinv, hparity, hcolp, hcolm⟩ := hfields
  have hdetp : Cpos.toLinearMap.det = -((-d⁻¹) ^ Module.finrank ℝ (BubbleEu n)) :=
    stabilized_bubble_positive_pole_block_det α hα d Cpos hpos
  have hdetm : Cneg.toLinearMap.det = -((d⁻¹) ^ Module.finrank ℝ (BubbleEu n)) := by
    rw [hparity, hdetp, mul_neg, ← mul_pow, neg_mul_neg, one_mul]
  refine ⟨hr, hIn, hOut, hRU, hknz, hα, hN, hunit, hnorth, hreg, hflat, hN', hS',
    hnorm, hmem, hinner, hdisk, hcollar, houtside, hpoints, hzeros, hfixed, hjets,
    Cpos, Cneg, hpos, hneg, hflip, hinv, hparity, hcolp, hcolm, hdetp, hdetm, ?_⟩
  intro σ hσ p
  have hd : 0 < d := div_pos hr (by norm_num)
  have hσα : ‖σ • α‖ = 1 := by
    rcases hσ with rfl | rfl
    · simpa only [one_smul] using hα
    · simpa only [neg_one_smul, norm_neg] using hα
  have hp : p ∈ Metric.ball x₀ (r / 4) := by
    change x₀ + d • (σ • α) ∈ _
    rcases hσ with rfl | rfl
    · simpa only [one_smul] using hpoints.1
    · simpa only [neg_one_smul, smul_neg, ← sub_eq_add_neg] using hpoints.2.1
  have hp₂ : p ∈ Metric.closedBall x₀ (r / 2) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hp)
  have hpU : p ∈ U := hRU (Metric.closedBall_subset_closedBall (half_le_self hr.le) hp₂)
  have hzp : z p = σ • α := by
    change d⁻¹ • (x₀ + d • (σ • α) - x₀) = σ • α
    rw [show x₀ + d • (σ • α) - x₀ = d • (σ • α) by abel, inv_smul_smul₀ hd.ne']
  obtain ⟨kNormal, hkNormal, _⟩ := hIso p hpU
  let b := WithLp.toLp 2 (σ • α, (0 : ℝ))
  let L := e.trans kNormal
  let TL (w : BubbleStab n) := WithLp.toLp 2 ((L w.fst : BubbleEu (2 * n)), w.snd)
  have hTL (w : BubbleStab n) : T p w = TL w :=
    congrArg (fun v : BubbleEu (2 * n) ↦ WithLp.toLp 2 (v, w.snd)) (hkNormal (e w.fst))
  obtain ⟨hpre, k, _, hformula⟩ := hreg (σ • α) hσα
  have hNb : N' p = TL b :=
    ((hdisk p hp₂).1.trans (congrArg (T p) ((hpre (z p)).mpr hzp))).trans (hTL b)
  have hD (h : BubbleEu n) :
      fderiv ℝ S' p h = TL ((-σ * d⁻¹) • (k h : BubbleStab n)) := by
    calc
      _ = T p (WithLp.toLp 2
          ((-σ * d⁻¹) • (h - inner ℝ α h • α), -d⁻¹ * inner ℝ α h)) :=
        ((hjets σ hσ).2.1 h).1
      _ = T p ((-σ) • (k (d⁻¹ • h) : BubbleStab n)) := by
        apply congrArg (T p)
        rw [hformula]
        exact (signed_scaled_bubble_pole_formula α h d σ hσ).symm
      _ = _ := by
        rw [map_smul, Submodule.coe_smul, smul_smul, hTL]
  have hq : -σ * d⁻¹ ≠ 0 := by
    apply mul_ne_zero _ (inv_ne_zero hd.ne')
    rcases hσ with rfl | rfl <;> norm_num
  rw [hNb]
  exact range_stabilized_normal_derivative_of_isometric_model (ν p) L b k (-σ * d⁻¹) hq
    (fderiv ℝ S' p) hD

end CriticalEmbedding.Stress


noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace CriticalEmbedding.Stress

/-- Precompose a spherical bubble with a source isometry. Each unit equatorial
vector has its prescribed inverse image and the differential there acts on the
transported source vector. -/
theorem exists_smooth_spherical_bubble_precomp (X : Type*) [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (R : X ≃ₗᵢ[ℝ] X) :
    ∃ N : X → WithLp 2 (X × ℝ), ContDiff ℝ ∞ N ∧ (∀ x, ‖N x‖ = 1) ∧
      (∀ x, 3 ≤ ‖x‖ → N x = WithLp.toLp 2 ((0 : X), (1 : ℝ))) ∧
      ∀ b : X, ‖b‖ = 1 →
        (∀ x, N x = WithLp.toLp 2 (b, (0 : ℝ)) ↔ x = R.symm b) ∧
        ∃ k : X ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
          HasFDerivAt N
            ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
              k.toContinuousLinearEquiv.toContinuousLinearMap) (R.symm b) ∧
          ∀ h, (k h : WithLp 2 (X × ℝ)) =
            WithLp.toLp 2 (R h - inner ℝ b (R h) • b, inner ℝ b (R h)) := by
  obtain ⟨N₀, hN, hunit, hout, hreg⟩ := exists_smooth_spherical_bubble X
  refine ⟨N₀ ∘ R, hN.comp R.toContinuousLinearEquiv.contDiff, fun x ↦ hunit (R x), ?_, ?_⟩
  · intro x hx
    exact hout (R x) (by simpa only [R.norm_map] using hx)
  · intro b hb
    obtain ⟨hpre, k₀, hk, hkval⟩ := hreg b hb
    constructor
    · intro x
      refine (hpre (R x)).trans ⟨fun h ↦ R.injective (h.trans (R.apply_symm_apply b).symm), ?_⟩
      rintro rfl
      exact R.apply_symm_apply b
    · refine ⟨R.trans k₀, ?_, fun h ↦ hkval (R h)⟩
      let «D» := (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
        k₀.toContinuousLinearEquiv.toContinuousLinearMap
      have hb' : HasFDerivAt N₀ «D» (R (R.symm b)) := by
        rw [R.apply_symm_apply]
        exact hk
      have hcomp := hb'.comp (R.symm b) R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      have hD : «D».comp R.toContinuousLinearEquiv.toContinuousLinearMap =
          (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
            (R.trans k₀).toContinuousLinearEquiv.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext
        intro h
        rfl
      rw [← hD]
      exact hcomp

end CriticalEmbedding.Stress


noncomputable section

open Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace CriticalEmbedding.Stress

/-- Precomposing the spherical bubble by a source isometry moves both poles and
multiplies the determinants of both completed pole derivatives by its determinant. -/
theorem exists_smooth_spherical_bubble_precomp_pole_section (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    (R : X ≃ₗᵢ[ℝ] X) :
    ∃ N : X → WithLp 2 (X × ℝ), ContDiff ℝ ∞ N ∧ (∀ x, ‖N x‖ = 1) ∧
      (∀ x, 3 ≤ ‖x‖ → N x = WithLp.toLp 2 ((0 : X), (1 : ℝ))) ∧
      (∀ b : X, ‖b‖ = 1 →
        (∀ x, N x = WithLp.toLp 2 (b, (0 : ℝ)) ↔ x = R.symm b) ∧
        ∃ k : X ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
          HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
            k.toContinuousLinearEquiv.toContinuousLinearMap) (R.symm b) ∧
          ∀ h, (k h : WithLp 2 (X × ℝ)) = WithLp.toLp 2
            (R h - inner ℝ b (R h) • b, inner ℝ b (R h))) ∧
      ∀ α : X, ‖α‖ = 1 →
        let u := WithLp.toLp 2 (α, (0 : ℝ))
        let S := fun x : X ↦ u - inner ℝ u (N x) • N x
        let pos := R.symm α
        let neg := R.symm (-α)
        ContDiff ℝ ∞ S ∧ (∀ x, inner ℝ (S x) (N x) = 0) ∧
          (∀ x, 3 ≤ ‖x‖ → S x = u) ∧ (∀ x, S x = 0 ↔ x = pos ∨ x = neg) ∧ pos ≠ neg ∧
          (HasFDerivAt S (fderiv ℝ S pos) pos ∧ ∀ h, ‖fderiv ℝ S pos h‖ = ‖h‖) ∧
          (HasFDerivAt S (fderiv ℝ S neg) neg ∧ ∀ h, ‖fderiv ℝ S neg h‖ = ‖h‖) ∧
          ∃ Bpos Bneg : WithLp 2 (X × ℝ) ≃ₗ[ℝ] WithLp 2 (X × ℝ),
            (∀ (h : X) (t : ℝ), Bpos (WithLp.toLp 2 (h,t)) =
              fderiv ℝ S pos h + t • N pos) ∧
            (∀ (h : X) (t : ℝ), Bneg (WithLp.toLp 2 (h,t)) =
              fderiv ℝ S neg h + t • N neg) ∧
            Bpos.toLinearMap.det = -((-1 : ℝ) ^ Module.finrank ℝ X) * R.toLinearMap.det ∧
            Bneg.toLinearMap.det = -R.toLinearMap.det := by
  obtain ⟨N, hN, hunit, hout, hreg⟩ := exists_smooth_spherical_bubble_precomp X R
  refine ⟨N, hN, hunit, hout, hreg, ?_⟩
  intro α hα u S pos neg
  let W := WithLp 2 (X × ℝ)
  let um := WithLp.toLp 2 (-α, (0 : ℝ))
  have hu : ‖u‖ = 1 := (WithLp.norm_toLp_fst 2 X ℝ α).trans hα
  have hum : um = -u := by
    change WithLp.toLp 2 (-α, (0 : ℝ)) = WithLp.toLp 2 (-α, -(0 : ℝ))
    rw [neg_zero]
  obtain ⟨hpre, kp, hkp, hkpval⟩ := hreg α hα
  obtain ⟨hpre', km, hkm, hkmval⟩ := hreg (-α) ((norm_neg α).trans hα)
  have hNp : N pos = u := (hpre pos).mpr rfl
  have hNm : N neg = um := (hpre' neg).mpr rfl
  have hconst : ContDiff ℝ ∞ (fun _ : X ↦ u) := contDiff_const
  have hs : ContDiff ℝ ∞ S := hconst.sub ((hconst.inner ℝ hN).smul hN)
  have hval (x : X) := unit_sphere_pole_section_values u (N x) hu (hunit x)
  have hcollar (x : X) (hx : 3 ≤ ‖x‖) : S x = u := by
    apply (hval x).2.2.2
    rw [hout x hx]
    simp [u, WithLp.prod_inner_apply]
  have hzeros (x : X) : S x = 0 ↔ x = pos ∨ x = neg := by
    have hm : N x = -u ↔ x = neg := by rw [← hum]; exact hpre' x
    exact (hval x).2.2.1.trans (or_congr (hpre x) hm)
  have hne : pos ≠ neg := by
    intro he
    have hbad : α = -α := R.symm.injective he
    have hh := congrArg (inner ℝ α) hbad
    change inner ℝ α α = inner ℝ α (-α) at hh
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hα] at hh
    norm_num at hh
  let Dp := (ℝ ∙ u)ᗮ.subtypeL.comp kp.toContinuousLinearEquiv.toContinuousLinearMap
  let Dm := (ℝ ∙ um)ᗮ.subtypeL.comp km.toContinuousLinearEquiv.toContinuousLinearMap
  have hpp : N pos = (1 : ℝ) • u := by rw [one_smul]; exact hNp
  have hmm : N neg = (-1 : ℝ) • u := by rw [neg_one_smul]; exact hNm.trans hum
  have hp : HasFDerivAt S (-Dp) pos := by
    simpa only [neg_smul, one_smul] using
      hasFDerivAt_unit_pole_projection hkp (Eventually.of_forall hunit) hu hpp (Or.inl rfl)
  have hm : HasFDerivAt S Dm neg := by
    simpa only [neg_neg, one_smul] using
      hasFDerivAt_unit_pole_projection hkm (Eventually.of_forall hunit) hu hmm (Or.inr rfl)
  have hdp (h : X) : fderiv ℝ S pos h = -(kp h : W) := DFunLike.congr_fun hp.fderiv h
  have hdm (h : X) : fderiv ℝ S neg h = (km h : W) := DFunLike.congr_fun hm.fderiv h
  refine ⟨hs, fun x ↦ (hval x).2.1, hcollar, hzeros, hne,
    ⟨hp.differentiableAt.hasFDerivAt, fun h ↦ (congrArg norm (hdp h)).trans
      ((norm_neg (kp h : W)).trans (kp.norm_map h))⟩,
    ⟨hm.differentiableAt.hasFDerivAt, fun h ↦ (congrArg norm (hdm h)).trans (km.norm_map h)⟩, ?_⟩
  obtain ⟨Cp, Cm, hCp, hCm, _, _, _, hdetp, hdetm⟩ :=
    exists_stabilized_bubble_pole_blocks_with_determinants α hα 1 zero_lt_one
  let j := WithLp.linearEquiv 2 ℝ (X × ℝ)
  let G₀ := R.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  let G := (j.trans G₀).trans j.symm
  have hdetG : G.toLinearMap.det = R.toLinearMap.det := by
    calc
      _ = G₀.toLinearMap.det := LinearMap.det_conj G₀.toLinearMap j.symm
      _ = _ := by
        change (R.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
        rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hdet (C : W ≃ₗ[ℝ] W) :
      (G.trans C).toLinearMap.det = C.toLinearMap.det * R.toLinearMap.det := by
    change (C.toLinearMap.comp G.toLinearMap).det = _
    rw [LinearMap.det_comp, hdetG]
  have hpack (v b : X) (s t : ℝ) : WithLp.toLp 2 (v + t • b,s) =
      WithLp.toLp 2 (v,s) + t • WithLp.toLp 2 (b,(0 : ℝ)) := by
    change WithLp.toLp 2 (v + t • b,s) = WithLp.toLp 2 (v + t • b,s + t • (0 : ℝ))
    rw [smul_zero, add_zero]
  have hpval (h : X) : fderiv ℝ S pos h = WithLp.toLp 2
      (-(R h - inner ℝ α (R h) • α), -inner ℝ α (R h)) := by
    calc
      _ = -(kp h : W) := hdp h
      _ = -(WithLp.toLp 2 (R h - inner ℝ α (R h) • α, inner ℝ α (R h))) :=
        congrArg Neg.neg (hkpval h)
      _ = _ := rfl
  have hmval (h : X) : fderiv ℝ S neg h = WithLp.toLp 2
      (R h - inner ℝ α (R h) • α, -inner ℝ α (R h)) := by
    rw [hdm, hkmval]
    simp only [inner_neg_left, neg_smul, smul_neg, neg_neg]
  refine ⟨G.trans Cp, G.trans Cm, ?_, ?_, ?_, ?_⟩
  · intro h t
    change Cp (WithLp.toLp 2 (R h,t)) = _
    rw [hCp, hpval, hNp]
    simpa only [inv_one, neg_one_smul, neg_one_mul] using
      hpack (-(R h - inner ℝ α (R h) • α)) α (-inner ℝ α (R h)) t
  · intro h t
    change Cm (WithLp.toLp 2 (R h,t)) = _
    rw [hCm, hmval, hNm]
    simpa only [inv_one, one_smul, neg_one_mul, smul_neg, sub_eq_add_neg] using
      hpack (R h - inner ℝ α (R h) • α) (-α) (-inner ℝ α (R h)) t
  · rw [hdet, hdetp, inv_one]
  · rw [hdet, hdetm, inv_one, one_pow, neg_one_mul]

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology

private abbrev PreEu (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev PreStab (k : ℕ) := WithLp 2 (PreEu k × ℝ)

/-- Pull back one actual local normal bubble by a source isometry fixing its center.
The same fields, normal frame, pole derivatives, and complete pole columns are retained. -/
theorem exists_local_stabilized_normal_bubble_sections_precomp {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ, PreEu n) ∞ M]
    (i : M → PreEu (2*n))
    (hi : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) i m))
    (a : PreEu n → M) (O : Set (PreEu n)) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu n) ∞ a O)
    (A : PreEu n → PreEu (2*n)) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := 𝓘(ℝ, PreEu n)) i (a x))
    (x₀ : PreEu n) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) :
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, PreEu n)) i (a x)
    let last := WithLp.toLp 2 ((0 : PreEu (2*n)), (1 : ℝ))
    ∃ (U : Set (PreEu n)) (L : PreEu n → PreEu n →L[ℝ] PreEu (2*n)) (r : ℝ)
      (α : PreEu n) (Fflat : PreEu n → PreEu (2*n)) (N' S' : PreEu n → PreStab (2*n)),
      let d := r / 12
      let pos := x₀ + d • R.symm α
      let neg := x₀ - d • R.symm α
      let T := fun x (w : PreStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧ ContDiffOn ℝ ∞ L U ∧
      (∀ x ∈ U, ∃ ℓ : PreEu n ≃ₗᵢ[ℝ] ν x, ∀ v, L x v = (ℓ v : PreEu (2*n))) ∧
      0 < r ∧ Metric.closedBall x₀ r ⊆ U ∧
      (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧ ‖α‖ = 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (r / 2), Fflat x = L x α) ∧
      ContDiffOn ℝ ∞ N' O ∧ ContDiffOn ℝ ∞ S' O ∧ (∀ x, ‖N' x‖ = 1) ∧
      (∀ x ∈ O, (N' x).fst ∈ ν x ∧ (S' x).fst ∈ ν x) ∧
      (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
      (∀ x, x ∉ Metric.closedBall x₀ (r / 4) →
        N' x = last ∧ S' x = WithLp.toLp 2 (Fflat x, (0 : ℝ))) ∧
      (∀ x, x ∉ Metric.closedBall x₀ r →
        N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
      pos ∈ Metric.ball x₀ (r / 4) ∧ neg ∈ Metric.ball x₀ (r / 4) ∧ pos ≠ neg ∧
      (∀ x, S' x = 0 ↔ A x = 0 ∨ x = pos ∨ x = neg) ∧
      (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let p := x₀ + d • R.symm (σ • α)
        N' p = T p (WithLp.toLp 2 (σ • α, (0 : ℝ))) ∧
        HasFDerivAt S' (fderiv ℝ S' p) p ∧
        (∀ h, fderiv ℝ S' p h = T p (WithLp.toLp 2
          ((-σ * d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) ∧
          ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧
        Function.Injective (fderiv ℝ S' p) ∧
        (fderiv ℝ S' p).toLinearMap.range =
          (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N' p)ᗮ) ∧
      ∃ Bpos Bneg : PreStab n ≃ₗ[ℝ] PreStab n,
        (∀ (h : PreEu n) (t : ℝ), T pos (Bpos (WithLp.toLp 2 (h, t))) =
          fderiv ℝ S' pos h + t • N' pos) ∧
        (∀ (h : PreEu n) (t : ℝ), T neg (Bneg (WithLp.toLp 2 (h, t))) =
          fderiv ℝ S' neg h + t • N' neg) ∧
        Bpos.toLinearMap.det = -((-d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det ∧
        Bneg.toLinearMap.det = -((d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det := by
  classical
  intro ν last
  let f (x : PreEu n) := x₀ + R (x - x₀)
  let g (x : PreEu n) := x₀ + R.symm (x - x₀)
  have hcancel (v : PreEu n) : x₀ + v - x₀ = v := by abel
  have hf0 : f x₀ = x₀ := by simp [f]
  have hg0 : g x₀ = x₀ := by simp [g]
  have hgf (x : PreEu n) : g (f x) = x := by
    change x₀ + R.symm (x₀ + R (x - x₀) - x₀) = x
    rw [hcancel, R.symm_apply_apply]
    abel
  have hinjf : Function.Injective f := Function.LeftInverse.injective hgf
  have hfadd : f = fun x : PreEu n ↦ R x + (x₀ - R x₀) := by
    funext x
    change x₀ + R (x - x₀) = _
    rw [map_sub]
    abel
  have hgadd : g = fun x : PreEu n ↦ R.symm x + (x₀ - R.symm x₀) := by
    funext x
    change x₀ + R.symm (x - x₀) = _
    rw [map_sub]
    abel
  let Rl := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiff ℝ ∞ f := by
    rw [hfadd]
    exact Rl.contDiff.add contDiff_const
  have hg : ContDiff ℝ ∞ g := by
    rw [hgadd]
    exact R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const
  have hfD (x : PreEu n) : HasFDerivAt f Rl x := by
    rw [hfadd]
    exact Rl.hasFDerivAt.add_const _
  have hdist (x : PreEu n) : dist (f x) x₀ = dist x x₀ := by
    simp only [dist_eq_norm]
    change ‖x₀ + R (x - x₀) - x₀‖ = _
    rw [hcancel, R.norm_map]
  have hball (x : PreEu n) (t : ℝ) : f x ∈ Metric.ball x₀ t ↔ x ∈ Metric.ball x₀ t := by
    simp only [Metric.mem_ball, hdist]
  have hclosed (x : PreEu n) (t : ℝ) : f x ∈ Metric.closedBall x₀ t ↔
      x ∈ Metric.closedBall x₀ t := by simp only [Metric.mem_closedBall, hdist]
  let Oold := g ⁻¹' O
  have hOo : IsOpen Oold := hO.preimage hg.continuous
  have hfO : Set.MapsTo f O Oold := by
    intro x hx
    change g (f x) ∈ O
    rwa [hgf]
  have hAO : ContDiffOn ℝ ∞ (A ∘ g) Oold :=
    hA.comp hg.contDiffOn (fun _ hx ↦ hx)
  have hag : ContMDiffOn 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu n) ∞ (a ∘ g) Oold :=
    ha.comp hg.contMDiff.contMDiffOn (fun _ hx ↦ hx)
  have hAback (x : PreEu n) : (A ∘ g) (f x) = A x := congrArg A (hgf x)
  obtain ⟨V, hV, hxV, hVO, J, Q, hJ, _, hIso, r, χ, e, N, ho⟩ :=
    exists_local_stabilized_normal_bubble_sections_with_pole_ranges i hi hinj (a ∘ g) Oold
      hOo hag (A ∘ g) hAO (fun x hx ↦ hn (g x) hx) x₀
      (by change g x₀ ∈ O; rwa [hg0]) (by change A (g x₀) ≠ 0; rwa [hg0])
  let q := fun x ↦ Q x ((A ∘ g) x)
  let c := ‖q x₀‖⁻¹ • q x₀
  let α := e.symm c
  let δ := r / 12
  let z₀ := fun x : PreEu n ↦ δ⁻¹ • (x - x₀)
  let north := WithLp.toLp 2 ((0 : PreEu n), (1 : ℝ))
  let u := WithLp.toLp 2 (α, (0 : ℝ))
  let P := fun w ↦ u - inner ℝ u (N w) • N w
  let T₀ := fun x (w : PreStab n) ↦ WithLp.toLp 2 (J x (e w.fst), w.snd)
  let F₀ := fun x ↦ @ite (PreEu (2*n)) (x ∈ V) (Classical.propDecidable _)
    (J x (q x + (1 * χ x) • (c - q x))) ((A ∘ g) x)
  let NN := fun x ↦ last + T₀ x (N (z₀ x) - north)
  let SS := fun x ↦ WithLp.toLp 2 (F₀ x, (0 : ℝ)) + T₀ x (P (z₀ x) - u)
  obtain ⟨hr, _, _, hRV, hnz, hα, _, _, _, hreg, hflat, hNN, hSS, hunit,
    hnormal, horth, hdisk, hcollar, hfar, hpoints, hzero, hgerm, hjets,
    Cp, Cm, _, _, _, _, _, hcolp, hcolm, hdetp, hdetm, hranges⟩ := ho
  let U := f ⁻¹' V
  let L := fun x ↦ (J (f x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hν (x : PreEu n) : ν (g (f x)) = ν x := congrArg ν (hgf x)
  have hFU : Set.MapsTo f U V := fun _ hx ↦ hx
  have hLU : ContDiffOn ℝ ∞ L U := (hJ.comp hf.contDiffOn hFU).clm_comp contDiffOn_const
  have hIL (x : PreEu n) (hx : x ∈ U) :
      ∃ l : PreEu n ≃ₗᵢ[ℝ] ν x, ∀ v, L x v = (l v : PreEu (2*n)) := by
    obtain ⟨k, hk, _⟩ := hIso (f x) hx
    let l := (e.trans k).trans (LinearIsometryEquiv.ofEq _ _ (hν x))
    refine ⟨l, fun v ↦ ?_⟩
    exact (hk (e v)).trans (LinearIsometryEquiv.coe_ofEq_apply (hν x) (k (e v))).symm
  have hOmem (x : PreEu n) (hx : x ∈ U) : x ∈ O := by
    have hm := hVO hx
    change g (f x) ∈ O at hm
    rwa [hgf] at hm
  have hjetcomp (x y : PreEu n) (hxy : f x = y)
      (hyj : HasFDerivAt SS (fderiv ℝ SS y) y) :
      HasFDerivAt (SS ∘ f) ((fderiv ℝ SS y).comp Rl) x := by
    have hyj' : HasFDerivAt SS (fderiv ℝ SS y) (f x) := by
      rw [hxy]
      exact hyj
    exact hyj'.comp x (hfD x)
  refine ⟨U, L, r, α, F₀ ∘ f, NN ∘ f, SS ∘ f, ?_⟩
  intro d pos neg T
  have hfPole (b : PreEu n) : f (x₀ + d • R.symm b) = x₀ + d • b := by
    change x₀ + R (x₀ + d • R.symm b - x₀) = _
    rw [hcancel, map_smul, R.apply_symm_apply]
  have hpos : f pos = x₀ + d • α := hfPole α
  have hneg : f neg = x₀ - d • α := by
    simpa only [map_neg, smul_neg, ← sub_eq_add_neg] using hfPole (-α)
  have hposB : pos ∈ Metric.ball x₀ (r / 4) := by
    apply (hball pos _).mp
    rw [hpos]
    exact hpoints.1
  have hnegB : neg ∈ Metric.ball x₀ (r / 4) := by
    apply (hball neg _).mp
    rw [hneg]
    exact hpoints.2.1
  have hne : pos ≠ neg := fun he ↦ hpoints.2.2 (hpos.symm.trans ((congrArg f he).trans hneg))
  have hzp (x : PreEu n) : (f x = x₀ + d • α) ↔ x = pos := by
    rw [← hpos]
    exact hinjf.eq_iff
  have hzm (x : PreEu n) : (f x = x₀ - d • α) ↔ x = neg := by
    rw [← hneg]
    exact hinjf.eq_iff
  refine ⟨hV.preimage hf.continuous, ?_, fun _ hx ↦ hOmem _ hx, hLU, hIL, hr,
    ?_, ?_, hα, ?_, hNN.comp hf.contDiffOn hfO, hSS.comp hf.contDiffOn hfO,
    fun x ↦ hunit (f x), ?_, fun x ↦ horth (f x), ?_, ?_,
    hposB, hnegB, hne, ?_, ?_, ?_, ?_⟩
  · change f x₀ ∈ V
    rwa [hf0]
  · intro x hx
    exact hRV ((hclosed x r).mpr hx)
  · intro x hx he
    exact hnz (f x) ((hclosed x r).mpr hx) ((hAback x).trans he)
  · intro x hx
    change F₀ (f x) = J (f x) (e (e.symm c))
    rw [e.apply_symm_apply]
    exact hflat (f x) ((hclosed x _).mpr hx)
  · intro x hx
    change (NN (f x)).fst ∈ ν x ∧ (SS (f x)).fst ∈ ν x
    rw [← hν x]
    exact hnormal (f x) (hfO hx)
  · intro x hx
    exact hcollar (f x) (fun hm ↦ hx ((hclosed x _).mp hm))
  · intro x hx
    obtain ⟨h1, h2⟩ := hfar (f x) (fun hm ↦ hx ((hclosed x _).mp hm))
    exact ⟨h1, h2.trans (congrArg (fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v, (0 : ℝ)))
      (hAback x))⟩
  · intro x
    have he := hzero (f x)
    change SS (f x) = 0 ↔ (A ∘ g) (f x) = 0 ∨ f x = x₀ + d • α ∨ f x = x₀ - d • α at he
    rw [hAback, hzp, hzm] at he
    exact he
  · intro y hy
    have he := hgerm (f y) ((hAback y).trans hy)
    filter_upwards [hf.continuous.continuousAt.eventually he] with x hx
    exact ⟨hx.1, hx.2.trans (congrArg (fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v, (0 : ℝ)))
      (hAback x))⟩
  · intro σ hσ p
    let y := x₀ + d • (σ • α)
    have hfy : f p = y := hfPole (σ • α)
    have hb : ‖σ • α‖ = 1 := by
      rcases hσ with h | h
      · simpa only [h, one_smul] using hα
      · simpa only [h, neg_one_smul, norm_neg] using hα
    have hy₄ : y ∈ Metric.ball x₀ (r / 4) := by
      change x₀ + d • (σ • α) ∈ _
      rcases hσ with h | h
      · simpa only [h, one_smul] using hpoints.1
      · simpa only [h, neg_one_smul, smul_neg, ← sub_eq_add_neg] using hpoints.2.1
    have hy₂ : y ∈ Metric.closedBall x₀ (r / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2) hy₄)
    have hd : 0 < d := div_pos hr (by norm_num)
    have hzy : z₀ y = σ • α := by
      change d⁻¹ • (x₀ + d • (σ • α) - x₀) = σ • α
      rw [hcancel, inv_smul_smul₀ hd.ne']
    have hbN : N (z₀ y) = WithLp.toLp 2 (σ • α, (0 : ℝ)) :=
      ((hreg (σ • α) hb).1 (z₀ y)).mpr hzy
    have hj := hjetcomp p y hfy (hjets σ hσ).1
    have hv (h : PreEu n) : fderiv ℝ (SS ∘ f) p h = fderiv ℝ SS y (R h) :=
      DFunLike.congr_fun hj.fderiv h
    have hT (w : PreStab n) : T₀ y w = T p w := congrArg (fun x ↦ T₀ x w) hfy.symm
    refine ⟨?_, hj.differentiableAt.hasFDerivAt, ?_, ?_, ?_⟩
    · change NN (f p) = T₀ (f p) (WithLp.toLp 2 (σ • α, (0 : ℝ)))
      rw [hfy]
      exact (hdisk y hy₂).1.trans (congrArg (T₀ y) hbN)
    · intro h
      obtain ⟨hraw, hnorm⟩ := (hjets σ hσ).2.1 (R h)
      exact ⟨(hv h).trans (hraw.trans (hT _)),
        (congrArg norm (hv h)).trans (hnorm.trans (congrArg (fun t : ℝ ↦ d⁻¹*t) (R.norm_map h)))⟩
    · intro v w he
      apply R.injective
      apply (hjets σ hσ).2.2
      exact (hv v).symm.trans (he.trans (hv w))
    · have hνy : ν (g y) = ν p := by rw [← hfy, hgf]
      calc
        (fderiv ℝ (SS ∘ f) p).toLinearMap.range = (fderiv ℝ SS y).toLinearMap.range := by
          rw [hj.fderiv]
          exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr R.surjective)
        _ = (ν (g y)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓
            (ℝ ∙ NN y)ᗮ := hranges σ hσ
        _ = (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓
            (ℝ ∙ (NN ∘ f) p)ᗮ := by
          change _ = _ ⊓ (ℝ ∙ NN (f p))ᗮ
          rw [hνy, hfy]
  · let j := WithLp.linearEquiv 2 ℝ (PreEu n × ℝ)
    let G₀ := R.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
    let G := (j.trans G₀).trans j.symm
    have hdetG : G.toLinearMap.det = R.toLinearEquiv.toLinearMap.det := by
      calc
        _ = G₀.toLinearMap.det := LinearMap.det_conj G₀.toLinearMap j.symm
        _ = _ := by
          change (R.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
          rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    have hdet (C : PreStab n ≃ₗ[ℝ] PreStab n) :
        (G.trans C).toLinearMap.det = C.toLinearMap.det * R.toLinearEquiv.toLinearMap.det := by
      change (C.toLinearMap.comp G.toLinearMap).det = _
      rw [LinearMap.det_comp, hdetG]
    have hpj : HasFDerivAt SS (fderiv ℝ SS (x₀ + d • α)) (x₀ + d • α) := by
      simpa only [one_smul] using (hjets 1 (Or.inl rfl)).1
    have hmj : HasFDerivAt SS (fderiv ℝ SS (x₀ - d • α)) (x₀ - d • α) := by
      simpa only [neg_one_smul, smul_neg, ← sub_eq_add_neg] using (hjets (-1) (Or.inr rfl)).1
    have hpD := (hjetcomp pos (x₀ + d • α) hpos hpj).fderiv
    have hmD := (hjetcomp neg (x₀ - d • α) hneg hmj).fderiv
    refine ⟨G.trans Cp, G.trans Cm, ?_, ?_, ?_, ?_⟩
    · intro h t
      change T₀ (f pos) (Cp (WithLp.toLp 2 (R h, t))) = fderiv ℝ (SS ∘ f) pos h + t • NN (f pos)
      rw [hpos, hpD]
      exact hcolp (R h) t
    · intro h t
      change T₀ (f neg) (Cm (WithLp.toLp 2 (R h, t))) = fderiv ℝ (SS ∘ f) neg h + t • NN (f neg)
      rw [hneg, hmD]
      exact hcolm (R h) t
    · rw [hdet, hdetp, finrank_euclideanSpace_fin]
    · rw [hdet, hdetm, finrank_euclideanSpace_fin]

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology

/-- The full tangent, pole-derivative, and normal columns of one reparameterized
bubble are compared in its actual tangent-normal frame at the positive pole. -/
theorem exists_fixed_chart_stabilized_normal_bubble_precomp_with_pole_determinants
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ, PreEu n) ∞ M] (i : M → PreEu (2*n))
    (hi : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ s)
    (hn : ∀ m, s m ∈ normalSpace (I := 𝓘(ℝ, PreEu n)) i m) (m₀ : M)
    (hs₀ : s m₀ ≠ 0) (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) :
    let κ := extChartAt 𝓘(ℝ, PreEu n) m₀
    let x₀ := κ m₀
    let A := s ∘ κ.symm
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, PreEu n)) i (κ.symm x)
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v, (0 : ℝ))
    let last := WithLp.toLp 2 ((0 : PreEu (2*n)), (1 : ℝ))
    ∃ (r : ℝ) (α : PreEu n) (N' S' : PreEu n → PreStab (2*n)),
      let d := r / 12
      let pos := x₀ + d • R.symm α
      let neg := x₀ - d • R.symm α
      0 < r ∧ ‖α‖ = 1 ∧ Metric.closedBall x₀ r ⊆ κ.target ∧
      (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧
      ContDiffOn ℝ ∞ N' κ.target ∧ ContDiffOn ℝ ∞ S' κ.target ∧ (∀ x, ‖N' x‖ = 1) ∧
      (∀ x ∈ κ.target, (N' x).fst ∈ ν x ∧ (S' x).fst ∈ ν x) ∧
      (∀ x, inner ℝ (S' x) (N' x) = 0) ∧
      (∀ x, x ∉ Metric.closedBall x₀ r → N' x = last ∧ S' x = hor (A x)) ∧
      pos ∈ Metric.ball x₀ (r / 4) ∧ neg ∈ Metric.ball x₀ (r / 4) ∧ pos ≠ neg ∧
      κ.symm pos ≠ κ.symm neg ∧ A pos ≠ 0 ∧ A neg ≠ 0 ∧
      (∀ x, S' x = 0 ↔ A x = 0 ∨ x = pos ∨ x = neg) ∧
      (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, N' x = last ∧ S' x = hor (A x)) ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let p := x₀ + d • R.symm (σ • α)
        HasFDerivAt S' (fderiv ℝ S' p) p ∧
        (∀ h, ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧
        Function.Injective (fderiv ℝ S' p) ∧ (fderiv ℝ S' p).toLinearMap.range =
          (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N' p)ᗮ) ∧
      ∃ (ℓpos : PreEu n ≃ₗᵢ[ℝ] ν pos)
        (E : (PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n))
        (Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) (ρ : ℝ),
        let detAt := fun F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n) ↦
          (E.symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
        (∀ (v : PreEu n) (w : PreStab n),
          E (v, w) = WithLp.toLp 2 («D» pos v + (ℓpos w.fst : PreEu (2*n)), w.snd)) ∧
        N' pos = hor (ℓpos α : PreEu (2*n)) ∧
        (∀ h, fderiv ℝ S' pos h = WithLp.toLp 2
          ((ℓpos ((-d⁻¹) • (R h - inner ℝ α (R h) • α)) : PreEu (2*n)),
            -d⁻¹ * inner ℝ α (R h))) ∧
        (∀ (v h : PreEu n) (t : ℝ), Fp (v, WithLp.toLp 2 (h, t)) =
          hor («D» pos v) + fderiv ℝ S' pos h + t • N' pos) ∧
        (∀ (v h : PreEu n) (t : ℝ), Fm (v, WithLp.toLp 2 (h, t)) =
          hor («D» neg v) + fderiv ℝ S' neg h + t • N' neg) ∧
        0 < ρ ∧ detAt Fp = -((-d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det ∧
        detAt Fm = ρ * (-((d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det) ∧
        detAt Fp ≠ 0 ∧ detAt Fm ≠ 0 ∧ detAt Fm = ρ * ((-1 : ℝ)^n * detAt Fp) := by
  classical
  intro κ x₀ A «D» ν hor last
  have hO : IsOpen κ.target := isOpen_extChartAt_target (I := 𝓘(ℝ, PreEu n)) m₀
  have ha : ContMDiffOn 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu n) ∞ κ.symm κ.target :=
    contMDiffOn_extChartAt_symm m₀
  have hA : ContDiffOn ℝ ∞ A κ.target := (hs.comp_contMDiffOn ha).contDiffOn
  have h₀ : A x₀ ≠ 0 := by
    change s ((extChartAt 𝓘(ℝ, PreEu n) m₀).symm
      (extChartAt 𝓘(ℝ, PreEu n) m₀ m₀)) ≠ 0
    rwa [extChartAt_to_inv]
  obtain ⟨U, L, r, α, Fflat, N', S', hfields⟩ :=
    exists_local_stabilized_normal_bubble_sections_precomp i hi hinj κ.symm κ.target hO
      ha A hA (fun x _ ↦ hn (κ.symm x)) x₀ (mem_extChartAt_target m₀) h₀ R
  obtain ⟨hU, _, hUO, hL, hIL, hr, hRU, hknz, hα, _, hN, hS, hunit,
    hnormal, horth, _, hout, hpb, hmb, hne, hzero, hgerm, hjets,
    Bp, Bm, hCp, hCm, hdetp, hdetm⟩ := hfields
  refine ⟨r, α, N', S', ?_⟩
  intro d pos neg
  let T := fun x (w : PreStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
  let K := Metric.closedBall x₀ (r / 2)
  have hsmall : Metric.ball x₀ (r / 4) ⊆ K :=
    (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2)).trans Metric.ball_subset_closedBall
  have hKR : K ⊆ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (half_le_self hr.le)
  have hKU : K ⊆ U := hKR.trans hRU
  have hpk : pos ∈ K := hsmall hpb
  have hmk : neg ∈ K := hsmall hmb
  have hmaterial : κ.symm pos ≠ κ.symm neg := by
    intro he
    exact hne ((κ.right_inv (hUO (hKU hpk))).symm.trans
      ((congrArg (fun m ↦ κ m) he).trans (κ.right_inv (hUO (hKU hmk)))))
  refine ⟨hr, hα, hRU.trans hUO, hknz, hN, hS, hunit, hnormal, horth, hout,
    hpb, hmb, hne, hmaterial, hknz pos (hKR hpk), hknz neg (hKR hmk),
    hzero, hgerm, ?_, ?_⟩
  · intro σ hσ p
    have hj := hjets σ hσ
    exact ⟨hj.2.1, fun h ↦ (hj.2.2.1 h).2, hj.2.2.2.1, hj.2.2.2.2⟩
  · obtain ⟨ℓpos, hℓpos⟩ := hIL pos (hKU hpk)
    let J := fun x ↦ (L x).comp ℓpos.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hJ : ContDiffOn ℝ ∞ J U := hL.clm_comp contDiffOn_const
    have hk (x : PreEu n) (hx : x ∈ U) : ∃ k : ν pos ≃ₗᵢ[ℝ] ν x,
        ∀ v : ν pos, J x v = (k v : PreEu (2*n)) := by
      obtain ⟨l, hl⟩ := hIL x hx
      exact ⟨ℓpos.symm.trans l, fun v ↦ hl (ℓpos.symm v)⟩
    obtain ⟨Φ, hΦ, hΦraw, hΦbij⟩ := exists_fixed_chart_stabilized_tangent_normal_frame
      i hi hinj m₀ U hU hUO (ν pos) ℓpos J hJ hk
    have hΦval (x v : PreEu n) (w : PreStab n) :
        Φ x (v,w) = WithLp.toLp 2 («D» x v + L x w.fst, w.snd) := by
      rw [hΦraw]
      change WithLp.toLp 2 («D» x v + L x (ℓpos.symm (ℓpos w.fst)), w.snd) = _
      rw [ℓpos.symm_apply_apply]
    have hsplit (x v : PreEu n) (w : PreStab n) : Φ x (v,w) = hor («D» x v) + T x w := by
      rw [hΦval]
      change WithLp.toLp 2 («D» x v + L x w.fst, w.snd) =
        WithLp.toLp 2 («D» x v + L x w.fst, (0 : ℝ) + w.snd)
      rw [zero_add]
    let detR := R.toLinearEquiv.toLinearMap.det
    have hcancel : (-1 : ℝ)^n * (-d⁻¹)^n = (d⁻¹)^n := by
      rw [← mul_pow, neg_one_mul, neg_neg]
    have hcoef : (-1 : ℝ)^n * (-((-d⁻¹)^n) * detR) = -((d⁻¹)^n) * detR := by
      calc
        _ = -(((-1 : ℝ)^n) * (-d⁻¹)^n) * detR := by ring
        _ = _ := by rw [hcancel]
    have hpar : Bm.toLinearMap.det = (-1 : ℝ)^n * Bp.toLinearMap.det := by
      rw [hdetm, hdetp, hcoef]
    obtain ⟨E, Fp, Fm, ρ, hE, hFp, hFm, hρ, hfactor, hnzp, hnzm⟩ :=
      exists_connected_stabilized_pole_blocks K (convex_closedBall x₀ (r / 2)).isPreconnected
        Φ (hΦ.mono hKU) (fun x hx ↦ (hΦbij x (hKU hx)).2.2) pos neg hpk hmk Bp Bm hpar
    refine ⟨ℓpos, E, Fp, Fm, ρ, ?_⟩
    intro detAt
    have hanchor (v : PreEu n) (w : PreStab n) :
        E (v,w) = WithLp.toLp 2 («D» pos v + (ℓpos w.fst : PreEu (2*n)), w.snd) := by
      calc
        E (v,w) = Φ pos (v,w) := DFunLike.congr_fun hE (v,w)
        _ = WithLp.toLp 2 («D» pos v + L pos w.fst, w.snd) := hΦval pos v w
        _ = _ := by rw [hℓpos w.fst]
    have hTpos (w : PreStab n) : T pos w =
        WithLp.toLp 2 ((ℓpos w.fst : PreEu (2*n)), w.snd) :=
      congrArg (fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v, w.snd)) (hℓpos w.fst)
    have hNpos : N' pos = hor (ℓpos α : PreEu (2*n)) := by
      have he : N' pos = T pos (WithLp.toLp 2 (α, (0 : ℝ))) := by
        simpa only [one_smul] using (hjets 1 (Or.inl rfl)).1
      exact he.trans (hTpos _)
    have hDpos (h : PreEu n) : fderiv ℝ S' pos h = WithLp.toLp 2
        ((ℓpos ((-d⁻¹) • (R h - inner ℝ α (R h) • α)) : PreEu (2*n)),
          -d⁻¹ * inner ℝ α (R h)) := by
      have he : fderiv ℝ S' pos h = T pos (WithLp.toLp 2
          ((-d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) := by
        simpa only [one_smul, neg_one_mul] using ((hjets 1 (Or.inl rfl)).2.2.1 h).1
      exact he.trans (hTpos _)
    have hcolp (h : PreEu n) (t : ℝ) :
        T pos (Bp (WithLp.toLp 2 (h, t))) = fderiv ℝ S' pos h + t • N' pos := hCp h t
    have hcolm (h : PreEu n) (t : ℝ) :
        T neg (Bm (WithLp.toLp 2 (h, t))) = fderiv ℝ S' neg h + t • N' neg := hCm h t
    have hfullp (v h : PreEu n) (t : ℝ) : Fp (v, WithLp.toLp 2 (h, t)) =
        hor («D» pos v) + fderiv ℝ S' pos h + t • N' pos := by
      rw [hFp, hsplit, hcolp, add_assoc]
    have hfullm (v h : PreEu n) (t : ℝ) : Fm (v, WithLp.toLp 2 (h, t)) =
        hor («D» neg v) + fderiv ℝ S' neg h + t • N' neg := by
      rw [hFm, hsplit, hcolm, add_assoc]
    have hcenter : E.symm.toLinearEquiv.toLinearMap.comp Fp.toLinearMap =
        (LinearMap.id : PreEu n →ₗ[ℝ] PreEu n).prodMap Bp.toLinearMap := by
      apply LinearMap.ext
      rintro ⟨v, w⟩
      change E.symm (Fp (v, w)) = (v, Bp w)
      calc
        E.symm (Fp (v, w)) = E.symm (Φ pos (v, Bp w)) :=
          congrArg (fun z ↦ E.symm z) (hFp v w)
        _ = E.symm (E (v, Bp w)) := congrArg (fun z ↦ E.symm z)
          (DFunLike.congr_fun hE (v, Bp w)).symm
        _ = (v, Bp w) := E.symm_apply_apply _
    have hphysicalModel : detAt Fp = Bp.toLinearMap.det := by
      change (E.symm.toLinearEquiv.toLinearMap.comp Fp.toLinearMap).det = _
      rw [hcenter, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    have hphysicalPos : detAt Fp = -((-d⁻¹)^n) * detR := hphysicalModel.trans hdetp
    have hphysicalNeg : detAt Fm = ρ * (-((d⁻¹)^n) * detR) := by
      calc
        _ = ρ * ((-1 : ℝ)^n * detAt Fp) := hfactor
        _ = _ := by rw [hphysicalPos, hcoef]
    exact ⟨hanchor, hNpos, hDpos, hfullp, hfullm, hρ, hphysicalPos, hphysicalNeg,
      hnzp, hnzm, hfactor⟩

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress

open scoped ContDiff Topology

private theorem bubble_family_corrected_field {n k j : ℕ}
    {U O K : Set (PreEu n)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (T : PreEu n → PreStab k →L[ℝ] PreStab j) (hT : ContDiffOn ℝ ∞ T U)
    (z : PreEu n → PreEu n) (hz : ContDiff ℝ ∞ z) (hfar : ∀ x, x ∉ K → 3 ≤ ‖z x‖)
    (v : PreEu n → PreStab k) (hv : ContDiff ℝ ∞ v) (c : PreStab k)
    (hout : ∀ w, 3 ≤ ‖w‖ → v w = c) (V : PreEu n → PreStab j) (hV : ContDiffOn ℝ ∞ V O)
    (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) :
    let V' := fun x ↦ V x + T x (v (R (z x)) - v (z x))
    ContDiffOn ℝ ∞ V' O ∧ (∀ x, x ∉ K → V' x = V x) ∧
      ∀ x, V x = T x (v (z x)) → V' x = T x (v (R (z x))) := by
  intro V'
  have hR : ContDiff ℝ ∞ (fun w ↦ R w) := R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hdiff : ContDiff ℝ ∞ (fun x ↦ v (R (z x)) - v (z x)) :=
    (hv.comp (hR.comp hz)).sub (hv.comp hz)
  have hzero (x : PreEu n) (hx : x ∉ K) : v (R (z x)) - v (z x) = 0 := by
    have hfar' : 3 ≤ ‖R (z x)‖ := by rw [R.norm_map]; exact hfar x hx
    rw [hout _ hfar', hout _ (hfar x hx), sub_self]
  refine ⟨hV.add (contDiffOn_apply_of_eq_zero_off_closed hU hK hKU T _ hT hdiff.contDiffOn hzero), ?_, ?_⟩
  · intro x hx
    change V x + T x (v (R (z x)) - v (z x)) = V x
    rw [hzero x hx, map_zero, add_zero]
  · intro x hx
    change V x + T x (v (R (z x)) - v (z x)) = _
    rw [hx, map_sub]
    abel

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress

open Filter
open scoped ContDiff Topology RealInnerProductSpace

private theorem hasFDerivAt_stabilized_normal_bubble_section_precomp_at_pole {n : ℕ}
    (N : PreEu n → PreStab n) (S' : PreEu n → PreStab (2*n))
    (L : PreEu n → PreEu n →L[ℝ] PreEu (2*n)) (x₀ α : PreEu n) (d σ : ℝ)
    (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) (hd : 0 < d) (hα : ‖α‖ = 1)
    (hσ : σ = 1 ∨ σ = -1) (hunit : ∀ w, ‖N w‖ = 1) :
    let b := σ • α
    let p := x₀ + d • R.symm b
    let z := fun x ↦ d⁻¹ • (x - x₀)
    let u := WithLp.toLp 2 (α, (0 : ℝ))
    let P := fun w ↦ u - inner ℝ u (N w) • N w
    let T := fun x (w : PreStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
    N b = WithLp.toLp 2 (b, (0 : ℝ)) →
    (∃ k : PreEu n ≃ₗᵢ[ℝ] (ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ,
      HasFDerivAt N ((ℝ ∙ WithLp.toLp 2 (b, (0 : ℝ)))ᗮ.subtypeL.comp
        k.toContinuousLinearEquiv.toContinuousLinearMap) b ∧
      ∀ h, (k h : PreStab n) = WithLp.toLp 2 (h - inner ℝ b h • b, inner ℝ b h)) →
    DifferentiableAt ℝ L p → (∀ v, ‖L p v‖ = ‖v‖) →
    S' =ᶠ[𝓝 p] (fun x ↦ T x (P (R (z x)))) →
    HasFDerivAt S' (fderiv ℝ S' p) p ∧
      (∀ h, fderiv ℝ S' p h = T p (WithLp.toLp 2
        ((-σ * d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) ∧
        ‖fderiv ℝ S' p h‖ = d⁻¹ * ‖h‖) ∧ Function.Injective (fderiv ℝ S' p) := by
  intro b p z u P T hpole hreg hL hLnorm hgerm
  let y := x₀ + d • b
  let f (x : PreEu n) := R x + (x₀ - R x₀)
  let g (x : PreEu n) := R.symm x + (x₀ - R.symm x₀)
  let Rl := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hfD (x : PreEu n) : HasFDerivAt f Rl x :=
    Rl.hasFDerivAt.add_const (x₀ - R x₀)
  have hgD (x : PreEu n) : HasFDerivAt g R.symm.toContinuousLinearEquiv.toContinuousLinearMap x :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const (x₀ - R.symm x₀)
  have hgf (x : PreEu n) : g (f x) = x := by
    simp only [f, g, map_add, map_sub, R.symm_apply_apply]
    abel
  have hfp : f p = y := by
    change R (x₀ + d • R.symm b) + (x₀ - R x₀) = x₀ + d • b
    simp only [map_add, map_smul, R.apply_symm_apply]
    abel
  have hgy : g y = p := (congrArg g hfp.symm).trans (hgf p)
  have hzg (w : PreEu n) : R (z (g w)) = z w := by
    change R (d⁻¹ • (R.symm w + (x₀ - R.symm x₀) - x₀)) = d⁻¹ • (w - x₀)
    simp only [map_smul, map_sub, map_add, R.apply_symm_apply]
    apply congrArg (fun v : PreEu n ↦ d⁻¹ • v)
    abel
  have hLo : DifferentiableAt ℝ (L ∘ g) y := by
    have h : DifferentiableAt ℝ L (g y) := by rw [hgy]; exact hL
    exact h.comp y (hgD y).differentiableAt
  have hNo (v : PreEu n) : ‖(L ∘ g) y v‖ = ‖v‖ := by
    change ‖L (g y) v‖ = ‖v‖
    rw [hgy, hLnorm]
  have ht : Filter.Tendsto g (𝓝 y) (𝓝 p) := by
    rw [← hgy]
    exact (hgD y).continuousAt
  have ho : (S' ∘ g) =ᶠ[𝓝 y] (fun w ↦ T (g w) (P (z w))) := by
    filter_upwards [hgerm.comp_tendsto ht] with w hw
    change S' (g w) = T (g w) (P (R (z (g w)))) at hw
    exact hw.trans (congrArg (fun v ↦ T (g w) (P v)) (hzg w))
  obtain ⟨hs, hv, hi⟩ := hasFDerivAt_stabilized_normal_bubble_section_at_pole
    N (S' ∘ g) (L ∘ g) x₀ α d σ hd hα hσ hunit hpole hreg hLo hNo ho
  let Do := fderiv ℝ (S' ∘ g) y
  have hs' : HasFDerivAt (S' ∘ g) Do (f p) := by rw [hfp]; exact hs
  have hchain : HasFDerivAt S' (Do.comp Rl) p :=
    (hs'.comp p (hfD p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun x ↦ (congrArg S' (hgf x)).symm))
  refine ⟨hchain.differentiableAt.hasFDerivAt, ?_, ?_⟩
  · intro h
    have hval := hv (R h)
    change Do (R h) = T (g y) (WithLp.toLp 2
      ((-σ * d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) ∧
      ‖Do (R h)‖ = d⁻¹ * ‖R h‖ at hval
    rw [hgy, R.norm_map] at hval
    rw [hchain.fderiv]
    exact hval
  · rw [hchain.fderiv]
    exact hi.comp R.injective

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology

/-- A single normal chart and bubble support a family indexed by all source isometries.
The background field, frame, radius, and old-zero neighborhoods are common to the family. -/
theorem exists_local_stabilized_normal_bubble_family {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ, PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) i m))
    (a : PreEu n → M) (O : Set (PreEu n)) (hO : IsOpen O)
    (ha : ContMDiffOn 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu n) ∞ a O)
    (A : PreEu n → PreEu (2*n)) (hA : ContDiffOn ℝ ∞ A O)
    (hn : ∀ x ∈ O, A x ∈ normalSpace (I := 𝓘(ℝ, PreEu n)) i (a x))
    (x₀ : PreEu n) (hx₀ : x₀ ∈ O) (h₀ : A x₀ ≠ 0) :
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, PreEu n)) i (a x)
    let last := WithLp.toLp 2 ((0 : PreEu (2*n)), (1 : ℝ))
    ∃ (U : Set (PreEu n)) (L : PreEu n → PreEu n →L[ℝ] PreEu (2*n)) (r : ℝ)
      (α : PreEu n) (Fflat : PreEu n → PreEu (2*n))
      (N' S' : (PreEu n ≃ₗᵢ[ℝ] PreEu n) → PreEu n → PreStab (2*n)),
      let d := r / 12
      let T := fun x (w : PreStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧ ContDiffOn ℝ ∞ L U ∧
      (∀ x ∈ U, ∃ l : PreEu n ≃ₗᵢ[ℝ] ν x, ∀ v, L x v = (l v : PreEu (2*n))) ∧
      0 < r ∧ Metric.closedBall x₀ r ⊆ U ∧
      (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧ ‖α‖ = 1 ∧
      (∀ x ∈ Metric.closedBall x₀ (r / 2), Fflat x = L x α) ∧
      (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, ∀ R,
        N' R x = last ∧ S' R x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
      ∀ R : PreEu n ≃ₗᵢ[ℝ] PreEu n,
        let pos := x₀ + d • R.symm α
        let neg := x₀ - d • R.symm α
        ContDiffOn ℝ ∞ (N' R) O ∧ ContDiffOn ℝ ∞ (S' R) O ∧
        (∀ x, ‖N' R x‖ = 1) ∧
        (∀ x ∈ O, (N' R x).fst ∈ ν x ∧ (S' R x).fst ∈ ν x) ∧
        (∀ x, inner ℝ (S' R x) (N' R x) = 0) ∧
        (∀ x, x ∉ Metric.closedBall x₀ (r / 4) →
          N' R x = last ∧ S' R x = WithLp.toLp 2 (Fflat x, (0 : ℝ))) ∧
        (∀ x, x ∉ Metric.closedBall x₀ r →
          N' R x = last ∧ S' R x = WithLp.toLp 2 (A x, (0 : ℝ))) ∧
        pos ∈ Metric.ball x₀ (r / 4) ∧ neg ∈ Metric.ball x₀ (r / 4) ∧ pos ≠ neg ∧
        (∀ x, S' R x = 0 ↔ A x = 0 ∨ x = pos ∨ x = neg) ∧
        (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          let p := x₀ + d • R.symm (σ • α)
          N' R p = T p (WithLp.toLp 2 (σ • α, (0 : ℝ))) ∧
          HasFDerivAt (S' R) (fderiv ℝ (S' R) p) p ∧
          (∀ h, fderiv ℝ (S' R) p h = T p (WithLp.toLp 2
            ((-σ * d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) ∧
            ‖fderiv ℝ (S' R) p h‖ = d⁻¹ * ‖h‖) ∧
          Function.Injective (fderiv ℝ (S' R) p) ∧
          (fderiv ℝ (S' R) p).toLinearMap.range =
            (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N' R p)ᗮ) ∧
        ∃ Bpos Bneg : PreStab n ≃ₗ[ℝ] PreStab n,
          (∀ (h : PreEu n) (t : ℝ), T pos (Bpos (WithLp.toLp 2 (h, t))) =
            fderiv ℝ (S' R) pos h + t • N' R pos) ∧
          (∀ (h : PreEu n) (t : ℝ), T neg (Bneg (WithLp.toLp 2 (h, t))) =
            fderiv ℝ (S' R) neg h + t • N' R neg) ∧
          Bpos.toLinearMap.det = -((-d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det ∧
          Bneg.toLinearMap.det = -((d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det := by
  classical
  intro ν last
  obtain ⟨U,hU,hxU,hUO,J,Q,hJ,_,hIso,r,χ,e,N,ho⟩ :=
    exists_local_stabilized_normal_bubble_sections_with_pole_ranges i hi hinj a O hO ha A hA hn x₀ hx₀ h₀
  let q := fun x ↦ Q x (A x)
  let c := ‖q x₀‖⁻¹ • q x₀
  let α := e.symm c
  let δ := r / 12
  let z := fun x : PreEu n ↦ δ⁻¹ • (x-x₀)
  let north := WithLp.toLp 2 ((0:PreEu n),(1:ℝ))
  let u := WithLp.toLp 2 (α,(0:ℝ))
  let P := fun w ↦ u-inner ℝ u (N w) • N w
  let L := fun x ↦ (J x).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let Tlin := stabilizedNormalChartMap e J
  let Fflat := fun x ↦ @ite (PreEu (2*n)) (x∈U) (Classical.propDecidable _)
    (J x (q x + (1 * χ x) • (c - q x))) (A x)
  let NN := fun x ↦ last + Tlin x (N (z x)-north)
  let SS := fun x ↦ WithLp.toLp 2 (Fflat x,(0:ℝ)) + Tlin x (P (z x)-u)
  obtain ⟨hr,_,_,hRU,hknz,hα,hN,hunit,houtN,hreg,hflat,hNN,hSS,hnorm,
    hmem,horth,hdisk,hcollar,hfar,hpoints0,hzeros0,_,_,
    Cp,Cm,hCp,hCm,_,_,_,_,_,hdetp,hdetm,_⟩ := ho
  have hLU : ContDiffOn ℝ ∞ L U := hJ.clm_comp contDiffOn_const
  have hIL (x : PreEu n) (hx : x∈U) : ∃ l : PreEu n ≃ₗᵢ[ℝ] ν x,
      ∀v, L x v=(l v : PreEu (2*n)) := by
    obtain ⟨k,hk,_⟩ := hIso x hx
    exact ⟨e.trans k, fun v ↦ hk (e v)⟩
  obtain ⟨hT,hTv⟩ := stabilizedNormalChartMap_spec e J hJ ν (by
    intro x hx
    obtain ⟨k,hk,_⟩ := hIso x hx
    exact ⟨k,hk⟩)
  obtain ⟨hP,hPorth,houtP,hPzero⟩ := sphericalBubblePoleSection_values
    N hN hunit houtN (fun b hb ↦ (hreg b hb).1) α hα
  obtain ⟨hd,_,hfarZ,hcoord,hpoints⟩ := scaledBubbleCoordinates x₀ hr
  let K := Metric.closedBall x₀ (r/4)
  let «D» := Metric.closedBall x₀ (r/2)
  have hKD : K⊆«D» := Metric.closedBall_subset_closedBall (by linarith)
  have hDR : «D»⊆Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (half_le_self hr.le)
  have hDU : «D»⊆U := hDR.trans hRU
  have hz : ContDiff ℝ ∞ z := by
    change ContDiff ℝ ∞ (fun x : PreEu n ↦ δ⁻¹ • (x-x₀))
    have hc : ContDiff ℝ ∞ (fun _ : PreEu n ↦ δ⁻¹) := contDiff_const
    exact hc.smul (contDiff_id.sub (contDiff_const (c := x₀)))
  let Nnew (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) := fun x ↦ NN x + Tlin x (N (R (z x)) - N (z x))
  let Snew (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) := fun x ↦ SS x + Tlin x (P (R (z x)) - P (z x))
  have hNc (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) := bubble_family_corrected_field hU
    Metric.isClosed_closedBall (hKD.trans hDU) Tlin hT z hz hfarZ N hN north houtN NN hNN R
  have hSc (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) := bubble_family_corrected_field hU
    Metric.isClosed_closedBall (hKD.trans hDU) Tlin hT z hz hfarZ P hP u houtP SS hSS R
  have hout (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) (x : PreEu n) (hx : x∉K) :
      Nnew R x=NN x ∧ Snew R x=SS x := ⟨(hNc R).2.1 x hx,(hSc R).2.1 x hx⟩
  have hinside (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) (x : PreEu n) (hx : x∈«D») :
      Nnew R x=Tlin x (N (R (z x))) ∧ Snew R x=Tlin x (P (R (z x))) :=
    ⟨(hNc R).2.2 x (hdisk x hx).1,(hSc R).2.2 x (hdisk x hx).2⟩
  have hOutside (R : PreEu n ≃ₗᵢ[ℝ] PreEu n) (x : PreEu n) (hx : x∉Metric.closedBall x₀ r) :
      Nnew R x=last ∧ Snew R x=WithLp.toLp 2 (A x,(0:ℝ)) := by
    have h := hout R x (fun hk ↦ hx (hDR (hKD hk)))
    exact ⟨h.1.trans (hfar x hx).1,h.2.trans (hfar x hx).2⟩
  have hzeroOuter (x : PreEu n) (hx : x∉K) : SS x=0 ↔ A x=0 := by
    have hp : x ≠ x₀+δ • α := by
      rintro rfl
      exact hx (Metric.ball_subset_closedBall hpoints0.1)
    have hm : x ≠ x₀-δ • α := by
      rintro rfl
      exact hx (Metric.ball_subset_closedBall hpoints0.2.1)
    have he : SS x=0 ↔ A x=0 ∨ x=x₀+δ • α ∨ x=x₀-δ • α := hzeros0 x
    simpa only [hp,hm,or_false] using he
  have hTmem (x : PreEu n) (hx : x∈U) (w : PreStab n) : (Tlin x w).fst∈ν x := by
    obtain ⟨k,hk,_⟩ := hIso x hx
    change J x (e w.fst)∈ν x
    rw [hk]
    exact (k (e w.fst)).property
  refine ⟨U,L,r,α,Fflat,Nnew,Snew,?_⟩
  intro d T
  refine ⟨hU,hxU,hUO,hLU,hIL,hr,hRU,hknz,hα,?_,?_,?_⟩
  · intro x hx
    change Fflat x=J x (e (e.symm c))
    rw [e.apply_symm_apply]
    exact hflat x hx
  · intro y hy
    have hys : y∈(Metric.closedBall x₀ r)ᶜ := fun hk ↦ hknz y hk hy
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hys] with x hx
    exact fun R ↦ hOutside R x hx
  · intro R pos neg
    have harr : ‖R.symm α‖=1 := (R.symm.norm_map α).trans hα
    obtain ⟨hp,hm,hne⟩ := hpoints (R.symm α) harr
    have hback (x b : PreEu n) : R (z x)=b ↔ z x=R.symm b := by
      constructor
      · intro he
        exact R.injective (he.trans (R.apply_symm_apply b).symm)
      · intro he
        exact (congrArg (fun v ↦ R v) he).trans (R.apply_symm_apply b)
    have hcoordR (x b : PreEu n) : R (z x)=b ↔ x=x₀+d • R.symm b :=
      (hback x b).trans (hcoord x (R.symm b))
    have hcoordM (x : PreEu n) : R (z x)= -α ↔ x=neg := by
      have he := hcoordR x (-α)
      change R (z x)= -α ↔ x=x₀-d • R.symm α
      simpa only [map_neg,smul_neg,← sub_eq_add_neg] using he
    have hzeros (x : PreEu n) : Snew R x=0 ↔ A x=0 ∨ x=pos ∨ x=neg := by
      by_cases hx : x∈K
      · have ht := hTv x (hDU (hKD hx))
        calc
          _ ↔ Tlin x (P (R (z x)))=0 := by rw [(hinside R x (hKD hx)).2]
          _ ↔ P (R (z x))=0 := by
            constructor
            · intro he
              exact ht.2.2 (he.trans (map_zero (Tlin x)).symm)
            · intro he
              rw [he,map_zero]
          _ ↔ R (z x)=α ∨ R (z x)= -α := hPzero _
          _ ↔ x=pos ∨ x=neg := or_congr (hcoordR x α) (hcoordM x)
          _ ↔ _ := by simp only [hknz x (hDR (hKD hx)),false_or]
      · have hxP : x≠pos := fun he ↦ hx (he.symm ▸ Metric.ball_subset_closedBall hp)
        have hxM : x≠neg := fun he ↦ hx (he.symm ▸ Metric.ball_subset_closedBall hm)
        rw [(hout R x hx).2,hzeroOuter x hx]
        simp only [hxP,hxM,or_false]
    have hjet (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
        let p := x₀+d • R.symm (σ • α)
        Nnew R p=T p (WithLp.toLp 2 (σ • α,(0:ℝ))) ∧
        HasFDerivAt (Snew R) (fderiv ℝ (Snew R) p) p ∧
        (∀h, fderiv ℝ (Snew R) p h=T p (WithLp.toLp 2
          ((-σ*d⁻¹) • (R h-inner ℝ α (R h) • α),-d⁻¹*inner ℝ α (R h))) ∧
          ‖fderiv ℝ (Snew R) p h‖=d⁻¹*‖h‖) ∧ Function.Injective (fderiv ℝ (Snew R) p) ∧
        (fderiv ℝ (Snew R) p).toLinearMap.range =
          (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ Nnew R p)ᗮ := by
      intro p
      have hb : ‖σ • α‖=1 := by
        rcases hσ with hs | hs
        · simpa only [hs,one_smul] using hα
        · simpa only [hs,neg_one_smul,norm_neg] using hα
      have hpp : p ∈ Metric.ball x₀ (r/4) := (hpoints (R.symm (σ • α))
        ((R.symm.norm_map (σ • α)).trans hb)).1
      have hp₂ : p ∈ Metric.ball x₀ (r/2) := Metric.ball_subset_ball (by linarith : r/4≤r/2) hpp
      have hpU : p∈U := hDU (Metric.ball_subset_closedBall hp₂)
      let b := WithLp.toLp 2 (σ • α,(0:ℝ))
      obtain ⟨hpre,k,hDN,hk⟩ := hreg (σ • α) hb
      have hpole : N (σ • α)=b := (hpre _).mpr rfl
      have hzp : R (z p)=σ • α := (hcoordR p _).mpr rfl
      have hNb : Nnew R p=T p b :=
        ((hinside R p (Metric.ball_subset_closedBall hp₂)).1).trans
          (congrArg (T p) ((hpre _).mpr hzp))
      obtain ⟨l,hl⟩ := hIL p hpU
      have hLD : DifferentiableAt ℝ L p := (hLU.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
      have hLn (v : PreEu n) : ‖L p v‖=‖v‖ := by
        rw [hl v]
        exact l.norm_map v
      have hgerm : Snew R =ᶠ[𝓝 p] (fun x ↦ T x (P (R (z x)))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hp₂] with x hx
        exact (hinside R x (Metric.ball_subset_closedBall hx)).2
      have hj := hasFDerivAt_stabilized_normal_bubble_section_precomp_at_pole N (Snew R) L
        x₀ α d σ R hd hα hσ hunit hpole ⟨k,hDN,hk⟩ hLD hLn hgerm
      let TL := fun w : PreStab n ↦ WithLp.toLp 2 ((l w.fst : PreEu (2*n)),w.snd)
      have hTL (w : PreStab n) : T p w=TL w :=
        congrArg (fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,w.snd)) (hl w.fst)
      let kR := R.trans k
      have hDraw (h : PreEu n) : fderiv ℝ (Snew R) p h=TL ((-σ*d⁻¹) • (kR h : PreStab n)) := by
        calc
          _ = T p (WithLp.toLp 2 ((-σ*d⁻¹) • (R h-inner ℝ α (R h) • α),
                -d⁻¹*inner ℝ α (R h))) := (hj.2.1 h).1
          _ = T p ((-σ) • (k (d⁻¹ • R h) : PreStab n)) := by
            apply congrArg (T p)
            rw [hk]
            exact (signed_scaled_bubble_pole_formula α (R h) d σ hσ).symm
          _ = _ := by
            rw [map_smul,Submodule.coe_smul,smul_smul,hTL]
            rfl
      have hq : -σ*d⁻¹ ≠ 0 := by
        apply mul_ne_zero _ (inv_ne_zero hd.ne')
        rcases hσ with h | h <;> rw [h] <;> norm_num
      refine ⟨hNb,hj.1,hj.2.1,hj.2.2,?_⟩
      rw [hNb.trans (hTL b)]
      exact range_stabilized_normal_derivative_of_isometric_model (ν p) l b kR
        (-σ*d⁻¹) hq (fderiv ℝ (Snew R) p) hDraw
    refine ⟨(hNc R).1,(hSc R).1,?_,?_,?_,?_,hOutside R,hp,hm,hne,hzeros,hjet,?_⟩
    · intro x
      by_cases hx : x∈K
      · rw [(hinside R x (hKD hx)).1]
        exact ((hTv x (hDU (hKD hx))).2.1 _).trans (hunit _)
      · rw [(hout R x hx).1]
        exact hnorm x
    · intro x hxO
      by_cases hx : x∈K
      · rw [(hinside R x (hKD hx)).1,(hinside R x (hKD hx)).2]
        exact ⟨hTmem x (hDU (hKD hx)) _,hTmem x (hDU (hKD hx)) _⟩
      · rw [(hout R x hx).1,(hout R x hx).2]
        exact hmem x hxO
    · intro x
      by_cases hx : x∈K
      · rw [(hinside R x (hKD hx)).1,(hinside R x (hKD hx)).2,(hTv x (hDU (hKD hx))).1]
        exact hPorth _
      · rw [(hout R x hx).1,(hout R x hx).2]
        exact horth x
    · intro x hx
      exact ⟨((hout R x hx).1).trans (hcollar x hx).1,
        ((hout R x hx).2).trans (hcollar x hx).2⟩
    · let j := WithLp.linearEquiv 2 ℝ (PreEu n × ℝ)
      let G₀ := R.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
      let G := (j.trans G₀).trans j.symm
      have hdetG : G.toLinearMap.det = R.toLinearEquiv.toLinearMap.det := by
        calc
          _ = G₀.toLinearMap.det := LinearMap.det_conj G₀.toLinearMap j.symm
          _ = _ := by
            change (R.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
            rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
      have hdet (C : PreStab n ≃ₗ[ℝ] PreStab n) :
          (G.trans C).toLinearMap.det = C.toLinearMap.det * R.toLinearEquiv.toLinearMap.det := by
        change (C.toLinearMap.comp G.toLinearMap).det = _
        rw [LinearMap.det_comp,hdetG]
      have hnp : Nnew R pos=T pos (WithLp.toLp 2 (α,(0:ℝ))) := by
        simpa only [one_smul] using (hjet 1 (Or.inl rfl)).1
      have hnm : Nnew R neg=T neg (WithLp.toLp 2 (-α,(0:ℝ))) := by
        have he := (hjet (-1) (Or.inr rfl)).1
        change Nnew R (x₀+d • R.symm ((-1:ℝ) • α)) = _ at he
        simpa only [neg_one_smul,map_neg,smul_neg,← sub_eq_add_neg] using he
      have hdp (h : PreEu n) : fderiv ℝ (Snew R) pos h = T pos (WithLp.toLp 2
          ((-d⁻¹) • (R h-inner ℝ α (R h) • α),-d⁻¹*inner ℝ α (R h))) := by
        simpa only [one_smul,neg_one_mul] using ((hjet 1 (Or.inl rfl)).2.2.1 h).1
      have hdm (h : PreEu n) : fderiv ℝ (Snew R) neg h = T neg (WithLp.toLp 2
          (d⁻¹ • (R h-inner ℝ α (R h) • α),-d⁻¹*inner ℝ α (R h))) := by
        have he := ((hjet (-1) (Or.inr rfl)).2.2.1 h).1
        change fderiv ℝ (Snew R) (x₀+d • R.symm ((-1:ℝ) • α)) h = _ at he
        simpa only [neg_one_smul,map_neg,smul_neg,← sub_eq_add_neg,neg_neg,one_mul] using he
      have hcol (x y b : PreEu n) (s t : ℝ) : T x (WithLp.toLp 2 (y+t • b,s)) =
          T x (WithLp.toLp 2 (y,s)) + t • T x (WithLp.toLp 2 (b,(0:ℝ))) := by
        have hpair : WithLp.toLp 2 (y+t • b,s) =
            WithLp.toLp 2 (y,s)+t • WithLp.toLp 2 (b,(0:ℝ)) := by
          change WithLp.toLp 2 (y+t • b,s) = WithLp.toLp 2 (y+t • b,s+t • (0:ℝ))
          rw [smul_zero,add_zero]
        change Tlin x (WithLp.toLp 2 (y+t • b,s)) =
          Tlin x (WithLp.toLp 2 (y,s)) + t • Tlin x (WithLp.toLp 2 (b,(0:ℝ)))
        rw [hpair,map_add,map_smul]
      refine ⟨G.trans Cp,G.trans Cm,?_,?_,?_,?_⟩
      · intro h t
        change T pos (Cp (WithLp.toLp 2 (R h,t))) = fderiv ℝ (Snew R) pos h + t • Nnew R pos
        rw [hCp,hdp h,hnp]
        exact hcol pos _ α _ t
      · intro h t
        change T neg (Cm (WithLp.toLp 2 (R h,t))) = fderiv ℝ (Snew R) neg h + t • Nnew R neg
        rw [hCm,hdm h,hnm]
        simpa only [smul_neg,sub_eq_add_neg] using
          hcol neg (d⁻¹ • (R h-inner ℝ α (R h) • α)) (-α) (-d⁻¹*inner ℝ α (R h)) t
      · rw [hdet,hdetp,finrank_euclideanSpace_fin]
      · rw [hdet,hdetm,finrank_euclideanSpace_fin]

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology

/-- Compare every source isometry in the same actual tangent-normal frame at the center
of one material disk. The determinant of each pole uses its own positive frame factor. -/
theorem exists_fixed_chart_stabilized_normal_bubble_family_with_pole_determinants_in
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ, PreEu n) ∞ M] (i : M → PreEu (2*n))
    (hi : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ s)
    (hn : ∀ m, s m ∈ normalSpace (I := 𝓘(ℝ, PreEu n)) i m) (m₀ : M) (hs₀ : s m₀ ≠ 0)
    (B : Set M) (hB : IsOpen B) (hmB : m₀ ∈ B) :
    let κ := extChartAt 𝓘(ℝ, PreEu n) m₀
    let x₀ := κ m₀
    let A := s ∘ κ.symm
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, PreEu n)) i (κ.symm x)
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v, (0 : ℝ))
    let last := WithLp.toLp 2 ((0 : PreEu (2*n)), (1 : ℝ))
    ∃ (r : ℝ) (α : PreEu n) (L : PreEu n → PreEu n →L[ℝ] PreEu (2*n))
      (Fflat : PreEu n → PreEu (2*n))
      (N' S' : (PreEu n ≃ₗᵢ[ℝ] PreEu n) → PreEu n → PreStab (2*n))
      (Φ : PreEu n → (PreEu n × PreStab n) →L[ℝ] PreStab (2*n))
      (ℓ₀ : PreEu n ≃ₗᵢ[ℝ] ν x₀) (E : (PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)),
      let d := r / 12
      let T := fun x (w : PreStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
      let K := Metric.closedBall x₀ (r / 2)
      let ρ := fun x ↦ (E.symm.toLinearEquiv.toLinearMap.comp (Φ x).toLinearMap).det
      let detAt := fun F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n) ↦
        (E.symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      0 < r ∧ ‖α‖ = 1 ∧ Metric.closedBall x₀ r ⊆ (κ.target ∩ κ.symm ⁻¹' B) ∧
      (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧
      (∀ x ∈ K, Fflat x = L x α) ∧
      (∀ x ∈ K, ∃ ℓ : PreEu n ≃ₗᵢ[ℝ] ν x, ∀ v, L x v = (ℓ v : PreEu (2*n))) ∧
      (∀ v, L x₀ v = (ℓ₀ v : PreEu (2*n))) ∧
      (∀ (x v : PreEu n) (w : PreStab n),
        Φ x (v,w) = WithLp.toLp 2 («D» x v + L x w.fst, w.snd)) ∧
      ContinuousOn Φ K ∧ (∀ x ∈ K, Function.Bijective (Φ x)) ∧
      E.toContinuousLinearMap = Φ x₀ ∧ (∀ x ∈ K, 0 < ρ x) ∧
      (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, ∀ R, N' R x = last ∧ S' R x = hor (A x)) ∧
      ∀ R : PreEu n ≃ₗᵢ[ℝ] PreEu n,
        let pos := x₀ + d • R.symm α
        let neg := x₀ - d • R.symm α
        ContDiffOn ℝ ∞ (N' R) κ.target ∧ ContDiffOn ℝ ∞ (S' R) κ.target ∧
        (∀ x, ‖N' R x‖ = 1) ∧
        (∀ x ∈ κ.target, (N' R x).fst ∈ ν x ∧ (S' R x).fst ∈ ν x) ∧
        (∀ x, inner ℝ (S' R x) (N' R x) = 0) ∧
        (∀ x, x ∉ Metric.closedBall x₀ (r / 4) → N' R x = last ∧ S' R x = hor (Fflat x)) ∧
        (∀ x, x ∉ Metric.closedBall x₀ r → N' R x = last ∧ S' R x = hor (A x)) ∧
        pos ∈ Metric.ball x₀ (r / 4) ∧ neg ∈ Metric.ball x₀ (r / 4) ∧ pos ≠ neg ∧
        κ.symm pos ≠ κ.symm neg ∧ A pos ≠ 0 ∧ A neg ≠ 0 ∧
        (∀ x, S' R x = 0 ↔ A x = 0 ∨ x = pos ∨ x = neg) ∧
        (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          let p := x₀ + d • R.symm (σ • α)
          N' R p = T p (WithLp.toLp 2 (σ • α, (0 : ℝ))) ∧
          HasFDerivAt (S' R) (fderiv ℝ (S' R) p) p ∧
          (∀ h, fderiv ℝ (S' R) p h = T p (WithLp.toLp 2
            ((-σ * d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) ∧
            ‖fderiv ℝ (S' R) p h‖ = d⁻¹ * ‖h‖) ∧
          Function.Injective (fderiv ℝ (S' R) p) ∧ (fderiv ℝ (S' R) p).toLinearMap.range =
            (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N' R p)ᗮ) ∧
        ∃ Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
          (∀ (v h : PreEu n) (t : ℝ), Fp (v, WithLp.toLp 2 (h,t)) =
            hor («D» pos v) + fderiv ℝ (S' R) pos h + t • N' R pos) ∧
          (∀ (v h : PreEu n) (t : ℝ), Fm (v, WithLp.toLp 2 (h,t)) =
            hor («D» neg v) + fderiv ℝ (S' R) neg h + t • N' R neg) ∧
          detAt Fp = ρ pos * (-((-d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det) ∧
          detAt Fm = ρ neg * (-((d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det) ∧
          detAt Fp ≠ 0 ∧ detAt Fm ≠ 0 := by
  classical
  intro κ x₀ A «D» ν hor last
  have ht : IsOpen κ.target := isOpen_extChartAt_target (I := 𝓘(ℝ, PreEu n)) m₀
  let O := κ.target ∩ κ.symm ⁻¹' B
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm (I := 𝓘(ℝ, PreEu n)) m₀).isOpen_inter_preimage ht hB
  have hOt : O ⊆ κ.target := Set.inter_subset_left
  have hxO : x₀ ∈ O := by
    refine ⟨mem_extChartAt_target m₀, ?_⟩
    change (extChartAt 𝓘(ℝ, PreEu n) m₀).symm ((extChartAt 𝓘(ℝ, PreEu n) m₀) m₀) ∈ B
    rwa [extChartAt_to_inv]
  have ha : ContMDiffOn 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu n) ∞ κ.symm κ.target :=
    contMDiffOn_extChartAt_symm m₀
  have hA : ContDiffOn ℝ ∞ A κ.target := (hs.comp_contMDiffOn ha).contDiffOn
  have h₀ : A x₀ ≠ 0 := by
    change s ((extChartAt 𝓘(ℝ, PreEu n) m₀).symm (extChartAt 𝓘(ℝ, PreEu n) m₀ m₀)) ≠ 0
    rwa [extChartAt_to_inv]
  obtain ⟨U, L, r, α, Fflat, N', S', hfields⟩ :=
    exists_local_stabilized_normal_bubble_family i hi hinj κ.symm O hO (ha.mono hOt) A (hA.mono hOt)
      (fun x _ ↦ hn (κ.symm x)) x₀ hxO h₀
  obtain ⟨hU, hxU, hUB, hL, hIL, hr, hRU, hknz, hα, hflat, hgerm, hfamily⟩ := hfields
  have hUO : U ⊆ κ.target := hUB.trans hOt
  have hKO : Metric.closedBall x₀ r ⊆ O := hRU.trans hUB
  have hHor : ContDiffOn ℝ ∞ (fun x : PreEu n ↦ hor (A x)) κ.target :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.contDiff.comp_contDiffOn
      (hA.prodMk (contDiffOn_const (c := (0:ℝ))))
  obtain ⟨ℓ₀, hℓ₀⟩ := hIL x₀ hxU
  let J := fun x ↦ (L x).comp ℓ₀.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hJ : ContDiffOn ℝ ∞ J U := hL.clm_comp contDiffOn_const
  have hk (x : PreEu n) (hx : x ∈ U) : ∃ k : ν x₀ ≃ₗᵢ[ℝ] ν x,
      ∀ v : ν x₀, J x v = (k v : PreEu (2*n)) := by
    obtain ⟨ℓ, hℓ⟩ := hIL x hx
    exact ⟨ℓ₀.symm.trans ℓ, fun v ↦ hℓ (ℓ₀.symm v)⟩
  obtain ⟨Φ, hΦ, hΦraw, hΦbij⟩ := exists_fixed_chart_stabilized_tangent_normal_frame
    i hi hinj m₀ U hU hUO (ν x₀) ℓ₀ J hJ hk
  have hΦval (x v : PreEu n) (w : PreStab n) :
      Φ x (v,w) = WithLp.toLp 2 («D» x v + L x w.fst, w.snd) := by
    rw [hΦraw]
    change WithLp.toLp 2 («D» x v + L x (ℓ₀.symm (ℓ₀ w.fst)), w.snd) = _
    rw [ℓ₀.symm_apply_apply]
  let K₀ := Metric.closedBall x₀ (r / 2)
  have hKR : K₀ ⊆ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (half_le_self hr.le)
  have hKU : K₀ ⊆ U := hKR.trans hRU
  have hbij (x : PreEu n) (hx : x ∈ K₀) : Function.Bijective (Φ x) :=
    (hΦbij x (hKU hx)).2.2
  obtain ⟨E, hE, hpositive⟩ := exists_positive_connected_frame_reference K₀
    (convex_closedBall x₀ (r / 2)).isPreconnected Φ (hΦ.mono hKU) hbij x₀
    (Metric.mem_closedBall_self (half_pos hr).le)
  refine ⟨r, α, L, Fflat, N', S', Φ, ℓ₀, E, ?_⟩
  intro d T K ρ detAt
  refine ⟨hr, hα, hKO, hknz, hflat, fun x hx ↦ hIL x (hKU hx), hℓ₀,
    hΦval, hΦ.mono hKU, hbij, hE, hpositive, hgerm, ?_⟩
  have hsmall : Metric.ball x₀ (r / 4) ⊆ K :=
    (Metric.ball_subset_ball (by linarith : r / 4 ≤ r / 2)).trans Metric.ball_subset_closedBall
  have hsplit (x v : PreEu n) (w : PreStab n) : Φ x (v,w) = hor («D» x v) + T x w := by
    rw [hΦval]
    change WithLp.toLp 2 («D» x v + L x w.fst, w.snd) =
      WithLp.toLp 2 («D» x v + L x w.fst, (0 : ℝ) + w.snd)
    rw [zero_add]
  let full (x : PreEu n) (hx : x ∈ K) (B : PreStab n ≃ₗ[ℝ] PreStab n) :=
    ((LinearEquiv.refl ℝ (PreEu n)).prodCongr B).trans
      (LinearEquiv.ofBijective (Φ x).toLinearMap (hbij x hx))
  have hfactor (x : PreEu n) (hx : x ∈ K) (B : PreStab n ≃ₗ[ℝ] PreStab n) :
      detAt (full x hx B) = ρ x * B.toLinearMap.det := by
    change LinearMap.det ((E.symm.toLinearEquiv.toLinearMap.comp (Φ x).toLinearMap).comp
      ((LinearMap.id : PreEu n →ₗ[ℝ] PreEu n).prodMap B.toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  intro R pos neg
  obtain ⟨hN, hS, hunit, hnormal, horth, hcollar, hout, hpb, hmb, hne, hzero, hjets,
    Bp, Bm, hCp, hCm, hdetp, hdetm⟩ := hfamily R
  let V : Set (PreEu n) := κ.target ∩ (Metric.closedBall x₀ r)ᶜ
  have hV : IsOpen V := ht.inter Metric.isClosed_closedBall.isOpen_compl
  have hVt : V ⊆ κ.target := fun _ hx ↦ hx.1
  have hcov : κ.target ⊆ O ∪ V := by
    intro x hx
    by_cases hk : x ∈ Metric.closedBall x₀ r
    · exact Or.inl (hKO hk)
    · exact Or.inr ⟨hx, hk⟩
  have hNout : ContDiffOn ℝ ∞ (N' R) V :=
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : PreEu n ↦ last) V).congr
      (fun x hx ↦ (hout x hx.2).1)
  have hSout : ContDiffOn ℝ ∞ (S' R) V :=
    (hHor.mono hVt).congr (fun x hx ↦ (hout x hx.2).2)
  have hNall := (hN.union_of_isOpen hNout hO hV).mono hcov
  have hSall := (hS.union_of_isOpen hSout hO hV).mono hcov
  have hnormalAll : ∀ x ∈ κ.target,
      (N' R x).fst ∈ ν x ∧ (S' R x).fst ∈ ν x := by
    intro x hx
    by_cases hk : x ∈ Metric.closedBall x₀ r
    · exact hnormal x (hKO hk)
    · obtain ⟨h1,h2⟩ := hout x hk
      rw [h1,h2]
      change (0 : PreEu (2*n)) ∈ ν x ∧ A x ∈ ν x
      exact ⟨(ν x).zero_mem, hn (κ.symm x)⟩
  have hpk : pos ∈ K := hsmall hpb
  have hmk : neg ∈ K := hsmall hmb
  have hmaterial : κ.symm pos ≠ κ.symm neg := by
    intro he
    exact hne ((κ.right_inv (hUO (hKU hpk))).symm.trans
      ((congrArg (fun m ↦ κ m) he).trans (κ.right_inv (hUO (hKU hmk)))))
  refine ⟨hNall, hSall, hunit, hnormalAll, horth, hcollar, hout, hpb, hmb, hne, hmaterial,
    hknz pos (hKR hpk), hknz neg (hKR hmk), hzero, hjets, full pos hpk Bp,
    full neg hmk Bm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h t
    have hcol : T pos (Bp (WithLp.toLp 2 (h,t))) = fderiv ℝ (S' R) pos h + t • N' R pos :=
      hCp h t
    change Φ pos (v, Bp (WithLp.toLp 2 (h,t))) = _
    rw [hsplit, hcol, add_assoc]
  · intro v h t
    have hcol : T neg (Bm (WithLp.toLp 2 (h,t))) = fderiv ℝ (S' R) neg h + t • N' R neg :=
      hCm h t
    change Φ neg (v, Bm (WithLp.toLp 2 (h,t))) = _
    rw [hsplit, hcol, add_assoc]
  · exact (hfactor pos hpk Bp).trans (congrArg (fun v : ℝ ↦ ρ pos * v) hdetp)
  · exact (hfactor neg hmk Bm).trans (congrArg (fun v : ℝ ↦ ρ neg * v) hdetm)
  · exact ((full pos hpk Bp).trans E.symm.toLinearEquiv).isUnit_det'.ne_zero
  · exact ((full neg hmk Bm).trans E.symm.toLinearEquiv).isUnit_det'.ne_zero

/-- The unrestricted chart family is the specialization to the whole physical manifold. -/
theorem exists_fixed_chart_stabilized_normal_bubble_family_with_pole_determinants
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ, PreEu n) ∞ M] (i : M → PreEu (2*n))
    (hi : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ, PreEu n) 𝓘(ℝ, PreEu (2*n)) ∞ s)
    (hn : ∀ m, s m ∈ normalSpace (I := 𝓘(ℝ, PreEu n)) i m) (m₀ : M) (hs₀ : s m₀ ≠ 0) :
    let κ := extChartAt 𝓘(ℝ, PreEu n) m₀
    let x₀ := κ m₀
    let A := s ∘ κ.symm
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ, PreEu n)) i (κ.symm x)
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v, (0 : ℝ))
    let last := WithLp.toLp 2 ((0 : PreEu (2*n)), (1 : ℝ))
    ∃ (r : ℝ) (α : PreEu n) (L : PreEu n → PreEu n →L[ℝ] PreEu (2*n))
      (Fflat : PreEu n → PreEu (2*n))
      (N' S' : (PreEu n ≃ₗᵢ[ℝ] PreEu n) → PreEu n → PreStab (2*n))
      (Φ : PreEu n → (PreEu n × PreStab n) →L[ℝ] PreStab (2*n))
      (ℓ₀ : PreEu n ≃ₗᵢ[ℝ] ν x₀) (E : (PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)),
      let d := r / 12
      let T := fun x (w : PreStab n) ↦ WithLp.toLp 2 (L x w.fst, w.snd)
      let K := Metric.closedBall x₀ (r / 2)
      let ρ := fun x ↦ (E.symm.toLinearEquiv.toLinearMap.comp (Φ x).toLinearMap).det
      let detAt := fun F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n) ↦
        (E.symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      0 < r ∧ ‖α‖ = 1 ∧ Metric.closedBall x₀ r ⊆ κ.target ∧
      (∀ x ∈ Metric.closedBall x₀ r, A x ≠ 0) ∧
      (∀ x ∈ K, Fflat x = L x α) ∧
      (∀ x ∈ K, ∃ ℓ : PreEu n ≃ₗᵢ[ℝ] ν x, ∀ v, L x v = (ℓ v : PreEu (2*n))) ∧
      (∀ v, L x₀ v = (ℓ₀ v : PreEu (2*n))) ∧
      (∀ (x v : PreEu n) (w : PreStab n),
        Φ x (v,w) = WithLp.toLp 2 («D» x v + L x w.fst, w.snd)) ∧
      ContinuousOn Φ K ∧ (∀ x ∈ K, Function.Bijective (Φ x)) ∧
      E.toContinuousLinearMap = Φ x₀ ∧ (∀ x ∈ K, 0 < ρ x) ∧
      (∀ y, A y = 0 → ∀ᶠ x in 𝓝 y, ∀ R, N' R x = last ∧ S' R x = hor (A x)) ∧
      ∀ R : PreEu n ≃ₗᵢ[ℝ] PreEu n,
        let pos := x₀ + d • R.symm α
        let neg := x₀ - d • R.symm α
        ContDiffOn ℝ ∞ (N' R) κ.target ∧ ContDiffOn ℝ ∞ (S' R) κ.target ∧
        (∀ x, ‖N' R x‖ = 1) ∧
        (∀ x ∈ κ.target, (N' R x).fst ∈ ν x ∧ (S' R x).fst ∈ ν x) ∧
        (∀ x, inner ℝ (S' R x) (N' R x) = 0) ∧
        (∀ x, x ∉ Metric.closedBall x₀ (r / 4) → N' R x = last ∧ S' R x = hor (Fflat x)) ∧
        (∀ x, x ∉ Metric.closedBall x₀ r → N' R x = last ∧ S' R x = hor (A x)) ∧
        pos ∈ Metric.ball x₀ (r / 4) ∧ neg ∈ Metric.ball x₀ (r / 4) ∧ pos ≠ neg ∧
        κ.symm pos ≠ κ.symm neg ∧ A pos ≠ 0 ∧ A neg ≠ 0 ∧
        (∀ x, S' R x = 0 ↔ A x = 0 ∨ x = pos ∨ x = neg) ∧
        (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
          let p := x₀ + d • R.symm (σ • α)
          N' R p = T p (WithLp.toLp 2 (σ • α, (0 : ℝ))) ∧
          HasFDerivAt (S' R) (fderiv ℝ (S' R) p) p ∧
          (∀ h, fderiv ℝ (S' R) p h = T p (WithLp.toLp 2
            ((-σ * d⁻¹) • (R h - inner ℝ α (R h) • α), -d⁻¹ * inner ℝ α (R h))) ∧
            ‖fderiv ℝ (S' R) p h‖ = d⁻¹ * ‖h‖) ∧
          Function.Injective (fderiv ℝ (S' R) p) ∧ (fderiv ℝ (S' R) p).toLinearMap.range =
            (ν p).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N' R p)ᗮ) ∧
        ∃ Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
          (∀ (v h : PreEu n) (t : ℝ), Fp (v, WithLp.toLp 2 (h,t)) =
            hor («D» pos v) + fderiv ℝ (S' R) pos h + t • N' R pos) ∧
          (∀ (v h : PreEu n) (t : ℝ), Fm (v, WithLp.toLp 2 (h,t)) =
            hor («D» neg v) + fderiv ℝ (S' R) neg h + t • N' R neg) ∧
          detAt Fp = ρ pos * (-((-d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det) ∧
          detAt Fm = ρ neg * (-((d⁻¹)^n) * R.toLinearEquiv.toLinearMap.det) ∧
          detAt Fp ≠ 0 ∧ detAt Fm ≠ 0 := by
  simpa only [Set.preimage_univ, Set.inter_univ] using
    (exists_fixed_chart_stabilized_normal_bubble_family_with_pole_determinants_in
      i hi hinj s hs hn m₀ hs₀ Set.univ isOpen_univ (Set.mem_univ m₀))

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress
open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology

/-- In even dimension, two modifications on the same chart disk have the same two new
zeros and opposite complete tangent--normal determinant signs at each physical point.
The center frame and the positive magnitudes are shared by both choices. -/
theorem exists_fixed_chart_even_dim_opposite_bubble_pair_in {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀m, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀m, s m∈normalSpace (I := 𝓘(ℝ,PreEu n)) i m) (m₀ : M)
    (hs₀ : s m₀≠0) (heven : Even n) (B : Set M) (hB : IsOpen B) (hmB : m₀ ∈ B) :
    let κ := extChartAt 𝓘(ℝ,PreEu n) m₀
    let x₀ := κ m₀
    let A := s ∘ κ.symm
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ,PreEu n)) i (κ.symm x)
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    ∃ (r : ℝ) (α : PreEu n) (ℓ₀ : PreEu n ≃ₗᵢ[ℝ] ν x₀)
      (E : (PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)) (μp μm : ℝ)
      (N S : Bool → PreEu n → PreStab (2*n)),
      let d := r/12
      let qp := x₀+d • α
      let qm := x₀-d • α
      let detAt := fun F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n) ↦
        (E.symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      0<r ∧ ‖α‖=1 ∧ Metric.closedBall x₀ r⊆(κ.target ∩ κ.symm ⁻¹' B) ∧ (∀x∈Metric.closedBall x₀ r,A x≠0) ∧
      qp∈Metric.ball x₀ (r/4) ∧ qm∈Metric.ball x₀ (r/4) ∧ qp≠qm ∧ κ.symm qp≠κ.symm qm ∧
      (∀ (v : PreEu n) (w : PreStab n), E (v,w)=WithLp.toLp 2 («D» x₀ v+(ℓ₀ w.fst : PreEu (2*n)),w.snd)) ∧
      0<μp ∧ 0<μm ∧
      (∀y,A y=0 → ∀ᶠ x in 𝓝 y, ∀b, N b x=last ∧ S b x=hor (A x)) ∧
      ∀b : Bool, ContDiffOn ℝ ∞ (N b) κ.target ∧ ContDiffOn ℝ ∞ (S b) κ.target ∧
        (∀x,‖N b x‖=1) ∧ (∀x∈κ.target,(N b x).fst∈ν x ∧ (S b x).fst∈ν x) ∧
        (∀x,inner ℝ (S b x) (N b x)=0) ∧
        (∀x,x∉Metric.closedBall x₀ r → N b x=last ∧ S b x=hor (A x)) ∧
        (∀x,S b x=0 ↔ A x=0 ∨ x=qp ∨ x=qm) ∧
        (∀x, x=qp ∨ x=qm → HasFDerivAt (S b) (fderiv ℝ (S b) x) x ∧
          (∀h,‖fderiv ℝ (S b) x h‖=d⁻¹*‖h‖) ∧ Function.Injective (fderiv ℝ (S b) x) ∧
          (fderiv ℝ (S b) x).toLinearMap.range =
            (ν x).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b x)ᗮ) ∧
        ∃ Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
          (∀(v h : PreEu n)(t:ℝ), Fp (v,WithLp.toLp 2 (h,t))=
            hor («D» qp v)+fderiv ℝ (S b) qp h+t • N b qp) ∧
          (∀(v h : PreEu n)(t:ℝ), Fm (v,WithLp.toLp 2 (h,t))=
            hor («D» qm v)+fderiv ℝ (S b) qm h+t • N b qm) ∧
          detAt Fp = (if b then μp else -μp) ∧ detAt Fm = (if b then μm else -μm) := by
  classical
  intro κ x₀ A «D» ν hor last
  obtain ⟨r,α,L,Fflat,N',S',Φ,ℓ₀,E,hfields⟩ :=
    exists_fixed_chart_stabilized_normal_bubble_family_with_pole_determinants_in
      i hi hinj s hs hn m₀ hs₀ B hB hmB
  obtain ⟨hr,hα,hKt,hknz,_,_,hℓ₀,hΦval,_,_,hE,hρ,hgerm,hfamily⟩ := hfields
  let H : PreEu n ≃ₗᵢ[ℝ] PreEu n := ((ℝ ∙ α)ᗮ).reflection
  let I₀ := LinearIsometryEquiv.refl ℝ (PreEu n)
  have hα0 : α≠0 := by
    intro he
    have hx : (0:ℝ)=1 := by simpa only [he,norm_zero] using hα
    exact zero_ne_one hx
  have hHα : H.symm α = -α := by
    change ((ℝ ∙ α)ᗮ).reflection.symm α = -α
    rw [Submodule.reflection_symm]
    exact Submodule.reflection_orthogonalComplement_singleton_eq_neg α
  have hdetH : H.toLinearEquiv.toLinearMap.det = -1 := by
    change LinearMap.det ((ℝ ∙ α)ᗮ).reflection.toLinearMap = -1
    rw [Submodule.det_reflection,Submodule.orthogonal_orthogonal,finrank_span_singleton hα0,pow_one]
  have hdetI : I₀.toLinearEquiv.toLinearMap.det=1 := by
    change LinearMap.det (LinearMap.id : PreEu n →ₗ[ℝ] PreEu n)=1
    simp
  let rot (b : Bool) := if b then H else I₀
  let N := fun b ↦ N' (rot b)
  let S := fun b ↦ S' (rot b)
  let ρ := fun x ↦ (E.symm.toLinearEquiv.toLinearMap.comp (Φ x).toLinearMap).det
  let δ := r/12
  let xp := x₀+δ • α
  let xm := x₀-δ • α
  let μp := ρ xp*(δ⁻¹)^n
  let μm := ρ xm*(δ⁻¹)^n
  refine ⟨r,α,ℓ₀,E,μp,μm,N,S,?_⟩
  intro d qp qm detAt
  obtain ⟨_,_,_,_,_,_,_,hpb,hmb,hne,hmat,_⟩ := hfamily I₀
  have hp : qp∈Metric.ball x₀ (r/4) := hpb
  have hm : qm∈Metric.ball x₀ (r/4) := hmb
  have hsub : Metric.ball x₀ (r/4) ⊆ Metric.closedBall x₀ (r/2) :=
    (Metric.ball_subset_ball (by linarith : r/4≤r/2)).trans Metric.ball_subset_closedBall
  have hd : 0<d := div_pos hr (by norm_num)
  have hdPow : 0<(d⁻¹)^n := pow_pos (inv_pos.mpr hd) _
  have hpow : (-d⁻¹)^n=(d⁻¹)^n := heven.neg_pow (d⁻¹)
  have hanchor (v : PreEu n) (w : PreStab n) :
      E (v,w)=WithLp.toLp 2 («D» x₀ v+(ℓ₀ w.fst:PreEu (2*n)),w.snd) := by
    calc
      E (v,w)=Φ x₀ (v,w) := DFunLike.congr_fun hE (v,w)
      _ = WithLp.toLp 2 («D» x₀ v+L x₀ w.fst,w.snd) := hΦval x₀ v w
      _ = _ := by rw [hℓ₀ w.fst]
  refine ⟨hr,hα,hKt,hknz,hp,hm,hne,hmat,hanchor,mul_pos (hρ qp (hsub hp)) hdPow,
    mul_pos (hρ qm (hsub hm)) hdPow,?_,?_⟩
  · intro y hy
    filter_upwards [hgerm y hy] with x hx
    exact fun b ↦ hx (rot b)
  · intro b
    let pp := x₀+d • (rot b).symm α
    let pm := x₀-d • (rot b).symm α
    have hpp : pp=(if b then qm else qp) := by
      cases b with
      | false => rfl
      | true =>
        change x₀+d • H.symm α = x₀-d • α
        rw [hHα,smul_neg,sub_eq_add_neg]
    have hpm : pm=(if b then qp else qm) := by
      cases b with
      | false => rfl
      | true =>
        change x₀-d • H.symm α = x₀+d • α
        rw [hHα,smul_neg,sub_neg_eq_add]
    have hsides (x : PreEu n) : (x=pp ∨ x=pm) ↔ (x=qp ∨ x=qm) := by
      rw [hpp,hpm]
      cases b
      · exact Iff.rfl
      · exact or_comm
    obtain ⟨hN,hS,hunit,hnormal,horth,_,hout,_,_,_,_,_,_,hz,hjets,
      Fp,Fm,hcp,hcm,hdp,hdm,_,_⟩ := hfamily (rot b)
    let Jet := fun x ↦ HasFDerivAt (S b) (fderiv ℝ (S b) x) x ∧
      (∀h, ‖fderiv ℝ (S b) x h‖=d⁻¹*‖h‖) ∧ Function.Injective (fderiv ℝ (S b) x) ∧
      (fderiv ℝ (S b) x).toLinearMap.range =
        (ν x).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b x)ᗮ
    have jet (σ : ℝ) (hσ : σ=1 ∨ σ= -1) : Jet (x₀+d • (rot b).symm (σ • α)) :=
      ⟨(hjets σ hσ).2.1, fun h ↦ ((hjets σ hσ).2.2.1 h).2,
        (hjets σ hσ).2.2.2.1,(hjets σ hσ).2.2.2.2⟩
    have jp : Jet pp := by simpa only [one_smul] using jet 1 (Or.inl rfl)
    have jm : Jet pm := by
      change Jet (x₀-d • (rot b).symm α)
      simpa only [neg_one_smul,map_neg,smul_neg,← sub_eq_add_neg] using jet (-1) (Or.inr rfl)
    refine ⟨hN,hS,hunit,hnormal,horth,hout,fun x ↦ (hz x).trans (or_congr Iff.rfl (hsides x)),?_,?_⟩
    · intro x hx
      rcases (hsides x).mpr hx with rfl | rfl
      · exact jp
      · exact jm
    · have cp (v h : PreEu n) (t : ℝ) : Fp (v,WithLp.toLp 2 (h,t)) =
          hor («D» pp v)+fderiv ℝ (S b) pp h+t • N b pp := hcp v h t
      have cm (v h : PreEu n) (t : ℝ) : Fm (v,WithLp.toLp 2 (h,t)) =
          hor («D» pm v)+fderiv ℝ (S b) pm h+t • N b pm := hcm v h t
      have dp : detAt Fp=ρ pp*(-((d⁻¹)^n)*(rot b).toLinearEquiv.toLinearMap.det) := by
        have he : detAt Fp=ρ pp*(-((-d⁻¹)^n)*(rot b).toLinearEquiv.toLinearMap.det) := hdp
        rwa [hpow] at he
      have dm : detAt Fm=ρ pm*(-((d⁻¹)^n)*(rot b).toLinearEquiv.toLinearMap.det) := hdm
      have flipDet (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) (x : PreEu n)
          (hF : detAt F=ρ x*(-((d⁻¹)^n)*(rot b).toLinearEquiv.toLinearMap.det))
          (hh : rot b=H) : detAt F=ρ x*(d⁻¹)^n := by
        rw [hF,hh,hdetH]
        ring
      have idDet (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) (x : PreEu n)
          (hF : detAt F=ρ x*(-((d⁻¹)^n)*(rot b).toLinearEquiv.toLinearMap.det))
          (hh : rot b=I₀) : detAt F= -(ρ x*(d⁻¹)^n) := by
        rw [hF,hh,hdetI]
        ring
      by_cases hb : b=true
      · have ep : pp=qm := hpp.trans (if_pos hb)
        have em : pm=qp := hpm.trans (if_pos hb)
        have hh : rot b=H := if_pos hb
        refine ⟨Fm,Fp,?_,?_,?_,?_⟩
        · intro v h t
          simpa only [em] using cm v h t
        · intro v h t
          simpa only [ep] using cp v h t
        · rw [if_pos hb]
          change detAt Fm=ρ qp*(d⁻¹)^n
          rw [← em]
          exact flipDet Fm pm dm hh
        · rw [if_pos hb]
          change detAt Fp=ρ qm*(d⁻¹)^n
          rw [← ep]
          exact flipDet Fp pp dp hh
      · have ep : pp=qp := hpp.trans (if_neg hb)
        have em : pm=qm := hpm.trans (if_neg hb)
        have hh : rot b=I₀ := if_neg hb
        refine ⟨Fp,Fm,?_,?_,?_,?_⟩
        · intro v h t
          simpa only [ep] using cp v h t
        · intro v h t
          simpa only [em] using cm v h t
        · rw [if_neg hb]
          change detAt Fp= -(ρ qp*(d⁻¹)^n)
          rw [← ep]
          exact idDet Fp pp dp hh
        · rw [if_neg hb]
          change detAt Fm= -(ρ qm*(d⁻¹)^n)
          rw [← em]
          exact idDet Fm pm dm hh

/-- The unrestricted even-dimensional pair is the specialization to the whole physical manifold. -/
theorem exists_fixed_chart_even_dim_opposite_bubble_pair {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀m, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀m, s m∈normalSpace (I := 𝓘(ℝ,PreEu n)) i m) (m₀ : M)
    (hs₀ : s m₀≠0) (heven : Even n) :
    let κ := extChartAt 𝓘(ℝ,PreEu n) m₀
    let x₀ := κ m₀
    let A := s ∘ κ.symm
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let ν := fun x ↦ normalSpace (I := 𝓘(ℝ,PreEu n)) i (κ.symm x)
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    ∃ (r : ℝ) (α : PreEu n) (ℓ₀ : PreEu n ≃ₗᵢ[ℝ] ν x₀)
      (E : (PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)) (μp μm : ℝ)
      (N S : Bool → PreEu n → PreStab (2*n)),
      let d := r/12
      let qp := x₀+d • α
      let qm := x₀-d • α
      let detAt := fun F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n) ↦
        (E.symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      0<r ∧ ‖α‖=1 ∧ Metric.closedBall x₀ r⊆κ.target ∧ (∀x∈Metric.closedBall x₀ r,A x≠0) ∧
      qp∈Metric.ball x₀ (r/4) ∧ qm∈Metric.ball x₀ (r/4) ∧ qp≠qm ∧ κ.symm qp≠κ.symm qm ∧
      (∀ (v : PreEu n) (w : PreStab n), E (v,w)=WithLp.toLp 2 («D» x₀ v+(ℓ₀ w.fst : PreEu (2*n)),w.snd)) ∧
      0<μp ∧ 0<μm ∧
      (∀y,A y=0 → ∀ᶠ x in 𝓝 y, ∀b, N b x=last ∧ S b x=hor (A x)) ∧
      ∀b : Bool, ContDiffOn ℝ ∞ (N b) κ.target ∧ ContDiffOn ℝ ∞ (S b) κ.target ∧
        (∀x,‖N b x‖=1) ∧ (∀x∈κ.target,(N b x).fst∈ν x ∧ (S b x).fst∈ν x) ∧
        (∀x,inner ℝ (S b x) (N b x)=0) ∧
        (∀x,x∉Metric.closedBall x₀ r → N b x=last ∧ S b x=hor (A x)) ∧
        (∀x,S b x=0 ↔ A x=0 ∨ x=qp ∨ x=qm) ∧
        (∀x, x=qp ∨ x=qm → HasFDerivAt (S b) (fderiv ℝ (S b) x) x ∧
          (∀h,‖fderiv ℝ (S b) x h‖=d⁻¹*‖h‖) ∧ Function.Injective (fderiv ℝ (S b) x) ∧
          (fderiv ℝ (S b) x).toLinearMap.range =
            (ν x).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b x)ᗮ) ∧
        ∃ Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
          (∀(v h : PreEu n)(t:ℝ), Fp (v,WithLp.toLp 2 (h,t))=
            hor («D» qp v)+fderiv ℝ (S b) qp h+t • N b qp) ∧
          (∀(v h : PreEu n)(t:ℝ), Fm (v,WithLp.toLp 2 (h,t))=
            hor («D» qm v)+fderiv ℝ (S b) qm h+t • N b qm) ∧
          detAt Fp = (if b then μp else -μp) ∧ detAt Fm = (if b then μm else -μm) := by
  simpa only [Set.preimage_univ, Set.inter_univ] using
    (exists_fixed_chart_even_dim_opposite_bubble_pair_in
      i hi hinj s hs hn m₀ hs₀ heven Set.univ isOpen_univ (Set.mem_univ m₀))

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology

/-- Insert either signed bubble into one prescribed neighborhood. The fields are
global, and both choices use the same two material points and center frame. -/
theorem exists_global_even_dim_opposite_bubble_pair_in {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ m, s m ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i m) (m₀ : M)
    (hs₀ : s m₀ ≠ 0) (heven : Even n) (B : Set M) (hB : IsOpen B) (hmB : m₀ ∈ B) :
    let I := 𝓘(ℝ,PreEu n)
    let κ := extChartAt I m₀
    let x₀ := κ m₀
    let «D» := fderiv ℝ (i ∘ κ.symm)
    let ν := fun m ↦ normalSpace (I := I) i m
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    ∃ (r : ℝ) (α : PreEu n) (ℓ₀ : PreEu n ≃ₗᵢ[ℝ] ν (κ.symm x₀))
      (E : (PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)) (μp μm : ℝ)
      (N S : Bool → M → PreStab (2*n)),
      let d := r/12
      let qp := x₀+d • α
      let qm := x₀-d • α
      let K := κ.symm '' Metric.closedBall x₀ r
      let detAt := fun F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n) ↦
        (E.symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      0<r ∧ ‖α‖=1 ∧ Metric.closedBall x₀ r⊆κ.target ∧ IsCompact K ∧ K⊆B ∧
      (∀ m∈K, s m≠0) ∧ qp∈Metric.ball x₀ (r/4) ∧ qm∈Metric.ball x₀ (r/4) ∧
      κ.symm qp≠κ.symm qm ∧
      (∀ (v : PreEu n) (w : PreStab n), E (v,w)=WithLp.toLp 2 («D» x₀ v+(ℓ₀ w.fst : PreEu (2*n)),w.snd)) ∧
      0<μp ∧ 0<μm ∧
      (∀ y,s y=0 → ∀ᶠ m in 𝓝 y, ∀b, N b m=last ∧ S b m=hor (s m)) ∧
      ∀ b : Bool, ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) ∧
        ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) ∧
        (∀ m, ‖N b m‖=1) ∧ (∀ m, (N b m).fst ∈ ν m ∧ (S b m).fst ∈ ν m) ∧
        (∀ m, inner ℝ (S b m) (N b m)=0) ∧
        (∀ m, m∉K → N b m=last ∧ S b m=hor (s m)) ∧
        (∀ m, S b m=0 ↔ s m=0 ∨ m=κ.symm qp ∨ m=κ.symm qm) ∧
        (∀ x, x=qp ∨ x=qm → HasFDerivAt (S b ∘ κ.symm) (fderiv ℝ (S b ∘ κ.symm) x) x ∧
          (∀ h, ‖fderiv ℝ (S b ∘ κ.symm) x h‖=d⁻¹*‖h‖) ∧
          Function.Injective (fderiv ℝ (S b ∘ κ.symm) x) ∧
          (fderiv ℝ (S b ∘ κ.symm) x).toLinearMap.range =
            (ν (κ.symm x)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b (κ.symm x))ᗮ) ∧
        ∃ Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
          (∀(v h : PreEu n)(t:ℝ), Fp (v,WithLp.toLp 2 (h,t))=
            hor («D» qp v)+fderiv ℝ (S b ∘ κ.symm) qp h+t • N b (κ.symm qp)) ∧
          (∀(v h : PreEu n)(t:ℝ), Fm (v,WithLp.toLp 2 (h,t))=
            hor («D» qm v)+fderiv ℝ (S b ∘ κ.symm) qm h+t • N b (κ.symm qm)) ∧
          detAt Fp = (if b then μp else -μp) ∧ detAt Fm = (if b then μm else -μm) := by
  classical
  intro I κ x₀ «D» ν hor last
  obtain ⟨r,α,ℓ₀,E,μp,μm,N,S,hfields⟩ :=
    exists_fixed_chart_even_dim_opposite_bubble_pair_in i hi hinj s hs hn m₀ hs₀ heven B hB hmB
  let d := r/12
  let qp := x₀+d • α
  let qm := x₀-d • α
  let Z := Metric.closedBall x₀ r
  let K := κ.symm '' Z
  obtain ⟨hr,hα,hZ,hknz,hpb,hmb,_,hmat,hE,hμp,hμm,_,hpair⟩ := hfields
  have hZt : Z ⊆ κ.target := fun x hx ↦ (hZ hx).1
  have hKt : IsCompact K := (isCompact_closedBall x₀ r).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) m₀).mono hZt)
  have hKs : K ⊆ κ.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact κ.map_target (hZt hx)
  have hKB : K ⊆ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hZ hx).2
  have hNZ : ∀ m∈K, s m ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hknz x hx
  have hpball : Metric.ball x₀ (r/4) ⊆ Z :=
    (Metric.ball_subset_ball (by linarith : r/4 ≤ r)).trans Metric.ball_subset_closedBall
  have hpt : qp ∈ κ.target := hZt (hpball hpb)
  have hmt : qm ∈ κ.target := hZt (hpball hmb)
  have hsource : IsOpen κ.source := isOpen_extChartAt_source (I := I) m₀
  have htarget : IsOpen κ.target := isOpen_extChartAt_target (I := I) m₀
  have hκ : ContMDiffOn I 𝓘(ℝ,PreEu n) ∞ κ κ.source := by
    simpa only [κ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (n := ∞) (x := m₀))
  let ext (f : PreEu n → PreStab (2*n)) (f₀ : M → PreStab (2*n)) (m : M) :=
    if m ∈ κ.source then f (κ m) else f₀ m
  have hOn (f f₀) (m : M) (hm : m ∈ κ.source) : ext f f₀ m = f (κ m) := by
    simp only [ext, if_pos hm]
  have hOff (f f₀) (hmatch : ∀ x, x∉Z → f x = f₀ (κ.symm x))
      (m : M) (hm : m∉K) : ext f f₀ m = f₀ m := by
    by_cases hsrc : m ∈ κ.source
    · have hz : κ m ∉ Z := fun h ↦ hm ⟨κ m,h,κ.left_inv hsrc⟩
      rw [hOn f f₀ m hsrc,hmatch _ hz,κ.left_inv hsrc]
    · simp only [ext, if_neg hsrc]
  have hSmooth (f f₀) (hf : ContDiffOn ℝ ∞ f κ.target)
      (hf₀ : ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ f₀)
      (hmatch : ∀ x, x∉Z → f x = f₀ (κ.symm x)) :
      ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (ext f f₀) := by
    intro m
    by_cases hm : m ∈ κ.source
    · have hf' : ContMDiffAt 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ f (κ m) :=
        (hf.contDiffAt (htarget.mem_nhds (κ.map_source hm))).contMDiffAt
      apply (hf'.comp m (hκ.contMDiffAt (hsource.mem_nhds hm))).congr_of_eventuallyEq
      filter_upwards [hsource.mem_nhds hm] with y hy
      exact hOn f f₀ y hy
    · apply (hf₀ m).congr_of_eventuallyEq
      filter_upwards [hKt.isClosed.isOpen_compl.mem_nhds (show m∉K from fun h ↦ hm (hKs h))] with y hy
      exact hOff f f₀ hmatch y hy
  let Ng (b : Bool) := ext (N b) (fun _ ↦ last)
  let Sg (b : Bool) := ext (S b) (fun m ↦ hor (s m))
  have haway (m : M) (hm : m∉K) (b : Bool) : Ng b m = last ∧ Sg b m = hor (s m) := by
    obtain ⟨_,_,_,_,_,hout,_⟩ := hpair b
    exact ⟨hOff (N b) (fun _ : M ↦ last) (fun x hx ↦ (hout x hx).1) m hm,
      hOff (S b) (fun y : M ↦ hor (s y)) (fun x hx ↦ (hout x hx).2) m hm⟩
  have hback (x : PreEu n) (hx : x ∈ κ.target) (b : Bool) :
      Ng b (κ.symm x) = N b x ∧ Sg b (κ.symm x) = S b x := by
    rw [show Ng b (κ.symm x) = N b (κ (κ.symm x)) from
        hOn (N b) (fun _ : M ↦ last) (κ.symm x) (κ.map_target hx),
      show Sg b (κ.symm x) = S b (κ (κ.symm x)) from
        hOn (S b) (fun y : M ↦ hor (s y)) (κ.symm x) (κ.map_target hx),
      κ.right_inv hx] <;> exact ⟨rfl,rfl⟩
  let H₀ : PreEu (2*n) →L[ℝ] PreStab (2*n) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod 0)
  have hhor : ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (fun m ↦ hor (s m)) :=
    (ContinuousLinearMap.contMDiff H₀).comp hs
  have hlast : ‖last‖ = 1 := by
    have hh := WithLp.prod_norm_sq_eq_of_L2 last
    change ‖last‖^2 = ‖(0 : PreEu (2*n))‖^2 + ‖(1:ℝ)‖^2 at hh
    simp only [norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), norm_one, one_pow, zero_add] at hh
    nlinarith [norm_nonneg last]
  have hor_zero (v : PreEu (2*n)) : hor v=0 ↔ v=0 := by
    constructor
    · intro h
      exact congrArg (fun w : PreStab (2*n) ↦ w.fst) h
    · rintro rfl
      rfl
  refine ⟨r,α,ℓ₀,E,μp,μm,Ng,Sg,hr,hα,hZt,hKt,hKB,hNZ,hpb,hmb,hmat,hE,hμp,hμm,?_,?_⟩
  · intro m hm
    filter_upwards [hKt.isClosed.isOpen_compl.mem_nhds (show m∉K from fun h ↦ hNZ m h hm)] with y hy
    exact haway y hy
  · intro b
    obtain ⟨hNc,hSc,hNu,hNν,horth,hout,hzero,hjet,Fp,Fm,hFp,hFm,hdetp,hdetm⟩ := hpair b
    have hnsm := hSmooth (N b) (fun _ ↦ last) hNc contMDiff_const (fun x hx ↦ (hout x hx).1)
    have hssm := hSmooth (S b) (fun m ↦ hor (s m)) hSc hhor (fun x hx ↦ (hout x hx).2)
    have hvalues (m : M) (hm : m∈κ.source) : Ng b m=N b (κ m) ∧ Sg b m=S b (κ m) :=
      ⟨hOn (N b) (fun _ : M ↦ last) m hm,
        hOn (S b) (fun y : M ↦ hor (s y)) m hm⟩
    have hxgerm (x : PreEu n) (hx : x∈κ.target) :
        Sg b ∘ κ.symm =ᶠ[𝓝 x] S b := by
      filter_upwards [htarget.mem_nhds hx] with y hy
      exact (hback y hy b).2
    have hdf (x : PreEu n) (hx : x∈κ.target) :
        fderiv ℝ (Sg b ∘ κ.symm) x = fderiv ℝ (S b) x := (hxgerm x hx).fderiv_eq
    refine ⟨hnsm,hssm,?_,?_,?_,fun m hm ↦ haway m hm b,?_,?_,Fp,Fm,?_,?_,hdetp,hdetm⟩
    · intro m
      by_cases hm : m∈κ.source
      · rw [(hvalues m hm).1]
        exact hNu _
      · rw [(haway m (fun h ↦ hm (hKs h)) b).1]
        exact hlast
    · intro m
      by_cases hm : m∈κ.source
      · rw [(hvalues m hm).1,(hvalues m hm).2]
        have h := hNν (κ m) (κ.map_source hm)
        change (N b (κ m)).fst ∈ ν (κ.symm (κ m)) ∧ (S b (κ m)).fst ∈ ν (κ.symm (κ m)) at h
        rwa [κ.left_inv hm] at h
      · rw [(haway m (fun h ↦ hm (hKs h)) b).1,(haway m (fun h ↦ hm (hKs h)) b).2]
        exact ⟨(ν m).zero_mem,hn m⟩
    · intro m
      by_cases hm : m∈κ.source
      · rw [(hvalues m hm).1,(hvalues m hm).2]
        exact horth _
      · rw [(haway m (fun h ↦ hm (hKs h)) b).1,(haway m (fun h ↦ hm (hKs h)) b).2]
        simp [hor,last,WithLp.prod_inner_apply]
    · intro m
      by_cases hm : m∈κ.source
      · rw [(hvalues m hm).2,hzero]
        change (s (κ.symm (κ m))=0 ∨ κ m=qp ∨ κ m=qm) ↔ _
        rw [κ.left_inv hm]
        have heq (x : PreEu n) (hx : x∈κ.target) : κ m=x ↔ m=κ.symm x :=
          ⟨fun h ↦ (κ.left_inv hm).symm.trans (congrArg κ.symm h),
            fun h ↦ (congrArg κ h).trans (κ.right_inv hx)⟩
        rw [heq qp hpt,heq qm hmt]
      · have hpx : m≠κ.symm qp := by rintro rfl; exact hm (κ.map_target hpt)
        have hmx : m≠κ.symm qm := by rintro rfl; exact hm (κ.map_target hmt)
        rw [(haway m (fun h ↦ hm (hKs h)) b).2,hor_zero]
        change s m=0 ↔ s m=0 ∨ m=κ.symm qp ∨ m=κ.symm qm
        constructor
        · exact Or.inl
        · rintro (h | hp | hm')
          · exact h
          · exact (hpx hp).elim
          · exact (hmx hm').elim
    · intro x hx
      have hxt : x∈κ.target := hx.elim (fun h ↦ h.symm ▸ hpt) (fun h ↦ h.symm ▸ hmt)
      obtain ⟨hd,hnorm,hin,hrange⟩ := hjet x hx
      rw [hdf x hxt,(hback x hxt b).1]
      exact ⟨hd.congr_of_eventuallyEq (hxgerm x hxt),hnorm,hin,hrange⟩
    · intro v h t
      rw [hdf qp hpt,(hback qp hpt b).1]
      exact hFp v h t
    · intro v h t
      rw [hdf qm hmt,(hback qm hmt b).1]
      exact hFm v h t

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology BigOperators

/-- Insert a signed pair of zeros in each of finitely many disjoint open sets.
The material points and center frames are fixed before the signs are chosen. -/
theorem exists_global_finite_even_dim_opposite_bubble_pairs_in {n : ℕ} {M «ι» : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    [Fintype «ι»] (i : M → PreEu (2*n))
    (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i m))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ m, s m ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i m)
    (m₀ : «ι» → M) (hs₀ : ∀ j, s (m₀ j) ≠ 0) (heven : Even n)
    (B : «ι» → Set M) (hB : ∀ j, IsOpen (B j)) (hmB : ∀ j, m₀ j ∈ B j)
    (hdis : Pairwise (fun j k ↦ Disjoint (B j) (B k))) :
    let I := 𝓘(ℝ,PreEu n)
    let κ := fun j : «ι» ↦ extChartAt I (m₀ j)
    let x₀ := fun j ↦ κ j (m₀ j)
    let «D» := fun j ↦ fderiv ℝ (i ∘ (κ j).symm)
    let ν := fun m ↦ normalSpace (I := I) i m
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    ∃ (r : «ι» → ℝ) (α : «ι» → PreEu n) (ℓ₀ : ∀ j, PreEu n ≃ₗᵢ[ℝ] ν ((κ j).symm (x₀ j)))
      (E : «ι» → ((PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n))) (μp μm : «ι» → ℝ)
      (Ng Sg : «ι» → Bool → M → PreStab (2*n)),
      let d := fun j ↦ r j/12
      let qp := fun j ↦ x₀ j + d j • α j
      let qm := fun j ↦ x₀ j - d j • α j
      let K := fun j ↦ (κ j).symm '' Metric.closedBall (x₀ j) (r j)
      let detAt := fun j (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) ↦
        ((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      let N := fun (b : «ι» → Bool) m ↦ last + ∑ j, (Ng j (b j) m - last)
      let S := fun (b : «ι» → Bool) m ↦ hor (s m) + ∑ j, (Sg j (b j) m - hor (s m))
      (∀ j, 0 < r j ∧ ‖α j‖ = 1 ∧ Metric.closedBall (x₀ j) (r j) ⊆ (κ j).target ∧
        IsCompact (K j) ∧ K j ⊆ B j ∧ (∀ m ∈ K j, s m ≠ 0) ∧
        qp j ∈ Metric.ball (x₀ j) (r j/4) ∧ qm j ∈ Metric.ball (x₀ j) (r j/4) ∧
        (κ j).symm (qp j) ≠ (κ j).symm (qm j) ∧
        (∀ (v : PreEu n) (w : PreStab n), E j (v,w) =
          WithLp.toLp 2 («D» j (x₀ j) v + (ℓ₀ j w.fst : PreEu (2*n)),w.snd)) ∧
        0 < μp j ∧ 0 < μm j) ∧
      Function.Injective (fun p : «ι» × Bool ↦
        if p.2 then (κ p.1).symm (qp p.1) else (κ p.1).symm (qm p.1)) ∧
      (∀ j m, m ∈ B j → ∀ b : «ι» → Bool,
        N b m = Ng j (b j) m ∧ S b m = Sg j (b j) m) ∧
      (∀ y, s y = 0 → ∀ᶠ m in 𝓝 y, ∀ b : «ι» → Bool, N b m = last ∧ S b m = hor (s m)) ∧
      ∀ b : «ι» → Bool, ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) ∧
        ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) ∧
        (∀ m, ‖N b m‖ = 1) ∧ (∀ m, (N b m).fst ∈ ν m ∧ (S b m).fst ∈ ν m) ∧
        (∀ m, inner ℝ (S b m) (N b m) = 0) ∧
        (∀ m, m ∉ (⋃ j, K j) → N b m = last ∧ S b m = hor (s m)) ∧
        (∀ m, S b m = 0 ↔ s m = 0 ∨ ∃ j, m = (κ j).symm (qp j) ∨ m = (κ j).symm (qm j)) ∧
        ∀ j, (∀ x, x = qp j ∨ x = qm j →
          HasFDerivAt (S b ∘ (κ j).symm) (fderiv ℝ (S b ∘ (κ j).symm) x) x ∧
          (∀ h, ‖fderiv ℝ (S b ∘ (κ j).symm) x h‖ = (d j)⁻¹ * ‖h‖) ∧
          Function.Injective (fderiv ℝ (S b ∘ (κ j).symm) x) ∧
          (fderiv ℝ (S b ∘ (κ j).symm) x).toLinearMap.range =
            (ν ((κ j).symm x)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓
              (ℝ ∙ N b ((κ j).symm x))ᗮ) ∧
          ∃ Fp Fm : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
            (∀ (v h : PreEu n) (t : ℝ), Fp (v,WithLp.toLp 2 (h,t)) =
              hor («D» j (qp j) v) + fderiv ℝ (S b ∘ (κ j).symm) (qp j) h +
                t • N b ((κ j).symm (qp j))) ∧
            (∀ (v h : PreEu n) (t : ℝ), Fm (v,WithLp.toLp 2 (h,t)) =
              hor («D» j (qm j) v) + fderiv ℝ (S b ∘ (κ j).symm) (qm j) h +
                t • N b ((κ j).symm (qm j))) ∧
            detAt j Fp = (if b j then μp j else -μp j) ∧
            detAt j Fm = (if b j then μm j else -μm j) := by
  classical
  intro I κ x₀ «D» ν hor last
  choose r α ℓ₀ E μp μm Ng Sg hraw using fun j : «ι» ↦
    exists_global_even_dim_opposite_bubble_pair_in i hi hinj s hs hn (m₀ j) (hs₀ j)
      heven (B j) (hB j) (hmB j)
  refine ⟨r,α,ℓ₀,E,μp,μm,Ng,Sg,?_⟩
  intro d qp qm K detAt N S
  let loc (j : «ι») := (hraw j).2.2.2.2.2.2.2.2.2.2.2.2.2
  have aux (j : «ι») : IsClosed (K j) ∧ K j ⊆ B j ∧ (∀ m ∈ K j, s m ≠ 0) ∧
      (qp j ∈ (κ j).target ∧ (κ j).symm (qp j) ∈ K j) ∧
      (qm j ∈ (κ j).target ∧ (κ j).symm (qm j) ∈ K j) ∧
      (κ j).symm (qp j) ≠ (κ j).symm (qm j) := by
    obtain ⟨hr,_,ht,hc,hsub,hnz,hp,hm,hne,_⟩ := hraw j
    have hb : Metric.ball (x₀ j) (r j/4) ⊆ Metric.closedBall (x₀ j) (r j) :=
      (Metric.ball_subset_ball (by linarith : r j/4 ≤ r j)).trans Metric.ball_subset_closedBall
    exact ⟨hc.isClosed,hsub,hnz,⟨ht (hb hp),qp j,hb hp,rfl⟩,
      ⟨ht (hb hm),qm j,hb hm,rfl⟩,hne⟩
  have hsingleOff (j : «ι») (b : Bool) (m : M) (hm : m ∉ K j) :
      Ng j b m = last ∧ Sg j b m = hor (s m) := (loc j b).2.2.2.2.2.1 m hm
  have inB (j : «ι») (m : M) (hm : m ∈ B j) (b : «ι» → Bool) :
      N b m = Ng j (b j) m ∧ S b m = Sg j (b j) m := by
    have off (k : «ι») (hk : k ≠ j) : Ng k (b k) m = last ∧ Sg k (b k) m = hor (s m) :=
      hsingleOff k (b k) m (fun h ↦ Set.disjoint_left.mp (hdis hk) ((aux k).2.1 h) hm)
    constructor
    · change last + (∑ k, (Ng k (b k) m - last)) = Ng j (b j) m
      rw [Finset.sum_eq_single j]
      · abel
      · intro k _ hk
        rw [(off k hk).1,sub_self]
      · simp
    · change hor (s m) + (∑ k, (Sg k (b k) m - hor (s m))) = Sg j (b j) m
      rw [Finset.sum_eq_single j]
      · abel
      · intro k _ hk
        rw [(off k hk).2,sub_self]
      · simp
  have away (m : M) (hm : m ∉ (⋃ j, K j)) (b : «ι» → Bool) :
      N b m = last ∧ S b m = hor (s m) := by
    have off (j : «ι») := hsingleOff j (b j) m (fun h ↦ hm (Set.mem_iUnion.mpr ⟨j,h⟩))
    constructor
    · change last + (∑ j, (Ng j (b j) m - last)) = last
      simp [fun j ↦ (off j).1]
    · change hor (s m) + (∑ j, (Sg j (b j) m - hor (s m))) = hor (s m)
      simp [fun j ↦ (off j).2]
  have hclosed : IsClosed (⋃ j, K j) := isClosed_iUnion_of_finite (fun j ↦ (aux j).1)
  have pole (j : «ι») (c : Bool) : (if c then (κ j).symm (qp j) else (κ j).symm (qm j)) ∈ K j := by
    cases c
    · exact (aux j).2.2.2.2.1.2
    · exact (aux j).2.2.2.1.2
  refine ⟨?_,?_,inB,?_,?_⟩
  · intro j
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩ := hraw j
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  · rintro ⟨j,c⟩ ⟨k,c'⟩ he
    have hjk : j = k := by
      by_contra h
      have hmem := (aux j).2.1 (pole j c)
      change (if c then (κ j).symm (qp j) else (κ j).symm (qm j)) =
        (if c' then (κ k).symm (qp k) else (κ k).symm (qm k)) at he
      rw [he] at hmem
      exact Set.disjoint_left.mp (hdis h) hmem ((aux k).2.1 (pole k c'))
    subst k
    cases c <;> cases c'
    · rfl
    · exact ((aux j).2.2.2.2.2 he.symm).elim
    · exact ((aux j).2.2.2.2.2 he).elim
    · rfl
  · intro y hy
    have hout : y ∉ (⋃ j, K j) := by
      intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact (aux j).2.2.1 y hj hy
    filter_upwards [hclosed.isOpen_compl.mem_nhds hout] with m hm
    exact away m hm
  · intro b
    let H₀ : PreEu (2*n) →L[ℝ] PreStab (2*n) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod 0)
    have hhor : ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (fun m ↦ hor (s m)) :=
      (ContinuousLinearMap.contMDiff H₀).comp hs
    have hlast : ‖last‖ = 1 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 last
      change ‖last‖^2 = ‖(0:PreEu (2*n))‖^2 + ‖(1:ℝ)‖^2 at h
      simp only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),norm_one,one_pow,zero_add] at h
      nlinarith [norm_nonneg last]
    have hor_zero (v : PreEu (2*n)) : hor v = 0 ↔ v = 0 := by
      constructor
      · intro h
        exact congrArg (fun w : PreStab (2*n) ↦ w.fst) h
      · rintro rfl
        rfl
    have smooth (m : M) :
        ContMDiffAt I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) m ∧
        ContMDiffAt I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) m := by
      by_cases hm : m ∈ (⋃ j, K j)
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
        have hnb := (hB j).mem_nhds ((aux j).2.1 hj)
        constructor
        · apply ((loc j (b j)).1 m).congr_of_eventuallyEq
          filter_upwards [hnb] with y hy
          exact (inB j y hy b).1
        · apply ((loc j (b j)).2.1 m).congr_of_eventuallyEq
          filter_upwards [hnb] with y hy
          exact (inB j y hy b).2
      · have hnb := hclosed.isOpen_compl.mem_nhds hm
        constructor
        · have hc : ContMDiffAt I 𝓘(ℝ,PreStab (2*n)) ∞ (fun _ : M ↦ last) m := contMDiffAt_const
          apply hc.congr_of_eventuallyEq
          filter_upwards [hnb] with y hy
          exact (away y hy b).1
        · apply (hhor m).congr_of_eventuallyEq
          filter_upwards [hnb] with y hy
          exact (away y hy b).2
    have facts (m : M) : ‖N b m‖ = 1 ∧ ((N b m).fst ∈ ν m ∧ (S b m).fst ∈ ν m) ∧
        inner ℝ (S b m) (N b m) = 0 ∧
        (S b m = 0 ↔ s m = 0 ∨ ∃ j, m = (κ j).symm (qp j) ∨ m = (κ j).symm (qm j)) := by
      have inside (j : «ι») (h : m = (κ j).symm (qp j) ∨ m = (κ j).symm (qm j)) : m ∈ K j := by
        rcases h with rfl | rfl
        · exact (aux j).2.2.2.1.2
        · exact (aux j).2.2.2.2.1.2
      by_cases hm : m ∈ (⋃ j, K j)
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
        obtain ⟨_,_,hu,hnm,ho,_,hz,_⟩ := loc j (b j)
        obtain ⟨en,es⟩ := inB j m ((aux j).2.1 hj) b
        rw [en,es]
        refine ⟨hu m,hnm m,ho m,(hz m).trans ?_⟩
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨j,h⟩
        · rintro (h | ⟨k,h⟩)
          · exact Or.inl h
          · have hkj : k = j := by
              by_contra hne
              exact Set.disjoint_left.mp (hdis hne) ((aux k).2.1 (inside k h)) ((aux j).2.1 hj)
            subst k
            exact Or.inr h
      · obtain ⟨en,es⟩ := away m hm b
        rw [en,es]
        refine ⟨hlast,⟨(ν m).zero_mem,hn m⟩,?_,?_⟩
        · simp [hor,last,WithLp.prod_inner_apply]
        · rw [hor_zero]
          constructor
          · exact Or.inl
          · rintro (h | ⟨j,h⟩)
            · exact h
            · exact (hm (Set.mem_iUnion.mpr ⟨j,inside j h⟩)).elim
    refine ⟨fun m ↦ (smooth m).1,fun m ↦ (smooth m).2,fun m ↦ (facts m).1,
      fun m ↦ (facts m).2.1,fun m ↦ (facts m).2.2.1,fun m hm ↦ away m hm b,
      fun m ↦ (facts m).2.2.2,?_⟩
    intro j
    obtain ⟨_,_,_,_,_,_,_,hjet,Fp,Fm,hFp,hFm,hpdet,hmdet⟩ := loc j (b j)
    have «near» (x : PreEu n) (hx : x = qp j ∨ x = qm j) :
        (S b ∘ (κ j).symm =ᶠ[𝓝 x] Sg j (b j) ∘ (κ j).symm) ∧
        N b ((κ j).symm x) = Ng j (b j) ((κ j).symm x) := by
      have hm : x ∈ (κ j).target ∧ (κ j).symm x ∈ K j := by
        rcases hx with rfl | rfl
        · exact (aux j).2.2.2.1
        · exact (aux j).2.2.2.2.1
      have hBx := (aux j).2.1 hm.2
      have hct : ContinuousAt (κ j).symm x :=
        (continuousOn_extChartAt_symm (I := I) (m₀ j)).continuousAt
          ((isOpen_extChartAt_target (I := I) (m₀ j)).mem_nhds hm.1)
      refine ⟨?_,(inB j _ hBx b).1⟩
      have hnb : (κ j).symm ⁻¹' B j ∈ 𝓝 x := hct.preimage_mem_nhds ((hB j).mem_nhds hBx)
      filter_upwards [hnb] with y hy
      exact (inB j ((κ j).symm y) hy b).2
    have df (x : PreEu n) (hx : x = qp j ∨ x = qm j) :
        fderiv ℝ (S b ∘ (κ j).symm) x = fderiv ℝ (Sg j (b j) ∘ (κ j).symm) x :=
      («near» x hx).1.fderiv_eq
    constructor
    · intro x hx
      obtain ⟨hg,hnval⟩ := «near» x hx
      obtain ⟨hd,hnorm,hin,hrange⟩ := hjet x hx
      rw [df x hx,hnval]
      exact ⟨hd.congr_of_eventuallyEq hg,hnorm,hin,hrange⟩
    · obtain ⟨_,enp⟩ := «near» (qp j) (Or.inl rfl)
      obtain ⟨_,enm⟩ := «near» (qm j) (Or.inr rfl)
      refine ⟨Fp,Fm,?_,?_,hpdet,hmdet⟩
      · intro v h t
        rw [df (qp j) (Or.inl rfl),enp]
        exact hFp v h t
      · intro v h t
        rw [df (qm j) (Or.inr rfl),enm]
        exact hFm v h t

end CriticalEmbedding.Stress

namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology BigOperators

private theorem exists_finite_disjoint_nonzero_neighborhoods {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    (hn : 0 < n) (s : M → PreEu (2*n)) (hs : Continuous s)
    (m₀ : M) (hs₀ : s m₀ ≠ 0) (B : Set M) (hB : IsOpen B) (hmB : m₀ ∈ B) (k : ℕ) :
    ∃ (m : Fin k → M) (U : Fin k → Set M), Function.Injective m ∧
      (∀ j, IsOpen (U j) ∧ m j ∈ U j ∧ U j ⊆ B ∩ {x | s x ≠ 0}) ∧
      Pairwise (fun j l ↦ Disjoint (U j) (U l)) := by
  classical
  let W : Set M := B ∩ {x | s x ≠ 0}
  have hW : IsOpen W := hB.inter (isOpen_ne_fun hs continuous_const)
  let κ := chartAt (PreEu n) m₀
  let V : Set (PreEu n) := κ.target ∩ κ.symm ⁻¹' W
  have hV : IsOpen V := κ.isOpen_inter_preimage_symm hW
  have hsour : m₀ ∈ κ.source := mem_chart_source (PreEu n) m₀
  have hx : κ m₀ ∈ V := by
    refine ⟨κ.map_source hsour,?_⟩
    change κ.symm (κ m₀) ∈ W
    rw [κ.left_inv hsour]
    exact ⟨hmB,hs₀⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI := Module.punctured_nhds_neBot ℝ (PreEu n) (κ m₀)
  have hvInf : V.Infinite := infinite_of_mem_nhds (κ m₀) (hV.mem_nhds hx)
  let e : ℕ ↪ V := Set.Infinite.natEmbedding V hvInf
  let z (j : Fin k) : V := e j.val
  let m (j : Fin k) : M := κ.symm (z j : PreEu n)
  have hw (j : Fin k) : m j ∈ W := (z j).property.2
  have hi : Function.Injective m := by
    intro j l hjl
    apply Fin.ext
    apply e.injective
    apply Subtype.ext
    exact κ.symm.injOn (z j).property.1 (z l).property.1 hjl
  obtain ⟨U,hU,hsep⟩ := (Set.finite_range m).t2_separation
  refine ⟨m,fun j ↦ U (m j) ∩ W,hi,?_,?_⟩
  · intro j
    exact ⟨(hU (m j)).2.inter hW,⟨(hU (m j)).1,hw j⟩,Set.inter_subset_right⟩
  · intro j l hjl
    have h := hsep (Set.mem_range_self j) (Set.mem_range_self l) (fun e ↦ hjl (hi e))
    exact h.mono Set.inter_subset_left Set.inter_subset_left

private theorem exists_packed_bubble_pairs_at_sites {n : ℕ} {M «ι» : Type*} [Fintype «ι»]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (heven : Even n) (m : «ι» → M) (hsM : ∀ j, s (m j) ≠ 0)
    (U : «ι» → Set M) (hU : ∀ j, IsOpen (U j)) (hmU : ∀ j, m j ∈ U j)
    (hsep : Pairwise (fun j l ↦ Disjoint (U j) (U l))) :
    let I := 𝓘(ℝ,PreEu n)
    let ν := fun x ↦ normalSpace (I := I) i x
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let κ := fun j ↦ extChartAt I (m j)
    let x₀ := fun j ↦ κ j (m j)
    let «D» := fun j ↦ fderiv ℝ (i ∘ (κ j).symm)
    ∃ (r : «ι» → ℝ) (α : «ι» → PreEu n)
      (ℓ₀ : ∀ j, PreEu n ≃ₗᵢ[ℝ] ν ((κ j).symm (x₀ j)))
      (E : «ι» → ((PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)))
      (p : («ι» × Bool) ↪ M) (μ : «ι» × Bool → ℝ)
      (N S : («ι» → Bool) → M → PreStab (2*n)),
      let d := fun j ↦ r j/12
      let q := fun u : «ι» × Bool ↦ if u.2 then x₀ u.1 + d u.1 • α u.1 else x₀ u.1 - d u.1 • α u.1
      let K := ⋃ j, (κ j).symm '' Metric.closedBall (x₀ j) (r j)
      let detAt := fun j (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) ↦
        ((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      (∀ j, 0 < r j ∧ ‖α j‖ = 1 ∧ Metric.closedBall (x₀ j) (r j) ⊆ (κ j).target ∧
        ∀ (v : PreEu n) (w : PreStab n), E j (v,w) =
          WithLp.toLp 2 («D» j (x₀ j) v + (ℓ₀ j w.fst : PreEu (2*n)),w.snd)) ∧
      IsCompact K ∧ K ⊆ (⋃ j, U j) ∩ {x | s x ≠ 0} ∧ (Set.range p).ncard = 2 * Fintype.card «ι» ∧
      (∀ u, p u = (κ u.1).symm (q u) ∧ q u ∈ Metric.ball (x₀ u.1) (r u.1/4) ∧
        p u ∈ K ∧ p u ∈ U u.1 ∧ 0 < μ u) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, ∀ b, N b x = last ∧ S b x = hor (s x)) ∧
      ∀ b : «ι» → Bool, ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) ∧
        ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) ∧
        (∀ x, ‖N b x‖ = 1 ∧ (N b x).fst ∈ ν x ∧ (S b x).fst ∈ ν x ∧
          inner ℝ (S b x) (N b x) = 0) ∧
        (∀ x, x ∉ K → N b x = last ∧ S b x = hor (s x)) ∧
        {x | S b x = 0} = {x | s x = 0} ∪ Set.range p ∧
        ∀ u : «ι» × Bool,
          let DS := fderiv ℝ (S b ∘ (κ u.1).symm) (q u)
          HasFDerivAt (S b ∘ (κ u.1).symm) DS (q u) ∧ (∀ h, ‖DS h‖ = (d u.1)⁻¹*‖h‖) ∧
            Function.Injective DS ∧ DS.toLinearMap.range =
              (ν (p u)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b (p u))ᗮ ∧
            ∃ F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
              (∀ (v h : PreEu n) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                hor («D» u.1 (q u) v) + DS h + t • N b (p u)) ∧
              detAt u.1 F = (if b u.1 then μ u else -μ u) := by
  classical
  intro I ν hor last κ x₀ «D»
  obtain ⟨r,α,ℓ₀,E,μp,μm,Ng,Sg,H⟩ :=
    exists_global_finite_even_dim_opposite_bubble_pairs_in i hi hinj s hs hn
      m hsM heven U hU hmU hsep
  let qp := fun j ↦ x₀ j + (r j/12) • α j
  let qm := fun j ↦ x₀ j - (r j/12) • α j
  let Kj := fun j ↦ (κ j).symm '' Metric.closedBall (x₀ j) (r j)
  let N := fun (b : «ι» → Bool) x ↦ last + ∑ j, (Ng j (b j) x - last)
  let S := fun (b : «ι» → Bool) x ↦ hor (s x) + ∑ j, (Sg j (b j) x - hor (s x))
  obtain ⟨hg,hpInj,_,hgerm,hfamily⟩ := H
  let p : («ι» × Bool) ↪ M :=
    ⟨fun u ↦ if u.2 then (κ u.1).symm (qp u.1) else (κ u.1).symm (qm u.1),hpInj⟩
  let μ := fun u : «ι» × Bool ↦ if u.2 then μp u.1 else μm u.1
  refine ⟨r,α,ℓ₀,E,p,μ,N,S,?_⟩
  intro d q K detAt
  refine ⟨?_,?_,?_,?_,?_,hgerm,?_⟩
  · intro j
    obtain ⟨hr,ha,ht,_,_,_,_,_,_,hE,_⟩ := hg j
    exact ⟨hr,ha,ht,hE⟩
  · exact isCompact_iUnion (fun j ↦ (hg j).2.2.2.1)
  · intro x hx
    obtain ⟨j,hj⟩ : ∃ j, x ∈ Kj j := Set.mem_iUnion.mp hx
    exact ⟨Set.mem_iUnion.mpr ⟨j,(hg j).2.2.2.2.1 hj⟩,(hg j).2.2.2.2.2.1 x hj⟩
  · rw [Set.ncard_range_of_injective p.injective, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_bool, Nat.mul_comm (Fintype.card «ι») 2]
  · rintro ⟨j,c⟩
    obtain ⟨hr,_,_,_,_,_,hp,hm,_,_,hμp,hμm⟩ := hg j
    have hsub : Metric.ball (x₀ j) (r j/4) ⊆ Metric.closedBall (x₀ j) (r j) :=
      (Metric.ball_subset_ball (by linarith : r j/4 ≤ r j)).trans Metric.ball_subset_closedBall
    cases c with
    | false =>
      have hK : (κ j).symm (qm j) ∈ Kj j := ⟨qm j,hsub hm,rfl⟩
      exact ⟨rfl,hm,Set.mem_iUnion.mpr ⟨j,hK⟩,(hg j).2.2.2.2.1 hK,hμm⟩
    | true =>
      have hK : (κ j).symm (qp j) ∈ Kj j := ⟨qp j,hsub hp,rfl⟩
      exact ⟨rfl,hp,Set.mem_iUnion.mpr ⟨j,hK⟩,(hg j).2.2.2.2.1 hK,hμp⟩
  · intro b
    obtain ⟨hnsm,hssm,hunit,hnorm,ho,hout,hz,hjet⟩ := hfamily b
    refine ⟨hnsm,hssm,fun x ↦ ⟨hunit x,(hnorm x).1,(hnorm x).2,ho x⟩,hout,?_,?_⟩
    · ext x
      change S b x = 0 ↔ s x = 0 ∨ x ∈ Set.range p
      apply (hz x).trans
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨j,h | h⟩
        · exact ⟨(j,true),h.symm⟩
        · exact ⟨(j,false),h.symm⟩
      · rintro ⟨⟨j,c⟩,rfl⟩
        cases c with
        | false => exact ⟨j,Or.inr rfl⟩
        | true => exact ⟨j,Or.inl rfl⟩
    · rintro ⟨j,c⟩
      obtain ⟨hd,Fp,Fm,hFp,hFm,hdetp,hdetm⟩ := hjet j
      cases c with
      | false =>
        intro DS
        obtain ⟨h1,h2,h3,h4⟩ := hd (qm j) (Or.inr rfl)
        exact ⟨h1,h2,h3,h4,Fm,hFm,hdetm⟩
      | true =>
        intro DS
        obtain ⟨h1,h2,h3,h4⟩ := hd (qp j) (Or.inl rfl)
        exact ⟨h1,h2,h3,h4,Fp,hFp,hdetp⟩

/-- Inside a prescribed neighborhood, insert exactly two new points per disk.
Each disk has its own choice of sign at its two points. -/
theorem exists_global_even_dim_k_bubble_pairs_in {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hpos : 0 < n) (heven : Even n) (m₀ : M) (hs₀ : s m₀ ≠ 0)
    (B : Set M) (hB : IsOpen B) (hmB : m₀ ∈ B) (k : ℕ) :
    let I := 𝓘(ℝ,PreEu n)
    let ν := fun x ↦ normalSpace (I := I) i x
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    ∃ m : Fin k → M,
      let κ := fun j ↦ extChartAt I (m j)
      let x₀ := fun j ↦ κ j (m j)
      let «D» := fun j ↦ fderiv ℝ (i ∘ (κ j).symm)
      ∃ (r : Fin k → ℝ) (α : Fin k → PreEu n)
        (ℓ₀ : ∀ j, PreEu n ≃ₗᵢ[ℝ] ν ((κ j).symm (x₀ j)))
        (E : Fin k → ((PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)))
        (p : (Fin k × Bool) ↪ M) (μ : Fin k × Bool → ℝ)
        (N S : (Fin k → Bool) → M → PreStab (2*n)),
        let d := fun j ↦ r j/12
        let q := fun u : Fin k × Bool ↦ if u.2 then x₀ u.1 + d u.1 • α u.1 else x₀ u.1 - d u.1 • α u.1
        let K := ⋃ j, (κ j).symm '' Metric.closedBall (x₀ j) (r j)
        let detAt := fun j (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) ↦
          ((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
        (∀ j, 0 < r j ∧ ‖α j‖ = 1 ∧ Metric.closedBall (x₀ j) (r j) ⊆ (κ j).target ∧
          ∀ (v : PreEu n) (w : PreStab n), E j (v,w) =
            WithLp.toLp 2 («D» j (x₀ j) v + (ℓ₀ j w.fst : PreEu (2*n)),w.snd)) ∧
        IsCompact K ∧ K ⊆ B ∩ {x | s x ≠ 0} ∧ (Set.range p).ncard = 2*k ∧
        (∀ u, p u = (κ u.1).symm (q u) ∧ q u ∈ Metric.ball (x₀ u.1) (r u.1/4) ∧
          p u ∈ K ∧ 0 < μ u) ∧
        (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, ∀ b, N b x = last ∧ S b x = hor (s x)) ∧
        ∀ b : Fin k → Bool, ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) ∧
          ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) ∧
          (∀ x, ‖N b x‖ = 1 ∧ (N b x).fst ∈ ν x ∧ (S b x).fst ∈ ν x ∧
            inner ℝ (S b x) (N b x) = 0) ∧
          (∀ x, x ∉ K → N b x = last ∧ S b x = hor (s x)) ∧
          {x | S b x = 0} = {x | s x = 0} ∪ Set.range p ∧
          ∀ u : Fin k × Bool,
            let DS := fderiv ℝ (S b ∘ (κ u.1).symm) (q u)
            HasFDerivAt (S b ∘ (κ u.1).symm) DS (q u) ∧ (∀ h, ‖DS h‖ = (d u.1)⁻¹*‖h‖) ∧
              Function.Injective DS ∧ DS.toLinearMap.range =
                (ν (p u)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b (p u))ᗮ ∧
              ∃ F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
                (∀ (v h : PreEu n) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                  hor («D» u.1 (q u) v) + DS h + t • N b (p u)) ∧
                detAt u.1 F = (if b u.1 then μ u else -μ u) := by
  classical
  intro I ν hor last
  obtain ⟨m,U,_,hmU,hsep⟩ := exists_finite_disjoint_nonzero_neighborhoods
    hpos s hs.continuous m₀ hs₀ B hB hmB k
  have hsM (j : Fin k) : s (m j) ≠ 0 := ((hmU j).2.2 (hmU j).2.1).2
  refine ⟨m,?_⟩
  intro κ x₀ «D»
  obtain ⟨r,α,ℓ₀,E,p,μ,N,S,H⟩ := exists_packed_bubble_pairs_at_sites i hi hinj s hs hn
    heven m hsM U (fun j ↦ (hmU j).1) (fun j ↦ (hmU j).2.1) hsep
  refine ⟨r,α,ℓ₀,E,p,μ,N,S,?_⟩
  intro d q K detAt
  obtain ⟨hgeo,hK,hsubset,hcard,hp,hgerm,hfamily⟩ := H
  refine ⟨hgeo,hK,?_,?_,?_,hgerm,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hsubset hx).1
    exact ⟨((hmU j).2.2 hj).1,(hsubset hx).2⟩
  · simpa only [Fintype.card_fin] using hcard
  · intro u
    exact ⟨(hp u).1,(hp u).2.1,(hp u).2.2.1,(hp u).2.2.2.2⟩
  · exact hfamily

end CriticalEmbedding.Stress

noncomputable section
namespace CriticalEmbedding.Stress
open CriticalEmbedding.NewBatch10

private def stabilizedZeroIndexSlotReordering (n : ℕ) :
    ((PreEu n × ℝ) × (PreEu n × ℝ)) ≃ₗ[ℝ] ((PreEu n × PreStab n) × ℝ) :=
  { toFun := fun u ↦ ((u.1.1, WithLp.toLp 2 (u.2.1,u.1.2)), u.2.2)
    invFun := fun u ↦ ((u.1.1,u.1.2.snd),(u.1.2.fst,u.2))
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Compare any two complete frames in the stated material basis and ambient coordinates. -/
theorem stabilized_relative_zero_index_comparison_of_columns (n : ℕ) :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A B : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0 : X),s)),0)) →
      (∀ H h t, B H (h,t) = c (H (0, WithLp.toLp 2 (h,(0 : ℝ))),t)) →
      ∀ E F : Y ≃ₗ[ℝ] G,
        relativeZeroDet b (A F) (B F) =
          relativeZeroDet b (A E) (B E) * (E.symm.toLinearMap.comp F.toLinearMap).det ∧
        relativeZeroIndex b (A E) (B E) * relativeZeroIndex b (A F) (B F) =
          (SignType.sign (E.symm.toLinearMap.comp F.toLinearMap).det : ℤ) := by
  classical
  intro X V Y G Z b c A B hA hB
  let p : (V × V) ≃ₗ[ℝ] (Y × ℝ) := stabilizedZeroIndexSlotReordering n
  let aug (H : Y ≃ₗ[ℝ] G) : (V × V) ≃ₗ[ℝ] Z :=
    p.trans ((H.prodCongr (LinearEquiv.refl ℝ ℝ)).trans c)
  have hcols (H : Y ≃ₗ[ℝ] G) : (A H).coprod (B H) = (aug H).toLinearMap := by
    have hleft : A H = (aug H).toLinearMap.comp (LinearMap.inl ℝ V V) := by
      apply LinearMap.ext
      rintro ⟨v,s⟩
      exact hA H v s
    have hright : B H = (aug H).toLinearMap.comp (LinearMap.inr ℝ V V) := by
      apply LinearMap.ext
      rintro ⟨h,t⟩
      exact hB H h t
    rw [hleft,hright]
    exact LinearMap.coprod_comp_inl_inr _
  intro E F
  let R := E.symm.toLinearMap.comp F.toLinearMap
  let U := R.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  let T := p.symm.toLinearMap.comp (U.comp p.toLinearMap)
  have ht : T.det = R.det := by
    calc
      T.det = U.det := LinearMap.det_conj U p.symm
      _ = R.det := by rw [show U = R.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) from rfl,
        LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hf : (aug F).toLinearMap = (aug E).toLinearMap.comp T := by
    apply LinearMap.ext
    intro u
    change c (F (p u).1,(p u).2) =
      c (E (p (p.symm (E.symm (F (p u).1),(p u).2))).1,
        (p (p.symm (E.symm (F (p u).1),(p u).2))).2)
    simp only [LinearEquiv.apply_symm_apply]
  let order : Fin (n+1) ⊕ Fin (n+1) ≃ Fin (2*(n+1)) :=
    finSumFinEquiv.trans (finCongr (two_mul (n+1)).symm)
  let amb := (EuclideanSpace.basisFun (Fin (2*(n+1))) ℝ).toBasis.reindex order.symm
  have hmat (H : Y ≃ₗ[ℝ] G) : relativeZeroDet b (A H) (B H) =
      (LinearMap.toMatrix (b.prod b) amb (aug H).toLinearMap).det := by
    change (LinearMap.toMatrix (b.prod b) amb ((A H).coprod (B H))).det = _
    rw [hcols H]
  have hd : relativeZeroDet b (A F) (B F) = relativeZeroDet b (A E) (B E) * R.det := by
    rw [hmat F,hmat E,hf,LinearMap.toMatrix_comp (b.prod b) (b.prod b) amb,
      Matrix.det_mul,LinearMap.det_toMatrix,ht]
  refine ⟨hd,?_⟩
  have hnz : relativeZeroDet b (A E) (B E) ≠ 0 := by
    rw [hmat E]
    exact ((aug E).isUnit_det (b.prod b) amb).ne_zero
  change (SignType.sign (relativeZeroDet b (A E) (B E)) : ℤ) *
      (SignType.sign (relativeZeroDet b (A F) (B F)) : ℤ) = (SignType.sign R.det : ℤ)
  rw [hd, sign_mul, SignType.coe_mul]
  rcases lt_or_gt_of_ne hnz with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- Add one fixed scalar slot to the material and ambient spaces. For the two square
column tables, the product of their relative zero indices measures the determinant
in the reference frame. Both tables use the same material basis and ambient coordinates. -/
theorem exists_stabilized_relative_zero_index_coordinates (n : ℕ) :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    ∃ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A B : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0 : X),s)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0, WithLp.toLp 2 (h,(0 : ℝ))),t)) ∧
      ∀ E F : Y ≃ₗ[ℝ] G,
        relativeZeroDet b (A F) (B F) =
          relativeZeroDet b (A E) (B E) * (E.symm.toLinearMap.comp F.toLinearMap).det ∧
        relativeZeroIndex b (A E) (B E) * relativeZeroIndex b (A F) (B F) =
          (SignType.sign (E.symm.toLinearMap.comp F.toLinearMap).det : ℤ) := by
  classical
  intro X V Y G Z
  have hv : Module.finrank ℝ V = n+1 := by
    change Module.finrank ℝ (PreEu n × ℝ) = n+1
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hg : Module.finrank ℝ G = 2*n+1 := by
    calc
      _ = Module.finrank ℝ (PreEu (2*n) × ℝ) :=
        (WithLp.linearEquiv 2 ℝ (PreEu (2*n) × ℝ)).finrank_eq
      _ = _ := by rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hz : Module.finrank ℝ (G × ℝ) = Module.finrank ℝ Z := by
    change Module.finrank ℝ (G × ℝ) = Module.finrank ℝ (PreEu (2*(n+1)))
    rw [Module.finrank_prod, hg, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  let b := Module.finBasisOfFinrankEq ℝ V hv
  let c : (G × ℝ) ≃ₗ[ℝ] Z := LinearEquiv.ofFinrankEq (G × ℝ) Z hz
  let p : (V × V) ≃ₗ[ℝ] (Y × ℝ) := stabilizedZeroIndexSlotReordering n
  let aug (H : Y ≃ₗ[ℝ] G) : (V × V) ≃ₗ[ℝ] Z :=
    p.trans ((H.prodCongr (LinearEquiv.refl ℝ ℝ)).trans c)
  let A (H : Y ≃ₗ[ℝ] G) := (aug H).toLinearMap.comp (LinearMap.inl ℝ V V)
  let B (H : Y ≃ₗ[ℝ] G) := (aug H).toLinearMap.comp (LinearMap.inr ℝ V V)
  have hA (H : Y ≃ₗ[ℝ] G) (v : X) (s : ℝ) :
      A H (v,s) = c (H (v, WithLp.toLp 2 ((0 : X),s)),0) := rfl
  have hB (H : Y ≃ₗ[ℝ] G) (h : X) (t : ℝ) :
      B H (h,t) = c (H (0, WithLp.toLp 2 (h,(0 : ℝ))),t) := rfl
  exact ⟨b,c,A,B,hA,hB,stabilized_relative_zero_index_comparison_of_columns n b c A B hA hB⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress
open CriticalEmbedding.NewBatch10

private theorem stabilized_relative_zero_index_baseline
    (n : ℕ) (β : Module.Basis (Fin n) ℝ (PreEu n))
    (ri : ((PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) → ℤ)
    (hcmp : ∀ E F, ri E * ri F =
      (SignType.sign (E.symm.toLinearMap.comp F.toLinearMap).det : ℤ)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ («D» S : PreEu n →ₗ[ℝ] PreEu (2*n))
        (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)),
        (∀ v h t, F (v, WithLp.toLp 2 (h,t)) = WithLp.toLp 2 («D» v + S h,t)) →
        ri F = ε * relativeZeroIndex β «D» S := by
  classical
  let order : Fin n ⊕ Fin n ≃ Fin (2*n) :=
    finSumFinEquiv.trans (finCongr (two_mul n).symm)
  let amb := (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis.reindex order.symm
  let U₀ := (β.prod β).equiv amb (Equiv.refl _)
  let p : (PreEu n × PreStab n) ≃ₗ[ℝ] ((PreEu n × PreEu n) × ℝ) :=
    { toFun := fun w ↦ ((w.1,w.2.fst),w.2.snd)
      invFun := fun w ↦ (w.1.1,WithLp.toLp 2 (w.1.2,w.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let F₀ := p.trans ((U₀.prodCongr (LinearEquiv.refl ℝ ℝ)).trans
    (WithLp.linearEquiv 2 ℝ (PreEu (2*n) × ℝ)).symm)
  have hid : F₀.symm.toLinearMap.comp F₀.toLinearMap =
      (LinearMap.id : (PreEu n × PreStab n) →ₗ[ℝ] (PreEu n × PreStab n)) := by
    apply LinearMap.ext
    intro w
    exact F₀.symm_apply_apply w
  have hself := hcmp F₀ F₀
  rw [hid, LinearMap.det_id] at hself
  have hs : ri F₀ * ri F₀ = 1 := by
    simpa only [sign_one,SignType.coe_one] using hself
  refine ⟨ri F₀, sq_eq_one_iff.mp (by simpa only [pow_two] using hs), ?_⟩
  intro «D» S F hF
  let U := «D».coprod S
  let R := U₀.symm.toLinearMap.comp U
  let T := R.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hu : U = U₀.toLinearMap.comp R := by
    apply LinearMap.ext
    intro w
    exact (U₀.apply_symm_apply (U w)).symm
  have hu₀ : LinearMap.toMatrix (β.prod β) amb U₀.toLinearMap = 1 :=
    LinearMap.toMatrix_basis_equiv amb (β.prod β)
  have hdold : relativeZeroDet β «D» S = R.det := by
    change (LinearMap.toMatrix (β.prod β) amb U).det = R.det
    rw [hu,LinearMap.toMatrix_comp (β.prod β) (β.prod β) amb,Matrix.det_mul,
      hu₀,Matrix.det_one,one_mul,LinearMap.det_toMatrix]
  have hc : F₀.symm.toLinearMap.comp F.toLinearMap =
      p.symm.toLinearMap.comp (T.comp p.toLinearMap) := by
    apply LinearMap.ext
    intro w
    change F₀.symm (F (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd))) =
      p.symm (R (w.1,w.2.fst),w.2.snd)
    rw [hF] <;> rfl
  have hrel : (F₀.symm.toLinearMap.comp F.toLinearMap).det = R.det := by
    rw [hc]
    calc
      _ = T.det := LinearMap.det_conj T p.symm
      _ = R.det := by
        change (R.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = R.det
        rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  have hr : ri F₀ * ri F = relativeZeroIndex β «D» S := by
    change ri F₀ * ri F = (SignType.sign (relativeZeroDet β «D» S) : ℤ)
    rw [hdold,← hrel]
    exact hcmp F₀ F
  calc
    ri F = (ri F₀ * ri F₀) * ri F := by rw [hs,one_mul]
    _ = ri F₀ * relativeZeroIndex β «D» S := by rw [mul_assoc,hr]

/-- Changing both material columns by the same linear equivalence preserves the
relative zero index in the given material basis and ambient coordinates. -/
theorem stabilized_relative_zero_index_reparametrize_of_columns (n : ℕ) :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A B : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0 : X),s)),0)) →
      (∀ H h t, B H (h,t) = c (H (0, WithLp.toLp 2 (h,(0 : ℝ))),t)) →
      ∀ P : X ≃ₗ[ℝ] X, ∃ R : Y ≃ₗ[ℝ] Y,
        (∀ (v h : X) (t : ℝ), R (v,WithLp.toLp 2 (h,t)) =
          (P v,WithLp.toLp 2 (P h,t))) ∧
        R.toLinearMap.det = P.toLinearMap.det ^ 2 ∧ 0 < R.toLinearMap.det ∧
        ∀ F : Y ≃ₗ[ℝ] G,
          relativeZeroIndex b (A (R.trans F)) (B (R.trans F)) = relativeZeroIndex b (A F) (B F) := by
  classical
  intro X V Y G Z b c A B hA hB
  have hfactor := stabilized_relative_zero_index_comparison_of_columns n b c A B hA hB
  intro P
  let K := WithLp.linearEquiv 2 ℝ (X × ℝ)
  let U := P.prodCongr (LinearEquiv.refl ℝ ℝ)
  let T := K.trans (U.trans K.symm)
  let R := P.prodCongr T
  have ht : T.toLinearMap.det = P.toLinearMap.det := by
    calc
      T.toLinearMap.det = U.toLinearMap.det := LinearMap.det_conj U.toLinearMap K.symm
      _ = P.toLinearMap.det := by
        change (P.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
        rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  have hr : R.toLinearMap.det = P.toLinearMap.det ^ 2 := by
    change (P.toLinearMap.prodMap T.toLinearMap).det = _
    rw [LinearMap.det_prodMap,ht,pow_two]
  have hpos : 0 < R.toLinearMap.det := by
    rw [hr]
    exact sq_pos_of_ne_zero P.isUnit_det'.ne_zero
  refine ⟨R,fun _ _ _ ↦ rfl,hr,hpos,?_⟩
  intro F
  have hcancel : F.symm.toLinearMap.comp (R.trans F).toLinearMap = R.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact F.symm_apply_apply (R v)
  change (SignType.sign (relativeZeroDet b (A (R.trans F)) (B (R.trans F))) : ℤ) =
    (SignType.sign (relativeZeroDet b (A F) (B F)) : ℤ)
  rw [(hfactor F (R.trans F)).1,hcancel,sign_mul,sign_pos hpos,mul_one]

/-- A fixed sign compares every horizontal old zero block with its ordinary index.
The same coordinates also preserve the index under every material change of basis. -/
theorem exists_stabilized_relative_zero_index_coordinates_with_baseline (n : ℕ) :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ∃ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A B : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z) (ε : ℤ),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0 : X),s)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0, WithLp.toLp 2 (h,(0 : ℝ))),t)) ∧
      (∀ E F : Y ≃ₗ[ℝ] G,
        relativeZeroDet b (A F) (B F) =
          relativeZeroDet b (A E) (B E) * (E.symm.toLinearMap.comp F.toLinearMap).det ∧
        relativeZeroIndex b (A E) (B E) * relativeZeroIndex b (A F) (B F) =
          (SignType.sign (E.symm.toLinearMap.comp F.toLinearMap).det : ℤ)) ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ («D» S : X →ₗ[ℝ] PreEu (2*n)) (F : Y ≃ₗ[ℝ] G),
        (∀ v h t, F (v,WithLp.toLp 2 (h,t)) = WithLp.toLp 2 («D» v + S h,t)) →
        relativeZeroIndex b (A F) (B F) = ε * relativeZeroIndex β «D» S) ∧
      ∀ P : X ≃ₗ[ℝ] X, ∃ R : Y ≃ₗ[ℝ] Y,
        (∀ (v h : X) (t : ℝ), R (v,WithLp.toLp 2 (h,t)) =
          (P v,WithLp.toLp 2 (P h,t))) ∧
        R.toLinearMap.det = P.toLinearMap.det ^ 2 ∧ 0 < R.toLinearMap.det ∧
        ∀ F : Y ≃ₗ[ℝ] G,
          relativeZeroIndex b (A (R.trans F)) (B (R.trans F)) = relativeZeroIndex b (A F) (B F) := by
  classical
  intro X V Y G Z β
  obtain ⟨b,c,A,B,hA,hB,hfactor⟩ := exists_stabilized_relative_zero_index_coordinates n
  obtain ⟨ε,hε,hold⟩ := stabilized_relative_zero_index_baseline n β
    (fun H ↦ relativeZeroIndex b (A H) (B H)) (fun E F ↦ (hfactor E F).2)
  refine ⟨b,c,A,B,ε,hA,hB,hfactor,hε,hold,?_⟩
  exact stabilized_relative_zero_index_reparametrize_of_columns n b c A B hA hB

/-- Material tangent columns, derivative columns in the residual normal plane,
and the normal axis together give an ambient basis. -/
theorem exists_stabilized_normal_derivative_column_frame {n : ℕ}
    («D» : PreEu n →L[ℝ] PreEu (2*n)) (N : PreStab (2*n))
    (hN : N.fst ∈ «D».toLinearMap.rangeᗮ)
    (B : PreEu n →L[ℝ] PreStab (2*n))
    (hB : B.toLinearMap.range =
      («D».toLinearMap.rangeᗮ).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N)ᗮ) :
    ∃ F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
      ∀ (v h : PreEu n) (t : ℝ), F (v, WithLp.toLp 2 (h,t)) =
        WithLp.toLp 2 («D» v,(0:ℝ)) + B h + t • N := by
  classical
  let E := PreEu (2*n)
  let G := PreStab (2*n)
  let C := («D».toLinearMap.rangeᗮ).comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap
  let hor : E →ₗ[ℝ] G := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toLinearMap.comp
    (LinearMap.inl ℝ E ℝ)
  let J : PreStab n →ₗ[ℝ] G :=
    B.toLinearMap.comp (WithLp.fstL 2 ℝ (PreEu n) ℝ).toLinearMap +
      (LinearMap.toSpanSingleton ℝ G N).comp (WithLp.sndL 2 ℝ (PreEu n) ℝ).toLinearMap
  let L := (hor.comp «D».toLinearMap).coprod J
  have hL (v h : PreEu n) (t : ℝ) :
      L (v, WithLp.toLp 2 (h,t)) = hor («D» v) + B h + t • N := by
    change hor («D» v) + (B h + t • N) = (hor («D» v) + B h) + t • N
    exact (add_assoc _ _ _).symm
  have hsur : Function.Surjective L := by
    intro g
    obtain ⟨tv,ht,nv,hn,hg⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := «D».toLinearMap.range) g.fst
    obtain ⟨v,hv⟩ := ht
    change «D» v = tv at hv
    let w : G := WithLp.toLp 2 (nv,g.snd)
    have hw : w ∈ C := hn
    have hNC : N ∈ C := hN
    obtain ⟨a,ha,b,hb,hwab⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := ℝ ∙ N) w
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ha
    have hbC : b ∈ C := by
      have hba : b = w - a := by rw [hwab]; abel
      rw [hba, ← ht]
      exact C.sub_mem hw (C.smul_mem t hNC)
    have hbr : b ∈ B.toLinearMap.range := by
      rw [hB]
      exact ⟨hbC,hb⟩
    obtain ⟨h,hh⟩ := hbr
    change B h = b at hh
    refine ⟨(v, WithLp.toLp 2 (h,t)),?_⟩
    calc
      L (v, WithLp.toLp 2 (h,t)) = hor («D» v) + B h + t • N := hL v h t
      _ = hor tv + b + a := by rw [hv,hh,ht]
      _ = hor tv + w := by rw [hwab]; abel
      _ = g := by
        apply (WithLp.equiv 2 (E × ℝ)).injective
        apply Prod.ext
        · change tv + nv = g.fst
          exact hg.symm
        · change 0 + g.snd = g.snd
          exact zero_add _
  have hdim : Module.finrank ℝ (PreEu n × PreStab n) = Module.finrank ℝ (PreStab (2*n)) := by
    rw [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (PreEu n × ℝ)).finrank_eq,
      (WithLp.linearEquiv 2 ℝ (PreEu (2*n) × ℝ)).finrank_eq]
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  exact ⟨LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hdim).mpr hsur,hsur⟩,
    fun v h t ↦ hL v h t⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped ContDiff Topology BigOperators

private theorem maximal_chart_symm_fderiv_range {n : ℕ} {M F : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : M → F)
    (hg : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,F) ∞ g)
    (κ : OpenPartialHomeomorph M (PreEu n)) (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℝ,PreEu n) ∞ M)
    (z : PreEu n) (hz : z ∈ κ.target) :
    (fderiv ℝ (g ∘ κ.symm) z).toLinearMap.range =
      (mvfderiv 𝓘(ℝ,PreEu n) g (κ.symm z)).toLinearMap.range := by
  let I := 𝓘(ℝ,PreEu n)
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  have hd : κ.MDifferentiable I I :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hκ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hκ).mdifferentiableOn (by simp)⟩
  have hcomp := mvfderiv_comp z (hg.mdifferentiable (by simp) (κ.symm z)) (hd.mdifferentiableAt_symm hz)
  rw [mvfderiv_eq_fderiv] at hcomp
  have hsur : Function.Surjective (mfderiv I I κ.symm z) := hd.symm.mfderiv_surjective hz
  ext w
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨mfderiv I I κ.symm z (e.symm v), ?_⟩
    calc
      mvfderiv I g (κ.symm z) (mfderiv I I κ.symm z (e.symm v)) =
          fderiv ℝ (g ∘ κ.symm) z (e (e.symm v)) :=
        (DFunLike.congr_fun hcomp (e.symm v)).symm
      _ = w := by rw [e.apply_symm_apply]; exact hv
  · rintro ⟨v,hv⟩
    obtain ⟨u,hu⟩ := hsur v
    refine ⟨e u, ?_⟩
    calc
      fderiv ℝ (g ∘ κ.symm) z (e u) =
        mvfderiv I g (κ.symm z) (mfderiv I I κ.symm z u) := DFunLike.congr_fun hcomp u
      _ = w := by rw [hu]; exact hv

theorem fderiv_comp_extChartAt_symm_range_eq_mvfderiv_range {n : ℕ} {M F : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : M → F)
    (hg : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,F) ∞ g) (c : M) (z : PreEu n)
    (hz : z ∈ (extChartAt 𝓘(ℝ,PreEu n) c).target) :
    (fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ,PreEu n) c).symm) z).toLinearMap.range =
      (mvfderiv 𝓘(ℝ,PreEu n) g ((extChartAt 𝓘(ℝ,PreEu n) c).symm z)).toLinearMap.range := by
  have hz' : z ∈ (chartAt (PreEu n) c).target := by
    rw [extChartAt_target] at hz
    exact hz.1
  exact maximal_chart_symm_fderiv_range g hg (chartAt (PreEu n) c)
    (IsManifold.chart_mem_maximalAtlas c) z hz'

private theorem exists_transverse_bubble_pairs_at_sites {n : ℕ} {M «ι» : Type*} [Fintype «ι»]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (heven : Even n) (m : «ι» → M) (hsM : ∀ j, s (m j) ≠ 0)
    (U : «ι» → Set M) (hU : ∀ j, IsOpen (U j)) (hmU : ∀ j, m j ∈ U j)
    (hsep : Pairwise (fun j l ↦ Disjoint (U j) (U l)))
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let I := 𝓘(ℝ,PreEu n)
    let ν := fun x ↦ normalSpace (I := I) i x
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let H₀ : PreEu (2*n) →L[ℝ] PreStab (2*n) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod (0 : PreEu (2*n) →L[ℝ] ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let κ := fun j ↦ extChartAt I (m j)
    let x₀ := fun j ↦ κ j (m j)
    let «D» := fun j ↦ fderiv ℝ (i ∘ (κ j).symm)
    ∃ (r : «ι» → ℝ) (α : «ι» → PreEu n)
      (ℓ₀ : ∀ j, PreEu n ≃ₗᵢ[ℝ] ν ((κ j).symm (x₀ j)))
      (E : «ι» → ((PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)))
      (p : («ι» × Bool) ↪ M) (μ : «ι» × Bool → ℝ)
      (N S : («ι» → Bool) → M → PreStab (2*n)),
      let d := fun j ↦ r j/12
      let q := fun u : «ι» × Bool ↦ if u.2 then x₀ u.1 + d u.1 • α u.1 else x₀ u.1 - d u.1 • α u.1
      let K := ⋃ j, (κ j).symm '' Metric.closedBall (x₀ j) (r j)
      let detAt := fun j (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) ↦
        ((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
      (∀ j, 0 < r j ∧ ‖α j‖ = 1 ∧ Metric.closedBall (x₀ j) (r j) ⊆ (κ j).target ∧
        ∀ (v : PreEu n) (w : PreStab n), E j (v,w) =
          WithLp.toLp 2 («D» j (x₀ j) v + (ℓ₀ j w.fst : PreEu (2*n)),w.snd)) ∧
      IsCompact K ∧ K ⊆ (⋃ j, U j) ∩ {x | s x ≠ 0} ∧ (Set.range p).ncard = 2 * Fintype.card «ι» ∧
      (∀ u, p u = (κ u.1).symm (q u) ∧ q u ∈ Metric.ball (x₀ u.1) (r u.1/4) ∧
        p u ∈ K ∧ p u ∈ U u.1 ∧ 0 < μ u) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, ∀ b, N b x = last ∧ S b x = hor (s x)) ∧
      ∀ b : «ι» → Bool, ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) ∧
        ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) ∧
        (∀ x, ‖N b x‖ = 1 ∧ (N b x).fst ∈ ν x ∧ (S b x).fst ∈ ν x ∧
          inner ℝ (S b x) (N b x) = 0) ∧
        (∀ x, x ∉ K → N b x = last ∧ S b x = hor (s x)) ∧
        {x | S b x = 0} = {x | s x = 0} ∪ Set.range p ∧
        {x | S b x = 0}.Finite ∧ {x | S b x = 0}.ncard = {x | s x = 0}.ncard + 2 * Fintype.card «ι» ∧
        (∀ y, S b y = 0 →
          let κy := extChartAt I y
          let DS := fderiv ℝ (S b ∘ κy.symm) (κy y)
          HasFDerivAt (S b ∘ κy.symm) DS (κy y) ∧ DS.toLinearMap.range =
            (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b y)ᗮ) ∧
        (∀ y, s y = 0 →
          let κy := extChartAt I y
          fderiv ℝ (S b ∘ κy.symm) (κy y) = H₀.comp (fderiv ℝ (s ∘ κy.symm) (κy y)) ∧
          N b y = last) ∧
        ∀ u : «ι» × Bool,
          let DS := fderiv ℝ (S b ∘ (κ u.1).symm) (q u)
          HasFDerivAt (S b ∘ (κ u.1).symm) DS (q u) ∧ (∀ h, ‖DS h‖ = (d u.1)⁻¹*‖h‖) ∧
            Function.Injective DS ∧ DS.toLinearMap.range =
              (ν (p u)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b (p u))ᗮ ∧
            ∃ F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
              (∀ (v h : PreEu n) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                hor («D» u.1 (q u) v) + DS h + t • N b (p u)) ∧
              detAt u.1 F = (if b u.1 then μ u else -μ u) := by
  classical
  intro I ν hor H₀ last κ x₀ «D»
  obtain ⟨r,α,ℓ₀,E,p,μ,N,S,hfields⟩ := exists_packed_bubble_pairs_at_sites i hi hinj s hs hn
    heven m hsM U hU hmU hsep
  refine ⟨r,α,ℓ₀,E,p,μ,N,S,?_⟩
  intro d q K detAt
  obtain ⟨hgeo,hK,hKB,hpCard,hp,hgerm,hfamily⟩ := hfields
  refine ⟨hgeo,hK,hKB,hpCard,hp,hgerm,?_⟩
  have hdis : Disjoint {y | s y = 0} (Set.range p) := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨u,rfl⟩
    exact (hKB (hp u).2.2.1).2 hy
  have hperp (w : PreStab (2*n)) : w ∈ (ℝ ∙ last)ᗮ ↔ w.snd = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change inner ℝ (0 : PreEu (2*n)) w.fst + inner ℝ (1 : ℝ) w.snd = 0 ↔ w.snd = 0
    simp [Real.inner_apply]
  intro b
  obtain ⟨hN,hS,hfiber,hout,hz,hjet⟩ := hfamily b
  have old (y : M) (hy : s y = 0) :
      let κy := extChartAt I y
      fderiv ℝ (S b ∘ κy.symm) (κy y) = H₀.comp (fderiv ℝ (s ∘ κy.symm) (κy y)) ∧
      N b y = last := by
    intro κy
    have hback : Tendsto κy.symm (𝓝 (κy y)) (𝓝 y) := by
      simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) y).tendsto
    have heq : S b ∘ κy.symm =ᶠ[𝓝 (κy y)] H₀ ∘ (s ∘ κy.symm) := by
      filter_upwards [hback.eventually (hgerm y hy)] with v hv
      exact (hv b).2
    have hsc : ContDiffOn ℝ ∞ (s ∘ κy.symm) κy.target :=
      (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) y)).contDiffOn
    have hd := (hsc.contDiffAt ((isOpen_extChartAt_target (I := I) y).mem_nhds
      (mem_extChartAt_target y))).differentiableAt (by simp)
    have hchain := H₀.hasFDerivAt.comp (κy y) hd.hasFDerivAt
    exact ⟨(hchain.congr_of_eventuallyEq heq).fderiv, ((hgerm y hy).self_of_nhds b).1⟩
  refine ⟨hN,hS,hfiber,hout,hz,?_,?_,?_,old,hjet⟩
  · rw [hz]
    exact hfinite.union (Set.finite_range p)
  · rw [hz,Set.ncard_union_eq hdis hfinite (Set.finite_range p),hpCard]
  · intro y hy κy DS
    have hst : ContDiffOn ℝ ∞ (S b ∘ κy.symm) κy.target :=
      (hS.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) y)).contDiffOn
    have hdiff := (hst.contDiffAt ((isOpen_extChartAt_target (I := I) y).mem_nhds
      (mem_extChartAt_target y))).differentiableAt (by simp)
    refine ⟨hdiff.hasFDerivAt,?_⟩
    have hfix : κy.symm (κy y) = y := κy.left_inv (mem_extChartAt_source y)
    have hmem : y ∈ {z | s z = 0} ∪ Set.range p := by rw [← hz]; exact hy
    rcases hmem with hyold | hynew
    · obtain ⟨ho,hNy⟩ := old y hyold
      have hsrc : (fderiv ℝ (s ∘ κy.symm) (κy y)).toLinearMap.range = ν y := by
        have hself : (fderiv ℝ (s ∘ κy.symm) (κy y)).toLinearMap.range =
            (mvfderiv I s y).toLinearMap.range := by
          have h := fderiv_comp_extChartAt_symm_range_eq_mvfderiv_range s hs y (κy y) (mem_extChartAt_target y)
          change (fderiv ℝ (s ∘ κy.symm) (κy y)).toLinearMap.range =
            (mvfderiv I s (κy.symm (κy y))).toLinearMap.range at h
          rwa [hfix] at h
        exact hself.trans (htrans y hyold)
      change (fderiv ℝ (S b ∘ κy.symm) (κy y)).toLinearMap.range = _
      rw [ho,hNy]
      ext w
      constructor
      · rintro ⟨v,rfl⟩
        refine ⟨?_,(hperp _).mpr rfl⟩
        change fderiv ℝ (s ∘ κy.symm) (κy y) v ∈ ν y
        rw [← hsrc]
        exact ⟨v,rfl⟩
      · rintro ⟨hw,hh⟩
        change w.fst ∈ ν y at hw
        rw [← hsrc] at hw
        obtain ⟨v,hv⟩ := hw
        refine ⟨v,?_⟩
        apply (WithLp.equiv 2 (PreEu (2*n) × ℝ)).injective
        exact Prod.ext hv ((hperp w).mp hh).symm
    · obtain ⟨u,hyu⟩ := hynew
      have hrad : r u.1 / 4 ≤ r u.1 := by
        have hr := (hgeo u.1).1
        linarith
      have hqt : q u ∈ (κ u.1).target := (hgeo u.1).2.2.1
        ((Metric.ball_subset_ball hrad).trans Metric.ball_subset_closedBall (hp u).2.1)
      have hch := fderiv_comp_extChartAt_symm_range_eq_mvfderiv_range (S b) hS (m u.1) (q u) hqt
      have hsame : (κ u.1).symm (q u) = y := (hp u).1.symm.trans hyu
      have hown : DS.toLinearMap.range = (mvfderiv I (S b) y).toLinearMap.range := by
        have h := fderiv_comp_extChartAt_symm_range_eq_mvfderiv_range (S b) hS y (κy y) (mem_extChartAt_target y)
        change DS.toLinearMap.range = (mvfderiv I (S b) (κy.symm (κy y))).toLinearMap.range at h
        rwa [hfix] at h
      have hdisk : (fderiv ℝ (S b ∘ (κ u.1).symm) (q u)).toLinearMap.range =
          (mvfderiv I (S b) y).toLinearMap.range := by
        change _ = (mvfderiv I (S b) ((κ u.1).symm (q u))).toLinearMap.range at hch
        rwa [hsame] at hch
      have hrange := (hjet u).2.2.2.1
      rw [hyu] at hrange
      exact hown.trans (hdisk.symm.trans hrange)

/-- Insert two zeros per disk and identify the derivative image in each zero's own chart.
The complete pole frames use the same fields and the same signed determinants. -/
theorem exists_global_even_dim_k_bubble_pairs_with_transverse_zero_set_in {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hpos : 0 < n) (heven : Even n) (m₀ : M) (hs₀ : s m₀ ≠ 0)
    (B : Set M) (hB : IsOpen B) (hmB : m₀ ∈ B) (k : ℕ)
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let I := 𝓘(ℝ,PreEu n)
    let ν := fun x ↦ normalSpace (I := I) i x
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let H₀ : PreEu (2*n) →L[ℝ] PreStab (2*n) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod (0 : PreEu (2*n) →L[ℝ] ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    ∃ m : Fin k → M,
      let κ := fun j ↦ extChartAt I (m j)
      let x₀ := fun j ↦ κ j (m j)
      let «D» := fun j ↦ fderiv ℝ (i ∘ (κ j).symm)
      ∃ (r : Fin k → ℝ) (α : Fin k → PreEu n)
        (ℓ₀ : ∀ j, PreEu n ≃ₗᵢ[ℝ] ν ((κ j).symm (x₀ j)))
        (E : Fin k → ((PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)))
        (p : (Fin k × Bool) ↪ M) (μ : Fin k × Bool → ℝ)
        (N S : (Fin k → Bool) → M → PreStab (2*n)),
        let d := fun j ↦ r j/12
        let q := fun u : Fin k × Bool ↦ if u.2 then x₀ u.1 + d u.1 • α u.1 else x₀ u.1 - d u.1 • α u.1
        let K := ⋃ j, (κ j).symm '' Metric.closedBall (x₀ j) (r j)
        let detAt := fun j (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) ↦
          ((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det
        (∀ j, 0 < r j ∧ ‖α j‖ = 1 ∧ Metric.closedBall (x₀ j) (r j) ⊆ (κ j).target ∧
          ∀ (v : PreEu n) (w : PreStab n), E j (v,w) =
            WithLp.toLp 2 («D» j (x₀ j) v + (ℓ₀ j w.fst : PreEu (2*n)),w.snd)) ∧
        IsCompact K ∧ K ⊆ B ∩ {x | s x ≠ 0} ∧ (Set.range p).ncard = 2*k ∧
        (∀ u, p u = (κ u.1).symm (q u) ∧ q u ∈ Metric.ball (x₀ u.1) (r u.1/4) ∧
          p u ∈ K ∧ 0 < μ u) ∧
        (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, ∀ b, N b x = last ∧ S b x = hor (s x)) ∧
        ∀ b : Fin k → Bool, ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (N b) ∧
          ContMDiff I 𝓘(ℝ,PreStab (2*n)) ∞ (S b) ∧
          (∀ x, ‖N b x‖ = 1 ∧ (N b x).fst ∈ ν x ∧ (S b x).fst ∈ ν x ∧
            inner ℝ (S b x) (N b x) = 0) ∧
          (∀ x, x ∉ K → N b x = last ∧ S b x = hor (s x)) ∧
          {x | S b x = 0} = {x | s x = 0} ∪ Set.range p ∧
          {x | S b x = 0}.Finite ∧ {x | S b x = 0}.ncard = {x | s x = 0}.ncard + 2*k ∧
          (∀ y, S b y = 0 →
            let κy := extChartAt I y
            let DS := fderiv ℝ (S b ∘ κy.symm) (κy y)
            HasFDerivAt (S b ∘ κy.symm) DS (κy y) ∧ DS.toLinearMap.range =
              (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b y)ᗮ) ∧
          (∀ y, s y = 0 →
            let κy := extChartAt I y
            fderiv ℝ (S b ∘ κy.symm) (κy y) = H₀.comp (fderiv ℝ (s ∘ κy.symm) (κy y)) ∧
            N b y = last) ∧
          ∀ u : Fin k × Bool,
            let DS := fderiv ℝ (S b ∘ (κ u.1).symm) (q u)
            HasFDerivAt (S b ∘ (κ u.1).symm) DS (q u) ∧ (∀ h, ‖DS h‖ = (d u.1)⁻¹*‖h‖) ∧
              Function.Injective DS ∧ DS.toLinearMap.range =
                (ν (p u)).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N b (p u))ᗮ ∧
              ∃ F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n),
                (∀ (v h : PreEu n) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                  hor («D» u.1 (q u) v) + DS h + t • N b (p u)) ∧
                detAt u.1 F = (if b u.1 then μ u else -μ u) := by
  classical
  intro I ν hor H₀ last
  obtain ⟨m,U,_,hmU,hsep⟩ := exists_finite_disjoint_nonzero_neighborhoods
    hpos s hs.continuous m₀ hs₀ B hB hmB k
  have hsM (j : Fin k) : s (m j) ≠ 0 := ((hmU j).2.2 (hmU j).2.1).2
  refine ⟨m,?_⟩
  intro κ x₀ «D»
  obtain ⟨r,α,ℓ₀,E,p,μ,N,S,H⟩ := exists_transverse_bubble_pairs_at_sites i hi hinj s hs hn
    heven m hsM U (fun j ↦ (hmU j).1) (fun j ↦ (hmU j).2.1) hsep hfinite htrans
  refine ⟨r,α,ℓ₀,E,p,μ,N,S,?_⟩
  intro d q K detAt
  obtain ⟨hgeo,hK,hsubset,hcard,hp,hgerm,hfamily⟩ := H
  refine ⟨hgeo,hK,?_,?_,?_,hgerm,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hsubset hx).1
    exact ⟨((hmU j).2.2 hj).1,(hsubset hx).2⟩
  · simpa only [Fintype.card_fin] using hcard
  · intro u
    exact ⟨(hp u).1,(hp u).2.1,(hp u).2.2.1,(hp u).2.2.2.2⟩
  · intro bits
    obtain ⟨hN,hS,hfiber,hout,hzero,hfin,hnum,hown,hold,hjet⟩ := hfamily bits
    exact ⟨hN,hS,hfiber,hout,hzero,hfin,by simpa only [Fintype.card_fin] using hnum,
      hown,hold,hjet⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter Set CriticalEmbedding.NewBatch10
open scoped Topology ContDiff BigOperators

private theorem maximal_chart_change_columns {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (S : M → PreStab (2*n))
    (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    (κ : OpenPartialHomeomorph M (PreEu n))
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℝ,PreEu n) ∞ M) (p : M) (hp : p ∈ κ.source) :
    let I := 𝓘(ℝ,PreEu n)
    let χ := extChartAt I p
    ∃ P : PreEu n ≃ₗ[ℝ] PreEu n,
      (∀ v, P v = fderiv ℝ (κ ∘ χ.symm) (χ p) v) ∧
      (∀ v, fderiv ℝ (i ∘ χ.symm) (χ p) v = fderiv ℝ (i ∘ κ.symm) (κ p) (P v)) ∧
      (∀ h, fderiv ℝ (S ∘ χ.symm) (χ p) h = fderiv ℝ (S ∘ κ.symm) (κ p) (P h)) := by
  classical
  intro I χ
  let a := chartAt (PreEu n) p
  let φ := I.extendCoordChange a κ
  have ha : p ∈ a.source := mem_chart_source (PreEu n) p
  have hatlas : a ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hsrc : χ p ∈ φ.source := by
    change a.extend I p ∈ (I.extendCoordChange a κ).source
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p,⟨ha,hp⟩,rfl⟩
  have hn : φ.source ∈ 𝓝 (χ p) := by
    change (I.extendCoordChange a κ).source ∈ 𝓝 (a.extend I p)
    have hh : (I.extendCoordChange a κ).source ∈ 𝓝[Set.range I] (a.extend I p) :=
      ModelWithCorners.extendCoordChange_source_mem_nhdsWithin'
        (I := I) (e := a) (e' := κ) (x := p) ha hp
    rw [I.range_eq_univ,nhdsWithin_univ] at hh
    exact hh
  have hd : ContDiffAt ℝ ∞ φ (χ p) :=
    (ModelWithCorners.contDiffOn_extendCoordChange (I := I) hatlas hκ).contDiffAt hn
  have hinv : (fderivWithin ℝ φ φ.source (χ p)).IsInvertible :=
    ModelWithCorners.isInvertible_fderivWithin_extendCoordChange (I := I) (n := ∞)
      (by simp) hatlas hκ hsrc
  rw [fderivWithin_of_mem_nhds hn] at hinv
  obtain ⟨P,hP⟩ := hinv
  have ht : HasFDerivAt (κ ∘ χ.symm) P.toContinuousLinearMap (χ p) := by
    change HasFDerivAt (φ : PreEu n → PreEu n) P.toContinuousLinearMap (χ p)
    rw [hP]
    exact (hd.differentiableAt (by simp)).hasFDerivAt
  have hself : p ∈ χ.source := mem_extChartAt_source p
  have hχ : χ.symm (χ p) = p := χ.left_inv hself
  have hχcont : ContinuousAt χ.symm (χ p) :=
    (continuousOn_extChartAt_symm (I := I) p).continuousAt
      ((isOpen_extChartAt_target (I := I) p).mem_nhds (χ.map_source hself))
  have hnear : ∀ᶠ x in 𝓝 (χ p), χ.symm x ∈ κ.source := by
    apply hχcont.preimage_mem_nhds
    rw [hχ]
    exact κ.open_source.mem_nhds hp
  have transport {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : M → W) (hg : ContMDiff I 𝓘(ℝ,W) ∞ g) :
      fderiv ℝ (g ∘ χ.symm) (χ p) = (fderiv ℝ (g ∘ κ.symm) (κ p)).comp P.toContinuousLinearMap := by
    have hloc : ContDiffOn ℝ ∞ (g ∘ κ.symm) κ.target :=
      (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hκ)).contDiffOn
    have hgD := (hloc.contDiffAt (κ.open_target.mem_nhds (κ.map_source hp))).differentiableAt (by simp)
    have hat : HasFDerivAt (g ∘ κ.symm) (fderiv ℝ (g ∘ κ.symm) (κ p))
        ((κ ∘ χ.symm) (χ p)) := by
      change HasFDerivAt (g ∘ κ.symm) _ (κ (χ.symm (χ p)))
      rw [hχ]
      exact hgD.hasFDerivAt
    have he : g ∘ χ.symm =ᶠ[𝓝 (χ p)] (g ∘ κ.symm) ∘ (κ ∘ χ.symm) := by
      filter_upwards [hnear] with x hx
      exact (congrArg g (κ.left_inv hx)).symm
    exact ((hat.comp (χ p) ht).congr_of_eventuallyEq he).fderiv
  refine ⟨P.toLinearEquiv,?_,?_,?_⟩
  · intro v
    exact congrArg (fun L : PreEu n →L[ℝ] PreEu n ↦ L v) ht.fderiv.symm
  · intro v
    rw [transport i hi] <;> rfl
  · intro h
    rw [transport S hS] <;> rfl

private theorem bubble_pole_chart_change_columns {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (S : M → PreStab (2*n))
    (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    (m₀ p : M) (hp : p ∈ (extChartAt 𝓘(ℝ,PreEu n) m₀).source) :
    let I := 𝓘(ℝ,PreEu n)
    let κ := extChartAt I m₀
    let χ := extChartAt I p
    ∃ P : PreEu n ≃ₗ[ℝ] PreEu n,
      (∀ v, P v = fderiv ℝ (κ ∘ χ.symm) (χ p) v) ∧
      (∀ v, fderiv ℝ (i ∘ χ.symm) (χ p) v = fderiv ℝ (i ∘ κ.symm) (κ p) (P v)) ∧
      (∀ h, fderiv ℝ (S ∘ χ.symm) (χ p) h = fderiv ℝ (S ∘ κ.symm) (κ p) (P h)) := by
  exact maximal_chart_change_columns i S hi hS (chartAt (PreEu n) m₀)
    (IsManifold.chart_mem_maximalAtlas m₀) p (by simpa only [extChartAt_source] using hp)

private theorem choose_bubble_pair_branches {n : ℕ} {«ι» : Type*}
    (ri : ((PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n)) → ℤ)
    (hcmp : ∀ E F, ri E * ri F =
      (SignType.sign (E.symm.toLinearMap.comp F.toLinearMap).det : ℤ))
    (E : «ι» → ((PreEu n × PreStab n) ≃L[ℝ] PreStab (2*n)))
    (wanted : «ι» → Bool) :
    let tag := fun b : Bool ↦ if b then (1 : ℤ) else -1
    ∃ b : «ι» → Bool,
      (∀ j a, tag a = ri (E j).toLinearEquiv * tag (wanted j) ↔ a = b j) ∧
      ∀ (j : «ι») (F : (PreEu n × PreStab n) ≃ₗ[ℝ] PreStab (2*n))
        (μ : ℝ), 0 < μ →
        ((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det =
          (if b j then μ else -μ) → ri F = tag (wanted j) := by
  intro tag
  let b (j : «ι») : Bool := if ri (E j).toLinearEquiv = 1 then wanted j else !(wanted j)
  have hsgn (j : «ι») : ri (E j).toLinearEquiv = 1 ∨ ri (E j).toLinearEquiv = -1 := by
    let e := (E j).toLinearEquiv
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact e.symm_apply_apply v
    have hh := hcmp e e
    rw [hid,LinearMap.det_id,sign_one,SignType.coe_one] at hh
    exact sq_eq_one_iff.mp (by simpa only [pow_two] using hh)
  refine ⟨b,?_,?_⟩
  · intro j a
    rcases hsgn j with he | he <;> cases hw : wanted j <;> cases a <;>
      simp [b,tag,he,hw]
  · intro j F μ hμ hdet
    have hh := hcmp (E j).toLinearEquiv F
    change ri (E j).toLinearEquiv * ri F =
      (SignType.sign (((E j).symm.toLinearEquiv.toLinearMap.comp F.toLinearMap).det) : ℤ) at hh
    rw [hdet] at hh
    rcases hsgn j with he | he <;> cases hw : wanted j <;>
      simp [b,tag,he,hw,sign_pos hμ,sign_neg (neg_lt_zero.mpr hμ)] at hh ⊢ <;> omega

private theorem weighted_sum_bubble_zero_indices {M : Type*} {«ι» : Type*} [Fintype «ι»]
    (O Z : Set M) (hO : O.Finite) (hZ : Z.Finite) (p : («ι» × Bool) ↪ M)
    (hz : Z = O ∪ Set.range p) (hdis : ∀ u, p u ∉ O) (ε : ℤ)
    (oi ni : M → ℤ) (wanted : «ι» → Bool)
    (hold : ∀ x ∈ O, ni x = ε * oi x)
    (hpole : ∀ u, ni (p u) = (if wanted u.1 then (1 : ℤ) else -1)) (w : M → ℤ) :
    ∑ x ∈ hZ.toFinset, w x * ni x =
      ε * (∑ x ∈ hO.toFinset, w x * oi x) +
        ∑ u : «ι» × Bool, w (p u) * (if wanted u.1 then (1 : ℤ) else -1) := by
  classical
  have hset : hZ.toFinset = hO.toFinset ∪ Finset.univ.map p := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_union,Finset.mem_map,
      Finset.mem_univ,true_and,hz,Set.mem_union,Set.mem_range]
  have hsep : Disjoint hO.toFinset (Finset.univ.map p) := by
    apply Finset.disjoint_left.mpr
    intro x hx hm
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hm
    exact hdis u (hO.mem_toFinset.mp hx)
  rw [hset, Finset.sum_union hsep, Finset.sum_map]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [hold x (hO.mem_toFinset.mp hx)]
    ring
  · apply Finset.sum_congr rfl
    intro u _
    rw [hpole u]

/-- Prescribe one index sign per given site in pairwise disjoint open sets.
The same compact set contains all new zeros for every sign choice. -/
theorem exists_global_finite_prescribed_bubble_zero_index_sum_in {n : ℕ} {M «ι» : Type*} [Fintype «ι»]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (heven : Even n) (m : «ι» → M) (hsM : ∀ j, s (m j) ≠ 0)
    (U : «ι» → Set M) (hU : ∀ j, IsOpen (U j)) (hmU : ∀ j, m j ∈ U j)
    (hsep : Pairwise (fun j l ↦ Disjoint (U j) (U l)))
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let X := PreEu n
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let κ := fun y : M ↦ extChartAt I y
    let «D» := fun y ↦ fderiv ℝ (i ∘ (κ y).symm) (κ y y)
    let ds := fun y ↦ fderiv ℝ (s ∘ (κ y).symm) (κ y y)
    let ν := fun y ↦ normalSpace (I := I) i y
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let oi := fun y ↦ relativeZeroIndex β («D» y).toLinearMap (ds y).toLinearMap
    let tag := fun bit : Bool ↦ if bit then (1:ℤ) else -1
    ∃ (b₀ : Module.Basis (Fin (n+1)) ℝ (X × ℝ))
      (c : (G × ℝ) ≃ₗ[ℝ] PreEu (2*(n+1)))
      (A B : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] PreEu (2*(n+1)))
      (ε : ℤ) (K : Set M) (E : «ι» → (Y ≃L[ℝ] G))
      (p : («ι» × Bool) ↪ M) (N S : («ι» → Bool) → M → G),
      let ri := fun F ↦ relativeZeroIndex b₀ (A F) (B F)
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ j, ∃ ℓ : X ≃ₗᵢ[ℝ] ν ((κ (m j)).symm (κ (m j) (m j))),
        ∀ (v : X) (w : PreStab n), E j (v,w) =
          WithLp.toLp 2 («D» (m j) v + (ℓ w.fst : PreEu (2*n)),w.snd)) ∧
      IsCompact K ∧ K ⊆ (⋃ j, U j) ∩ {x | s x ≠ 0} ∧ (Set.range p ⊆ K) ∧
      (∀ u, p u ∈ U u.1 ∧ s (p u) ≠ 0) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, ∀ bits, N bits x = last ∧ S bits x = hor (s x)) ∧
      ∀ wanted : «ι» → Bool, ∃ bits : «ι» → Bool,
        (∀ j a, tag a = ri (E j).toLinearEquiv * tag (wanted j) ↔ a = bits j) ∧
        ContMDiff I 𝓘(ℝ,G) ∞ (N bits) ∧ ContMDiff I 𝓘(ℝ,G) ∞ (S bits) ∧
        (∀ y, ‖N bits y‖ = 1 ∧ (N bits y).fst ∈ ν y ∧
          (S bits y).fst ∈ ν y ∧ inner ℝ (S bits y) (N bits y) = 0) ∧
        (∀ y, y ∉ (⋃ j, U j) → N bits y = last ∧ S bits y = hor (s y)) ∧
        {y | S bits y = 0} = {y | s y = 0} ∪ Set.range p ∧
        ∃ (hZ : {y | S bits y = 0}.Finite) (idx : M → ℤ),
          (∀ y, S bits y = 0 →
            ∃ F : Y ≃ₗ[ℝ] G, (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
              hor («D» y v) + fderiv ℝ (S bits ∘ (κ y).symm) (κ y y) h + t • N bits y) ∧
              idx y = ri F) ∧
          (∀ y, S bits y = 0 →
            let DS := fderiv ℝ (S bits ∘ (κ y).symm) (κ y y)
            HasFDerivAt (S bits ∘ (κ y).symm) DS (κ y y) ∧ DS.toLinearMap.range =
              (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N bits y)ᗮ) ∧
          (∀ y, S bits y = 0 → idx y = 1 ∨ idx y = -1) ∧
          (∀ y, s y = 0 → idx y = ε * oi y) ∧
          (∀ u, idx (p u) = tag (wanted u.1)) ∧
          (∀ w : M → ℤ, ∑ y ∈ hZ.toFinset, w y * idx y =
            ε * (∑ y ∈ hfinite.toFinset, w y * oi y) +
              ∑ u : «ι» × Bool, w (p u) * tag (wanted u.1)) ∧
          ∑ y ∈ hZ.toFinset, idx y =
            ε * (∑ y ∈ hfinite.toFinset, oi y) + 2 * ∑ j, tag (wanted j) := by
  classical
  intro X Y G I κ «D» ds ν hor last β oi tag
  obtain ⟨b₀,c,A,B,ε,hA,hB,hfactor,hε,hbase,hchange⟩ :=
    exists_stabilized_relative_zero_index_coordinates_with_baseline n
  obtain ⟨r,α,ℓ,E,p,μ,N,S,hgeo,hK,hKV,_,hpoint,hgerm,hfamily⟩ :=
    exists_transverse_bubble_pairs_at_sites i hi hinj s hs hn heven m hsM U hU hmU hsep hfinite htrans
  let K := ⋃ j, (κ (m j)).symm '' Metric.closedBall (κ (m j) (m j)) (r j)
  refine ⟨b₀,c,A,B,ε,K,E,p,N,S,?_⟩
  intro ri
  have hrangeK : Set.range p ⊆ K := by
    rintro _ ⟨u,rfl⟩
    exact (hpoint u).2.2.1
  have hpin (u : «ι» × Bool) : p u ∈ U u.1 ∧ s (p u) ≠ 0 :=
    ⟨(hpoint u).2.2.2.1,(hKV (hpoint u).2.2.1).2⟩
  refine ⟨hA,hB,hε,fun j ↦ ⟨ℓ j,(hgeo j).2.2.2⟩,hK,hKV,hrangeK,hpin,hgerm,?_⟩
  intro wanted
  obtain ⟨bits,hunique,hcal⟩ := choose_bubble_pair_branches ri
    (fun E F ↦ (hfactor E F).2) E wanted
  obtain ⟨hN,hS,hfib,hout,hz,hZ,_,hown,hOld,hjet⟩ := hfamily bits
  have hVout (y : M) (hy : y ∉ (⋃ j, U j)) : N bits y = last ∧ S bits y = hor (s y) :=
    hout y (fun h ↦ hy (hKV h).1)
  refine ⟨bits,hunique,hN,hS,hfib,hVout,hz,hZ,?_⟩
  let dd (y : M) := fderiv ℝ (S bits ∘ (κ y).symm) (κ y y)
  let cols (y : M) (F : Y ≃ₗ[ℝ] G) :=
    ∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
      hor («D» y v) + dd y h + t • N bits y
  have htrue (y : M) : ν y = («D» y).toLinearMap.rangeᗮ := by
    have hx : (κ y).symm (κ y y) = y := (κ y).left_inv (mem_extChartAt_source y)
    have he := normalSpace_eq_fixed_chart_range_orthogonal i y (κ y y)
      (mem_extChartAt_target y) (hi.mdifferentiable (by simp) ((κ y).symm (κ y y)))
    change normalSpace (I := I) i ((κ y).symm (κ y y)) = («D» y).toLinearMap.rangeᗮ at he
    simpa only [hx] using he
  have full (y : M) (hy : S bits y = 0) : ∃ F : Y ≃ₗ[ℝ] G, cols y F := by
    have hfst : (N bits y).fst ∈ («D» y).toLinearMap.rangeᗮ := by
      rw [← htrue y]
      exact (hfib y).2.1
    have hr := (hown y hy).2
    change (dd y).toLinearMap.range =
      (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N bits y)ᗮ at hr
    rw [htrue y] at hr
    exact exists_stabilized_normal_derivative_column_frame («D» y) (N bits y) hfst (dd y) hr
  let idx (y : M) : ℤ := if hy : S bits y = 0 then ri (Classical.choose (full y hy)) else 0
  have identify (y : M) (hy : S bits y = 0) (F : Y ≃ₗ[ℝ] G) (hf : cols y F) :
      idx y = ri F := by
    have he : Classical.choose (full y hy) = F := by
      apply LinearEquiv.ext
      intro w
      exact ((Classical.choose_spec (full y hy)) w.1 w.2.fst w.2.snd).trans
        (hf w.1 w.2.fst w.2.snd).symm
    dsimp only [idx]
    rw [dif_pos hy,he]
  have hreal (y : M) (hy : S bits y = 0) :
      ∃ F : Y ≃ₗ[ℝ] G, cols y F ∧ idx y = ri F := by
    obtain ⟨F,hf⟩ := full y hy
    exact ⟨F,hf,identify y hy F hf⟩
  let H₀ : PreEu (2*n) →L[ℝ] G :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod (0 : PreEu (2*n) →L[ℝ] ℝ))
  have old (y : M) (hy : s y = 0) : idx y = ε * oi y := by
    have hyZ : y ∈ {x | S bits x = 0} := by rw [hz]; exact Or.inl hy
    obtain ⟨F,hF⟩ := full y hyZ
    refine (identify y hyZ F hF).trans ?_
    apply hbase («D» y).toLinearMap (ds y).toLinearMap F
    intro v h t
    have ho : dd y = H₀.comp (ds y) ∧ N bits y = last := hOld y hy
    rw [hF v h t,ho.1,ho.2]
    apply (WithLp.equiv 2 (PreEu (2*n) × ℝ)).injective
    apply Prod.ext
    · change «D» y v + ds y h + t • (0 : PreEu (2*n)) = «D» y v + ds y h
      simp
    · change (0:ℝ) + 0 + t • (1:ℝ) = t
      simp [smul_eq_mul]
  have pole (u : «ι» × Bool) : idx (p u) = tag (wanted u.1) := by
    let κj := κ (m u.1)
    let xj := κj (m u.1)
    let q := if u.2 then xj + (r u.1/12) • α u.1 else xj - (r u.1/12) • α u.1
    have hpu : p u = κj.symm q := (hpoint u).1
    have hsmall : q ∈ Metric.ball xj (r u.1/4) := (hpoint u).2.1
    have hr := (hgeo u.1).1
    have hqt : q ∈ κj.target :=
      (hgeo u.1).2.2.1 (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith : r u.1/4 ≤ r u.1) hsmall))
    have hps : p u ∈ κj.source := by rw [hpu]; exact κj.map_target hqt
    have hcoord : κj (p u) = q := by rw [hpu,κj.right_inv hqt]
    obtain ⟨P,_,hDi,hDS⟩ :=
      bubble_pole_chart_change_columns i (S bits) hi hS (m u.1) (p u) hps
    have hPv (v : X) : «D» (p u) v = fderiv ℝ (i ∘ κj.symm) q (P v) := by
      have h := hDi v
      change «D» (p u) v = fderiv ℝ (i ∘ κj.symm) (κj (p u)) (P v) at h
      simpa only [hcoord] using h
    have hPh (h : X) : dd (p u) h = fderiv ℝ (S bits ∘ κj.symm) q (P h) := by
      have hw := hDS h
      change dd (p u) h = fderiv ℝ (S bits ∘ κj.symm) (κj (p u)) (P h) at hw
      simpa only [hcoord] using hw
    obtain ⟨_,_,_,_,Fg,hFg,hdet⟩ := hjet u
    obtain ⟨R,hR,_,_,hri⟩ := hchange P
    have hfgen (v h : X) (t : ℝ) : Fg (v,WithLp.toLp 2 (h,t)) =
        hor (fderiv ℝ (i ∘ κj.symm) q v) +
          fderiv ℝ (S bits ∘ κj.symm) q h + t • N bits (p u) := hFg v h t
    have hf : cols (p u) (R.trans Fg) := by
      intro v h t
      change Fg (R (v,WithLp.toLp 2 (h,t))) = hor («D» (p u) v) + dd (p u) h + t • N bits (p u)
      rw [hR v h t,hfgen (P v) (P h) t,hPv v,hPh h]
    have hpZ : p u ∈ {x | S bits x = 0} := by
      rw [hz]
      exact Or.inr ⟨u,rfl⟩
    exact (identify (p u) hpZ (R.trans Fg) hf).trans
      ((hri Fg).trans (hcal u.1 Fg (μ u) (hpoint u).2.2.2.2 hdet))
  have weighted (w : M → ℤ) :
      ∑ y ∈ hZ.toFinset, w y * idx y =
        ε * (∑ y ∈ hfinite.toFinset, w y * oi y) +
          ∑ u : «ι» × Bool, w (p u) * tag (wanted u.1) :=
    weighted_sum_bubble_zero_indices {y | s y = 0} {y | S bits y = 0} hfinite hZ p
      hz (fun u ↦ (hpin u).2) ε oi idx wanted old pole w
  have hsign (y : M) (hy : S bits y = 0) : idx y = 1 ∨ idx y = -1 := by
    obtain ⟨F,_,hidx⟩ := hreal y hy
    rw [hidx]
    have hid : F.symm.toLinearMap.comp F.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro w
      exact F.symm_apply_apply w
    have hh := (hfactor F F).2
    change ri F * ri F = (SignType.sign (F.symm.toLinearMap.comp F.toLinearMap).det : ℤ) at hh
    rw [hid,LinearMap.det_id,sign_one,SignType.coe_one] at hh
    exact sq_eq_one_iff.mp (by simpa only [pow_two] using hh)
  refine ⟨idx,hreal,hown,hsign,old,pole,weighted,?_⟩
  have htwice : (∑ u : «ι» × Bool, tag (wanted u.1)) = 2 * ∑ j, tag (wanted j) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [Finset.sum_add_distrib,two_mul]
  simpa only [one_mul,htwice] using weighted (fun _ ↦ 1)

/-- Prescribe the common sign of the two zeros in each disk. The old-zero
calibration and the material and ambient coordinates are shared by all choices. -/
theorem exists_global_even_dim_prescribed_bubble_zero_index_sum_in {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hpos : 0 < n) (heven : Even n) (m₀ : M) (hs₀ : s m₀ ≠ 0)
    (V : Set M) (hV : IsOpen V) (hmV : m₀ ∈ V) (k : ℕ)
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let X := PreEu n
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let κ := fun y : M ↦ extChartAt I y
    let «D» := fun y ↦ fderiv ℝ (i ∘ (κ y).symm) (κ y y)
    let ds := fun y ↦ fderiv ℝ (s ∘ (κ y).symm) (κ y y)
    let ν := fun y ↦ normalSpace (I := I) i y
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let oi := fun y ↦ relativeZeroIndex β («D» y).toLinearMap (ds y).toLinearMap
    let tag := fun bit : Bool ↦ if bit then (1:ℤ) else -1
    ∃ (b₀ : Module.Basis (Fin (n+1)) ℝ (X × ℝ))
      (c : (G × ℝ) ≃ₗ[ℝ] PreEu (2*(n+1)))
      (A B : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] PreEu (2*(n+1)))
      (ε : ℤ) (m : Fin k → M) (E : Fin k → (Y ≃L[ℝ] G))
      (p : (Fin k × Bool) ↪ M) (N S : (Fin k → Bool) → M → G),
      let ri := fun F ↦ relativeZeroIndex b₀ (A F) (B F)
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ j, ∃ ℓ : X ≃ₗᵢ[ℝ] ν ((κ (m j)).symm (κ (m j) (m j))),
        ∀ (v : X) (w : PreStab n), E j (v,w) =
          WithLp.toLp 2 («D» (m j) v + (ℓ w.fst : PreEu (2*n)),w.snd)) ∧
      (∀ u, p u ∈ V ∧ s (p u) ≠ 0) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, ∀ bits, N bits x = last ∧ S bits x = hor (s x)) ∧
      ∀ wanted : Fin k → Bool, ∃ bits : Fin k → Bool,
        (∀ j a, tag a = ri (E j).toLinearEquiv * tag (wanted j) ↔ a = bits j) ∧
        ContMDiff I 𝓘(ℝ,G) ∞ (N bits) ∧ ContMDiff I 𝓘(ℝ,G) ∞ (S bits) ∧
        (∀ y, ‖N bits y‖ = 1 ∧ (N bits y).fst ∈ ν y ∧
          (S bits y).fst ∈ ν y ∧ inner ℝ (S bits y) (N bits y) = 0) ∧
        (∀ y, y ∉ V → N bits y = last ∧ S bits y = hor (s y)) ∧
        {y | S bits y = 0} = {y | s y = 0} ∪ Set.range p ∧
        ∃ (hZ : {y | S bits y = 0}.Finite) (idx : M → ℤ),
          (∀ y, S bits y = 0 →
            ∃ F : Y ≃ₗ[ℝ] G, (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
              hor («D» y v) + fderiv ℝ (S bits ∘ (κ y).symm) (κ y y) h + t • N bits y) ∧
              idx y = ri F) ∧
          (∀ y, S bits y = 0 →
            let DS := fderiv ℝ (S bits ∘ (κ y).symm) (κ y y)
            HasFDerivAt (S bits ∘ (κ y).symm) DS (κ y y) ∧ DS.toLinearMap.range =
              (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N bits y)ᗮ) ∧
          (∀ y, S bits y = 0 → idx y = 1 ∨ idx y = -1) ∧
          (∀ y, s y = 0 → idx y = ε * oi y) ∧
          (∀ u, idx (p u) = tag (wanted u.1)) ∧
          (∀ w : M → ℤ, ∑ y ∈ hZ.toFinset, w y * idx y =
            ε * (∑ y ∈ hfinite.toFinset, w y * oi y) +
              ∑ u : Fin k × Bool, w (p u) * tag (wanted u.1)) ∧
          ∑ y ∈ hZ.toFinset, idx y =
            ε * (∑ y ∈ hfinite.toFinset, oi y) + 2 * ∑ j, tag (wanted j) := by
  classical
  intro X Y G I κ «D» ds ν hor last β oi tag
  obtain ⟨m,U,_,hmU,hsep⟩ := exists_finite_disjoint_nonzero_neighborhoods
    hpos s hs.continuous m₀ hs₀ V hV hmV k
  have hsM (j : Fin k) : s (m j) ≠ 0 := ((hmU j).2.2 (hmU j).2.1).2
  obtain ⟨b₀,c,A,B,ε,K,E,p,N,S,H⟩ := exists_global_finite_prescribed_bubble_zero_index_sum_in
    i hi hinj s hs hn heven m hsM U (fun j ↦ (hmU j).1) (fun j ↦ (hmU j).2.1) hsep hfinite htrans
  refine ⟨b₀,c,A,B,ε,m,E,p,N,S,?_⟩
  intro ri
  obtain ⟨hA,hB,hε,hE,_,_,_,hp,hgerm,hfamily⟩ := H
  refine ⟨hA,hB,hε,hE,fun u ↦ ⟨((hmU u.1).2.2 (hp u).1).1,(hp u).2⟩,hgerm,?_⟩
  intro wanted
  obtain ⟨bits,hunique,hN,hS,hfiber,hout,hzero,hrest⟩ := hfamily wanted
  refine ⟨bits,hunique,hN,hS,hfiber,?_,hzero,hrest⟩
  intro y hy
  apply hout y
  intro h
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  exact hy ((hmU j).2.2 hj).1

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter CriticalEmbedding.NewBatch10
open scoped Classical ContDiff Topology BigOperators

private theorem exists_nonzero_in_open_of_finite_zero_set {n : ℕ} {M F : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [Zero F]
    (hn : 0 < n) (s : M → F) (hz : {y | s y = 0}.Finite) {B : Set M}
    (hB : IsOpen B) (hne : B.Nonempty) : ∃ m ∈ B, s m ≠ 0 := by
  classical
  obtain ⟨y,hy⟩ := hne
  let κ := chartAt (PreEu n) y
  let V : Set (PreEu n) := κ.target ∩ κ.symm ⁻¹' B
  have hV : IsOpen V := κ.isOpen_inter_preimage_symm hB
  have hs : y ∈ κ.source := mem_chart_source (PreEu n) y
  have hv : κ y ∈ V := by
    refine ⟨κ.map_source hs,?_⟩
    change κ.symm (κ y) ∈ B
    rwa [κ.left_inv hs]
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI := Module.punctured_nhds_neBot ℝ (PreEu n) (κ y)
  have hvInf : V.Infinite := infinite_of_mem_nhds (κ y) (hV.mem_nhds hv)
  have hj : Set.InjOn κ.symm V := κ.symm.injOn.mono (fun x hx ↦ hx.1)
  have hInf : (κ.symm '' V).Infinite := (Set.infinite_image_iff hj).mpr hvInf
  by_contra hno
  apply hInf
  apply hz.subset
  rintro _ ⟨x,hx,rfl⟩
  by_contra hne
  exact hno ⟨κ.symm x,hx.2,hne⟩

/-- Change the signed zero sum on one connected component by an even increment.
The same global fields and the same index coordinates determine every component sum. -/
theorem exists_global_even_dim_component_bubble_zero_index_adjustment_in {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hpos : 0 < n) (heven : Even n) (a : M) (V : Set M) (hV : IsOpen V)
    (hne : (V ∩ connectedComponent a).Nonempty) (z : ℤ)
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let X := PreEu n
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let κ := fun y : M ↦ extChartAt I y
    let «D» := fun y ↦ fderiv ℝ (i ∘ (κ y).symm) (κ y y)
    let ds := fun y ↦ fderiv ℝ (s ∘ (κ y).symm) (κ y y)
    let ν := fun y ↦ normalSpace (I := I) i y
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let oi := fun y ↦ relativeZeroIndex β («D» y).toLinearMap (ds y).toLinearMap
    let wt := fun (b y : M) ↦ if y ∈ connectedComponent b then (1:ℤ) else 0
    ∃ (b₀ : Module.Basis (Fin (n+1)) ℝ (X × ℝ))
      (c : (G × ℝ) ≃ₗ[ℝ] PreEu (2*(n+1)))
      (A B : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] PreEu (2*(n+1)))
      (ε : ℤ) (p : (Fin z.natAbs × Bool) ↪ M) (N S : M → G)
      (hZ : {y | S y = 0}.Finite) (idx : M → ℤ),
      let ri := fun F ↦ relativeZeroIndex b₀ (A F) (B F)
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ u, p u ∈ V ∩ connectedComponent a ∧ s (p u) ≠ 0) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, N x = last ∧ S x = hor (s x)) ∧
      ContMDiff I 𝓘(ℝ,G) ∞ N ∧ ContMDiff I 𝓘(ℝ,G) ∞ S ∧
      (∀ y, ‖N y‖ = 1 ∧ (N y).fst ∈ ν y ∧ (S y).fst ∈ ν y ∧ inner ℝ (S y) (N y) = 0) ∧
      (∀ y, y ∉ V ∩ connectedComponent a → N y = last ∧ S y = hor (s y)) ∧
      {y | S y = 0} = {y | s y = 0} ∪ Set.range p ∧
      {y | S y = 0}.ncard = {y | s y = 0}.ncard + 2*z.natAbs ∧
      (∀ y, S y = 0 →
        ∃ F : Y ≃ₗ[ℝ] G, (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
          hor («D» y v) + fderiv ℝ (S ∘ (κ y).symm) (κ y y) h + t • N y) ∧ idx y = ri F) ∧
      (∀ y, S y = 0 →
        let DS := fderiv ℝ (S ∘ (κ y).symm) (κ y y)
        HasFDerivAt (S ∘ (κ y).symm) DS (κ y y) ∧ DS.toLinearMap.range =
          (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N y)ᗮ) ∧
      (∀ y, S y = 0 → idx y = 1 ∨ idx y = -1) ∧
      (∀ y, s y = 0 → idx y = ε * oi y) ∧
      (∀ b : M, ∑ y ∈ hZ.toFinset, wt b y * idx y =
        ε * ((∑ y ∈ hfinite.toFinset, wt b y * oi y) +
          (if connectedComponent b = connectedComponent a then 2*z else 0))) := by
  classical
  intro X Y G I κ «D» ds ν hor last β oi wt
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (PreEu n) M
  let U := V ∩ connectedComponent a
  have hU : IsOpen U := hV.inter (isOpen_connectedComponent (x := a))
  obtain ⟨m₀,hm₀,hs₀⟩ := exists_nonzero_in_open_of_finite_zero_set hpos s hfinite hU hne
  obtain ⟨b₀,c,A,B,ε,m,E,p,N,S,hfields⟩ :=
    exists_global_even_dim_prescribed_bubble_zero_index_sum_in i hi hinj s hs hn
      hpos heven m₀ hs₀ U hU hm₀ z.natAbs hfinite htrans
  obtain ⟨hA,hB,hε,_,hpin,hgerm,hchoose⟩ := hfields
  let tag := fun bit : Bool ↦ if bit then (1:ℤ) else -1
  let wanted : Fin z.natAbs → Bool := fun _ ↦ decide (0 ≤ ε*z)
  have hmag : (z.natAbs : ℤ) = |ε*z| := by
    rcases hε with h | h <;> rw [h] <;> simp [Int.natCast_natAbs]
  have hsum : (∑ j : Fin z.natAbs, tag (wanted j)) = ε*z := by
    by_cases hp : 0 ≤ ε*z
    · have hval : (z.natAbs : ℤ) = ε*z := hmag.trans (abs_of_nonneg hp)
      simpa [tag,wanted,hp,nsmul_eq_mul] using hval
    · have hval : -(z.natAbs : ℤ) = ε*z := by
        rw [hmag,abs_of_neg (lt_of_not_ge hp),neg_neg]
      simpa [tag,wanted,hp,nsmul_eq_mul] using hval
  have htwice : (∑ u : Fin z.natAbs × Bool, tag (wanted u.1)) = ε*(2*z) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [Finset.sum_add_distrib,hsum]
    ring
  obtain ⟨bits,_,hN,hS,hfiber,hout,hz,hZ,idx,hreal,hown,hsign,hold,_,hw,_⟩ := hchoose wanted
  refine ⟨b₀,c,A,B,ε,p,N bits,S bits,hZ,idx,?_⟩
  intro ri
  refine ⟨hA,hB,hε,hpin,?_,hN,hS,hfiber,hout,hz,?_,hreal,hown,hsign,hold,?_⟩
  · intro y hy
    filter_upwards [hgerm y hy] with x hx
    exact hx bits
  · have hdis : Disjoint {y | s y = 0} (Set.range p) := by
      apply Set.disjoint_left.mpr
      rintro _ hy ⟨u,rfl⟩
      exact (hpin u).2 hy
    rw [hz,Set.ncard_union_eq hdis hfinite (Set.finite_range p),
      Set.ncard_range_of_injective p.injective, Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm z.natAbs 2]
  · intro b
    have hsumW : (∑ y ∈ hZ.toFinset, wt b y * idx y) =
        ε * (∑ y ∈ hfinite.toFinset, wt b y * oi y) +
          ∑ u : Fin z.natAbs × Bool, wt b (p u) * tag (wanted u.1) := hw (wt b)
    have hmembership (u : Fin z.natAbs × Bool) :
        p u ∈ connectedComponent b ↔ connectedComponent b = connectedComponent a := by
      constructor
      · intro hb
        exact (connectedComponent_eq hb).trans (connectedComponent_eq (hpin u).1.2).symm
      · intro hb
        rw [hb]
        exact (hpin u).1.2
    by_cases hb : connectedComponent b = connectedComponent a
    · have hone (u : Fin z.natAbs × Bool) : wt b (p u) = 1 :=
        if_pos ((hmembership u).mpr hb)
      rw [hsumW]
      simp only [hone,one_mul,htwice,if_pos hb,mul_add]
    · have hzero (u : Fin z.natAbs × Bool) : wt b (p u) = 0 :=
        if_neg (fun h ↦ hb ((hmembership u).mp h))
      rw [hsumW]
      simp only [hzero,zero_mul,Finset.sum_const_zero,if_neg hb,add_zero]

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff

/-- A nowhere-zero residual normal section in the stabilized pair supplies the
second normal field for the horizontal immersion theorem. -/
theorem horizontalStart_of_nonvanishing_stabilized_normal_section {n : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M] (hn : 2 ≤ n)
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hiInj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N S : M → PreStab (2*n))
    (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    (hf : ∀ x, ‖N x‖ = 1 ∧
      (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x ∧
      (S x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x ∧ inner ℝ (S x) (N x) = 0)
    (hs0 : ∀ x, S x ≠ 0) : Reference.Draft.horizontalStart n M := by
  let I := 𝓘(ℝ,PreEu n)
  let Z := PreEu (2*n+1)
  let j₁ : ℝ ≃ₗᵢ[ℝ] PreEu 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let G : PreStab (2*n) ≃ₗᵢ[ℝ] Z :=
    (LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (PreEu (2*n))) j₁).trans
      (Reference.graphCoordinates (2*n) 1)
  have hG (w : PreStab (2*n)) :
      G w = Reference.graphConcat (2*n) 1 (w.fst,j₁ w.snd) := rfl
  let L := (Reference.graphLeft (2*n) 1).toContinuousLinearMap
  let b : M → Z := fun x ↦ G (WithLp.toLp 2 (i x,(0:ℝ)))
  have hbEq : b = L ∘ i := by
    funext x
    change G (WithLp.toLp 2 (i x,(0:ℝ))) = L (i x)
    rw [hG]
    change Reference.graphConcat (2*n) 1 (i x,j₁ 0) = Reference.graphConcat (2*n) 1 (i x,0)
    rw [map_zero]
  have hb : ContMDiff I 𝓘(ℝ,Z) ∞ b := by
    rw [hbEq]
    exact (ContinuousLinearMap.contMDiff L).comp hi
  have hd (x : M) : mvfderiv I b x = L.comp (mvfderiv I i x) := by
    rw [hbEq]
    exact Reference.mvfderiv_linear_postcomp L (hi.mdifferentiable (by simp) x)
  have hbi (x : M) : Function.Injective (mfderiv I 𝓘(ℝ,Z) b x) := by
    intro u v huv
    have he : mvfderiv I b x u = mvfderiv I b x v :=
      congrArg (fun w ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (b x) w) huv
    rw [hd x] at he
    have he' : mvfderiv I i x u = mvfderiv I i x v := (Reference.graphLeft (2*n) 1).injective he
    exact hiInj x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (i x)).injective he')
  have hnormal (x : M) (w : PreStab (2*n)) (hw : w.fst ∈ normalSpace (I := I) i x) :
      G w ∈ normalSpace (I := I) b x := by
    rw [hG,hbEq]
    exact (NewBatch10.mem_normalSpace_graphLeft_iff i x (hi.mdifferentiable (by simp) x) _ _).mpr hw
  have hscalar : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x ↦ ‖S x‖⁻¹) := by
    intro x
    have h : ContDiffAt ℝ ∞ (fun w : PreStab (2*n) ↦ ‖w‖⁻¹) (S x) :=
      (contDiffAt_norm ℝ (hs0 x)).inv (norm_ne_zero_iff.mpr (hs0 x))
    exact h.comp_contMDiffAt (f := S) (x := x) (hS x)
  let G' := G.toContinuousLinearEquiv.toContinuousLinearMap
  have hGN : ContMDiff I 𝓘(ℝ,Z) ∞ (fun x ↦ G (N x)) := (ContinuousLinearMap.contMDiff G').comp hN
  have hGS : ContMDiff I 𝓘(ℝ,Z) ∞ (fun x ↦ G (S x)) := (ContinuousLinearMap.contMDiff G').comp hS
  refine NewBatch02.exists_horizontal_immersion_of_two_normal_fields hn b hb hbi
    (fun x ↦ G (N x)) (fun x ↦ ‖S x‖⁻¹ • G (S x)) hGN (hscalar.smul hGS)
    (fun x ↦ (G.norm_map (N x)).trans (hf x).1) ?_ ?_ ?_
  · intro x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      G.norm_map,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hs0 x))]
  · intro x
    rw [real_inner_smul_right,G.inner_map_map,real_inner_comm (S x) (N x),(hf x).2.2.2,mul_zero]
  · intro x
    exact ⟨hnormal x (N x) (hf x).2.1,
      (normalSpace (I := I) b x).smul_mem _ (hnormal x (S x) (hf x).2.2.1)⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter CriticalEmbedding.NewBatch10
open scoped Classical ContDiff Topology BigOperators

private theorem exists_component_bubble_sites {n : ℕ} {M J : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [Fintype J]
    (hpos : 0 < n) (s : M → PreEu (2*n)) (hs : Continuous s)
    (hfinite : {y | s y = 0}.Finite) (a : J → M) (z : J → ℤ)
    (hdiff : Pairwise (fun j l ↦ connectedComponent (a j) ≠ connectedComponent (a l)))
    (V : Set M) (hV : IsOpen V)
    (hmeet : ∀ j, z j ≠ 0 → (V ∩ connectedComponent (a j)).Nonempty) :
    ∃ (m : (Σ j, Fin (z j).natAbs) → M) (U : (Σ j, Fin (z j).natAbs) → Set M),
      (∀ q, s (m q) ≠ 0 ∧ IsOpen (U q) ∧ m q ∈ U q ∧
        U q ⊆ V ∩ connectedComponent (a q.1)) ∧
      Pairwise (fun q t ↦ Disjoint (U q) (U t)) := by
  classical
  letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (PreEu n) M
  have each (j : J) :
      ∃ (m : Fin (z j).natAbs → M) (U : Fin (z j).natAbs → Set M),
        (∀ k, IsOpen (U k) ∧ m k ∈ U k ∧
          U k ⊆ (V ∩ connectedComponent (a j)) ∩ {x | s x ≠ 0}) ∧
        Pairwise (fun k l ↦ Disjoint (U k) (U l)) := by
    by_cases hz : z j = 0
    · have empty (k : Fin (z j).natAbs) : False := by
        have hk := k.isLt
        simp [hz] at hk
      exact ⟨fun k ↦ (empty k).elim, fun k ↦ (empty k).elim,
        fun k ↦ (empty k).elim, by intro k l hkl; exact (empty k).elim⟩
    · have hOpen : IsOpen (V ∩ connectedComponent (a j)) :=
        hV.inter (isOpen_connectedComponent (x := a j))
      obtain ⟨x,hx,hsx⟩ := exists_nonzero_in_open_of_finite_zero_set
        hpos s hfinite hOpen (hmeet j hz)
      obtain ⟨m,U,_,hU,hdis⟩ := exists_finite_disjoint_nonzero_neighborhoods
        hpos s hs x hsx (V ∩ connectedComponent (a j)) hOpen hx (z j).natAbs
      exact ⟨m,U,hU,hdis⟩
  choose m U hg using each
  refine ⟨fun q ↦ m q.1 q.2, fun q ↦ U q.1 q.2, ?_, ?_⟩
  · rintro ⟨j,k⟩
    obtain ⟨ho,hin,hsub⟩ := (hg j).1 k
    exact ⟨(hsub hin).2,ho,hin,fun _ hx ↦ (hsub hx).1⟩
  · rintro ⟨j,k⟩ ⟨l,t⟩ hne
    by_cases hjl : j = l
    · subst l
      apply (hg j).2
      intro hkt
      apply hne
      cases hkt
      rfl
    · exact (connectedComponent_disjoint (hdiff hjl)).mono
        (fun _ hx ↦ (((hg j).1 k).2.2 hx).1.2)
        (fun _ hx ↦ (((hg l).1 t).2.2 hx).1.2)

/-- Adjust the signed zero sums on finitely many distinct connected components
using the same two fields and the same index coordinates on all components. -/
theorem exists_global_even_dim_finite_component_bubble_zero_index_adjustment_in {n : ℕ} {M J : Type*}
    [Fintype J]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hpos : 0 < n) (heven : Even n) (a : J → M) (z : J → ℤ)
    (hdist : Pairwise (fun j l ↦ connectedComponent (a j) ≠ connectedComponent (a l)))
    (V : Set M) (hV : IsOpen V)
    (hmeet : ∀ j, z j ≠ 0 → (V ∩ connectedComponent (a j)).Nonempty)
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let X := PreEu n
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let κ := fun y : M ↦ extChartAt I y
    let «D» := fun y ↦ fderiv ℝ (i ∘ (κ y).symm) (κ y y)
    let ds := fun y ↦ fderiv ℝ (s ∘ (κ y).symm) (κ y y)
    let ν := fun y ↦ normalSpace (I := I) i y
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let oi := fun y ↦ relativeZeroIndex β («D» y).toLinearMap (ds y).toLinearMap
    let wt := fun (b y : M) ↦ if y ∈ connectedComponent b then (1:ℤ) else 0
    ∃ (b₀ : Module.Basis (Fin (n+1)) ℝ (X × ℝ))
      (c : (G × ℝ) ≃ₗ[ℝ] PreEu (2*(n+1)))
      (A B : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] PreEu (2*(n+1)))
      (ε : ℤ) (p : ((Σ j : J, Fin (z j).natAbs) × Bool) ↪ M) (N S : M → G)
      (hZ : {y | S y = 0}.Finite) (idx : M → ℤ),
      let ri := fun F ↦ relativeZeroIndex b₀ (A F) (B F)
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) ∧
      (ε = 1 ∨ ε = -1) ∧ (∀ u, p u ∈ V ∩ connectedComponent (a u.1.1) ∧ s (p u) ≠ 0) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, N x = last ∧ S x = hor (s x)) ∧
      ContMDiff I 𝓘(ℝ,G) ∞ N ∧ ContMDiff I 𝓘(ℝ,G) ∞ S ∧
      (∀ y, ‖N y‖ = 1 ∧ (N y).fst ∈ ν y ∧ (S y).fst ∈ ν y ∧ inner ℝ (S y) (N y) = 0) ∧
      (∀ y, y ∉ V ∨ (∀ j, z j ≠ 0 → y ∉ connectedComponent (a j)) →
        N y = last ∧ S y = hor (s y)) ∧
      {y | S y = 0} = {y | s y = 0} ∪ Set.range p ∧
      {y | S y = 0}.ncard = {y | s y = 0}.ncard + 2 * (∑ j, (z j).natAbs) ∧
      (∀ y, S y = 0 →
        ∃ F : Y ≃ₗ[ℝ] G, (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
          hor («D» y v) + fderiv ℝ (S ∘ (κ y).symm) (κ y y) h + t • N y) ∧ idx y = ri F) ∧
      (∀ y, S y = 0 →
        let DS := fderiv ℝ (S ∘ (κ y).symm) (κ y y)
        HasFDerivAt (S ∘ (κ y).symm) DS (κ y y) ∧ DS.toLinearMap.range =
          (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N y)ᗮ) ∧
      (∀ y, S y = 0 → idx y = 1 ∨ idx y = -1) ∧
      (∀ y, s y = 0 → idx y = ε * oi y) ∧
      (∀ u, idx (p u) = if decide (0 ≤ ε * z u.1.1) then (1 : ℤ) else -1) ∧
      (∀ b : M, ∑ y ∈ hZ.toFinset, wt b y * idx y =
        ε * ((∑ y ∈ hfinite.toFinset, wt b y * oi y) +
          2 * (∑ j, if connectedComponent b = connectedComponent (a j) then z j else 0))) := by
  classical
  intro X Y G I κ «D» ds ν hor last β oi wt
  let Sites := Sigma (fun j : J ↦ Fin (z j).natAbs)
  obtain ⟨m,U,hsite,hsep⟩ := exists_component_bubble_sites
    hpos s hs.continuous hfinite a z hdist V hV hmeet
  obtain ⟨b₀,c,A,B,ε,K,E,p,N,S,H⟩ := exists_global_finite_prescribed_bubble_zero_index_sum_in
    i hi hinj s hs hn heven m (fun q ↦ (hsite q).1) U
    (fun q ↦ (hsite q).2.1) (fun q ↦ (hsite q).2.2.1) hsep hfinite htrans
  obtain ⟨hA,hB,hε,_,_,_,_,hpin,hgerm,hchoose⟩ := H
  have hp (u : Sites × Bool) : p u ∈ V ∩ connectedComponent (a u.1.1) ∧ s (p u) ≠ 0 :=
    ⟨(hsite u.1).2.2.2 (hpin u).1,(hpin u).2⟩
  let tag := fun bit : Bool ↦ if bit then (1:ℤ) else -1
  let wanted (q : Sites) : Bool := decide (0 ≤ ε * z q.1)
  have htag (j : J) : (∑ l : Fin (z j).natAbs, tag (wanted ⟨j,l⟩)) = ε * z j := by
    have hmag : ((z j).natAbs : ℤ) = |ε * z j| := by
      rcases hε with h | h <;> rw [h] <;> simp [Int.natCast_natAbs]
    by_cases h : 0 ≤ ε * z j
    · have hval := hmag.trans (abs_of_nonneg h)
      simpa [tag,wanted,h,nsmul_eq_mul] using hval
    · have hval : -((z j).natAbs : ℤ) = ε * z j := by
        rw [hmag,abs_of_neg (lt_of_not_ge h),neg_neg]
      simpa [tag,wanted,h,nsmul_eq_mul] using hval
  obtain ⟨bits,_,hN,hS,hfiber,hout,hz,hZ,idx,hreal,hown,hsign,hold,hpole,hwActual,_⟩ :=
    hchoose wanted
  refine ⟨b₀,c,A,B,ε,p,N bits,S bits,hZ,idx,?_⟩
  intro ri
  refine ⟨hA,hB,hε,hp,?_,hN,hS,hfiber,?_,hz,?_,hreal,hown,hsign,hold,hpole,?_⟩
  · intro y hy
    filter_upwards [hgerm y hy] with x hx
    exact hx bits
  · intro y hy
    apply hout y
    intro h
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp h
    have hin := (hsite q).2.2.2 hq
    rcases hy with hv | hc
    · exact hv hin.1
    · have hactive : z q.1 ≠ 0 := by
        intro hzero
        have hk : 0 < (z q.1).natAbs := Nat.zero_lt_of_lt q.2.isLt
        simp [hzero] at hk
      exact hc q.1 hactive hin.2
  · have hdis : Disjoint {y | s y = 0} (Set.range p) := by
      apply Set.disjoint_left.mpr
      rintro _ hy ⟨u,rfl⟩
      exact (hpin u).2 hy
    have hcard : Fintype.card Sites = ∑ j : J, (z j).natAbs := by
      change Fintype.card (Sigma (fun j : J ↦ Fin (z j).natAbs)) = _
      simp only [Fintype.card_sigma,Fintype.card_fin]
    rw [hz,Set.ncard_union_eq hdis hfinite (Set.finite_range p),
      Set.ncard_range_of_injective p.injective,Nat.card_eq_fintype_card,
      Fintype.card_prod,Fintype.card_bool,Nat.mul_comm (Fintype.card Sites) 2,hcard]
  · intro b
    let sel (j : J) : Prop := connectedComponent b = connectedComponent (a j)
    have hsumW : (∑ y ∈ hZ.toFinset, wt b y * idx y) =
        ε * (∑ y ∈ hfinite.toFinset, wt b y * oi y) +
          ∑ u : Sites × Bool, wt b (p u) * tag (wanted u.1) := hwActual (wt b)
    have hw (u : Sites × Bool) : wt b (p u) = (if sel u.1.1 then (1:ℤ) else 0) := by
      have hm : p u ∈ connectedComponent b ↔ sel u.1.1 := by
        constructor
        · intro h
          exact (connectedComponent_eq h).trans (connectedComponent_eq (hp u).1.2).symm
        · intro h
          change connectedComponent b = connectedComponent (a u.1.1) at h
          rw [h]
          exact (hp u).1.2
      simp only [wt,hm]
    have block (j : J) :
        (∑ l : Fin (z j).natAbs, (if sel j then (1:ℤ) else 0) * tag (wanted ⟨j,l⟩)) =
          ε * (if sel j then z j else 0) := by
      by_cases hj : sel j
      · simpa only [if_pos hj,one_mul] using htag j
      · simp [hj]
    have hgroup : (∑ q : Sites, (if sel q.1 then (1:ℤ) else 0) * tag (wanted q)) =
        ε * ∑ j : J, if sel j then z j else 0 := by
      change (∑ q : Sigma (fun j : J ↦ Fin (z j).natAbs), _) = _
      rw [Fintype.sum_sigma,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ block j)
    have hnew : (∑ u : Sites × Bool, wt b (p u) * tag (wanted u.1)) =
        ε * (2 * ∑ j : J, if sel j then z j else 0) := by
      simp_rw [hw]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp only [Finset.sum_add_distrib,hgroup]
      ring
    change (∑ y ∈ hZ.toFinset, wt b y * idx y) =
      ε * ((∑ y ∈ hfinite.toFinset, wt b y * oi y) + 2 * ∑ j : J, if sel j then z j else 0)
    rw [hsumW,hnew,mul_add]

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter CriticalEmbedding.NewBatch10
open scoped Classical ContDiff Topology BigOperators

/-- If each component meeting the old zero set has even signed index sum,
choose one stabilized pair whose signed sum vanishes on every component. -/
theorem exists_global_even_dim_normal_sections_with_balanced_component_indices {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hpos : 0 < n) (heven : Even n)
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let X := PreEu n
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let κ := fun y : M ↦ extChartAt I y
    let «D» := fun y ↦ fderiv ℝ (i ∘ (κ y).symm) (κ y y)
    let ds := fun y ↦ fderiv ℝ (s ∘ (κ y).symm) (κ y y)
    let ν := fun y ↦ normalSpace (I := I) i y
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let last := WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let oi := fun y ↦ relativeZeroIndex β («D» y).toLinearMap (ds y).toLinearMap
    let wt := fun (b y : M) ↦ if y ∈ connectedComponent b then (1:ℤ) else 0
    let oldSum := fun b ↦ ∑ y ∈ hfinite.toFinset, wt b y * oi y
    (∀ y, s y = 0 → Even (oldSum y)) →
    ∃ (b₀ : Module.Basis (Fin (n+1)) ℝ (X × ℝ))
      (c : (G × ℝ) ≃ₗ[ℝ] PreEu (2*(n+1)))
      (A B : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] PreEu (2*(n+1)))
      (ε : ℤ) (N S : M → G)
      (hZ : {y | S y = 0}.Finite) (idx : M → ℤ),
      let ri := fun F ↦ relativeZeroIndex b₀ (A F) (B F)
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ y, s y = 0 → ∀ᶠ x in 𝓝 y, N x = last ∧ S x = hor (s x)) ∧
      ContMDiff I 𝓘(ℝ,G) ∞ N ∧ ContMDiff I 𝓘(ℝ,G) ∞ S ∧
      (∀ y, ‖N y‖ = 1 ∧ (N y).fst ∈ ν y ∧ (S y).fst ∈ ν y ∧ inner ℝ (S y) (N y) = 0) ∧
      (∀ y, (∀ x, s x = 0 → y ∉ connectedComponent x) → N y = last ∧ S y = hor (s y)) ∧
      (∀ y, S y = 0 →
        ∃ F : Y ≃ₗ[ℝ] G, (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
          hor («D» y v) + fderiv ℝ (S ∘ (κ y).symm) (κ y y) h + t • N y) ∧ idx y = ri F) ∧
      (∀ y, S y = 0 →
        let DS := fderiv ℝ (S ∘ (κ y).symm) (κ y y)
        HasFDerivAt (S ∘ (κ y).symm) DS (κ y y) ∧ DS.toLinearMap.range =
          (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N y)ᗮ) ∧
      (∀ y, S y = 0 → idx y = 1 ∨ idx y = -1) ∧
      (∀ y, s y = 0 → idx y = ε * oi y) ∧
      (∀ b : M, ∑ y ∈ hZ.toFinset, wt b y * idx y = 0) := by
  classical
  intro X Y G I κ «D» ds ν hor last β oi wt oldSum hEven
  let C : Set (Set M) := connectedComponent '' {y | s y = 0}
  have hC : C.Finite := hfinite.image connectedComponent
  letI : Fintype C := hC.fintype
  have repr (j : C) : ∃ y : M, s y = 0 ∧ connectedComponent y = (j : Set M) :=
    j.property
  choose a ha using repr
  have hdist : Pairwise (fun j l : C ↦ connectedComponent (a j) ≠ connectedComponent (a l)) := by
    intro j l hjl h
    exact hjl (Subtype.ext ((ha j).2.symm.trans (h.trans (ha l).2)))
  choose t ht using fun j : C ↦ hEven (a j) (ha j).1
  let z (j : C) := -t j
  have hmeet (j : C) (_ : z j ≠ 0) :
      (Set.univ ∩ connectedComponent (a j)).Nonempty :=
    ⟨a j, Set.mem_univ _, mem_connectedComponent⟩
  obtain ⟨b₀,c,A,B,ε,p,N,S,hZ,idx,H⟩ :=
    exists_global_even_dim_finite_component_bubble_zero_index_adjustment_in
      i hi hinj s hs hn hpos heven a z hdist Set.univ isOpen_univ hmeet hfinite htrans
  obtain ⟨hA,hB,hε,_,hgerm,hN,hS,hfiber,hout,_,_,hreal,hown,hsign,hold,_,hsum⟩ := H
  refine ⟨b₀,c,A,B,ε,N,S,hZ,idx,?_⟩
  intro ri
  refine ⟨hA,hB,hε,hgerm,hN,hS,hfiber,?_,hreal,hown,hsign,hold,?_⟩
  · intro y hy
    exact hout y (Or.inr (fun j _ ↦ hy (a j) (ha j).1))
  · intro b
    have hsumB : (∑ y ∈ hZ.toFinset, wt b y * idx y) = ε * (oldSum b +
        2 * (∑ j : C, if connectedComponent b = connectedComponent (a j) then z j else 0)) := hsum b
    rw [hsumB]
    by_cases hb : connectedComponent b ∈ C
    · let j : C := ⟨connectedComponent b,hb⟩
      have he : connectedComponent b = connectedComponent (a j) := (ha j).2.symm
      have ho : oldSum b = t j + t j := by
        calc
          oldSum b = oldSum (a j) := by simp only [oldSum,wt,he]
          _ = t j + t j := ht j
      have hu : (∑ l : C, if connectedComponent b = connectedComponent (a l) then z l else 0) =
          z j := by
        rw [Finset.sum_eq_single j]
        · exact if_pos he
        · intro l _ hlj
          exact if_neg (fun hl ↦ hdist hlj (hl.symm.trans he))
        · simp
      rw [ho,hu]
      change ε * ((t j + t j) + 2 * (-t j)) = 0
      ring
    · have hnC (j : C) : connectedComponent b ≠ connectedComponent (a j) := by
        intro he
        apply hb
        rw [he,(ha j).2]
        exact j.property
      have hu : (∑ j : C, if connectedComponent b = connectedComponent (a j) then z j else 0) =
          0 := Finset.sum_eq_zero (fun j _ ↦ if_neg (hnC j))
      have ho : oldSum b = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hy0 : s y = 0 := hfinite.mem_toFinset.mp hy
        have hyout : y ∉ connectedComponent b :=
          fun hyb ↦ hb ⟨y,hy0,(connectedComponent_eq hyb).symm⟩
        change (if y ∈ connectedComponent b then (1:ℤ) else 0) * oi y = 0
        rw [if_neg hyout,zero_mul]
      rw [ho,hu,mul_zero,add_zero,mul_zero]

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper CriticalEmbedding.NewBatch10
open scoped ContDiff Topology

/-- The orthogonal projection onto the part of the stabilized normal space
perpendicular to a smooth unit normal field varies smoothly. -/
theorem contMDiff_stabilized_residual_normal_projection {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x) :
    let I := 𝓘(ℝ,PreEu n)
    let G := PreStab (2*n)
    let ν := fun x ↦ normalSpace (I := I) i x
    let W := fun x ↦ (ν x).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    ContMDiff I 𝓘(ℝ,G →L[ℝ] G) ∞ (fun x ↦ (W x).starProjection) := by
  intro I G ν W
  let V := PreEu (2*n)
  let C := fun x ↦ (ν x).comap (WithLp.fstL 2 ℝ V ℝ).toLinearMap
  let Q (x : M) (w : G) : G := WithLp.toLp 2 ((ν x).starProjection w.fst,w.snd)
  have hν : ContMDiff I 𝓘(ℝ,V →L[ℝ] V) ∞ (fun x ↦ (ν x).starProjection) :=
    smooth_immersion_normal_projection (I := I) i hi hinj
  have hQ (w : G) : ContMDiff I 𝓘(ℝ,G) ∞ (fun x ↦ Q x w) := by
    have hfirst : ContMDiff I 𝓘(ℝ,V) ∞ (fun x ↦ (ν x).starProjection w.fst) :=
      hν.clm_apply contMDiff_const
    have hlast : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun _ : M ↦ w.snd) := contMDiff_const
    let toStab : (V × ℝ) →L[ℝ] G :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm.toContinuousLinearMap
    exact (ContinuousLinearMap.contMDiff toStab).comp (hfirst.prodMk_space hlast)
  have hproj (x : M) (w : G) :
      (W x).starProjection w = unitNormalProjection (N x) (Q x w) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := W x)
    · constructor
      · change Q x w - inner ℝ (N x) (Q x w) • N x ∈ C x
        have hcQ : Q x w ∈ C x := (ν x).starProjection_apply_mem w.fst
        have hcN : N x ∈ C x := horiz x
        exact (C x).sub_mem hcQ ((C x).smul_mem _ hcN)
      · exact unitNormalProjection_mem (N x) (hunit x) (Q x w)
    · intro y hy
      have horth : inner ℝ (w - Q x w) y = 0 := by
        rw [WithLp.prod_inner_apply]
        change inner ℝ (w.fst - (ν x).starProjection w.fst) y.fst +
          inner ℝ (w.snd - w.snd) y.snd = 0
        rw [Submodule.starProjection_inner_eq_zero (K := ν x) w.fst y.fst hy.1,
          sub_self, inner_zero_left, add_zero]
      have hsplit : w - unitNormalProjection (N x) (Q x w) =
          (w-Q x w) + (Q x w - unitNormalProjection (N x) (Q x w)) := by abel
      rw [hsplit,inner_add_left,horth,zero_add,unitNormalProjection_eq_starProjection (N x) (hunit x)]
      exact Submodule.starProjection_inner_eq_zero (K := (ℝ ∙ N x)ᗮ) _ _ hy.2
  intro x
  apply (manifold_finite_operator_smooth_iff (I := I) (fun y ↦ (W y).starProjection) x).2
  intro w
  have hfun : (fun y ↦ (W y).starProjection w) =
      (fun y ↦ unitNormalProjection (N y) (Q y w)) := funext (fun y ↦ hproj y w)
  rw [hfun]
  exact ((contMDiff_unitNormalProjection N hN).clm_apply (hQ w)) x

private theorem exists_stabilized_residual_section_approx_eqOn {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (s : M → PreStab (2*n)) (hs : Continuous s)
    (ε : M → ℝ) (hε : Continuous ε) (hpos : ∀ x, 0 < ε x)
    {K U : Set M} (hK : IsClosed K) (hU : U ∈ 𝓝ˢ K)
    (hsU : ContMDiffOn 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ s U) :
    let W := fun x ↦ (normalSpace (I := 𝓘(ℝ,PreEu n)) i x).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    (∀ x, s x ∈ W x) → ∃ g : M → PreStab (2*n),
      ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ g ∧ Set.EqOn g s K ∧
      (∀ x, g x ∈ W x) ∧ ∀ x, dist (g x) (s x) < ε x := by
  classical
  intro W hmem
  let I := 𝓘(ℝ,PreEu n)
  let P := fun x : M ↦ (W x).starProjection
  have hP : ContMDiff I 𝓘(ℝ,PreStab (2*n) →L[ℝ] PreStab (2*n)) ∞ P :=
    contMDiff_stabilized_residual_normal_projection i hi hinj N hN hunit horiz
  obtain ⟨u, hu, hKval, _⟩ :=
    Continuous.exists_contMDiff_approx_and_eqOn I (⊤ : ℕ∞) hs hε hpos hK hU hsU
  let g := fun x : M ↦ P x (u x)
  have hfix (x : M) : P x (s x) = s x :=
    Submodule.starProjection_eq_self_iff.mpr (hmem x)
  have hclose (x : M) : dist (g x) (s x) < ε x := by
    refine lt_of_le_of_lt ?_ (hu x)
    calc
      dist (g x) (s x) = ‖P x (u x - s x)‖ := by
        change dist (P x (u x)) (s x) = ‖P x (u x - s x)‖
        rw [dist_eq_norm, map_sub, hfix x]
      _ ≤ ‖u x - s x‖ := (W x).norm_starProjection_apply_le _
      _ = dist (u x) (s x) := (dist_eq_norm _ _).symm
  refine ⟨g, hP.clm_apply u.contMDiff, ?_, fun x ↦ (W x).starProjection_apply_mem _, hclose⟩
  intro x hx
  change P x (u x) = s x
  rw [hKval hx, hfix x]

/-- Smooth a continuous nonvanishing residual normal section while preserving its
values on a closed set where it is already smooth on a neighborhood. -/
theorem exists_smooth_nonvanishing_stabilized_residual_section_eqOn {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (s : M → PreStab (2*n)) (hs : Continuous s) (hs0 : ∀ x, s x ≠ 0)
    {K U : Set M} (hK : IsClosed K) (hU : U ∈ 𝓝ˢ K)
    (hsU : ContMDiffOn 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ s U) :
    let W := fun x ↦ (normalSpace (I := 𝓘(ℝ,PreEu n)) i x).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    (∀ x, s x ∈ W x) → ∃ g : M → PreStab (2*n),
      ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ g ∧ Set.EqOn g s K ∧
      (∀ x, g x ∈ W x) ∧ (∀ x, g x ≠ 0) ∧ ∀ x, dist (g x) (s x) < ‖s x‖ / 2 := by
  classical
  intro W hmem
  obtain ⟨g,hg,hEq,hW,hclose⟩ :=
    exists_stabilized_residual_section_approx_eqOn i hi hinj N hN hunit horiz s hs
      (fun x ↦ ‖s x‖ / 2) (hs.norm.div_const (2 : ℝ))
      (fun x ↦ half_pos (norm_pos_iff.mpr (hs0 x))) hK hU hsU hmem
  refine ⟨g,hg,hEq,hW,?_,hclose⟩
  intro x hzero
  have h := hclose x
  rw [hzero, dist_zero_left] at h
  linarith [norm_nonneg (s x)]

/-- Smooth a residual normal section while preserving its zeros and their germs
inside a closed set on whose neighborhood the section is already smooth. -/
theorem exists_smooth_stabilized_residual_section_preserving_zero_germs {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (s : M → PreStab (2*n)) (hs : Continuous s)
    {K U : Set M} (hK : IsClosed K) (hU : U ∈ 𝓝ˢ K)
    (hprotect : {x | s x = 0} ⊆ interior K)
    (hsU : ContMDiffOn 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ s U) :
    let W := fun x ↦ (normalSpace (I := 𝓘(ℝ,PreEu n)) i x).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    (∀ x, s x ∈ W x) → ∃ g : M → PreStab (2*n),
      ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ g ∧ Set.EqOn g s K ∧
      (∀ x, g x ∈ W x) ∧ (∀ x, g x = 0 ↔ s x = 0) ∧
      (∀ x, s x = 0 → g =ᶠ[𝓝 x] s) ∧
      ∀ x, x ∉ K → dist (g x) (s x) < ‖s x‖ / 2 := by
  classical
  intro W hmem
  have hZ : IsClosed {x | s x = 0} := isClosed_eq hs continuous_const
  have hdis : Disjoint (interior K)ᶜ {x | s x = 0} := by
    rw [Set.disjoint_left]
    intro x hx hz
    exact hx (hprotect hz)
  obtain ⟨χ,hχ0,hχ1,hχ⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ,PreEu n) (n := 0)
      isOpen_interior.isClosed_compl hZ hdis
  let ε := fun x : M ↦ (‖s x‖ + χ x) / 2
  have hε : Continuous ε := (hs.norm.add χ.contMDiff.continuous).div_const (2 : ℝ)
  have hpos (x : M) : 0 < ε x := by
    change 0 < (‖s x‖ + χ x) / 2
    apply half_pos
    by_cases hx : s x = 0
    · have hχx : χ x = 1 := hχ1 hx
      rw [hx,norm_zero,hχx,zero_add]
      exact zero_lt_one
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hx) (hχ x).1
  obtain ⟨g,hg,hEq,hW,hclose⟩ :=
    exists_stabilized_residual_section_approx_eqOn i hi hinj N hN hunit horiz s hs
      ε hε hpos hK hU hsU hmem
  have hout (x : M) (hx : x ∉ K) : dist (g x) (s x) < ‖s x‖ / 2 := by
    have hnot : x ∈ (interior K)ᶜ := fun h ↦ hx (interior_subset h)
    have hχx : χ x = 0 := hχ0 hnot
    simpa only [ε,hχx,add_zero] using hclose x
  refine ⟨g,hg,hEq,hW,?_,?_,hout⟩
  · intro x
    by_cases hxK : x ∈ K
    · rw [hEq hxK]
    · have hsx : s x ≠ 0 := fun hx ↦ hxK (interior_subset (hprotect hx))
      have hgx : g x ≠ 0 := by
        intro hgz
        have h := hout x hxK
        rw [hgz,dist_zero_left] at h
        linarith [norm_nonneg (s x)]
      exact ⟨fun h ↦ (hgx h).elim,fun h ↦ (hsx h).elim⟩
  · intro x hx
    filter_upwards [isOpen_interior.mem_nhds (hprotect hx)] with y hy
    exact hEq (interior_subset hy)

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff

/-- Removing the distinguished unit line from the stabilized normal space
leaves a space of the dimension of the source. -/
theorem finrank_stabilized_residual_normal_space {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    (i : M → PreEu (2*n)) (x : M)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (u : PreStab (2*n)) (hunit : ‖u‖ = 1)
    (horiz : u.fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x) :
    let ν := normalSpace (I := 𝓘(ℝ,PreEu n)) i x
    let W := ν.comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ u)ᗮ
    Module.finrank ℝ W = n := by
  intro ν W
  let C := ν.comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap
  have hν : Module.finrank ℝ ν = n := by
    have h := immersion_normal_rank (I := 𝓘(ℝ,PreEu n)) i x hinj
    rw [finrank_euclideanSpace_fin] at h
    change Module.finrank ℝ ν = 2*n - n at h
    omega
  let unpack : C ≃ₗ[ℝ] (ν × ℝ) :=
    { toFun := fun w ↦ (⟨w.val.fst,w.property⟩,w.val.snd)
      invFun := fun p ↦ ⟨WithLp.toLp 2 ((p.1 : PreEu (2*n)),p.2),p.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hC : Module.finrank ℝ C = n+1 := by
    rw [unpack.finrank_eq, Module.finrank_prod, hν, Module.finrank_self]
  have hline : ℝ ∙ u ≤ C := (Submodule.span_singleton_le_iff_mem u C).mpr horiz
  have hn0 : u ≠ 0 := by
    intro h
    simpa [h] using hunit
  have hd : Module.finrank ℝ (ℝ ∙ u) + n = Module.finrank ℝ C := by
    rw [finrank_span_singleton hn0,hC]
    omega
  change Module.finrank ℝ (C ⊓ (ℝ ∙ u)ᗮ : Submodule ℝ (PreStab (2*n))) = n
  rw [inf_comm]
  exact Submodule.finrank_add_inf_finrank_orthogonal' hline hd

/-- Transport a given frame along a finite chain of nearby orthogonal projections.
The ambient representative of the inverse on the terminal fiber is the adjoint. -/
theorem smooth_fiber_isometry_of_finite_projection_chain
    {X G M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace M] [ChartedSpace X M] (N : ℕ) (U : Set M)
    (W : Fin (N+1) → M → Submodule ℝ G) (J₀ : M → X →L[ℝ] G)
    (hP : ∀ j, ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,G →L[ℝ] G) ∞ (fun x ↦ (W j x).starProjection) U)
    (hgap : ∀ j : Fin N, ∀ x ∈ U, ‖(W j.succ x).starProjection - (W j.castSucc x).starProjection‖ < 1)
    (hJ₀ : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X →L[ℝ] G) ∞ J₀ U)
    (he₀ : ∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W 0 x, ∀ v, J₀ x v = (e v : G)) :
    let F (i : Fin (N+1)) := Fin.induction (motive := fun _ : Fin (N+1) ↦ M → X →L[ℝ] G) J₀
      (fun j prev x ↦ (actualPolarOperator (W j.succ x).starProjection
        (W j.castSucc x).starProjection).comp (prev x)) i
    let J := F (Fin.last N)
    let Q := fun x ↦ (J x).adjoint
    ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X →L[ℝ] G) ∞ J U ∧
      ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,G →L[ℝ] X) ∞ Q U ∧
      ∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W (Fin.last N) x,
        (∀ v, J x v = (e v : G)) ∧ ∀ w : W (Fin.last N) x, Q x (w : G) = e.symm w := by
  intro F J Q
  let I := 𝓘(ℝ,X)
  have hstage (i : Fin (N+1)) :
      ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ (F i) U ∧
      ∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W i x, ∀ v, F i x v = (e v : G) := by
    induction i using Fin.induction with
    | zero => exact ⟨hJ₀,he₀⟩
    | succ j ih =>
      let T := fun x : M ↦ actualPolarOperator (W j.succ x).starProjection (W j.castSucc x).starProjection
      have hT : ContMDiffOn I 𝓘(ℝ,G →L[ℝ] G) ∞ T U :=
        contMDiffOn_actualPolarOperator I _ _ U (hP j.succ) (hP j.castSucc) (hgap j)
      constructor
      · change ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ (fun x ↦ (T x).comp (F j.castSucc x)) U
        exact hT.clm_comp ih.1
      · intro x hx
        obtain ⟨e,he⟩ := ih.2 x hx
        let k := actualNormalPolarEquiv (W j.succ x) (W j.castSucc x) (hgap j x hx)
        refine ⟨e.trans k,?_⟩
        intro v
        change actualPolarOperator (W j.succ x).starProjection (W j.castSucc x).starProjection
          (F j.castSucc x v) = (k (e v) : G)
        rw [he v,← actualNormalPolarEquiv_operator (W j.succ x) (W j.castSucc x) (hgap j x hx)]
        change (k ((W j.castSucc x).orthogonalProjectionOnto (e v : G)) : G) = (k (e v) : G)
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  obtain ⟨hJ,heJ⟩ := hstage (Fin.last N)
  let adj : (X →L[ℝ] G) →L[ℝ] (G →L[ℝ] X) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := X) (F := G)).toContinuousLinearEquiv.toContinuousLinearMap
  have hAdj : ContMDiff 𝓘(ℝ,X →L[ℝ] G) 𝓘(ℝ,G →L[ℝ] X) ∞ adj :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := X →L[ℝ] G) (F := G →L[ℝ] X) (n := ∞) adj
  refine ⟨hJ,hAdj.comp_contMDiffOn hJ,?_⟩
  intro x hx
  obtain ⟨e,he⟩ := heJ x hx
  have hv (v : X) : J x v = (e v : G) := he v
  refine ⟨e,hv,?_⟩
  intro w
  change (J x).adjoint (w : G) = e.symm w
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,hv v]
  change inner ℝ (e v) w = inner ℝ v (e.symm w)
  exact LinearIsometryEquiv.inner_map_eq_flip (𝕜 := ℝ) (E := X) (E' := ↥(W (Fin.last N) x)) e v w

private theorem exists_local_fiber_isometry_of_smooth_starProjection
    {X : Type*} {G : Type*} {M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [TopologicalSpace M] [ChartedSpace X M] (W : M → Submodule ℝ G) (m₀ : M)
    (e₀ : X ≃ₗᵢ[ℝ] W m₀)
    (hP : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G →L[ℝ] G) ∞ (fun x : M ↦ (W x).starProjection)) :
    ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧
      ∃ (J : M → X →L[ℝ] G) (Q : M → G →L[ℝ] X),
        ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,X →L[ℝ] G) ∞ J U ∧ ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,G →L[ℝ] X) ∞ Q U ∧
        ∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W x, (∀ v, J x v = (e v : G)) ∧
          ∀ w : W x, Q x (w : G) = e.symm w := by
  let I := 𝓘(ℝ,X)
  let P := fun x : M ↦ (W x).starProjection
  change ContMDiff I 𝓘(ℝ,G →L[ℝ] G) ∞ P at hP
  let O := {L : G →L[ℝ] G | ‖L - P m₀‖ < 1}
  have hO : IsOpen O := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  let U := P ⁻¹' O
  have hU : IsOpen U := hO.preimage hP.continuous
  have hm₀ : m₀ ∈ U := by
    change ‖P m₀ - P m₀‖ < 1
    simp
  have hclose (x : M) (hx : x ∈ U) : ‖P x - P m₀‖ < 1 := hx
  let W₂ (j : Fin 2) : M → Submodule ℝ G := Fin.cases
    (motive := fun _ : Fin 2 ↦ M → Submodule ℝ G) (fun _ ↦ W m₀) (fun _ ↦ W) j
  have hP₂ (j : Fin 2) : ContMDiffOn I 𝓘(ℝ,G →L[ℝ] G) ∞ (fun x ↦ (W₂ j x).starProjection) U := by
    cases j using Fin.cases with
    | zero =>
      change ContMDiffOn I 𝓘(ℝ,G →L[ℝ] G) ∞ (fun _ : M ↦ (W m₀).starProjection) U
      exact contMDiffOn_const (M := M) (I := I) (I' := 𝓘(ℝ,G →L[ℝ] G))
        (c := (W m₀).starProjection) (s := U) (n := ∞)
    | succ j => exact hP.contMDiffOn
  have hgap (j : Fin 1) (x : M) (hx : x ∈ U) :
      ‖(W₂ j.succ x).starProjection - (W₂ j.castSucc x).starProjection‖ < 1 := by
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact hclose x hx
  let J₀ : X →L[ℝ] G := (W m₀).subtypeL.comp e₀.toContinuousLinearEquiv.toContinuousLinearMap
  have hh := smooth_fiber_isometry_of_finite_projection_chain 1 U W₂ (fun _ : M ↦ J₀)
    hP₂ hgap contMDiffOn_const (fun _ _ ↦ ⟨e₀,fun _ ↦ rfl⟩)
  let J := fun x : M ↦ (actualPolarOperator (P x) (P m₀)).comp J₀
  exact ⟨U,hU,hm₀,J,fun x ↦ (J x).adjoint,hh⟩

/-- On an open neighborhood, the residual normal spaces have smooth ambient
representatives of a fiberwise isometry from Euclidean space and of its inverse. -/
theorem exists_local_stabilized_residual_normal_isometry_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x) (m₀ : M) :
    let X := PreEu n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let W := fun x ↦ (normalSpace (I := I) i x).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧
      ∃ (J : M → X →L[ℝ] G) (Q : M → G →L[ℝ] X),
        ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ J U ∧ ContMDiffOn I 𝓘(ℝ,G →L[ℝ] X) ∞ Q U ∧
        ∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W x, (∀ v, J x v = (e v : G)) ∧
          ∀ w : W x, Q x (w : G) = e.symm w := by
  intro X G I W
  have hdim : Module.finrank ℝ (W m₀) = n :=
    finrank_stabilized_residual_normal_space i m₀ (hinj m₀) (N m₀) (hunit m₀) (horiz m₀)
  obtain ⟨e₀⟩ : Nonempty (X ≃ₗᵢ[ℝ] W m₀) :=
    ⟨((stdOrthonormalBasis ℝ (W m₀)).reindex (finCongr hdim)).repr.symm⟩
  let P := fun x : M ↦ (W x).starProjection
  have hP : ContMDiff I 𝓘(ℝ,G →L[ℝ] G) ∞ P :=
    contMDiff_stabilized_residual_normal_projection i hi hinj N hN hunit horiz
  exact exists_local_fiber_isometry_of_smooth_starProjection (X := X) (G := G) W m₀ e₀ hP

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology

/-- In residual normal coordinates, a transverse zero has an invertible derivative
in its own chart, obtained by applying the inverse fiber coordinates to the section derivative. -/
theorem exists_local_stabilized_residual_section_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (m₀ : M) :
    let X := PreEu n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let W := fun x ↦ (normalSpace (I := I) i x).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧
      ∃ (J : M → X →L[ℝ] G) (Q : M → G →L[ℝ] X),
        ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ J U ∧ ContMDiffOn I 𝓘(ℝ,G →L[ℝ] X) ∞ Q U ∧
        (∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W x, (∀ v, J x v = (e v : G)) ∧
          ∀ w : W x, Q x (w : G) = e.symm w) ∧
        ∀ S : M → G, ContMDiffOn I 𝓘(ℝ,G) ∞ S U → (∀ x ∈ U, S x ∈ W x) →
          let q := fun x ↦ Q x (S x)
          ContMDiffOn I 𝓘(ℝ,X) ∞ q U ∧ (∀ x ∈ U, q x = 0 ↔ S x = 0) ∧
          ∀ x ∈ U, S x = 0 →
            let κ := extChartAt I x
            let DS := fderiv ℝ (S ∘ κ.symm) (κ x)
            DS.toLinearMap.range = W x →
              ∃ B : X ≃L[ℝ] X, B.toContinuousLinearMap = (Q x).comp DS ∧
                HasFDerivAt (q ∘ κ.symm) B.toContinuousLinearMap (κ x) := by
  intro X G I W
  obtain ⟨U,hU,hm₀,J,Q,hJ,hQ,hIso⟩ :=
    exists_local_stabilized_residual_normal_isometry_coordinates i hi hinj N hN hunit horiz m₀
  refine ⟨U,hU,hm₀,J,Q,hJ,hQ,hIso,?_⟩
  intro S hS hmem q
  refine ⟨hQ.clm_apply hS,?_,?_⟩
  · intro x hx
    obtain ⟨e,_,heQ⟩ := hIso x hx
    let w : W x := ⟨S x,hmem x hx⟩
    have hv : q x = e.symm w := heQ w
    constructor
    · intro h
      have hw : w = 0 := e.symm.injective (by rw [← hv,h,map_zero])
      exact congrArg Subtype.val hw
    · intro h
      change Q x (S x) = 0
      rw [h,map_zero]
  · intro x hx hzero κ DS hrange
    obtain ⟨e,_,heQ⟩ := hIso x hx
    let L := (Q x).comp DS
    have hsur : Function.Surjective L := by
      intro v
      have hev : (e v : G) ∈ DS.toLinearMap.range := hrange.ge (e v).property
      obtain ⟨h,hh⟩ := hev
      change DS h = (e v : G) at hh
      refine ⟨h,?_⟩
      change Q x (DS h) = v
      rw [hh, heQ (e v), e.symm_apply_apply]
    have hinjL : Function.Injective L.toLinearMap :=
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr hsur
    let B : X ≃L[ℝ] X := (LinearEquiv.ofBijective L.toLinearMap ⟨hinjL,hsur⟩).toContinuousLinearEquiv
    have hBL : B.toContinuousLinearMap = L := by ext v; rfl
    have hback : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
    have hκ : ContMDiffAt I I ∞ κ.symm (κ x) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target x))
    have hdQ : DifferentiableAt ℝ (Q ∘ κ.symm) (κ x) :=
      ((hQ.contMDiffAt (hU.mem_nhds hx)).comp_of_eq (x := κ x) hκ hback).contDiffAt.differentiableAt (by simp)
    have hdS : DifferentiableAt ℝ (S ∘ κ.symm) (κ x) :=
      ((hS.contMDiffAt (hU.mem_nhds hx)).comp_of_eq (x := κ x) hκ hback).contDiffAt.differentiableAt (by simp)
    have he := hdQ.hasFDerivAt.clm_apply hdS.hasFDerivAt
    change HasFDerivAt (q ∘ κ.symm)
      ((Q (κ.symm (κ x))).comp DS + (fderiv ℝ (Q ∘ κ.symm) (κ x)).flip (S (κ.symm (κ x)))) (κ x) at he
    rw [hback,hzero,map_zero,add_zero] at he
    refine ⟨B,hBL,?_⟩
    rw [hBL]
    exact he

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper CriticalEmbedding.NewBatch10
open scoped ContDiff Topology BigOperators

/-- Horizontal stabilization preserves the transverse zero set in every dimension.
A single choice of coordinates calibrates every weighted sum of its actual zero indices. -/
theorem exists_stabilized_normal_sections_with_original_zero_indices {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (s : M → PreEu (2*n)) (hs : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ s)
    (hn : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (hfinite : {y | s y = 0}.Finite)
    (htrans : ∀ y, s y = 0 → (mvfderiv 𝓘(ℝ,PreEu n) s y).toLinearMap.range =
      normalSpace (I := 𝓘(ℝ,PreEu n)) i y) :
    let X := PreEu n
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let κ := fun y : M ↦ extChartAt I y
    let di := fun y ↦ fderiv ℝ (i ∘ (κ y).symm) (κ y y)
    let ds := fun y ↦ fderiv ℝ (s ∘ (κ y).symm) (κ y y)
    let β := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let oi := fun y ↦ relativeZeroIndex β (di y).toLinearMap (ds y).toLinearMap
    let ν := fun y ↦ normalSpace (I := I) i y
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    let N : M → G := fun _ ↦ WithLp.toLp 2 ((0:PreEu (2*n)),(1:ℝ))
    let S : M → G := hor ∘ s
    let dS := fun y ↦ fderiv ℝ (S ∘ (κ y).symm) (κ y y)
    ∃ (b₀ : Module.Basis (Fin (n+1)) ℝ (X × ℝ))
      (c : (G × ℝ) ≃ₗ[ℝ] PreEu (2*(n+1)))
      (A B : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] PreEu (2*(n+1))) (ε : ℤ),
      let idx : M → ℤ := fun y ↦ ε * oi y
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) ∧
      (∀ H h t, B H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) ∧
      (ε = 1 ∨ ε = -1) ∧ ContMDiff I 𝓘(ℝ,G) ∞ N ∧ ContMDiff I 𝓘(ℝ,G) ∞ S ∧
      (∀ y, ‖N y‖ = 1 ∧ (N y).fst ∈ ν y ∧ (S y).fst ∈ ν y ∧ inner ℝ (S y) (N y) = 0) ∧
      {y | S y = 0} = {y | s y = 0} ∧ ∃ hZ : {y | S y = 0}.Finite,
        (∀ y, S y = 0 → HasFDerivAt (S ∘ (κ y).symm) (dS y) (κ y y) ∧
          (dS y).toLinearMap.range = (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N y)ᗮ ∧
          (idx y = 1 ∨ idx y = -1) ∧ ∃ F : Y ≃ₗ[ℝ] G,
            (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
              hor (di y v) + dS y h + t • N y) ∧ idx y = relativeZeroIndex b₀ (A F) (B F)) ∧
        ∀ w : M → ℤ, ∑ y ∈ hZ.toFinset, w y * idx y = ε * ∑ y ∈ hfinite.toFinset, w y * oi y := by
  classical
  intro X Y G I κ di ds β oi ν hor N S dS
  obtain ⟨b₀,c,A,B,ε,hA,hB,hfactor,hε,hbase,_⟩ :=
    exists_stabilized_relative_zero_index_coordinates_with_baseline n
  refine ⟨b₀,c,A,B,ε,?_⟩
  intro idx
  let H₀ : PreEu (2*n) →L[ℝ] G :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod (0 : PreEu (2*n) →L[ℝ] ℝ))
  have hS : ContMDiff I 𝓘(ℝ,G) ∞ S := (ContinuousLinearMap.contMDiff H₀).comp hs
  have hN : ContMDiff I 𝓘(ℝ,G) ∞ N := contMDiff_const
  have hfiber (y : M) : ‖N y‖ = 1 ∧ (N y).fst ∈ ν y ∧ (S y).fst ∈ ν y ∧
      inner ℝ (S y) (N y) = 0 := by
    refine ⟨?_, (ν y).zero_mem, hn y, ?_⟩
    · change ‖WithLp.toLp 2 ((0 : PreEu (2*n)), (1 : ℝ))‖ = 1
      rw [WithLp.norm_toLp_snd,norm_one]
    · change inner ℝ (s y) 0 + inner ℝ (0:ℝ) 1 = 0
      simp
  have hz0 (y : M) : S y = 0 ↔ s y = 0 := by
    constructor
    · exact fun h ↦ congrArg (fun w : G ↦ w.fst) h
    · intro h
      change hor (s y) = 0
      rw [h] <;> rfl
  have hz : {y | S y = 0} = {y | s y = 0} := Set.ext hz0
  have hZ : {y | S y = 0}.Finite := by rwa [hz]
  refine ⟨hA,hB,hε,hN,hS,hfiber,hz,hZ,?_,?_⟩
  · intro y hy
    have hfix : (κ y).symm (κ y y) = y := (κ y).left_inv (mem_extChartAt_source y)
    have hc : ContDiffOn ℝ ∞ (s ∘ (κ y).symm) (κ y).target :=
      (hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) y)).contDiffOn
    have hd := (hc.contDiffAt ((isOpen_extChartAt_target (I := I) y).mem_nhds
      (mem_extChartAt_target y))).differentiableAt (by simp)
    have hchain : HasFDerivAt (S ∘ (κ y).symm) (H₀.comp (ds y)) (κ y y) :=
      H₀.hasFDerivAt.comp (κ y y) hd.hasFDerivAt
    have heq : dS y = H₀.comp (ds y) := hchain.fderiv
    have hsrc : (ds y).toLinearMap.range = ν y := by
      have h := fderiv_comp_extChartAt_symm_range_eq_mvfderiv_range s hs y (κ y y) (mem_extChartAt_target y)
      change (ds y).toLinearMap.range = (mvfderiv I s ((κ y).symm (κ y y))).toLinearMap.range at h
      rw [hfix] at h
      exact h.trans (htrans y ((hz0 y).mp hy))
    have hperp (w : G) : w ∈ (ℝ ∙ N y)ᗮ ↔ w.snd = 0 := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change inner ℝ (0 : PreEu (2*n)) w.fst + inner ℝ (1 : ℝ) w.snd = 0 ↔ w.snd = 0
      simp [Real.inner_apply]
    have hr : (dS y).toLinearMap.range =
        (ν y).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N y)ᗮ := by
      rw [heq]
      ext w
      constructor
      · rintro ⟨v,rfl⟩
        refine ⟨?_,(hperp _).mpr rfl⟩
        change ds y v ∈ ν y
        rw [← hsrc]
        exact ⟨v,rfl⟩
      · rintro ⟨hw,hh⟩
        change w.fst ∈ ν y at hw
        rw [← hsrc] at hw
        obtain ⟨v,hv⟩ := hw
        refine ⟨v,?_⟩
        apply (WithLp.equiv 2 (PreEu (2*n) × ℝ)).injective
        exact Prod.ext hv ((hperp w).mp hh).symm
    have htrue : ν y = (di y).toLinearMap.rangeᗮ := by
      have h := normalSpace_eq_fixed_chart_range_orthogonal i y (κ y y)
        (mem_extChartAt_target y) (hi.mdifferentiable (by simp) ((κ y).symm (κ y y)))
      change normalSpace (I := I) i ((κ y).symm (κ y y)) = (di y).toLinearMap.rangeᗮ at h
      simpa only [hfix] using h
    have hNs : (N y).fst ∈ (di y).toLinearMap.rangeᗮ := by
      rw [← htrue]
      exact (hfiber y).2.1
    have hrc := hr
    rw [htrue] at hrc
    obtain ⟨F,hF⟩ := exists_stabilized_normal_derivative_column_frame (di y) (N y) hNs (dS y) hrc
    have hri : idx y = relativeZeroIndex b₀ (A F) (B F) := by
      symm
      apply hbase (di y).toLinearMap (ds y).toLinearMap F
      intro v h t
      rw [hF v h t,heq]
      apply (WithLp.equiv 2 (PreEu (2*n) × ℝ)).injective
      apply Prod.ext
      · change di y v + ds y h + t • (0 : PreEu (2*n)) = di y v + ds y h
        simp
      · change (0:ℝ) + 0 + t • (1:ℝ) = t
        simp [smul_eq_mul]
    have hid : F.symm.toLinearMap.comp F.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact F.symm_apply_apply v
    have hsign := (hfactor F F).2
    rw [hid,LinearMap.det_id,sign_one,SignType.coe_one] at hsign
    refine ⟨?_,hr,?_,F,hF,hri⟩
    · rw [heq]
      exact hchain
    · rw [hri]
      exact sq_eq_one_iff.mp (by simpa only [pow_two] using hsign)
  · intro w
    have he : hZ.toFinset = hfinite.toFinset := by
      ext y
      rw [hZ.mem_toFinset,hfinite.mem_toFinset]
      exact hz0 y
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change w y * (ε * oi y) = ε * (w y * oi y)
    ring

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open scoped Classical BigOperators

/-- Pair the positive and negative zeros in each connected component
when their signed sum on that component is zero. -/
theorem exists_component_preserving_equiv_of_balanced_zero_indices
    {M : Type*} [TopologicalSpace M] (Z : Set M) (hZ : Z.Finite) (idx : M → ℤ)
    (hsgn : ∀ y ∈ Z, idx y = 1 ∨ idx y = -1)
    (hbal : ∀ b : M, (∑ y ∈ hZ.toFinset,
      (if y ∈ connectedComponent b then (1 : ℤ) else 0) * idx y) = 0) :
    ∃ e : {y : Z // idx y.1 = 1} ≃ {y : Z // idx y.1 = -1},
      ∀ y, connectedComponent ((e y).1 : M) = connectedComponent (y.1 : M) := by
  classical
  letI : Fintype Z := hZ.fintype
  let Points (d : ℤ) := {y : Z // idx y.1 = d}
  let label (d : ℤ) (y : Points d) : ConnectedComponents M := ConnectedComponents.mk y.1.1
  have cards (c : ConnectedComponents M) :
      Fintype.card {y : Points 1 // label 1 y = c} =
        Fintype.card {y : Points (-1) // label (-1) y = c} := by
    obtain ⟨b,rfl⟩ := ConnectedComponents.surjective_coe c
    let inFiber (d : ℤ) (x : Z) : Prop := idx x.1 = d ∧
      ConnectedComponents.mk x.1 = ConnectedComponents.mk b
    have count (d : ℤ) :
        (Fintype.card {y : Points d // label d y = ConnectedComponents.mk b} : ℤ) =
          ∑ x : Z, if inFiber d x then (1 : ℤ) else 0 := by
      let flatten : {y : Points d // label d y = ConnectedComponents.mk b} ≃
          {x : Z // inFiber d x} :=
        Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Z ↦ idx x.1 = d)
          (fun x : Z ↦ ConnectedComponents.mk x.1 = ConnectedComponents.mk b)
      have hc : Fintype.card {y : Points d // label d y = ConnectedComponents.mk b} =
          (Finset.univ.filter (inFiber d)).card :=
        (Fintype.card_congr flatten).trans (Fintype.card_subtype (inFiber d))
      calc
        _ = ∑ _x ∈ Finset.univ.filter (inFiber d), (1 : ℤ) := by simp [hc,nsmul_eq_mul]
        _ = _ := Finset.sum_filter (inFiber d) (fun _ : Z ↦ (1 : ℤ))
    let weight (x : M) := (if x ∈ connectedComponent b then (1 : ℤ) else 0) * idx x
    have hzero : (∑ x : Z, weight x.1) = 0 := by
      calc
        _ = ∑ x ∈ hZ.toFinset, weight x :=
          (Finset.sum_subtype hZ.toFinset (fun x ↦ hZ.mem_toFinset) weight).symm
        _ = 0 := hbal b
    have each (x : Z) :
        (if inFiber 1 x then (1 : ℤ) else 0) -
          (if inFiber (-1) x then (1 : ℤ) else 0) = weight x.1 := by
      have hcc : ConnectedComponents.mk x.1 = ConnectedComponents.mk b ↔
          x.1 ∈ connectedComponent b := ConnectedComponents.coe_eq_coe'
      simp only [inFiber,weight,hcc]
      by_cases hx : x.1 ∈ connectedComponent b <;>
        rcases hsgn x.1 x.2 with hi | hi <;> simp [hx,hi] <;> norm_num
    have equalCount :
        (Fintype.card {y : Points 1 // label 1 y = ConnectedComponents.mk b} : ℤ) -
          (Fintype.card {y : Points (-1) // label (-1) y = ConnectedComponents.mk b} : ℤ) = 0 := by
      calc
        _ = ∑ x : Z, ((if inFiber 1 x then (1 : ℤ) else 0) -
            (if inFiber (-1) x then (1 : ℤ) else 0)) := by
          rw [count 1,count (-1),Finset.sum_sub_distrib]
        _ = ∑ x : Z, weight x.1 := Finset.sum_congr rfl (fun x _ ↦ each x)
        _ = 0 := hzero
    exact_mod_cast (sub_eq_zero.mp equalCount)
  let ev (c : ConnectedComponents M) :
      {y : Points 1 // label 1 y = c} ≃ {y : Points (-1) // label (-1) y = c} :=
    Fintype.equivOfCardEq (cards c)
  refine ⟨Equiv.ofFiberEquiv ev,?_⟩
  intro y
  exact ConnectedComponents.coe_eq_coe.mp (Equiv.ofFiberEquiv_map ev y)

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open CriticalEmbedding.NewBatch10

private theorem residual_index_of_linear_columns (n : ℕ) :
    let X := PreEu n
    let E := PreEu (2*n)
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
      (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∀ (di : X →L[ℝ] E) (N : G), N.fst ∈ di.toLinearMap.rangeᗮ →
        let W := (di.toLinearMap.rangeᗮ).comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N)ᗮ
        ∀ (J : X →L[ℝ] G) (Q : G →L[ℝ] X) (e : X ≃ₗ[ℝ] W),
          (∀ h, J h = (e h : G)) → (∀ w : W, Q (w : G) = e.symm w) →
          ∃ E₀ : Y ≃ₗ[ℝ] G,
            (∀ (v h : X) (t : ℝ), E₀ (v,WithLp.toLp 2 (h,t)) = hor (di v) + J h + t • N) ∧
            ∀ (DS : X →L[ℝ] G), DS.toLinearMap.range ≤ W → ∀ F : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) = hor (di v) + DS h + t • N) →
              (E₀.symm.toLinearMap.comp F.toLinearMap).det = (Q.comp DS).toLinearMap.det ∧
              relativeZeroIndex b (A F) (C F) = relativeZeroIndex b (A E₀) (C E₀) *
                (SignType.sign (Q.comp DS).toLinearMap.det : ℤ) := by
  classical
  intro X E Y G Z hor b c A C hA hC di N hN W J Q e hJ hQ
  have hJR : J.toLinearMap.range = W := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      change J v ∈ W
      rw [hJ v]
      exact (e v).property
    · intro hw
      let u : W := ⟨w,hw⟩
      refine ⟨e.symm u,?_⟩
      exact (hJ (e.symm u)).trans (congrArg Subtype.val (e.apply_symm_apply u))
  obtain ⟨E₀,hE₀⟩ := exists_stabilized_normal_derivative_column_frame di N hN J hJR
  refine ⟨E₀,hE₀,?_⟩
  intro DS hDS F hF
  have recover (h : X) : J (Q (DS h)) = DS h := by
    let w : W := ⟨DS h,hDS ⟨h,rfl⟩⟩
    change J (Q (w : G)) = (w : G)
    rw [hQ w]
    exact (hJ (e.symm w)).trans (congrArg Subtype.val (e.apply_symm_apply w))
  let K := WithLp.linearEquiv 2 ℝ (X × ℝ)
  let U := (Q.comp DS).toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  let T := K.symm.toLinearMap.comp (U.comp K.toLinearMap)
  let L := (LinearMap.id : X →ₗ[ℝ] X).prodMap T
  have hL : E₀.symm.toLinearMap.comp F.toLinearMap = L := by
    apply LinearMap.ext
    intro w
    apply E₀.injective
    change E₀ (E₀.symm (F (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd)))) =
      E₀ (w.1,WithLp.toLp 2 (Q (DS w.2.fst),w.2.snd))
    rw [E₀.apply_symm_apply,hF,hE₀,recover]
  have hdet : (E₀.symm.toLinearMap.comp F.toLinearMap).det = (Q.comp DS).toLinearMap.det := by
    rw [hL]
    calc
      L.det = T.det := by
        change ((LinearMap.id : X →ₗ[ℝ] X).prodMap T).det = T.det
        rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul]
      _ = U.det := LinearMap.det_conj U K.symm
      _ = _ := by
        change ((Q.comp DS).toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
        rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  refine ⟨hdet,?_⟩
  have hcmp := (stabilized_relative_zero_index_comparison_of_columns n b c A C hA hC E₀ F).1
  change (SignType.sign (relativeZeroDet b (A F) (C F)) : ℤ) =
    (SignType.sign (relativeZeroDet b (A E₀) (C E₀)) : ℤ) *
      (SignType.sign (Q.comp DS).toLinearMap.det : ℤ)
  rw [hcmp,hdet,sign_mul,SignType.coe_mul]

/-- In a fixed residual frame, the determinant of the coordinate derivative gives the
factor between the reference frame and the actual section's full column frame. -/
theorem stabilized_relative_zero_index_of_residual_coordinates (n : ℕ) :
    let X := PreEu n
    let E := PreEu (2*n)
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
      (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∀ (di : X →L[ℝ] E) (N : G), N.fst ∈ di.toLinearMap.rangeᗮ →
        let W := (di.toLinearMap.rangeᗮ).comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N)ᗮ
        ∀ (J : X →L[ℝ] G) (Q : G →L[ℝ] X) (e : X ≃ₗᵢ[ℝ] W),
          (∀ h, J h = (e h : G)) → (∀ w : W, Q (w : G) = e.symm w) →
          ∃ E₀ : Y ≃ₗ[ℝ] G,
            (∀ (v h : X) (t : ℝ), E₀ (v,WithLp.toLp 2 (h,t)) = hor (di v) + J h + t • N) ∧
            ∀ (DS : X →L[ℝ] G), DS.toLinearMap.range ≤ W → ∀ F : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) = hor (di v) + DS h + t • N) →
              (E₀.symm.toLinearMap.comp F.toLinearMap).det = (Q.comp DS).toLinearMap.det ∧
              relativeZeroIndex b (A F) (C F) = relativeZeroIndex b (A E₀) (C E₀) *
                (SignType.sign (Q.comp DS).toLinearMap.det : ℤ) := by
  intro X E Y G Z hor b c A C hA hC di N hN W J Q e hJ hQ
  exact residual_index_of_linear_columns n b c A C hA hC di N hN J Q e.toLinearEquiv hJ hQ

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper CriticalEmbedding.NewBatch10
open scoped ContDiff

/-- At a transverse zero in a residual coordinate chart, the coordinate derivative
calibrates the full column index relative to a frame fixed before the section. -/
theorem exists_local_stabilized_residual_zero_index_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x) (m₀ : M) :
    let X := PreEu n
    let E := PreEu (2*n)
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,X)
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    let W := fun x ↦ (normalSpace (I := I) i x).comap
      (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧
      ∃ (J : M → X →L[ℝ] G) (Q : M → G →L[ℝ] X),
        ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ J U ∧ ContMDiffOn I 𝓘(ℝ,G →L[ℝ] X) ∞ Q U ∧
        (∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W x, (∀ v, J x v = (e v : G)) ∧
          ∀ w : W x, Q x (w : G) = e.symm w) ∧
        ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
          (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
          (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
          (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
          ∀ x ∈ U,
            let κ := extChartAt I x
            let di := fderiv ℝ (i ∘ κ.symm) (κ x)
            ∃ E₀ : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), E₀ (v,WithLp.toLp 2 (h,t)) =
                hor (di v) + J x h + t • N x) ∧
              ∀ S : M → G, ContMDiffOn I 𝓘(ℝ,G) ∞ S U → (∀ y ∈ U, S y ∈ W y) →
                let q := fun y ↦ Q y (S y)
                ContMDiffOn I 𝓘(ℝ,X) ∞ q U ∧ (∀ y ∈ U, q y = 0 ↔ S y = 0) ∧
                (S x = 0 →
                  let DS := fderiv ℝ (S ∘ κ.symm) (κ x)
                  let dq := fderiv ℝ (q ∘ κ.symm) (κ x)
                  DS.toLinearMap.range = W x →
                    ∃ B : X ≃L[ℝ] X, B.toContinuousLinearMap = (Q x).comp DS ∧
                      HasFDerivAt (q ∘ κ.symm) B.toContinuousLinearMap (κ x) ∧
                      ∀ F : Y ≃ₗ[ℝ] G,
                        (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                          hor (di v) + DS h + t • N x) →
                        (E₀.symm.toLinearMap.comp F.toLinearMap).det = dq.toLinearMap.det ∧
                        relativeZeroIndex b (A F) (C F) = relativeZeroIndex b (A E₀) (C E₀) *
                          (SignType.sign dq.toLinearMap.det : ℤ)) := by
  intro X E Y G Z I hor W
  obtain ⟨U,hU,hm₀,J,Q,hJ,hQ,hIso,hspec⟩ :=
    exists_local_stabilized_residual_section_coordinates i hi hinj N hN hunit horiz m₀
  refine ⟨U,hU,hm₀,J,Q,hJ,hQ,hIso,?_⟩
  intro b c A C hA hC x hx κ di
  obtain ⟨e,heJ,heQ⟩ := hIso x hx
  have hself : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have htrue : normalSpace (I := I) i x = di.toLinearMap.rangeᗮ := by
    have h := normalSpace_eq_fixed_chart_range_orthogonal i x (κ x)
      (mem_extChartAt_target x) (hi.mdifferentiable (by simp) (κ.symm (κ x)))
    change normalSpace (I := I) i (κ.symm (κ x)) = di.toLinearMap.rangeᗮ at h
    simpa only [hself] using h
  have hNs : (N x).fst ∈ di.toLinearMap.rangeᗮ := by
    rw [← htrue]
    exact horiz x
  have hpoint := stabilized_relative_zero_index_of_residual_coordinates n b c A C hA hC di (N x) hNs
  dsimp only at hpoint
  rw [← htrue] at hpoint
  obtain ⟨E₀,hE₀,hcmp⟩ := hpoint (J x) (Q x) e heJ heQ
  refine ⟨E₀,hE₀,?_⟩
  intro S hS hmem q
  obtain ⟨hqs,hqz,hdq⟩ := hspec S hS hmem
  refine ⟨hqs,hqz,?_⟩
  intro hz DS dq hr
  obtain ⟨B,hBL,hFD⟩ := hdq x hx hz hr
  refine ⟨B,hBL,hFD,?_⟩
  intro F hF
  have heq : dq = (Q x).comp DS := hFD.fderiv.trans hBL
  rw [heq]
  exact hcmp DS hr.le F hF

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open CriticalEmbedding.NewBatch10

/-- A continuous family of complete frames on a preconnected set has the same
relative zero index as its specified frame at the anchor. -/
theorem stabilized_relative_zero_index_eq_of_preconnected_frame (n : ℕ)
    {P : Type*} [TopologicalSpace P] :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0:X),s)),0)) →
      (∀ H h t, C H (h,t) = c (H (0, WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∀ (K : Set P), IsPreconnected K → ∀ (Φ : P → Y →L[ℝ] G),
        ContinuousOn Φ K → (∀ x ∈ K, Function.Bijective (Φ x)) →
        ∀ x₀ ∈ K, ∀ F₀ : Y ≃ₗ[ℝ] G, F₀.toLinearMap = (Φ x₀).toLinearMap →
        ∀ x ∈ K, ∀ F : Y ≃ₗ[ℝ] G, F.toLinearMap = (Φ x).toLinearMap →
          relativeZeroIndex b (A F) (C F) = relativeZeroIndex b (A F₀) (C F₀) := by
  classical
  intro X V Y G Z b c A C hA hC K hK Φ hΦ hbij x₀ hx₀ F₀ hF₀
  obtain ⟨E,hE,hpos⟩ := exists_positive_connected_frame_reference K hK Φ hΦ hbij x₀ hx₀
  have hanchor : E.toLinearEquiv = F₀ := by
    apply LinearEquiv.ext
    intro v
    exact (congrArg (fun L : Y →L[ℝ] G ↦ L v) hE).trans
      (congrArg (fun L : Y →ₗ[ℝ] G ↦ L v) hF₀.symm)
  intro x hx F hF
  have hp : 0 < (F₀.symm.toLinearMap.comp F.toLinearMap).det := by
    rw [← hanchor,hF]
    exact hpos x hx
  have hcmp := (stabilized_relative_zero_index_comparison_of_columns n b c A C hA hC F₀ F).1
  change (SignType.sign (relativeZeroDet b (A F) (C F)) : ℤ) =
    (SignType.sign (relativeZeroDet b (A F₀) (C F₀)) : ℤ)
  rw [hcmp,sign_mul,sign_pos hp,mul_one]

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold CriticalEmbedding.NewBatch10
open scoped ContDiff

/-- Changing from the point's own chart to any chart in the smooth maximal atlas
preserves the relative zero index of the two derivative columns and the fixed last axis. -/
theorem stabilized_relative_zero_index_eq_in_maximal_chart {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (S : M → PreStab (2*n))
    (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    (κ : OpenPartialHomeomorph M (PreEu n))
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℝ,PreEu n) ∞ M) (p : M) (hp : p ∈ κ.source) (N : PreStab (2*n)) :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,PreEu n)
    let χ := extChartAt I p
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0:X),s)),0)) →
      (∀ H h t, C H (h,t) = c (H (0, WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∀ Fown Fchart : Y ≃ₗ[ℝ] G,
        (∀ (v h : X) (t : ℝ), Fown (v,WithLp.toLp 2 (h,t)) =
          hor (fderiv ℝ (i ∘ χ.symm) (χ p) v) + fderiv ℝ (S ∘ χ.symm) (χ p) h + t • N) →
        (∀ (v h : X) (t : ℝ), Fchart (v,WithLp.toLp 2 (h,t)) =
          hor (fderiv ℝ (i ∘ κ.symm) (κ p) v) + fderiv ℝ (S ∘ κ.symm) (κ p) h + t • N) →
        relativeZeroIndex b (A Fown) (C Fown) = relativeZeroIndex b (A Fchart) (C Fchart) := by
  classical
  intro X V Y G Z I χ hor b c A C hA hC Fown Fchart hown hchart
  obtain ⟨P,_,hDi,hDS⟩ := maximal_chart_change_columns i S hi hS κ hκ p hp
  obtain ⟨R,hR,_,_,hri⟩ :=
    stabilized_relative_zero_index_reparametrize_of_columns n b c A C hA hC P
  have hframes : Fown = R.trans Fchart := by
    apply LinearEquiv.ext
    intro w
    change Fown (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd)) =
      Fchart (R (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd)))
    rw [hR w.1 w.2.fst w.2.snd,hchart (P w.1) (P w.2.fst) w.2.snd,
      hown w.1 w.2.fst w.2.snd,hDi w.1,hDS w.2.fst]
  rw [hframes]
  exact hri Fchart

/-- At a point in a fixed chart, its own chart and the fixed chart give the same
relative zero index for the two derivative columns and the same last axis. -/
theorem stabilized_relative_zero_index_eq_in_fixed_chart {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (S : M → PreStab (2*n))
    (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    (m₀ p : M) (hp : p ∈ (extChartAt 𝓘(ℝ,PreEu n) m₀).source) (N : PreStab (2*n)) :
    let X := PreEu n
    let V := X × ℝ
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,PreEu n)
    let κ := extChartAt I m₀
    let χ := extChartAt I p
    let hor := fun v : PreEu (2*n) ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∀ (b : Module.Basis (Fin (n+1)) ℝ V) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → V →ₗ[ℝ] Z),
      (∀ H v s, A H (v,s) = c (H (v, WithLp.toLp 2 ((0:X),s)),0)) →
      (∀ H h t, C H (h,t) = c (H (0, WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∀ Fown Fchart : Y ≃ₗ[ℝ] G,
        (∀ (v h : X) (t : ℝ), Fown (v,WithLp.toLp 2 (h,t)) =
          hor (fderiv ℝ (i ∘ χ.symm) (χ p) v) + fderiv ℝ (S ∘ χ.symm) (χ p) h + t • N) →
        (∀ (v h : X) (t : ℝ), Fchart (v,WithLp.toLp 2 (h,t)) =
          hor (fderiv ℝ (i ∘ κ.symm) (κ p) v) + fderiv ℝ (S ∘ κ.symm) (κ p) h + t • N) →
        relativeZeroIndex b (A Fown) (C Fown) = relativeZeroIndex b (A Fchart) (C Fchart) := by
  exact stabilized_relative_zero_index_eq_in_maximal_chart i S hi hS (chartAt (PreEu n) m₀)
    (IsManifold.chart_mem_maximalAtlas m₀) p (by simpa only [extChartAt_source] using hp) N

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

/-- Assemble the material and residual normal columns and a varying last axis
into a continuous family of complete linear frames on the given set. -/
theorem exists_continuous_stabilized_residual_frame (n : ℕ) {P : Type*}
    [TopologicalSpace P] (U : Set P) (di : P → PreEu n →L[ℝ] PreEu (2*n))
    (J : P → PreEu n →L[ℝ] PreStab (2*n)) (N : P → PreStab (2*n))
    (hdi : ContinuousOn di U) (hJ : ContinuousOn J U) (hN : ContinuousOn N U)
    (horiz : ∀ x ∈ U, (N x).fst ∈ (di x).toLinearMap.rangeᗮ)
    (hrange : ∀ x ∈ U, (J x).toLinearMap.range =
      ((di x).toLinearMap.rangeᗮ).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓
        (ℝ ∙ N x)ᗮ) :
    ∃ Φ : P → (PreEu n × PreStab n) →L[ℝ] PreStab (2*n),
      ContinuousOn Φ U ∧
      (∀ (x : P) (v h : PreEu n) (t : ℝ), Φ x (v,WithLp.toLp 2 (h,t)) =
        WithLp.toLp 2 (di x v,(0:ℝ)) + J x h + t • N x) ∧
      ∀ x ∈ U, Function.Bijective (Φ x) := by
  let H₀ : PreEu (2*n) →L[ℝ] PreStab (2*n) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (PreEu (2*n)) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (PreEu (2*n))).prod (0 : PreEu (2*n) →L[ℝ] ℝ))
  let Φ (x : P) : (PreEu n × PreStab n) →L[ℝ] PreStab (2*n) :=
    (H₀.comp (di x)).coprod ((J x).comp (WithLp.fstL 2 ℝ (PreEu n) ℝ) +
      (WithLp.sndL 2 ℝ (PreEu n) ℝ).smulRight (N x))
  have hcols (x : P) (v h : PreEu n) (t : ℝ) :
      Φ x (v,WithLp.toLp 2 (h,t)) = WithLp.toLp 2 (di x v,(0:ℝ)) + J x h + t • N x := by
    change H₀ (di x v) + (J x h + t • N x) = (H₀ (di x v) + J x h) + t • N x
    exact (add_assoc _ _ _).symm
  refine ⟨Φ,?_,hcols,?_⟩
  · apply continuousOn_clm_apply.mpr
    intro w
    have hleft : ContinuousOn (fun x ↦ H₀ (di x w.1)) U :=
      H₀.continuous.comp_continuousOn ((continuousOn_clm_apply.mp hdi) w.1)
    have hmid := (continuousOn_clm_apply.mp hJ) w.2.fst
    have haxis : ContinuousOn (fun x ↦ w.2.snd • N x) U :=
      (hN.const_smul (w.2.snd : ℝ)).congr (fun _ _ ↦ rfl)
    exact ((hleft.add hmid).add haxis).congr (fun x _ ↦ hcols x w.1 w.2.fst w.2.snd)
  · intro x hx
    obtain ⟨F,hF⟩ := exists_stabilized_normal_derivative_column_frame
      (di x) (N x) (horiz x hx) (J x) (hrange x hx)
    have heq : (fun w ↦ Φ x w) = (fun w ↦ F w) := by
      funext w
      change Φ x (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd)) =
        F (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd))
      rw [hcols,hF]
    change Function.Bijective (fun w ↦ Φ x w)
    rw [heq]
    exact F.bijective

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff

/-- In a fixed chart the coordinate differential, residual normal columns and
moving axis form a continuous family of complete frames on the specified subset. -/
theorem exists_fixed_chart_stabilized_residual_frame {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (m₀ : M) (U : Set (PreEu n)) (hUt : U ⊆ (extChartAt 𝓘(ℝ,PreEu n) m₀).target)
    (J : PreEu n → PreEu n →L[ℝ] PreStab (2*n)) (N : PreEu n → PreStab (2*n))
    (hJ : ContinuousOn J U) (hN : ContinuousOn N U) :
    let I := 𝓘(ℝ,PreEu n)
    let κ := extChartAt I m₀
    let ν := fun z ↦ normalSpace (I := I) i (κ.symm z)
    let di := fderiv ℝ (i ∘ κ.symm)
    (∀ z ∈ U, (N z).fst ∈ ν z) →
    (∀ z ∈ U, (J z).toLinearMap.range =
      (ν z).comap (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N z)ᗮ) →
    ∃ Φ : PreEu n → (PreEu n × PreStab n) →L[ℝ] PreStab (2*n),
      ContinuousOn Φ U ∧
      (∀ (z v h : PreEu n) (t : ℝ), Φ z (v,WithLp.toLp 2 (h,t)) =
        WithLp.toLp 2 (di z v,(0:ℝ)) + J z h + t • N z) ∧
      ∀ z ∈ U, Function.Bijective (Φ z) := by
  intro I κ ν di horiz hrange
  have hc : ContDiffOn ℝ ∞ (i ∘ κ.symm) κ.target :=
    (hi.comp_contMDiffOn (contMDiffOn_extChartAt_symm m₀)).contDiffOn
  have hdi : ContinuousOn di U :=
    (hc.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target (I := I) m₀) (by simp)).mono hUt
  have htrue (z : PreEu n) (hz : z ∈ U) : ν z = (di z).toLinearMap.rangeᗮ :=
    normalSpace_eq_fixed_chart_range_orthogonal i m₀ z (hUt hz)
      (hi.mdifferentiable (by simp) (κ.symm z))
  apply exists_continuous_stabilized_residual_frame n U di J N hdi hJ hN
  · intro z hz
    rw [← htrue z hz]
    exact horiz z hz
  · intro z hz
    rw [← htrue z hz]
    exact hrange z hz

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open CriticalEmbedding.NewBatch10

private theorem constant_residual_index_of_linear_columns (n : ℕ) {P : Type*}
    [TopologicalSpace P] :
    let X := PreEu n
    let E := PreEu (2*n)
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∀ (K : Set P), IsPreconnected K →
      ∀ (di : P → X →L[ℝ] E) (J : P → X →L[ℝ] G) (N : P → G) (Q : P → G →L[ℝ] X),
        ContinuousOn di K → ContinuousOn J K → ContinuousOn N K →
        (∀ x ∈ K, (N x).fst ∈ (di x).toLinearMap.rangeᗮ) →
        let W := fun x ↦ ((di x).toLinearMap.rangeᗮ).comap
          (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
        (∀ x ∈ K, ∃ e : X ≃ₗ[ℝ] W x,
          (∀ h, J x h = (e h : G)) ∧ (∀ w : W x, Q x (w : G) = e.symm w)) →
        ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
          (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
          (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
          (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ K,
            ∀ (DS : X →L[ℝ] G), DS.toLinearMap.range ≤ W x → ∀ F : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                hor (di x v) + DS h + t • N x) →
              relativeZeroIndex b (A F) (C F) =
                ε * (SignType.sign ((Q x).comp DS).toLinearMap.det : ℤ) := by
  classical
  intro X E Y G Z hor K hK di J N Q hdi hJ hN horiz W hIso b c A C hA hC
  by_cases hne : K.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hne
    have hJR (x : P) (hx : x ∈ K) : (J x).toLinearMap.range = W x := by
      obtain ⟨e,heJ,_⟩ := hIso x hx
      ext w
      constructor
      · rintro ⟨v,rfl⟩
        change J x v ∈ W x
        rw [heJ v]
        exact (e v).property
      · intro hw
        let u : W x := ⟨w,hw⟩
        refine ⟨e.symm u,?_⟩
        exact (heJ (e.symm u)).trans (congrArg Subtype.val (e.apply_symm_apply u))
    obtain ⟨Φ,hΦ,hcols,hbij⟩ := exists_continuous_stabilized_residual_frame
      n K di J N hdi hJ hN horiz hJR
    let F₀ : Y ≃ₗ[ℝ] G := LinearEquiv.ofBijective (Φ x₀).toLinearMap (hbij x₀ hx₀)
    have hF₀ : F₀.toLinearMap = (Φ x₀).toLinearMap := rfl
    have hid : F₀.symm.toLinearMap.comp F₀.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro w
      exact F₀.symm_apply_apply w
    have hsign := (stabilized_relative_zero_index_comparison_of_columns n b c A C hA hC F₀ F₀).2
    rw [hid,LinearMap.det_id,sign_one,SignType.coe_one] at hsign
    refine ⟨relativeZeroIndex b (A F₀) (C F₀),
      sq_eq_one_iff.mp (by simpa only [pow_two] using hsign),?_⟩
    have hcal := stabilized_relative_zero_index_eq_of_preconnected_frame n b c A C hA hC
      K hK Φ hΦ hbij x₀ hx₀ F₀ hF₀
    intro x hx DS hDS F hF
    obtain ⟨e,heJ,heQ⟩ := hIso x hx
    obtain ⟨Eₓ,hEₓ,hpoint⟩ := residual_index_of_linear_columns
      n b c A C hA hC (di x) (N x) (horiz x hx) (J x) (Q x) e heJ heQ
    have heq : Eₓ.toLinearMap = (Φ x).toLinearMap := by
      apply LinearMap.ext
      intro w
      change Eₓ (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd)) =
        Φ x (w.1,WithLp.toLp 2 (w.2.fst,w.2.snd))
      rw [hEₓ,hcols]
    rw [(hpoint DS hDS F hF).2,hcal x hx Eₓ heq]
  · refine ⟨1,Or.inl rfl,?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

/-- One sign calibrates all residual derivative frames on a preconnected set
in the given column coordinates. -/
theorem exists_constant_stabilized_residual_index_calibration (n : ℕ) {P : Type*}
    [TopologicalSpace P] :
    let X := PreEu n
    let E := PreEu (2*n)
    let Y := X × PreStab n
    let G := PreStab (2*n)
    let Z := PreEu (2*(n+1))
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∀ (K : Set P), IsPreconnected K →
      ∀ (di : P → X →L[ℝ] E) (J : P → X →L[ℝ] G) (N : P → G) (Q : P → G →L[ℝ] X),
        ContinuousOn di K → ContinuousOn J K → ContinuousOn N K →
        (∀ x ∈ K, (N x).fst ∈ (di x).toLinearMap.rangeᗮ) →
        let W := fun x ↦ ((di x).toLinearMap.rangeᗮ).comap
          (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
        (∀ x ∈ K, ∃ e : X ≃ₗᵢ[ℝ] W x,
          (∀ h, J x h = (e h : G)) ∧ (∀ w : W x, Q x (w : G) = e.symm w)) →
        ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
          (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
          (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
          (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ K,
            ∀ (DS : X →L[ℝ] G), DS.toLinearMap.range ≤ W x → ∀ F : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), F (v,WithLp.toLp 2 (h,t)) =
                hor (di x v) + DS h + t • N x) →
              relativeZeroIndex b (A F) (C F) =
                ε * (SignType.sign ((Q x).comp DS).toLinearMap.det : ℤ) := by
  intro X E Y G Z hor K hK di J N Q hdi hJ hN horiz W hIso
  refine constant_residual_index_of_linear_columns n K hK di J N Q hdi hJ hN horiz ?_
  intro x hx
  obtain ⟨e,heJ,heQ⟩ := hIso x hx
  exact ⟨e.toLinearEquiv,heJ,heQ⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper CriticalEmbedding.NewBatch10
open scoped ContDiff

/-- In a linear trivialization on a preconnected chart set, a single sign relates
all regular zero indices to the determinants in those same coordinates. -/
theorem exists_maximal_chart_stabilized_residual_zero_index_calibration_of_linear_coordinates {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (κ : OpenPartialHomeomorph M (PreEu n)) (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℝ,PreEu n) ∞ M)
    (K : Set (PreEu n)) (hK : IsPreconnected K) (hKt : K ⊆ κ.target)
    (J : PreEu n → PreEu n →L[ℝ] PreStab (2*n)) (N : PreEu n → PreStab (2*n))
    (Q : PreEu n → PreStab (2*n) →L[ℝ] PreEu n)
    (hJ : ContinuousOn J K) (hN : ContinuousOn N K) (hQ : ∀ z ∈ K, DifferentiableAt ℝ Q z) :
    let X := PreEu n
    let E := PreEu (2*n)
    let G := PreStab (2*n)
    let Y := X × PreStab n
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,X)
    let ν := fun z ↦ normalSpace (I := I) i (κ.symm z)
    let W := fun z ↦ (ν z).comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N z)ᗮ
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    (∀ z ∈ K, (N z).fst ∈ ν z) →
    (∀ z ∈ K, ∃ e : X ≃ₗ[ℝ] W z,
      (∀ h, J z h = (e h : G)) ∧ (∀ w : W z, Q z (w : G) = e.symm w)) →
    ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
      (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ S : M → G, ContMDiff I 𝓘(ℝ,G) ∞ S →
        let q := fun y : X ↦ Q y (S (κ.symm y))
        ∀ z ∈ K,
          let p := κ.symm z
          let χ := extChartAt I p
          let DS := fderiv ℝ (S ∘ κ.symm) z
          S p = 0 → (mvfderiv I S p).toLinearMap.range = W z →
            HasFDerivAt q ((Q z).comp DS) z ∧ ∀ Fown : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), Fown (v,WithLp.toLp 2 (h,t)) =
                hor (fderiv ℝ (i ∘ χ.symm) (χ p) v) +
                  fderiv ℝ (S ∘ χ.symm) (χ p) h + t • N z) →
              relativeZeroIndex b (A Fown) (C Fown) =
                ε * (SignType.sign (fderiv ℝ q z).toLinearMap.det : ℤ) := by
  intro X E G Y Z I ν W hor horiz hIso b c A C hA hC
  let di := fderiv ℝ (i ∘ κ.symm)
  let Wd := fun z : X ↦ ((di z).toLinearMap.rangeᗮ).comap
    (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N z)ᗮ
  have htarget : IsOpen κ.target := κ.open_target
  have hc : ContDiffOn ℝ ∞ (i ∘ κ.symm) κ.target :=
    (hi.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hκ)).contDiffOn
  have hdi : ContinuousOn di K := (hc.continuousOn_fderiv_of_isOpen htarget (by simp)).mono hKt
  have htrue (z : X) (hz : z ∈ K) : ν z = (di z).toLinearMap.rangeᗮ := by
    change (mvfderiv I i (κ.symm z)).toLinearMap.rangeᗮ =
      (fderiv ℝ (i ∘ κ.symm) z).toLinearMap.rangeᗮ
    rw [maximal_chart_symm_fderiv_range i hi κ hκ z (hKt hz)]
  have hW (z : X) (hz : z ∈ K) : W z = Wd z :=
    congrArg (fun L : Submodule ℝ E ↦ L.comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓
      (ℝ ∙ N z)ᗮ) (htrue z hz)
  have hNd (z : X) (hz : z ∈ K) : (N z).fst ∈ (di z).toLinearMap.rangeᗮ := by
    rw [← htrue z hz]
    exact horiz z hz
  have hId (z : X) (hz : z ∈ K) : ∃ e : X ≃ₗ[ℝ] Wd z,
      (∀ h, J z h = (e h : G)) ∧ (∀ w : Wd z, Q z (w : G) = e.symm w) := by
    rw [← hW z hz]
    exact hIso z hz
  obtain ⟨ε,hε,hcal⟩ := constant_residual_index_of_linear_columns
    n K hK di J N Q hdi hJ hN hNd hId b c A C hA hC
  refine ⟨ε,hε,?_⟩
  intro S hS q z hz p χ DS hzero hr
  have hsκ : ContDiffOn ℝ ∞ (S ∘ κ.symm) κ.target :=
    (hS.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hκ)).contDiffOn
  have hdS := (hsκ.contDiffAt (htarget.mem_nhds (hKt hz))).differentiableAt (by simp)
  have hfd : HasFDerivAt q ((Q z).comp DS) z := by
    have he := (hQ z hz).hasFDerivAt.clm_apply hdS.hasFDerivAt
    change HasFDerivAt q ((Q z).comp DS + (fderiv ℝ Q z).flip (S p)) z at he
    simpa only [hzero,map_zero,add_zero] using he
  refine ⟨hfd,?_⟩
  intro Fown hFo
  have hrκ : DS.toLinearMap.range = Wd z :=
    ((maximal_chart_symm_fderiv_range S hS κ hκ z (hKt hz)).trans hr).trans (hW z hz)
  obtain ⟨Fκ,hFκ⟩ := exists_stabilized_normal_derivative_column_frame
    (di z) (N z) (hNd z hz) DS hrκ
  have hfixed := hcal z hz DS hrκ.le Fκ hFκ
  have hp : p ∈ κ.source := κ.map_target (hKt hz)
  have hkp : κ p = z := κ.right_inv (hKt hz)
  have hFc (v h : X) (t : ℝ) : Fκ (v,WithLp.toLp 2 (h,t)) =
      hor (fderiv ℝ (i ∘ κ.symm) (κ p) v) + fderiv ℝ (S ∘ κ.symm) (κ p) h + t • N z := by
    rw [hkp]
    exact hFκ v h t
  have hown := stabilized_relative_zero_index_eq_in_maximal_chart i S hi hS κ hκ p hp (N z)
    b c A C hA hC Fown Fκ hFo hFc
  rw [hfd.fderiv]
  exact hown.trans hfixed

/-- On a preconnected subset of a smooth chart's target, one sign compares each
section's index in its own chart with its residual coordinate derivative in the given chart. -/
theorem exists_maximal_chart_stabilized_residual_zero_index_calibration {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (κ : OpenPartialHomeomorph M (PreEu n)) (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℝ,PreEu n) ∞ M)
    (K : Set (PreEu n)) (hK : IsPreconnected K) (hKt : K ⊆ κ.target)
    (J : PreEu n → PreEu n →L[ℝ] PreStab (2*n)) (N : PreEu n → PreStab (2*n))
    (Q : PreEu n → PreStab (2*n) →L[ℝ] PreEu n)
    (hJ : ContinuousOn J K) (hN : ContinuousOn N K) (hQ : ∀ z ∈ K, DifferentiableAt ℝ Q z) :
    let X := PreEu n
    let E := PreEu (2*n)
    let G := PreStab (2*n)
    let Y := X × PreStab n
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,X)
    let ν := fun z ↦ normalSpace (I := I) i (κ.symm z)
    let W := fun z ↦ (ν z).comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N z)ᗮ
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    (∀ z ∈ K, (N z).fst ∈ ν z) →
    (∀ z ∈ K, ∃ e : X ≃ₗᵢ[ℝ] W z,
      (∀ h, J z h = (e h : G)) ∧ (∀ w : W z, Q z (w : G) = e.symm w)) →
    ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
      (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ S : M → G, ContMDiff I 𝓘(ℝ,G) ∞ S →
        let q := fun y : X ↦ Q y (S (κ.symm y))
        ∀ z ∈ K,
          let p := κ.symm z
          let χ := extChartAt I p
          let DS := fderiv ℝ (S ∘ κ.symm) z
          S p = 0 → (mvfderiv I S p).toLinearMap.range = W z →
            HasFDerivAt q ((Q z).comp DS) z ∧ ∀ Fown : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), Fown (v,WithLp.toLp 2 (h,t)) =
                hor (fderiv ℝ (i ∘ χ.symm) (χ p) v) +
                  fderiv ℝ (S ∘ χ.symm) (χ p) h + t • N z) →
              relativeZeroIndex b (A Fown) (C Fown) =
                ε * (SignType.sign (fderiv ℝ q z).toLinearMap.det : ℤ) := by
  intro X E G Y Z I ν W hor horiz hIso
  refine exists_maximal_chart_stabilized_residual_zero_index_calibration_of_linear_coordinates i hi κ hκ K hK hKt J N Q hJ hN hQ horiz ?_
  intro z hz
  obtain ⟨e,heJ,heQ⟩ := hIso z hz
  exact ⟨e.toLinearEquiv,heJ,heQ⟩

/-- A single sign on a preconnected chart set compares the index in each zero's
own chart with the derivative of the section coordinates in the fixed chart. -/
theorem exists_fixed_chart_stabilized_residual_zero_index_calibration {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (m₀ : M) (K : Set (PreEu n)) (hK : IsPreconnected K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ,PreEu n) m₀).target)
    (J : PreEu n → PreEu n →L[ℝ] PreStab (2*n)) (N : PreEu n → PreStab (2*n))
    (Q : PreEu n → PreStab (2*n) →L[ℝ] PreEu n)
    (hJ : ContinuousOn J K) (hN : ContinuousOn N K) (hQ : ∀ z ∈ K, DifferentiableAt ℝ Q z) :
    let X := PreEu n
    let E := PreEu (2*n)
    let G := PreStab (2*n)
    let Y := X × PreStab n
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,X)
    let κ := extChartAt I m₀
    let ν := fun z ↦ normalSpace (I := I) i (κ.symm z)
    let W := fun z ↦ (ν z).comap (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N z)ᗮ
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    (∀ z ∈ K, (N z).fst ∈ ν z) →
    (∀ z ∈ K, ∃ e : X ≃ₗᵢ[ℝ] W z,
      (∀ h, J z h = (e h : G)) ∧ (∀ w : W z, Q z (w : G) = e.symm w)) →
    ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
      (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
      (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
      (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ S : M → G, ContMDiff I 𝓘(ℝ,G) ∞ S →
        let q := fun y : X ↦ Q y (S (κ.symm y))
        ∀ z ∈ K,
          let p := κ.symm z
          let χ := extChartAt I p
          let DS := fderiv ℝ (S ∘ κ.symm) z
          S p = 0 → (mvfderiv I S p).toLinearMap.range = W z →
            HasFDerivAt q ((Q z).comp DS) z ∧ ∀ Fown : Y ≃ₗ[ℝ] G,
              (∀ (v h : X) (t : ℝ), Fown (v,WithLp.toLp 2 (h,t)) =
                hor (fderiv ℝ (i ∘ χ.symm) (χ p) v) +
                  fderiv ℝ (S ∘ χ.symm) (χ p) h + t • N z) →
              relativeZeroIndex b (A Fown) (C Fown) =
                ε * (SignType.sign (fderiv ℝ q z).toLinearMap.det : ℤ) := by
  have ht : K ⊆ (chartAt (PreEu n) m₀).target := by
    intro z hz
    have ht' := hKt hz
    rw [extChartAt_target] at ht'
    exact ht'.1
  exact exists_maximal_chart_stabilized_residual_zero_index_calibration i hi (chartAt (PreEu n) m₀)
    (IsManifold.chart_mem_maximalAtlas m₀) K hK ht J N Q hJ hN hQ

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper CriticalEmbedding.NewBatch10
open scoped ContDiff

/-- One local residual trivialization calibrates the zero indices of all sections
on each preconnected subset of a fixed chart in its domain. -/
theorem exists_local_stabilized_residual_index_calibration {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ x, ‖N x‖ = 1)
    (horiz : ∀ x, (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x)
    (m₀ : M) :
    let X := PreEu n
    let E := PreEu (2*n)
    let G := PreStab (2*n)
    let Y := X × PreStab n
    let Z := PreEu (2*(n+1))
    let I := 𝓘(ℝ,X)
    let W := fun x ↦ (normalSpace (I := I) i x).comap
      (WithLp.fstL 2 ℝ E ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
    let hor := fun v : E ↦ WithLp.toLp 2 (v,(0:ℝ))
    ∃ U : Set M, IsOpen U ∧ m₀ ∈ U ∧
      ∃ (J : M → X →L[ℝ] G) (Q : M → G →L[ℝ] X),
        ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ J U ∧ ContMDiffOn I 𝓘(ℝ,G →L[ℝ] X) ∞ Q U ∧
        (∀ x ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W x, (∀ h, J x h = (e h : G)) ∧
          ∀ w : W x, Q x (w : G) = e.symm w) ∧
        ∀ m₁ : M,
          let κ := extChartAt I m₁
          ∀ K : Set X, IsPreconnected K → K ⊆ κ.target ∩ κ.symm ⁻¹' U →
            ∀ (b : Module.Basis (Fin (n+1)) ℝ (X × ℝ)) (c : (G × ℝ) ≃ₗ[ℝ] Z)
              (A C : (Y ≃ₗ[ℝ] G) → (X × ℝ) →ₗ[ℝ] Z),
              (∀ H v t, A H (v,t) = c (H (v,WithLp.toLp 2 ((0:X),t)),0)) →
              (∀ H h t, C H (h,t) = c (H (0,WithLp.toLp 2 (h,(0:ℝ))),t)) →
              ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ S : M → G, ContMDiff I 𝓘(ℝ,G) ∞ S →
                (∀ x ∈ U, S x ∈ W x) →
                let q := fun x : M ↦ Q x (S x)
                ContMDiffOn I 𝓘(ℝ,X) ∞ q U ∧ (∀ x ∈ U, q x = 0 ↔ S x = 0) ∧
                ∀ z ∈ K,
                  let p := κ.symm z
                  let χ := extChartAt I p
                  let DS := fderiv ℝ (S ∘ κ.symm) z
                  S p = 0 → (mvfderiv I S p).toLinearMap.range = W p →
                    HasFDerivAt (q ∘ κ.symm) ((Q p).comp DS) z ∧ ∀ Fown : Y ≃ₗ[ℝ] G,
                      (∀ (v h : X) (t : ℝ), Fown (v,WithLp.toLp 2 (h,t)) =
                        hor (fderiv ℝ (i ∘ χ.symm) (χ p) v) +
                          fderiv ℝ (S ∘ χ.symm) (χ p) h + t • N p) →
                      relativeZeroIndex b (A Fown) (C Fown) =
                        ε * (SignType.sign (fderiv ℝ (q ∘ κ.symm) z).toLinearMap.det : ℤ) := by
  intro X E G Y Z I W hor
  obtain ⟨U,hU,hm₀,J,Q,hJ,hQ,hIso,hspec⟩ :=
    exists_local_stabilized_residual_section_coordinates i hi hinj N hN hunit horiz m₀
  refine ⟨U,hU,hm₀,J,Q,hJ,hQ,hIso,?_⟩
  intro m₁ κ K hK hsub b c A C hA hC
  have hKt : K ⊆ κ.target := hsub.trans Set.inter_subset_left
  have hKU : K ⊆ κ.symm ⁻¹' U := hsub.trans Set.inter_subset_right
  have hκ : ContMDiffOn 𝓘(ℝ,X) I ∞ κ.symm κ.target :=
    contMDiffOn_extChartAt_symm (I := I) m₁
  have hJκ : ContinuousOn (J ∘ κ.symm) K :=
    (hJ.comp (hκ.mono hKt) hKU).continuousOn
  have hNκ : ContinuousOn (N ∘ κ.symm) K :=
    hN.continuous.comp_continuousOn (hκ.mono hKt).continuousOn
  have hQκ (z : X) (hz : z ∈ K) : DifferentiableAt ℝ (Q ∘ κ.symm) z := by
    have hκz := hκ.contMDiffAt ((isOpen_extChartAt_target (I := I) m₁).mem_nhds (hKt hz))
    exact ((hQ.contMDiffAt (hU.mem_nhds (hKU hz))).comp z hκz).contDiffAt.differentiableAt (by simp)
  obtain ⟨ε,hε,hcal⟩ := exists_fixed_chart_stabilized_residual_zero_index_calibration
    i hi m₁ K hK hKt (J ∘ κ.symm) (N ∘ κ.symm) (Q ∘ κ.symm) hJκ hNκ hQκ
    (fun z _ ↦ horiz (κ.symm z)) (fun z hz ↦ hIso (κ.symm z) (hKU hz)) b c A C hA hC
  refine ⟨ε,hε,?_⟩
  intro S hS hSW q
  obtain ⟨hqs,hqzero,_⟩ := hspec S hS.contMDiffOn hSW
  exact ⟨hqs,hqzero,hcal S hS⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff Topology

/-- A continuous nowhere-zero residual normal section can be smoothed in the
same stabilized normal spaces to obtain a horizontal immersion. -/
theorem horizontalStart_of_continuous_nonvanishing_stabilized_normal_section {n : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M] (hn : 2 ≤ n)
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hiInj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i x))
    (N S : M → PreStab (2*n))
    (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hS : Continuous S)
    (hf : ∀ x, ‖N x‖ = 1 ∧
      (N x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x ∧
      (S x).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i x ∧ inner ℝ (S x) (N x) = 0)
    (hs0 : ∀ x, S x ≠ 0) : Reference.Draft.horizontalStart n M := by
  classical
  let I := 𝓘(ℝ,PreEu n)
  let W := fun x ↦ (normalSpace (I := I) i x).comap
    (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N x)ᗮ
  have hSW (x : M) : S x ∈ W x :=
    ⟨(hf x).2.2.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hf x).2.2.2⟩
  obtain ⟨T,hT,_,hWT,hT0,_⟩ :=
    exists_smooth_nonvanishing_stabilized_residual_section_eqOn (K := ∅) (U := ∅)
      i hi hiInj N hN (fun x ↦ (hf x).1) (fun x ↦ (hf x).2.1) S hS hs0
      isClosed_empty mem_nhdsSet_empty contMDiffOn_empty hSW
  refine horizontalStart_of_nonvanishing_stabilized_normal_section hn i hi hiInj N T hN hT ?_ hT0
  intro x
  exact ⟨(hf x).1,(hf x).2.1,(hWT x).1,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hWT x).2⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Set Filter
open scoped ContDiff Topology

/-- Deform a transverse zero to its actual linear part inside a prescribed neighborhood.
The homotopy fixes its derivative and preserves the zero set throughout the unit interval. -/
theorem exists_local_transverse_zero_linearization_homotopy
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (q : X → Y) {O : Set X} (hO : IsOpen O) (z : X) (hz : z ∈ O)
    (hq : ContDiffOn ℝ ∞ q O) (hzero : q z = 0) (B : X ≃L[ℝ] Y)
    (hB : HasFDerivAt q B.toContinuousLinearMap z) {V : Set X} (hV : V ∈ 𝓝 z) :
    ∃ (r : ℝ) (χ : ContDiffBump z),
      let H := fun p : ℝ × X ↦ q p.2 + (p.1 * χ p.2) • (B (p.2-z) - q p.2)
      0 < r ∧ χ.rIn = r/2 ∧ χ.rOut = r ∧ Metric.closedBall z r ⊆ O ∩ V ∧
      ContDiffOn ℝ ∞ H ((Set.univ : Set ℝ) ×ˢ O) ∧
      (∀ x, H (0,x) = q x) ∧
      (∀ x ∈ Metric.closedBall z (r/2), H (1,x) = B (x-z)) ∧
      (∀ t x, x ∉ Metric.closedBall z r → H (t,x) = q x) ∧
      (∀ t : ℝ, H (t,z) = 0 ∧ HasFDerivAt (fun x ↦ H (t,x)) B.toContinuousLinearMap z) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Metric.closedBall z r, H (t,x) = 0 ↔ x = z) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x : X, H (t,x) = 0 ↔ q x = 0 := by
  have hq₁ : ContDiffAt ℝ 1 q z := (hq.contDiffAt (hO.mem_nhds hz)).of_le (by simp)
  have hinj : Function.Injective (fderiv ℝ q z) := by
    rw [hB.fderiv]
    exact B.injective
  obtain ⟨c,hc,U,hU,hco⟩ := NewBatch10.exists_local_chord_tangent_coercivity hq₁ hinj
  obtain ⟨r,hr,hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (inter_mem (hO.mem_nhds hz) hV) hU)
  let χ : ContDiffBump z := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨r,χ,?_⟩
  intro H
  have hpair (x : X) (hx : x ∈ Metric.closedBall z r) (hne : x ≠ z) :
      0 < inner ℝ (q x) (B (x-z)) := by
    have h := hco x (hball hx).2 z (mem_of_mem_nhds hU)
    rw [hzero,sub_zero,hB.fderiv] at h
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).trans_le h
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × X ↦ q p.2) ((Set.univ : Set ℝ) ×ˢ O) :=
    hq.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hlin : ContDiff ℝ ∞ (fun p : ℝ × X ↦ B (p.2-z)) := by
    have hsub : ContDiff ℝ ∞ (fun p : ℝ × X ↦ p.2-z) :=
      contDiff_snd.sub (contDiff_const (c := z))
    exact B.toContinuousLinearMap.contDiff.comp hsub
  have htime : ContDiff ℝ ∞ (fun p : ℝ × X ↦ p.1 * χ p.2) :=
    contDiff_fst.mul (χ.contDiff.comp contDiff_snd)
  have hH : ContDiffOn ℝ ∞ H ((Set.univ : Set ℝ) ×ˢ O) := by
    simpa only [H,Pi.smul_apply'] using hsnd.add (htime.contDiffOn.smul (hlin.contDiffOn.sub hsnd))
  have hstart (x : X) : H (0,x) = q x := by simp [H]
  have hend (x : X) (hx : x ∈ Metric.closedBall z (r/2)) : H (1,x) = B (x-z) := by
    have hone : χ x = 1 := χ.one_of_mem_closedBall hx
    simp only [H,hone,one_mul,one_smul]
    abel
  have hout (t : ℝ) (x : X) (hx : x ∉ Metric.closedBall z r) : H (t,x) = q x := by
    have hd : r < dist x z := lt_of_not_ge (fun h ↦ hx (Metric.mem_closedBall.mpr h))
    have hoff : χ x = 0 := χ.zero_of_le_dist hd.le
    simp [H,hoff]
  have hcenter (t : ℝ) : H (t,z) = 0 ∧
      HasFDerivAt (fun x ↦ H (t,x)) B.toContinuousLinearMap z := by
    refine ⟨by simp [H,hzero],?_⟩
    have hdlin : HasFDerivAt (fun x : X ↦ B (x-z)) B.toContinuousLinearMap z := by
      simpa only [map_sub,ContinuousLinearEquiv.coe_coe] using
        (B.toContinuousLinearMap.hasFDerivAt (x := z)).sub_const (B z)
    have hd : HasFDerivAt (fun x : X ↦ q x + t • (B (x-z) - q x)) B.toContinuousLinearMap z := by
      have hh := hB.add ((hdlin.sub hB).const_smul t)
      change HasFDerivAt (fun x : X ↦ q x + t • (B (x-z) - q x))
        (B.toContinuousLinearMap + t • (B.toContinuousLinearMap - B.toContinuousLinearMap)) z at hh
      simpa only [sub_self,smul_zero,add_zero] using hh
    apply hd.congr_of_eventuallyEq
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x = 1 at hx
    simp only [H,hx,mul_one]
  have hisolated (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : X)
      (hx : x ∈ Metric.closedBall z r) : H (t,x) = 0 ↔ x = z := by
    refine ⟨?_,fun h ↦ by simpa only [h] using (hcenter t).1⟩
    intro h0
    by_contra hne
    have hdot := hpair x hx hne
    have hBn : B (x-z) ≠ 0 := by
      intro h
      exact hne (sub_eq_zero.mp (B.injective (h.trans B.map_zero.symm)))
    have hself : 0 < inner ℝ (B (x-z)) (B (x-z)) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hBn)
    have ha : 0 ≤ t * χ x := mul_nonneg ht.1 χ.nonneg
    have hb : t * χ x ≤ 1 := calc
      t * χ x ≤ 1 * χ x := mul_le_mul_of_nonneg_right ht.2 χ.nonneg
      _ ≤ 1 := by simpa only [one_mul] using (χ.le_one (x := x))
    have hm : 0 < inner ℝ (H (t,x)) (B (x-z)) := by
      have he : inner ℝ (H (t,x)) (B (x-z)) =
          (1-t*χ x) * inner ℝ (q x) (B (x-z)) + (t*χ x) * inner ℝ (B (x-z)) (B (x-z)) := by
        change inner ℝ (q x + (t*χ x) • (B (x-z) - q x)) (B (x-z)) = _
        rw [inner_add_left,real_inner_smul_left,inner_sub_left]
        ring
      rw [he]
      rcases eq_or_lt_of_le ha with h | h
      · simpa only [← h,sub_zero,one_mul,zero_mul,add_zero] using hdot
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) hdot.le) (mul_pos h hself)
    simpa [h0] using hm
  refine ⟨hr,rfl,rfl,fun _ hx ↦ (hball hx).1,hH,hstart,hend,hout,hcenter,hisolated,?_⟩
  intro t ht x
  by_cases hx : x ∈ Metric.closedBall z r
  · have hqiff : q x = 0 ↔ x = z := by
      simpa only [hstart x] using hisolated 0 ⟨le_rfl,zero_le_one⟩ x hx
    exact (hisolated t ht x hx).trans hqiff.symm
  · rw [hout t x hx]

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Set Filter
open scoped ContDiff Topology

/-- In a prescribed chart and residual frame, linearize a transverse zero by
a compactly supported homotopy of global smooth residual sections. -/
theorem exists_stabilized_residual_section_linearization_homotopy {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (PreEu n) M] [IsManifold 𝓘(ℝ,PreEu n) ∞ M]
    (i : M → PreEu (2*n)) (N S : M → PreStab (2*n)) (m₀ p : M)
    {U V : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hV : IsOpen V) (hpV : p ∈ V)
    (J : M → PreEu n →L[ℝ] PreStab (2*n)) (Q : M → PreStab (2*n) →L[ℝ] PreEu n) :
    let X := PreEu n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let W := fun m ↦ (normalSpace (I := I) i m).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N m)ᗮ
    let κ := extChartAt I m₀
    let z := κ p
    let q := fun m ↦ Q m (S m)
    let DS := fderiv ℝ (S ∘ κ.symm) z
    p ∈ κ.source →
    ContMDiffOn I 𝓘(ℝ,X →L[ℝ] G) ∞ J U → ContMDiffOn I 𝓘(ℝ,G →L[ℝ] X) ∞ Q U →
    (∀ m ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W m, (∀ h, J m h = (e h : G)) ∧
      ∀ w : W m, Q m (w : G) = e.symm w) →
    ContMDiff I 𝓘(ℝ,G) ∞ S → (∀ m, S m ∈ W m) → S p = 0 →
    ∀ B : X ≃L[ℝ] X, HasFDerivAt (q ∘ κ.symm) B.toContinuousLinearMap z →
      ∃ (r : ℝ) (T : M → G),
        let K := κ.symm '' Metric.closedBall z r
        let F := fun a : ℝ × M ↦ S a.2 + a.1 • (T a.2 - S a.2)
        0 < r ∧ Metric.closedBall z r ⊆ κ.target ∧ IsCompact K ∧ K ⊆ U ∩ V ∧
        ContMDiff I 𝓘(ℝ,G) ∞ T ∧ ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,G) ∞ F ∧
        (∀ m, F (0,m) = S m ∧ F (1,m) = T m) ∧ (∀ t m, F (t,m) ∈ W m) ∧
        (∀ m, m ∉ K → ∀ t, F (t,m) = S m) ∧
        (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ m, F (t,m) = 0 ↔ S m = 0) ∧
        (∀ t : ℝ, F (t,p) = 0 ∧ HasFDerivAt (fun x ↦ F (t,κ.symm x)) DS z) ∧
        (∀ y, y ≠ p → S y = 0 → ∀ᶠ m in 𝓝 y, ∀ t : ℝ, F (t,m) = S m) ∧
        ∀ x ∈ Metric.closedBall z (r/2), Q (κ.symm x) (T (κ.symm x)) = B (x-z) := by
  classical
  intro X G I W κ z q DS hpκ hJ hQ hIso hS hSW hp0 B hB
  let O := κ.target ∩ κ.symm ⁻¹' (U ∩ V)
  let L := κ.source ∩ (U ∩ V)
  have ht : IsOpen κ.target := isOpen_extChartAt_target (I := I) m₀
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm (I := I) m₀).isOpen_inter_preimage ht (hU.inter hV)
  have hL : IsOpen L := (isOpen_extChartAt_source (I := I) m₀).inter (hU.inter hV)
  have hback : κ.symm z = p := κ.left_inv hpκ
  have hzO : z ∈ O := ⟨κ.map_source hpκ,by change κ.symm z ∈ U ∩ V; rw [hback]; exact ⟨hpU,hpV⟩⟩
  have hsO (x : X) (hx : x ∈ O) : κ.symm x ∈ L := ⟨κ.map_target hx.1,hx.2⟩
  have hκO : L ⊆ κ ⁻¹' O := by
    intro m hm
    refine ⟨κ.map_source hm.1,?_⟩
    change κ.symm (κ m) ∈ U ∩ V
    rw [κ.left_inv hm.1]
    exact hm.2
  have hLU : L ⊆ U := fun _ hm ↦ hm.2.1
  have hOU : O ⊆ κ.symm ⁻¹' U := fun _ hx ↦ hx.2.1
  have hκi : ContMDiffOn I I ∞ κ.symm O :=
    (contMDiffOn_extChartAt_symm (I := I) m₀).mono (fun _ hx ↦ hx.1)
  have hκf : ContMDiffOn I I ∞ κ L := by
    have hc : ContMDiffOn I I ∞ κ κ.source := by
      simpa only [κ,extChartAt_source] using (contMDiffOn_extChartAt (I := I) (n := ∞) (x := m₀))
    exact hc.mono (fun _ hm ↦ hm.1)
  have hqs : ContMDiffOn I I ∞ q U := hQ.clm_apply hS.contMDiffOn
  have hqc : ContDiffOn ℝ ∞ (q ∘ κ.symm) O := (hqs.comp hκi hOU).contDiffOn
  have hqz : (q ∘ κ.symm) z = 0 := by
    change Q (κ.symm z) (S (κ.symm z)) = 0
    rw [hback,hp0,map_zero]
  obtain ⟨r,χ,hr,_,_,hb,hHs,hstart,hend,hout,hcenter,hiso,hzeros⟩ :=
    exists_local_transverse_zero_linearization_homotopy (q ∘ κ.symm) hO z hzO hqc hqz B hB
      (V := Set.univ) Filter.univ_mem
  let H := fun a : ℝ × X ↦ (q ∘ κ.symm) a.2 +
    (a.1 * χ a.2) • (B (a.2-z) - (q ∘ κ.symm) a.2)
  change ∀ x ∈ Metric.closedBall z (r/2), H (1,x) = B (x-z) at hend
  change ∀ (t : ℝ) (x : X), x ∉ Metric.closedBall z r → H (t,x) = (q ∘ κ.symm) x at hout
  change ∀ t : ℝ, H (t,z) = 0 ∧
    HasFDerivAt (fun x ↦ H (t,x)) B.toContinuousLinearMap z at hcenter
  let K := κ.symm '' Metric.closedBall z r
  have hbO : Metric.closedBall z r ⊆ O := fun x hx ↦ (hb hx).1
  have hbt : Metric.closedBall z r ⊆ κ.target := fun x hx ↦ (hbO hx).1
  have hKc : IsCompact K := (isCompact_closedBall z r).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) m₀).mono hbt)
  have hKL : K ⊆ L := by
    rintro _ ⟨x,hx,rfl⟩
    exact hsO x (hbO hx)
  have hc (m : M) (hm : m ∈ U) :
      (∀ v, J m v ∈ W m ∧ Q m (J m v) = v) ∧ J m (q m) = S m := by
    obtain ⟨e,heJ,heQ⟩ := hIso m hm
    constructor
    · intro v
      rw [heJ v]
      exact ⟨(e v).property,(heQ (e v)).trans (e.symm_apply_apply v)⟩
    · let w : W m := ⟨S m,hSW m⟩
      change J m (Q m (w : G)) = (w : G)
      rw [heQ w,heJ,e.apply_symm_apply]
  have hJzero (m : M) (hm : m ∈ U) (v : X) : J m v = 0 ↔ v = 0 := by
    refine ⟨fun he ↦ ?_,fun he ↦ by rw [he,map_zero]⟩
    exact ((hc m hm).1 v).2.symm.trans ((congrArg (Q m) he).trans (map_zero _))
  let T := fun m : M ↦ if m ∈ L then J m (H (1,κ m)) else S m
  let F := fun a : ℝ × M ↦ S a.2 + a.1 • (T a.2 - S a.2)
  have hTon (m : M) (hm : m ∈ L) : T m = J m (H (1,κ m)) := if_pos hm
  have hToff (m : M) (hm : m ∉ K) : T m = S m := by
    by_cases h : m ∈ L
    · have hx : κ m ∉ Metric.closedBall z r := fun hz ↦ hm ⟨κ m,hz,κ.left_inv h.1⟩
      rw [hTon m h,hout 1 _ hx,Function.comp_apply,κ.left_inv h.1]
      exact (hc m h.2.1).2
    · exact if_neg h
  have hHs1 : ContDiffOn ℝ ∞ (fun x : X ↦ H (1,x)) O :=
    hHs.comp ((contDiffOn_const (c := (1:ℝ))).prodMk contDiffOn_id) (fun _ hx ↦ ⟨Set.mem_univ _,hx⟩)
  have hlocal : ContMDiffOn I 𝓘(ℝ,G) ∞ (fun m ↦ J m (H (1,κ m))) L :=
    (hJ.mono hLU).clm_apply (hHs1.contMDiffOn.comp hκf hκO)
  have hT : ContMDiff I 𝓘(ℝ,G) ∞ T := by
    intro m
    by_cases hm : m ∈ L
    · apply (hlocal.contMDiffAt (hL.mem_nhds hm)).congr_of_eventuallyEq
      filter_upwards [hL.mem_nhds hm] with y hy
      exact hTon y hy
    · apply (hS m).congr_of_eventuallyEq
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds (show m ∉ K from fun hk ↦ hm (hKL hk))] with y hy
      exact hToff y hy
  have hfst : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := contMDiff_fst
  have hsnd : ContMDiff (𝓘(ℝ,ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
  have hsm : ContMDiff (𝓘(ℝ,ℝ).prod I) 𝓘(ℝ,G) ∞ F :=
    (hS.comp hsnd).add (hfst.smul ((hT.sub hS).comp hsnd))
  have hends (m : M) : F (0,m) = S m ∧ F (1,m) = T m := by
    constructor
    · simp [F]
    · change S m + (1:ℝ) • (T m - S m) = T m
      rw [one_smul]
      abel
  have haway (m : M) (hm : m ∉ K) (t : ℝ) : F (t,m) = S m := by simp [F,hToff m hm]
  have hSC (m : M) (hm : m ∈ L) : J m ((q ∘ κ.symm) (κ m)) = S m := by
    rw [Function.comp_apply,κ.left_inv hm.1]
    exact (hc m hm.2.1).2
  have hAff (t : ℝ) (x : X) : H (t,x) = (q ∘ κ.symm) x + t • (H (1,x) - (q ∘ κ.symm) x) := by
    have he : H (1,x) - (q ∘ κ.symm) x = χ x • (B (x-z) - (q ∘ κ.symm) x) := by
      change (q ∘ κ.symm) x + (1 * χ x) • _ - (q ∘ κ.symm) x = _
      rw [one_mul]
      abel
    rw [he,smul_smul]
  have hFon (t : ℝ) (m : M) (hm : m ∈ L) : F (t,m) = J m (H (t,κ m)) := by
    change S m + t • (T m - S m) = _
    rw [hAff t (κ m),map_add,map_smul,map_sub,hSC m hm,hTon m hm]
  have hzeroall (t : ℝ) (ht' : t ∈ Set.Icc (0:ℝ) 1) (m : M) : F (t,m) = 0 ↔ S m = 0 := by
    by_cases hm : m ∈ L
    · calc
        _ ↔ H (t,κ m) = 0 := by rw [hFon t m hm,hJzero m hm.2.1]
        _ ↔ (q ∘ κ.symm) (κ m) = 0 := hzeros t ht' (κ m)
        _ ↔ S m = 0 := by rw [← hSC m hm,hJzero m hm.2.1]
    · rw [haway m (fun hk ↦ hm (hKL hk)) t]
  have hJd : DifferentiableAt ℝ (J ∘ κ.symm) z :=
    ((hJ.comp hκi hOU).contDiffOn.contDiffAt (hO.mem_nhds hzO)).differentiableAt (by simp)
  let deriv := (J (κ.symm z)).comp B.toContinuousLinearMap
  have hjet (t : ℝ) : HasFDerivAt (fun x ↦ F (t,κ.symm x)) deriv z := by
    have hmod : HasFDerivAt (fun x ↦ J (κ.symm x) (H (t,x))) deriv z := by
      have hh := hJd.hasFDerivAt.clm_apply (hcenter t).2
      change HasFDerivAt (fun x : X ↦ J (κ.symm x) (H (t,x)))
        (deriv + (fderiv ℝ (J ∘ κ.symm) z).flip (H (t,z))) z at hh
      rw [(hcenter t).1,map_zero,add_zero] at hh
      exact hh
    apply hmod.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hzO] with x hx
    change F (t,κ.symm x) = J (κ.symm x) (H (t,x))
    rw [hFon t _ (hsO x hx),κ.right_inv hx.1]
  have hDS : DS = deriv := by
    have hsjet : HasFDerivAt (S ∘ κ.symm) deriv z :=
      (hjet 0).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x ↦ ((hends (κ.symm x)).1).symm))
    exact hsjet.fderiv
  refine ⟨r,T,hr,hbt,hKc,fun m hm ↦ (hKL hm).2,hT,hsm,hends,?_,haway,hzeroall,?_,?_,?_⟩
  · intro t m
    change F (t,m) ∈ W m
    by_cases hm : m ∈ L
    · rw [hFon t m hm]
      exact ((hc m hm.2.1).1 _).1
    · rw [haway m (fun hk ↦ hm (hKL hk)) t]
      exact hSW m
  · intro t
    constructor
    · calc
        F (t,p) = J p (H (t,z)) := hFon t p ⟨hpκ,hpU,hpV⟩
        _ = 0 := by rw [(hcenter t).1,map_zero]
    · rw [hDS]
      exact hjet t
  · intro y hyneq hy
    have hyK : y ∉ K := by
      rintro ⟨x,hx,rfl⟩
      have hzero : (q ∘ κ.symm) x = 0 := by
        change Q (κ.symm x) (S (κ.symm x)) = 0
        rw [hy,map_zero]
      have hxz := (hiso 0 ⟨le_rfl,zero_le_one⟩ x hx).mp ((hstart x).trans hzero)
      exact hyneq ((congrArg κ.symm hxz).trans hback)
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hyK] with m hm
    exact haway m hm
  · intro x hx
    have hxr := Metric.closedBall_subset_closedBall (half_le_self hr.le) hx
    have hxO := hbO hxr
    rw [hTon _ (hsO x hxO),κ.right_inv hxO.1,hend x hx]
    exact ((hc _ hxO.2.1).1 _).2

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Filter Set
open scoped ContDiff Topology

/-- On each sufficiently small sphere around a transverse zero, the normalized
map is homotopic to the normalized derivative on the unit sphere. -/
theorem exists_small_sphere_normalized_map_homotopic_linearization
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (q : X → Y) {O : Set X} (hO : IsOpen O) (z : X) (hz : z ∈ O)
    (hq : ContDiffOn ℝ ∞ q O) (hzero : q z = 0) (B : X ≃L[ℝ] Y)
    (hB : HasFDerivAt q B.toContinuousLinearMap z) {V : Set X} (hV : V ∈ 𝓝 z) :
    let SX := Metric.sphere (0:X) 1
    let SY := Metric.sphere (0:Y) 1
    ∃ (R : ℝ) (g : C(SX,SY)), 0 < R ∧ Metric.closedBall z R ⊆ O ∩ V ∧
      (∀ u : SX, (g u : Y) = NormedSpace.normalize (B (u : X))) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ R → ∃ f : C(SX,SY),
        (∀ u : SX, (f u : Y) = NormedSpace.normalize (q (z + ρ • (u : X)))) ∧ f.Homotopic g := by
  intro SX SY
  let punct := {y : Y // y ≠ 0}
  let normMap : C(punct,SY) :=
    { toFun := fun a ↦ ⟨NormedSpace.normalize (a : Y),
        Metric.mem_sphere.mpr ((dist_zero_right _).trans (NormedSpace.norm_normalize a.property))⟩
      continuous_toFun := by
        have ha : Continuous (fun a : punct ↦ (a : Y)) := continuous_subtype_val
        apply Continuous.subtype_mk
        exact (ha.norm.inv₀ (fun a ↦ norm_ne_zero_iff.mpr a.property)).smul ha }
  have hBcont : Continuous (fun u : SX ↦ B (u : X)) := B.continuous.comp continuous_subtype_val
  have hBn (u : SX) : B (u : X) ≠ 0 := fun he ↦
    Metric.ne_of_mem_sphere u.property one_ne_zero (B.injective (he.trans B.map_zero.symm))
  let bmap : C(SX,punct) := ⟨fun u ↦ ⟨B (u : X),hBn u⟩,hBcont.subtype_mk hBn⟩
  let g := normMap.comp bmap
  obtain ⟨r,χ,hr,_,_,hball,hH,hstart,hend,_,_,hiso,_⟩ :=
    exists_local_transverse_zero_linearization_homotopy q hO z hz hq hzero B hB hV
  let H := fun a : ℝ × X ↦ q a.2 + (a.1 * χ a.2) • (B (a.2-z) - q a.2)
  change ∀ x : X, H (0,x) = q x at hstart
  change ∀ x ∈ Metric.closedBall z (r/2), H (1,x) = B (x-z) at hend
  have hsmall : Metric.closedBall z (r/2) ⊆ Metric.closedBall z r :=
    Metric.closedBall_subset_closedBall (half_le_self hr.le)
  refine ⟨r/2,g,half_pos hr,hsmall.trans hball,fun _ ↦ rfl,?_⟩
  intro ρ hρ hρr
  let w := fun u : SX ↦ z + ρ • (u : X)
  have hw : Continuous w := continuous_const.add (continuous_subtype_val.const_smul ρ)
  have hdist (u : SX) : dist (w u) z = ρ := by
    have hu : ‖(u : X)‖ = 1 := (dist_zero_right _).symm.trans (Metric.mem_sphere.mp u.property)
    change dist (z + ρ • (u : X)) z = ρ
    rw [dist_eq_norm,show z + ρ • (u : X) - z = ρ • (u : X) by abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hu,mul_one]
  have hwr (u : SX) : w u ∈ Metric.closedBall z (r/2) :=
    Metric.mem_closedBall.mpr ((hdist u).trans_le hρr)
  have hne (u : SX) : w u ≠ z := by
    intro he
    have hd := hdist u
    rw [he,dist_self] at hd
    exact hρ.ne' hd.symm
  let d := fun a : unitInterval × SX ↦ ((a.1 : ℝ),w a.2)
  have hd : Continuous d :=
    (continuous_subtype_val.comp continuous_fst).prodMk (hw.comp continuous_snd)
  let v := H ∘ d
  have hv : Continuous v := hH.continuousOn.comp_continuous hd
    (fun a ↦ ⟨Set.mem_univ _,(hball (hsmall (hwr a.2))).1⟩)
  have hvn (a : unitInterval × SX) : v a ≠ 0 := fun he ↦
    hne a.2 ((hiso (a.1 : ℝ) a.1.property (w a.2) (hsmall (hwr a.2))).mp he)
  let vmap : C(unitInterval × SX,punct) := ⟨fun a ↦ ⟨v a,hvn a⟩,hv.subtype_mk hvn⟩
  let K := normMap.comp vmap
  let f : C(SX,SY) := ⟨fun u ↦ K (0,u),K.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f,?_,⟨?_⟩⟩
  · intro u
    change NormedSpace.normalize (H (0,w u)) = NormedSpace.normalize (q (w u))
    rw [hstart (w u)]
  · refine { toContinuousMap := K, map_zero_left := fun _ ↦ rfl, map_one_left := ?_ }
    intro u
    apply Subtype.ext
    change NormedSpace.normalize (H (1,w u)) = NormedSpace.normalize (B (u : X))
    rw [hend (w u) (hwr u),show w u - z = ρ • (u : X) by dsimp only [w]; abel,
      map_smul,NormedSpace.normalize_smul_of_pos hρ]

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

/-- Every real special linear matrix is joined to the identity by a path in the
special linear group, including when the index type has at most one element. -/
theorem joined_one_real_specialLinearGroup
    {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix.SpecialLinearGroup K ℝ) : Joined 1 A := by
  classical
  rcases subsingleton_or_nontrivial K with hK | hK
  · letI := hK
    simpa only [Subsingleton.elim A (1 : Matrix.SpecialLinearGroup K ℝ)] using
      Joined.refl (1 : Matrix.SpecialLinearGroup K ℝ)
  letI := hK
  have htrans (i j : K) (hij : i ≠ j) (a : ℝ) :
      Joined (1 : Matrix.SpecialLinearGroup K ℝ) (Matrix.SpecialLinearGroup.transvection hij a) := by
    refine ⟨{ toFun := fun t ↦ Matrix.SpecialLinearGroup.transvection hij ((t : ℝ) * a)
              continuous_toFun := ?_
              source' := ?_
              target' := ?_ }⟩
    · have hline : Continuous (fun t : unitInterval ↦
          (1 : Matrix K K ℝ) + (t : ℝ) • Matrix.single i j a) :=
        continuous_const.add (continuous_subtype_val.smul continuous_const)
      have hmat : Continuous (fun t : unitInterval ↦ Matrix.transvection i j ((t : ℝ) * a)) := by
        simpa only [Matrix.transvection, Matrix.smul_single, smul_eq_mul] using hline
      exact hmat.subtype_mk (fun t ↦ Matrix.det_transvection_of_ne i j hij ((t : ℝ) * a))
    · change Matrix.SpecialLinearGroup.transvection hij ((0 : ℝ) * a) = 1
      rw [zero_mul, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    · change Matrix.SpecialLinearGroup.transvection hij ((1 : ℝ) * a) = _
      rw [one_mul]
  have hmul (L R : Matrix.SpecialLinearGroup K ℝ) (hL : Joined 1 L) (hR : Joined 1 R) :
      Joined 1 (L * R) := by
    simpa only [one_mul] using hL.mul hR
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction' (fun M ↦ Joined 1 M) A
    ?_ htrans hmul
  intro i j hij a ha
  let mat : Matrix K K ℝ := 1 * Matrix.transvection i j (a - 1) * Matrix.transvection j i 1 *
    Matrix.transvection i j (a⁻¹ - 1) * Matrix.transvection j i (-a)
  have hcol (x y : K) : mat x y = (1 : Matrix K K ℝ) x y *
      (if y = i then a else if y = j then a⁻¹ else 1) := by
    by_cases hyi : y = i
    · subst y
      rw [if_pos rfl]
      simp only [mat, Matrix.mul_transvection_apply_same,
        Matrix.mul_transvection_apply_of_ne i j x i hij,
        Matrix.mul_transvection_apply_of_ne j i x j hij.symm] <;> field_simp [ha] <;> ring
    · by_cases hyj : y = j
      · subst y
        rw [if_neg (Ne.symm hij), if_pos rfl]
        simp only [mat, Matrix.mul_transvection_apply_same,
          Matrix.mul_transvection_apply_of_ne i j x i hij,
          Matrix.mul_transvection_apply_of_ne j i x j hij.symm] <;> field_simp [ha] <;> ring
      · rw [if_neg hyi, if_neg hyj, mul_one]
        simp only [mat, Matrix.mul_transvection_apply_of_ne i j x y hyj,
          Matrix.mul_transvection_apply_of_ne j i x y hyi]
  have hmat : Matrix.diagonal (fun k : K ↦ if k = i then a else if k = j then a⁻¹ else 1) = mat := by
    apply Matrix.ext
    intro x y
    rw [hcol]
    by_cases hxy : x = y
    · subst y
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hxy, Ne.symm hxy]
  have hdiag : Matrix.SpecialLinearGroup.diag2n hij a ha =
      Matrix.SpecialLinearGroup.transvection hij (a - 1) * Matrix.SpecialLinearGroup.transvection hij.symm 1 *
        Matrix.SpecialLinearGroup.transvection hij (a⁻¹ - 1) * Matrix.SpecialLinearGroup.transvection hij.symm (-a) := by
    apply Subtype.ext
    change Matrix.diagonal _ = Matrix.transvection i j (a - 1) * Matrix.transvection j i 1 *
      Matrix.transvection i j (a⁻¹ - 1) * Matrix.transvection j i (-a)
    simpa only [mat, one_mul] using hmat
  rw [hdiag]
  exact hmul _ _ (hmul _ _ (hmul _ _ (htrans i j hij _) (htrans j i hij.symm _))
    (htrans i j hij _)) (htrans j i hij.symm _)

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

/-- Every real invertible matrix of positive determinant is joined to the
identity through invertible matrices of positive determinant. -/
theorem joined_one_real_generalLinearGroup_pos
    {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix.GLPos K ℝ) : Joined 1 A := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · letI := hK
    have hA : A = 1 := by
      apply Subtype.ext
      apply Units.ext
      exact Matrix.ext (fun i _ ↦ (IsEmpty.false i).elim)
    simpa only [hA] using Joined.refl (1 : Matrix.GLPos K ℝ)
  obtain ⟨i⟩ := hK
  let d : ℝ := Matrix.GeneralLinearGroup.det A.val
  have hd : 0 < d := (Matrix.mem_glpos A.val).mp A.property
  let s := fun t : unitInterval ↦ (1 - (t : ℝ)) + (t : ℝ) * d
  have hs : Continuous s :=
    (continuous_const.sub continuous_subtype_val).add (continuous_subtype_val.mul continuous_const)
  have hpos (t : unitInterval) : 0 < s t := by
    by_cases ht : (t : ℝ) = 0
    · simp [s, ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
        (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) hd)
  let mat := fun v : ℝ ↦ Matrix.diagonal (fun j : K ↦ if j = i then v else 1)
  have hprod (v w : ℝ) (hvw : v * w = 1) : mat v * mat w = 1 := by
    change Matrix.diagonal _ * Matrix.diagonal _ = (1 : Matrix K K ℝ)
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext j
    by_cases hji : j = i <;> simp [hji, hvw]
  have hdet (v : ℝ) : (mat v).det = v := by simp [mat, Matrix.det_diagonal]
  let u (t : unitInterval) : Matrix.GeneralLinearGroup K ℝ :=
    ⟨mat (s t), mat ((s t)⁻¹), hprod _ _ (mul_inv_cancel₀ (hpos t).ne'),
      hprod _ _ (inv_mul_cancel₀ (hpos t).ne')⟩
  have hdu (t : unitInterval) : (Matrix.GeneralLinearGroup.det (u t) : ℝ) = s t := hdet _
  let pathPt (t : unitInterval) : Matrix.GLPos K ℝ :=
    ⟨u t, (Matrix.mem_glpos _).mpr (lt_of_lt_of_eq (hpos t) (hdu t).symm)⟩
  have hmatCont (f : unitInterval → ℝ) (hf : Continuous f) :
      Continuous (fun t ↦ mat (f t)) := by
    have hvec : Continuous (fun (t : unitInterval) (j : K) ↦ if j = i then f t else 1) :=
      continuous_pi (fun j ↦ hf.if_const (j = i) continuous_const)
    exact hvec.matrix_diagonal
  have hu : Continuous u := Units.continuous_iff.mpr
    ⟨hmatCont s hs, hmatCont _ (hs.inv₀ (fun t ↦ (hpos t).ne'))⟩
  have hp : Joined (1 : Matrix.GLPos K ℝ) (pathPt 1) := by
    refine ⟨{ toFun := pathPt
              continuous_toFun := hu.subtype_mk (fun t ↦ (pathPt t).property)
              source' := ?_
              target' := rfl }⟩
    apply Subtype.ext
    apply Units.ext
    change mat (s 0) = 1
    simp [mat, s]
  have hend : Matrix.GeneralLinearGroup.det (pathPt 1).val =
      Matrix.GeneralLinearGroup.det A.val := by
    apply Units.ext
    exact (hdu 1).trans (by simp [s, d])
  let g := A * (pathPt 1)⁻¹
  have hg : Matrix.GeneralLinearGroup.det g.val = 1 := by
    change Matrix.GeneralLinearGroup.det (A.val * (pathPt 1).val⁻¹) = 1
    rw [map_mul, map_inv, hend, mul_inv_cancel]
  let k : (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup K ℝ →* ℝˣ).ker := ⟨g.val, hg⟩
  let L := (Matrix.SpecialLinearGroup.toGLKerEquiv (n := K) (R := ℝ)).symm k
  have hL : Matrix.SpecialLinearGroup.toGLPos L = g := by
    apply Subtype.ext
    exact congrArg (fun w : (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup K ℝ →* ℝˣ).ker ↦ w.val)
      (Matrix.SpecialLinearGroup.toGLKerEquiv.apply_symm_apply k)
  have hinc : Continuous (Matrix.SpecialLinearGroup.toGLPos :
      Matrix.SpecialLinearGroup K ℝ → Matrix.GLPos K ℝ) :=
    (Matrix.SpecialLinearGroup.continuous_toGL (n := K) (R := ℝ)).subtype_mk
      (fun L ↦ (Matrix.SpecialLinearGroup.toGLPos L).property)
  have hpath : Joined 1 g := by
    simpa only [map_one, hL] using (joined_one_real_specialLinearGroup L).map hinc
  simpa only [one_mul, g, mul_assoc, inv_mul_cancel, mul_one] using hpath.mul hp

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open scoped Topology

/-- Linear isomorphisms with positive relative determinant induce homotopic
normalized maps between the unit spheres of their domain and codomain. -/
theorem exists_normalized_linear_equiv_sphere_homotopy
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B₀ B₁ : X ≃L[ℝ] Y)
    (hdet : 0 < LinearMap.det (B₁.trans B₀.symm).toLinearEquiv.toLinearMap) :
    let SX := Metric.sphere (0 : X) 1
    let SY := Metric.sphere (0 : Y) 1
    ∃ f g : C(SX,SY),
      (∀ u : SX, (f u : Y) = NormedSpace.normalize (B₀ (u : X))) ∧
      (∀ u : SX, (g u : Y) = NormedSpace.normalize (B₁ (u : X))) ∧ f.Homotopic g := by
  classical
  intro SX SY
  let K := Fin (Module.finrank ℝ X)
  let b : Module.Basis K ℝ X := Module.finBasis ℝ X
  let e : X ≃L[ℝ] (K → ℝ) := b.equivFun.toContinuousLinearEquiv
  let L := (B₁.trans B₀.symm).toLinearEquiv.toLinearMap
  let M := LinearMap.toMatrix b b L
  have hM : 0 < M.det := by simpa only [M, LinearMap.det_toMatrix] using hdet
  let U := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM.ne'
  let P : Matrix.GLPos K ℝ := ⟨U, (Matrix.mem_glpos U).mpr hM⟩
  obtain ⟨γ⟩ := joined_one_real_generalLinearGroup_pos P
  let matAt (t : unitInterval) : Matrix K K ℝ := (γ t).val.val
  have hmat : Continuous matAt :=
    Units.continuous_val.comp (continuous_subtype_val.comp γ.continuous)
  let v := fun a : unitInterval × SX ↦ B₀ (e.symm ((matAt a.1).mulVec (e (a.2 : X))))
  have hv : Continuous v :=
    B₀.continuous.comp (e.symm.continuous.comp ((hmat.comp continuous_fst).matrix_mulVec
      (e.continuous.comp (continuous_subtype_val.comp continuous_snd))))
  have hvn (a : unitInterval × SX) : v a ≠ 0 := by
    intro hz
    have hzero : e (a.2 : X) = 0 := by
      apply Matrix.mulVec_injective_of_isUnit (γ a.1).val.isUnit
      rw [Matrix.mulVec_zero]
      apply e.symm.injective
      rw [map_zero]
      exact B₀.injective (hz.trans B₀.map_zero.symm)
    exact Metric.ne_of_mem_sphere a.2.property one_ne_zero
      (e.injective (hzero.trans e.map_zero.symm))
  have hstart (u : SX) : v (0,u) = B₀ (u : X) := by
    change B₀ (e.symm ((γ 0).val.val.mulVec (e (u : X)))) = _
    rw [γ.source]
    change B₀ (e.symm ((1 : Matrix K K ℝ).mulVec (e (u : X)))) = _
    rw [Matrix.one_mulVec, e.symm_apply_apply]
  have hend (u : SX) : v (1,u) = B₁ (u : X) := by
    have hcoords : M.mulVec (e (u : X)) = e (L (u : X)) := by
      change (LinearMap.toMatrix b b L).mulVec (b.equivFun (u : X)) = b.equivFun (L (u : X))
      simpa only [Module.Basis.equivFun_apply] using (LinearMap.toMatrix_mulVec_repr b b L (u : X))
    change B₀ (e.symm ((γ 1).val.val.mulVec (e (u : X)))) = _
    rw [γ.target]
    change B₀ (e.symm (M.mulVec (e (u : X)))) = _
    rw [hcoords, e.symm_apply_apply]
    exact B₀.apply_symm_apply (B₁ (u : X))
  have hmem (a : unitInterval × SX) : NormedSpace.normalize (v a) ∈ SY :=
    Metric.mem_sphere.mpr ((dist_zero_right _).trans (NormedSpace.norm_normalize (hvn a)))
  let H : C(unitInterval × SX,SY) :=
    ⟨fun a ↦ ⟨NormedSpace.normalize (v a),hmem a⟩,
      ((hv.norm.inv₀ (fun a ↦ norm_ne_zero_iff.mpr (hvn a))).smul hv).subtype_mk hmem⟩
  let face (t : unitInterval) : C(SX,SY) :=
    ⟨fun u ↦ H (t,u), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨face 0,face 1,?_,?_,⟨?_⟩⟩
  · intro u
    exact congrArg NormedSpace.normalize (hstart u)
  · intro u
    exact congrArg NormedSpace.normalize (hend u)
  · exact { toContinuousMap := H, map_zero_left := fun _ ↦ rfl, map_one_left := fun _ ↦ rfl }

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Orthogonal polar normalization sends paths in the real special linear group to paths
in the special orthogonal group and fixes their special orthogonal endpoints. -/
theorem joined_one_real_specialOrthogonalGroup
    {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix.specialOrthogonalGroup K ℝ) : Joined 1 A := by
  classical
  let SL := Matrix.SpecialLinearGroup K ℝ
  let Sym := selfAdjoint.submodule ℝ (Matrix K K ℝ)
  let M (a : SL) : Matrix K K ℝ := a.val
  have hM : Continuous M := continuous_subtype_val
  have hG (a : SL) : ((M a)ᴴ * M a).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit
      (Matrix.SpecialLinearGroup.toGL a).isUnit)
  let gram (a : SL) : Sym := ⟨(M a)ᴴ * M a, (hG a).isHermitian⟩
  have hg : Continuous gram := (hM.matrix_conjTranspose.mul hM).subtype_mk _
  have hroot (a : SL) := GlobalEmbedding.Paper.smooth_positive_matrix_root (gram a) (hG a)
  let P (a : SL) := CFC.sqrt (gram a : Matrix K K ℝ)
  let C (a : SL) := (P a)⁻¹
  have hP (a : SL) : (P a).PosDef := (hroot a).1
  have hPP (a : SL) : P a * P a = (gram a : Matrix K K ℝ) :=
    (pow_two (P a)).symm.trans (hroot a).2.1
  have hC : Continuous C := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hR : ContinuousAt (fun H : Sym ↦ (CFC.sqrt (H : Matrix K K ℝ))⁻¹) (gram a) :=
      (hroot a).2.2.2.2.1.continuousAt
    exact hR.comp hg.continuousAt
  let Q (a : SL) := M a * C a
  have horth (a : SL) : (Q a)ᵀ * Q a = 1 := by
    have hu : IsUnit (P a).det := (Matrix.isUnit_iff_isUnit_det _).mp (hP a).isUnit
    have hCP : C a * P a = 1 := Matrix.nonsing_inv_mul _ hu
    have hPC : P a * C a = 1 := Matrix.mul_nonsing_inv _ hu
    have hcstar : (C a)ᴴ = C a := (hP a).inv.isHermitian.eq
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial (Q a)]
    change (M a * C a)ᴴ * (M a * C a) = 1
    rw [Matrix.conjTranspose_mul, hcstar]
    calc
      C a * (M a)ᴴ * (M a * C a) = C a * (gram a : Matrix K K ℝ) * C a := by
        change _ = C a * ((M a)ᴴ * M a) * C a
        simp only [mul_assoc]
      _ = (C a * P a) * (P a * C a) := by rw [← hPP a]; simp only [mul_assoc]
      _ = 1 := by rw [hCP,hPC,one_mul]
  have hdet (a : SL) : (Q a).det = 1 := by
    have hpos : 0 < (Q a).det := by
      change 0 < (M a * C a).det
      rw [Matrix.det_mul, show (M a).det = 1 from a.property, one_mul]
      exact (hP a).inv.det_pos
    have hs : (Q a).det ^ 2 = 1 := by
      simpa only [pow_two, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
        (congrArg Matrix.det (horth a))
    exact (sq_eq_one_iff.mp hs).resolve_right (by intro he; linarith only [hpos, he])
  let pol (a : SL) : Matrix.specialOrthogonalGroup K ℝ :=
    ⟨Q a, Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' K ℝ).mpr (horth a), hdet a⟩⟩
  have hpol : Continuous pol := (hM.mul hC).subtype_mk _
  have hfix (a : SL) (h : (M a)ᵀ * M a = 1) : (pol a).val = M a := by
    change M a * (CFC.sqrt ((M a)ᴴ * M a))⁻¹ = M a
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, h, CFC.sqrt_one, inv_one, mul_one]
  have hone : pol (1 : SL) = 1 := Subtype.ext (hfix 1 (by
    change (1 : Matrix K K ℝ)ᵀ * 1 = 1
    simp))
  have hA := Matrix.mem_specialOrthogonalGroup_iff.mp A.property
  let liftA : SL := ⟨A.val,hA.2⟩
  have hend : pol liftA = A :=
    Subtype.ext (hfix liftA ((Matrix.mem_orthogonalGroup_iff' K ℝ).mp hA.1))
  simpa only [hone, hend] using (joined_one_real_specialLinearGroup liftA).map hpol

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Filter
open scoped Topology

private theorem continuous_stabilized_residual_replacement_of_linear_coordinates
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    (i : M → PreEu (2*n)) (N S : M → PreStab (2*n))
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (J : M → PreEu n →L[ℝ] PreStab (2*n)) (Q : M → PreStab (2*n) →L[ℝ] PreEu n)
    (q : M → PreEu n) :
    let X := PreEu n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let W := fun m ↦ (normalSpace (I := I) i m).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N m)ᗮ
    Continuous S → (∀ m, S m ∈ W m) → ContinuousOn J U →
    (∀ m ∈ U, ∃ e : X ≃ₗ[ℝ] W m, (∀ h, J m h = (e h : G)) ∧
      ∀ w : W m, Q m (w : G) = e.symm w) →
    ContinuousOn q U → Set.EqOn q (fun m ↦ Q m (S m)) (U \ K) →
    (∀ m ∈ K, q m ≠ 0) → ∃ T : M → G, Continuous T ∧ (∀ m, T m ∈ W m) ∧
      (∀ m ∈ U, T m = J m (q m) ∧ Q m (T m) = q m) ∧ Set.EqOn T S Kᶜ ∧
      (∀ m ∉ K, T =ᶠ[𝓝 m] S) ∧ ∀ m, T m = 0 ↔ S m = 0 ∧ m ∉ K := by
  classical
  intro X G I W hS hSW hJ hIso hq hmatch hnz
  have hc (m : M) (hm : m ∈ U) :
      (∀ v, J m v ∈ W m ∧ Q m (J m v) = v) ∧ J m (Q m (S m)) = S m := by
    obtain ⟨e,heJ,heQ⟩ := hIso m hm
    constructor
    · intro v
      rw [heJ v]
      exact ⟨(e v).property,(heQ (e v)).trans (e.symm_apply_apply v)⟩
    · let w : W m := ⟨S m,hSW m⟩
      change J m (Q m (w : G)) = (w : G)
      rw [heQ w,heJ,e.apply_symm_apply]
  have overlap (m : M) (hu : m ∈ U) (hk : m ∉ K) : J m (q m) = S m := by
    rw [hmatch ⟨hu,hk⟩]
    exact (hc m hu).2
  let pieces (b : Bool) : Set M := if b then Kᶜ else U
  let inside : C(pieces false,G) :=
    ⟨fun m ↦ J m.1 (q m.1), (hJ.clm_apply hq).domRestrict⟩
  let outside : C(pieces true,G) := ⟨fun m ↦ S m.1,hS.comp continuous_subtype_val⟩
  let patch : (b : Bool) → C(pieces b,G) :=
    Bool.rec (motive := fun b ↦ C(pieces b,G)) inside outside
  have agree : ∀ a b (m : M) (ha : m ∈ pieces a) (hb : m ∈ pieces b),
      patch a ⟨m,ha⟩ = patch b ⟨m,hb⟩ := by
    intro a b
    cases a <;> cases b <;> intro m ha hb
    · rfl
    · exact overlap m ha hb
    · exact (overlap m hb ha).symm
    · rfl
  have cover (m : M) : ∃ b, pieces b ∈ 𝓝 m := by
    by_cases hm : m ∈ U
    · exact ⟨false,hU.mem_nhds hm⟩
    · exact ⟨true,hK.isOpen_compl.mem_nhds (show m ∉ K from fun hk ↦ hm (hKU hk))⟩
  let T := ContinuousMap.liftCover pieces patch agree cover
  have hTon (m : M) (hm : m ∈ U) : T m = J m (q m) :=
    ContinuousMap.liftCover_coe (S := pieces) (φ := patch) (hφ := agree) (hS := cover)
      (i := false) ⟨m,hm⟩
  have hToff (m : M) (hm : m ∉ K) : T m = S m :=
    ContinuousMap.liftCover_coe (S := pieces) (φ := patch) (hφ := agree) (hS := cover)
      (i := true) ⟨m,hm⟩
  have hread (m : M) (hm : m ∈ U) : Q m (T m) = q m := by
    rw [hTon m hm]
    exact ((hc m hm).1 (q m)).2
  refine ⟨T,T.continuous,?_,fun m hm ↦ ⟨hTon m hm,hread m hm⟩,?_,?_,?_⟩
  · intro m
    by_cases hm : m ∈ U
    · rw [hTon m hm]
      exact ((hc m hm).1 (q m)).1
    · rw [hToff m (fun hk ↦ hm (hKU hk))]
      exact hSW m
  · intro m hm
    exact hToff m hm
  · intro m hm
    filter_upwards [hK.isOpen_compl.mem_nhds hm] with y hy
    exact hToff y hy
  · intro m
    by_cases hm : m ∈ K
    · have hne : T m ≠ 0 := by
        intro ht
        apply hnz m hm
        rw [← hread m (hKU hm),ht,map_zero]
      exact ⟨fun ht ↦ (hne ht).elim,fun hs ↦ (hs.2 hm).elim⟩
    · rw [hToff m hm]
      exact ⟨fun hs ↦ ⟨hs,hm⟩,fun hs ↦ hs.1⟩

/-- Glue a prescribed residual coordinate field to the original section. The
replacement removes precisely the old zeros in the closed set. -/
theorem exists_continuous_stabilized_residual_section_of_coordinate_replacement
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    (i : M → PreEu (2*n)) (N S : M → PreStab (2*n))
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (J : M → PreEu n →L[ℝ] PreStab (2*n)) (Q : M → PreStab (2*n) →L[ℝ] PreEu n)
    (q : M → PreEu n) :
    let X := PreEu n
    let G := PreStab (2*n)
    let I := 𝓘(ℝ,X)
    let W := fun m ↦ (normalSpace (I := I) i m).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N m)ᗮ
    Continuous S → (∀ m, S m ∈ W m) → ContinuousOn J U →
    (∀ m ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W m, (∀ h, J m h = (e h : G)) ∧
      ∀ w : W m, Q m (w : G) = e.symm w) →
    ContinuousOn q U → Set.EqOn q (fun m ↦ Q m (S m)) (U \ K) →
    (∀ m ∈ K, q m ≠ 0) → ∃ T : M → G, Continuous T ∧ (∀ m, T m ∈ W m) ∧
      (∀ m ∈ U, T m = J m (q m) ∧ Q m (T m) = q m) ∧ Set.EqOn T S Kᶜ ∧
      (∀ m ∉ K, T =ᶠ[𝓝 m] S) ∧ ∀ m, T m = 0 ↔ S m = 0 ∧ m ∉ K := by
  intro X G I W hS hSW hJ hIso hq hmatch hnz
  refine continuous_stabilized_residual_replacement_of_linear_coordinates i N S
    hU hK hKU J Q q hS hSW hJ ?_ hq hmatch hnz
  intro m hm
  obtain ⟨e,heJ,heQ⟩ := hIso m hm
  exact ⟨e.toLinearEquiv,heJ,heQ⟩

end CriticalEmbedding.Stress
end

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper Set Filter
open scoped ContDiff Topology

/-- Smooth a residual coordinate replacement in a linear trivialization while
preserving the original section near the remaining zeros and outside the patch. -/
theorem exists_smooth_stabilized_residual_section_of_linear_coordinate_replacement
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M] [SigmaCompactSpace M] [T2Space M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i m))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ m, ‖N m‖ = 1)
    (horiz : ∀ m, (N m).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i m)
    (S : M → PreStab (2*n)) (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (J : M → PreEu n →L[ℝ] PreStab (2*n)) (Q : M → PreStab (2*n) →L[ℝ] PreEu n)
    (q : M → PreEu n) :
    let X := PreEu n
    let G := PreStab (2*n)
    let W := fun m ↦ (normalSpace (I := 𝓘(ℝ,X)) i m).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N m)ᗮ
    (∀ m, S m ∈ W m) → ContinuousOn J U →
    (∀ m ∈ U, ∃ e : X ≃ₗ[ℝ] W m, (∀ h, J m h = (e h : G)) ∧
      ∀ w : W m, Q m (w : G) = e.symm w) →
    ContinuousOn q U → Set.EqOn q (fun m ↦ Q m (S m)) (U \ K) →
    (∀ m ∈ K, q m ≠ 0) → ∃ g : M → G,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G) ∞ g ∧ (∀ m, g m ∈ W m) ∧
      (∀ m, g m = 0 ↔ S m = 0 ∧ m ∉ K) ∧
      (∀ m ∉ U, g =ᶠ[𝓝 m] S) ∧ ∀ m, g m = 0 → g =ᶠ[𝓝 m] S := by
  classical
  intro X G W hSW hJ hIso hq hmatch hnz
  obtain ⟨T,hT,hTW,_,hOff,_,hzero⟩ :=
    continuous_stabilized_residual_replacement_of_linear_coordinates i N S
      hU hK hKU J Q q hS.continuous hSW hJ hIso hq hmatch hnz
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace X M
  let A : Set M := Uᶜ ∪ {m | T m = 0}
  have hAc : IsClosed A := hU.isClosed_compl.union (isClosed_eq hT continuous_const)
  have hAK : A ⊆ Kᶜ := by
    intro m hm
    rcases hm with hm | hm
    · exact fun hk ↦ hm (hKU hk)
    · exact ((hzero m).mp hm).2
  obtain ⟨P,hPA,hPc,hPK⟩ := exists_mem_nhdsSet_isClosed_subset
    (hK.isOpen_compl.mem_nhdsSet.mpr hAK) hAc
  have hAI : A ⊆ interior P := subset_interior_iff_mem_nhdsSet.mpr hPA
  have hprotect : {m | T m = 0} ⊆ interior P := fun _ hm ↦ hAI (Or.inr hm)
  have hTS : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,G) ∞ T Kᶜ :=
    hS.contMDiffOn.congr (fun _ hm ↦ hOff hm)
  obtain ⟨g,hg,hEq,hgW,hgz,_,_⟩ :=
    exists_smooth_stabilized_residual_section_preserving_zero_germs i hi hinj N hN hunit horiz
      T hT hPc (hK.isOpen_compl.mem_nhdsSet.mpr hPK) hprotect hTS hTW
  have hgerm (m : M) (hm : m ∈ A) : g =ᶠ[𝓝 m] S := by
    filter_upwards [isOpen_interior.mem_nhds (hAI hm)] with y hy
    have hp : y ∈ P := interior_subset hy
    exact (hEq hp).trans (hOff (hPK hp))
  exact ⟨g,hg,hgW,fun m ↦ (hgz m).trans (hzero m),
    fun m hm ↦ hgerm m (Or.inl hm),fun m hm ↦ hgerm m (Or.inr ((hgz m).mp hm))⟩

/-- Smooth a prescribed residual coordinate replacement, keeping the original
section near every remaining zero and every point outside the patch. -/
theorem exists_smooth_stabilized_residual_section_of_coordinate_replacement
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (PreEu n) M]
    [IsManifold 𝓘(ℝ,PreEu n) ∞ M] [SigmaCompactSpace M] [T2Space M]
    (i : M → PreEu (2*n)) (hi : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) ∞ i)
    (hinj : ∀ m, Function.Injective (mfderiv 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreEu (2*n)) i m))
    (N : M → PreStab (2*n)) (hN : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ N)
    (hunit : ∀ m, ‖N m‖ = 1)
    (horiz : ∀ m, (N m).fst ∈ normalSpace (I := 𝓘(ℝ,PreEu n)) i m)
    (S : M → PreStab (2*n)) (hS : ContMDiff 𝓘(ℝ,PreEu n) 𝓘(ℝ,PreStab (2*n)) ∞ S)
    {U K : Set M} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (J : M → PreEu n →L[ℝ] PreStab (2*n)) (Q : M → PreStab (2*n) →L[ℝ] PreEu n)
    (q : M → PreEu n) :
    let X := PreEu n
    let G := PreStab (2*n)
    let W := fun m ↦ (normalSpace (I := 𝓘(ℝ,X)) i m).comap
      (WithLp.fstL 2 ℝ (PreEu (2*n)) ℝ).toLinearMap ⊓ (ℝ ∙ N m)ᗮ
    (∀ m, S m ∈ W m) → ContinuousOn J U →
    (∀ m ∈ U, ∃ e : X ≃ₗᵢ[ℝ] W m, (∀ h, J m h = (e h : G)) ∧
      ∀ w : W m, Q m (w : G) = e.symm w) →
    ContinuousOn q U → Set.EqOn q (fun m ↦ Q m (S m)) (U \ K) →
    (∀ m ∈ K, q m ≠ 0) → ∃ g : M → G,
      ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G) ∞ g ∧ (∀ m, g m ∈ W m) ∧
      (∀ m, g m = 0 ↔ S m = 0 ∧ m ∉ K) ∧
      (∀ m ∉ U, g =ᶠ[𝓝 m] S) ∧ ∀ m, g m = 0 → g =ᶠ[𝓝 m] S := by
  intro X G W hSW hJ hIso hq hmatch hnz
  refine exists_smooth_stabilized_residual_section_of_linear_coordinate_replacement i hi hinj N hN hunit horiz S hS
    hU hK hKU J Q q hSW hJ ?_ hq hmatch hnz
  intro m hm
  obtain ⟨e,heJ,heQ⟩ := hIso m hm
  exact ⟨e.toLinearEquiv,heJ,heQ⟩

end CriticalEmbedding.Stress
end
