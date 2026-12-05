import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Embedding a complex vector bundle as a summand of a finite trivial bundle

The weights are square roots of an actual subordinate partition of unity.
Ordinary linear bundle charts suffice because the same weight occurs in the
embedding and its left inverse. The composite on each fiber is the identity.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Bundle Set Filter
open scoped Topology Bundle

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    {ι : Type*} [Fintype ι] (center : ι → B) (ρ : PartitionOfUnity ι B univ)

private abbrev chart (i : ι) := trivializationAt F E (center i)

private def weight (i : ι) (b : B) : ℂ := (Real.sqrt (ρ i b) : ℂ)

omit [Fintype ι] in
private theorem weight_continuous (i : ι) : Continuous (weight ρ i) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (ρ i).continuous)

/-- Weighted local coordinates from the actual bundle fiber into a fixed finite product. -/
def bundleEmbedding (b : B) : E b →ₗ[ℂ] (ι → F) :=
  LinearMap.pi fun i => weight ρ i b • ((chart (E := E) (F := F) center i).continuousLinearMapAt ℂ b).toLinearMap

/-- Reconstruction from the finite product using the inverse local charts. -/
def bundleRetraction (b : B) : (ι → F) →ₗ[ℂ] E b :=
  ∑ i, ((chart (E := E) (F := F) center i).symmL ℂ b).toLinearMap.comp
    (weight ρ i b • LinearMap.proj i)

theorem bundleRetraction_embedding
    (hρ : ρ.IsSubordinate (fun i => (chart (E := E) (F := F) center i).baseSet)) (b : B) :
    (bundleRetraction (E := E) (F := F) center ρ b).comp (bundleEmbedding (E := E) (F := F) center ρ b) = LinearMap.id := by
  ext v
  change (bundleRetraction (E := E) (F := F) center ρ b) ((bundleEmbedding (E := E) (F := F) center ρ b) v) = v
  rw [bundleRetraction, LinearMap.sum_apply]
  have hterm (i : ι) :
      (((chart (E := E) (F := F) center i).symmL ℂ b).toLinearMap.comp
        (weight ρ i b • LinearMap.proj i)) ((bundleEmbedding (E := E) (F := F) center ρ b) v) = (ρ i b : ℂ) • v := by
    change (chart (E := E) (F := F) center i).symmL ℂ b (weight ρ i b •
      (weight ρ i b • (chart (E := E) (F := F) center i).continuousLinearMapAt ℂ b v)) = _
    by_cases hb : b ∈ (chart (E := E) (F := F) center i).baseSet
    · rw [map_smul, map_smul, Bundle.Trivialization.symmL_continuousLinearMapAt _ hb, smul_smul]
      congr 1
      rw [weight, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (ρ.nonneg i b)]
    · have hz : ρ i b = 0 := image_eq_zero_of_notMem_tsupport (fun hc => hb (hρ i hc))
      simp [weight, hz]
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ b)]
  simp

omit [Fintype ι] in
private theorem continuous_bundleEmbedding_coord
    (hρ : ρ.IsSubordinate (fun i => (chart (E := E) (F := F) center i).baseSet)) (i : ι) :
    Continuous (fun z : TotalSpace F E => (bundleEmbedding (E := E) (F := F) center ρ z.proj z.2) i) := by
  let e := chart (E := E) (F := F) center i
  have hb : Continuous (fun z : TotalSpace F E => z.proj) := FiberBundle.continuous_proj F E
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hs : z.proj ∈ tsupport (ρ i)
  · have hu : z.proj ∈ e.baseSet := hρ i hs
    have he : ContinuousAt (fun y : TotalSpace F E => (e y).2) z :=
      (e.continuousAt (e.mem_source.mpr hu)).snd
    apply ((weight_continuous ρ i).continuousAt.comp hb.continuousAt |>.smul he).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt (e.open_baseSet.mem_nhds hu)] with y hy
    symm
    change weight ρ i y.proj • (e y).2 = weight ρ i y.proj • e.continuousLinearMapAt ℂ y.proj y.2
    rw [e.continuousLinearMapAt_apply_of_mem ℂ hy]
  · apply (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq
    filter_upwards [hb.continuousAt ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hs)] with y hy
    symm
    change (0 : F) = weight ρ i y.proj • e.continuousLinearMapAt ℂ y.proj y.2
    simp [weight, image_eq_zero_of_notMem_tsupport hy]

omit [Fintype ι] in
theorem continuous_bundleEmbedding
    (hρ : ρ.IsSubordinate (fun i => (chart (E := E) (F := F) center i).baseSet)) :
    Continuous (fun z : TotalSpace F E => (z.proj, bundleEmbedding (E := E) (F := F) center ρ z.proj z.2)) :=
  (FiberBundle.continuous_proj F E).prodMk (continuous_pi (continuous_bundleEmbedding_coord center ρ hρ))


omit [Fintype ι] in
private theorem continuous_bundleRetraction_coord
    (hρ : ρ.IsSubordinate (fun i => (chart (E := E) (F := F) center i).baseSet)) (i : ι) :
    Continuous (fun z : B × (ι → F) => TotalSpace.mk' F z.1
      ((chart (E := E) (F := F) center i).symmL ℂ z.1 (weight ρ i z.1 • z.2 i))) := by
  let e := chart (E := E) (F := F) center i
  have hw : Continuous (fun z : B × (ι → F) => weight ρ i z.1 • z.2 i) :=
    ((weight_continuous ρ i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hs : z.1 ∈ tsupport (ρ i)
  · have hu : z.1 ∈ e.baseSet := hρ i hs
    have hc := (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hu)).comp
      ((continuous_fst.prodMk hw).continuousAt (x := z))
    apply hc.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (e.open_baseSet.mem_nhds hu)] with y hy
    symm
    change e.toOpenPartialHomeomorph.symm (y.1, weight ρ i y.1 • y.2 i) =
      TotalSpace.mk y.1 (e.symmL ℂ y.1 (weight ρ i y.1 • y.2 i))
    rw [e.symmL_apply hy, e.mk_symm hy]
  · have hz : Continuous (fun y : B × (ι → F) => Bundle.zeroSection F E y.1) :=
      (Bundle.Trivialization.continuous_zeroSection ℂ).comp continuous_fst
    apply hz.continuousAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hs)] with y hy
    symm
    change TotalSpace.mk' F y.1 0 = TotalSpace.mk' F y.1 (e.symmL ℂ y.1 (weight ρ i y.1 • y.2 i))
    simp [weight, image_eq_zero_of_notMem_tsupport hy]

theorem continuous_bundleRetraction
    (hρ : ρ.IsSubordinate (fun i => (chart (E := E) (F := F) center i).baseSet)) :
    Continuous (fun z : B × (ι → F) => TotalSpace.mk' F z.1 (bundleRetraction (E := E) (F := F) center ρ z.1 z.2)) := by
  let u (i : ι) (z : B × (ι → F)) :=
    (chart (E := E) (F := F) center i).symmL ℂ z.1 (weight ρ i z.1 • z.2 i)
  have hu (i : ι) : Continuous (fun z : B × (ι → F) => TotalSpace.mk' F z.1 (u i z)) :=
    continuous_bundleRetraction_coord center ρ hρ i
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let e := trivializationAt F E z.1
  have he (i : ι) : ContinuousAt (fun y : B × (ι → F) => (e (TotalSpace.mk' F y.1 (u i y))).2) z :=
    (FiberBundle.continuousAt_totalSpace F _).mp (hu i).continuousAt |>.2
  have hs : ContinuousAt (fun y : B × (ι → F) =>
      ∑ i, (e (TotalSpace.mk' F y.1 (u i y))).2) z :=
    tendsto_finsetSum Finset.univ fun i _ => he i
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E z.1))] with y hy
  symm
  change ∑ i, (e (TotalSpace.mk' F y.1 (u i y))).2 =
    (e (TotalSpace.mk' F y.1 (bundleRetraction (E := E) (F := F) center ρ y.1 y.2))).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℂ hy, bundleRetraction, LinearMap.sum_apply,
    map_sum]
  rfl

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.bundleRetraction_embedding
#print axioms CriticalEmbedding.SignedPencils.P02.continuous_bundleEmbedding

#print axioms CriticalEmbedding.SignedPencils.P02.continuous_bundleRetraction
