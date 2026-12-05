import CriticalEmbedding.NewBatch05.PositivePairingSelection
import CriticalEmbedding.Stress.BundleSupportedVariations
import CriticalEmbedding.Foundations.Phase1.StressMetric
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Smoothing a continuous fiberwise injection

The selection takes place in the actual Hom bundle. The convex constraints
pair the selected map with the prescribed continuous map on each nonzero
source vector. Source charts and compactness of their model unit sphere
give smooth local candidates satisfying all these constraints at once.
Equal fiber dimensions upgrade the selected map to an equivalence. The
inverse uses the existing Foundations theorem, without a new inverse proof.

This gives a qualitative smooth equivalence. It does not claim a prescribed
operator-norm approximation tolerance or preservation of isometry.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

variable {G H B F K : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [T2Space B] [CompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U W : B → Type*}
  [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace F U)] [FiberBundle F U] [VectorBundle ℝ F U]
  [TopologicalSpace (TotalSpace K W)] [FiberBundle K W] [VectorBundle ℝ K W]
  [ContMDiffVectorBundle ∞ F U I] [ContMDiffVectorBundle ∞ K W I]
  [IsContinuousRiemannianBundle K W]

/-- From an actual continuous, fiberwise injective map, construct one smooth
Hom section that remains injective in every fiber and has positive pairing
with the original map on every nonzero vector. -/
theorem exists_smooth_positive_bundle_monomorphism
    (A : (x : B) → U x →L[ℝ] W x)
    (hA : Continuous (fun z : TotalSpace F U =>
      TotalSpace.mk' K z.proj (A z.proj z.snd)))
    (hinj : ∀ x, Function.Injective (A x)) :
    ∃ T : (x : B) → U x →L[ℝ] W x,
      ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (T x)) ∧
      (∀ x, T x ∈ positivePairingSet (A x)) ∧
      ∀ x, Function.Injective (T x) := by
  obtain ⟨n, _, s, hs, _, hspan⟩ := Stress.exists_finite_supported_spanning_sections
    (I := I) (F := F →L[ℝ] K) (V := fun x => U x →L[ℝ] W x)
    (fun _ => univ) (fun _ => Filter.univ_mem)
  have hloc : ∀ x₀ : B, ∃ V ∈ 𝓝 x₀, ∃ L : (x : B) → U x →L[ℝ] W x,
      ContMDiffOn I (I.prod 𝓘(ℝ,F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (L x)) V ∧
      ∀ x ∈ V, L x ∈ positivePairingSet (A x) := by
    intro x₀
    obtain ⟨c, hc⟩ :=
      (span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ (fun i => s i x₀)).mp
        (hspan x₀) (A x₀)
    let L (x : B) : U x →L[ℝ] W x := ∑ i, c i • s i x
    have hL : ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (L x)) :=
      ContMDiff.sum_section fun i _ => contMDiff_const.smul_section (hs i)
    have hL₀ : L x₀ = A x₀ := by
      simpa only [Fintype.linearCombination_apply] using hc
    let e := trivializationAt F U x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F U x₀
    let b₀ : e.baseSet := ⟨x₀, hx₀⟩
    let a (b : e.baseSet) : F →L[ℝ] W b.val := (A b.val).comp (e.symmL ℝ b.val)
    let t (b : e.baseSet) : F →L[ℝ] W b.val := (L b.val).comp (e.symmL ℝ b.val)
    have hlift : Continuous (fun z : e.baseSet × F =>
        TotalSpace.mk' F z.1.val (e.symmL ℝ z.1.val z.2)) := by
      have h := e.continuousOn_symm.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun z : e.baseSet × F => ⟨z.1.property, mem_univ z.2⟩)
      have heq : (fun z : e.baseSet × F =>
          TotalSpace.mk' F z.1.val (e.symmL ℝ z.1.val z.2)) =
          (fun z : e.baseSet × F => TotalSpace.mk' F z.1.val (e.symm z.1.val z.2)) := by
        funext z
        congr 1
        exact e.symmL_apply (R := ℝ) z.1.property z.2
      rw [heq]
      exact h
    have ha : Continuous (fun z : e.baseSet × F =>
        TotalSpace.mk' K z.1.val (a z.1 z.2)) := hA.comp hlift
    have ht : Continuous (fun z : e.baseSet × F =>
        TotalSpace.mk' K z.1.val (t z.1 z.2)) :=
      (hL.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_bundle_apply
        (F₁ := F) (F₂ := K) hlift
    have hai : Function.Injective (a b₀) := by
      apply (hinj x₀).comp
      intro v w h
      change e.symmL ℝ x₀ v = e.symmL ℝ x₀ w at h
      have he := congrArg (e.continuousLinearMapAt ℝ x₀) h
      simpa only [e.continuousLinearMapAt_symmL hx₀] using he
    have hat : t b₀ = a b₀ := by
      dsimp [t, a, b₀]
      rw [hL₀]
    have hnear := eventually_mem_positivePairingSet_of_eq
      (E := W) (S := K) (fun b : e.baseSet => b.val) a t ha ht b₀ hai hat
    have hnear' : ∀ᶠ b : e.baseSet in 𝓝 b₀,
        L b.val ∈ positivePairingSet (A b.val) := by
      filter_upwards [hnear] with b hb
      intro v hv
      let w := e.continuousLinearMapAt ℝ b.val v
      have he : e.symmL ℝ b.val w = v :=
        e.symmL_continuousLinearMapAt b.property v
      have hw : w ≠ 0 := by
        intro hz
        apply hv
        rw [← he, hz, map_zero]
      have hp := hb w hw
      change 0 < inner ℝ (A b.val (e.symmL ℝ b.val w))
        (L b.val (e.symmL ℝ b.val w)) at hp
      simpa only [he] using hp
    have hbase : ∀ᶠ x in 𝓝 x₀, L x ∈ positivePairingSet (A x) := by
      have hwithin := (eventually_nhds_subtype_iff e.baseSet b₀
        (fun x => L x ∈ positivePairingSet (A x))).mp hnear'
      change ∀ᶠ x in 𝓝[e.baseSet] x₀, L x ∈ positivePairingSet (A x) at hwithin
      rw [e.open_baseSet.nhdsWithin_eq hx₀] at hwithin
      exact hwithin
    exact ⟨_, hbase, L, hL.contMDiffOn, fun _ h => h⟩
  obtain ⟨T, hT⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) I (fun x => U x →L[ℝ] W x)
    (fun x => positivePairingSet (A x)) (fun x => convex_positivePairingSet (A x)) hloc
  exact ⟨T, T.contMDiff, hT, fun x => injective_of_mem_positivePairingSet _ _ (hT x)⟩

/-- Smooth a genuine continuous family of bundle equivalences. The same
selected equivalence supplies both the smooth forward and smooth inverse
Hom sections. No pointwise isometry conclusion is asserted. -/
theorem exists_smooth_bundle_isomorphism_of_continuous
    (A : (x : B) → U x ≃L[ℝ] W x)
    (hA : Continuous (fun z : TotalSpace F U =>
      TotalSpace.mk' K z.proj (A z.proj z.snd))) :
    ∃ S : (x : B) → U x ≃L[ℝ] W x,
      ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] K)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] K) x (S x).toContinuousLinearMap) ∧
      ContMDiff I (I.prod 𝓘(ℝ,K →L[ℝ] F)) ∞
        (fun x => TotalSpace.mk' (K →L[ℝ] F) x (S x).symm.toContinuousLinearMap) ∧
      ∀ x, (S x).toContinuousLinearMap ∈ positivePairingSet (A x).toContinuousLinearMap := by
  obtain ⟨T, hT, hp, hi⟩ := exists_smooth_positive_bundle_monomorphism (I := I)
    (fun x => (A x).toContinuousLinearMap) hA (fun x => (A x).injective)
  let : ∀ x, FiniteDimensional ℝ (U x) := fun x => VectorBundle.finiteDimensional ℝ F U x
  let : ∀ x, FiniteDimensional ℝ (W x) := fun x => VectorBundle.finiteDimensional ℝ K W x
  have hs (x : B) : Function.Surjective (T x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (A x).toLinearEquiv.finrank_eq (f := (T x).toLinearMap)).mp (hi x)
  let S (x : B) : U x ≃L[ℝ] W x := ContinuousLinearEquiv.ofBijective (T x)
    (LinearMap.ker_eq_bot.mpr (hi x)) (LinearMap.range_eq_top.mpr (hs x))
  have hS (x : B) : (S x).toContinuousLinearMap = T x := by
    ext v
    rfl
  have hsm : ContMDiff I (I.prod 𝓘(ℝ,F →L[ℝ] K)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] K) x (S x).toContinuousLinearMap) := by
    simpa only [hS] using hT
  refine ⟨S, hsm, CriticalEmbedding.Phase1.contMDiff_bundle_inverse (IB := I) S hsm, ?_⟩
  intro x
  simpa only [hS] using hp x

#print axioms exists_smooth_positive_bundle_monomorphism
#print axioms exists_smooth_bundle_isomorphism_of_continuous

end CriticalEmbedding.NewBatch05
