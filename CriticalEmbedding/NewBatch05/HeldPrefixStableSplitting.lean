import CriticalEmbedding.NewBatch05.HeldPrefixAtlas
import CriticalEmbedding.NewBatch05.RieszRowSplitting
import CriticalEmbedding.Foundations.Phase1.NestedKernelMetric

/-! # A canonical stable splitting between two consecutive held prefixes -/

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.NewBatch05

private theorem continuous_prod_trivial_map
    {B S T : Type*} [TopologicalSpace B] {U V : B → Type*}
    [TopologicalSpace (TotalSpace S U)] [TopologicalSpace (TotalSpace T V)]
    (a : (x : B) → U x → V x)
    (ha : Continuous (fun z : TotalSpace S U => TotalSpace.mk' T z.proj (a z.proj z.snd))) :
    Continuous (fun z : TotalSpace (S × ℝ) (U ×ᵇ Bundle.Trivial B ℝ) =>
      TotalSpace.mk' (T × ℝ) (E := V ×ᵇ Bundle.Trivial B ℝ) z.proj
        (a z.proj z.snd.1, z.snd.2)) := by
  have ds := FiberBundle.Prod.isInducing_diag S U ℝ (Bundle.Trivial B ℝ)
  have dt := FiberBundle.Prod.isInducing_diag T V ℝ (Bundle.Trivial B ℝ)
  exact dt.continuous_iff.mpr
    ((ha.comp (continuous_fst.comp ds.continuous)).prodMk (continuous_snd.comp ds.continuous))

variable {G HB B F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {q j : ℕ} (H : (x : B) → V x →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EuclideanSpace ℝ (Fin q))) ∞
    (fun x => TotalSpace.mk' (F →L[ℝ] EuclideanSpace ℝ (Fin q)) x (H x)))
  (ho : ∀ x, Function.Surjective (H x)) (g : ContMDiffRiemannianMetric I ∞ F V) (hj : j < q)

local notation "Ej" => EuclideanSpace ℝ (Fin j)
local notation "En" => EuclideanSpace ℝ (Fin (j + 1))
local notation "T" => Bundle.Trivial B Ej
local notation "R" => Bundle.Trivial B ℝ
local notation "P" => fun x => heldPrefixRow (H x) (Nat.le_of_lt hj)
local notation "N" => fun x => heldPrefixRow (H x) (Nat.succ_le_of_lt hj)
local notation "C" => fun x => heldNextRow (H x) hj
local notation "hP" => contMDiff_heldPrefixRow H hH (Nat.le_of_lt hj)
local notation "hN" => contMDiff_heldPrefixRow H hH (Nat.succ_le_of_lt hj)
local notation "hC" => contMDiff_heldNextRow H hH hj
local notation "hoP" => fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.le_of_lt hj)
local notation "hoN" => fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.succ_le_of_lt hj)
local notation "hor" => fun x => heldNextRow_on_prefix_surjective (H x) (ho x) hj
local notation "A" => Phase1.bundleKernelPrebundle F Ej I V T P hP hoP
local notation "AE" => Phase1.euclideanModelPrebundle A
local notation "AN" => Phase1.bundleKernelPrebundle F En I V (Bundle.Trivial B En) N hN hoN
local notation "ANE" => Phase1.euclideanModelPrebundle AN
local notation "EK" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ Ej))
local notation "EN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ En))
local notation "KH" => Phase1.NestedRows.kernelFiber P
local notation "KN" => Phase1.NestedRows.kernelFiber N
local notation "res" => Phase1.NestedRows.residual P C
local notation "Kres" => Phase1.NestedRows.kernelFiber res
local notation "hres" => Phase1.euclideanKernel_domRestrict_contMDiff I F Ej ℝ V T R P C hP hC hoP
local notation "AR" => Phase1.bundleKernelPrebundle EK ℝ I KH R res hres hor
local notation "KR" => Phase1.KernelAtlasModel EK ℝ
local notation "Kₙ" => Phase1.KernelAtlasModel F En
local notation "gP" => Phase1.euclideanHeldKernelMetric I F Ej V T P hP hoP g

/-- The distinguished vector in the prefix kernel is the Riesz right lift
of the next named row for the restriction of the given metric. -/
def heldPrefixStableAxis (x : B) : KH x := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  exact rieszRowLift gP res x

/-- Split the current prefix into its next actual prefix and the real line. -/
def heldPrefixStableSplitting (x : B) : (KN x × ℝ) ≃L[ℝ] KH x := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  exact (((heldPrefixNestedIsometry (H x) hj).symm.toContinuousLinearEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (rieszRowSplitting gP res hor x)

theorem heldPrefixStableAxis_read (x : B) :
    (heldNextRow (H x) hj) (heldPrefixStableAxis H hH ho g hj x : V x) = 1 := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  exact rieszRowLift_read gP res hor x

theorem heldPrefixStableSplitting_apply (x : B) (w : KN x) (t : ℝ) :
    (heldPrefixStableSplitting H hH ho g hj x (w, t) : V x) =
      (w : V x) + t • (heldPrefixStableAxis H hH ho g hj x : V x) := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  exact congrArg (fun z : KH x => (z : V x))
    (rieszRowSplitting_apply gP res hor x ((heldPrefixNestedIsometry (H x) hj).symm w, t))

theorem heldPrefixStableSplitting_symm_apply (x : B) (v : KH x) :
    (((heldPrefixStableSplitting H hH ho g hj x).symm v).1 : V x) =
      (v : V x) - (heldNextRow (H x) hj) (v : V x) •
        (heldPrefixStableAxis H hH ho g hj x : V x) ∧
    ((heldPrefixStableSplitting H hH ho g hj x).symm v).2 = (heldNextRow (H x) hj) (v : V x) := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  obtain ⟨ha, hb⟩ := rieszRowSplitting_symm_apply gP res hor x v
  exact ⟨congrArg (fun z : KH x => (z : V x)) ha, hb⟩

theorem heldPrefixStableSplitting_axis (x : B) :
    heldPrefixStableSplitting H hH ho g hj x (0, 1) = heldPrefixStableAxis H hH ho g hj x := by
  apply Subtype.ext
  simpa using heldPrefixStableSplitting_apply H hH ho g hj x 0 1

/-- Both directions of the constructed equivalence act continuously on
the two actual Euclidean-model prefix kernel atlases. -/
theorem continuous_heldPrefixStableSplitting :
    letI := (AE).totalSpaceTopology
    letI := (AE).toFiberBundle
    letI := (ANE).totalSpaceTopology
    letI := (ANE).toFiberBundle
    Continuous (fun z : TotalSpace (EN × ℝ) (KN ×ᵇ R) =>
      TotalSpace.mk' EK (E := KH) z.proj (heldPrefixStableSplitting H hH ho g hj z.proj z.snd)) ∧
    Continuous (fun z : TotalSpace EK KH =>
      TotalSpace.mk' (EN × ℝ) (E := KN ×ᵇ R) z.proj
        ((heldPrefixStableSplitting H hH ho g hj z.proj).symm z.snd)) := by
  let _ := (AE).totalSpaceTopology
  let _ := (AE).toFiberBundle
  let _ := (AE).toVectorBundle
  let _ := Phase1.bundleKernelPrebundle_isContMDiff F Ej I V T P hP hoP
  let _ := Phase1.euclideanModelPrebundle_isContMDiff I A (k := ∞)
  let _ := (AE).contMDiffVectorBundle (n := ∞) I
  let _ := (AR).totalSpaceTopology
  let _ := (AR).toFiberBundle
  let _ := (AN).totalSpaceTopology
  let _ := (AN).toFiberBundle
  let _ := (ANE).totalSpaceTopology
  let _ := (ANE).toFiberBundle
  let ψ := heldPrefixSuccessorDiffeomorph H hH ho hj
  let χ := Phase1.recoordTotalHomeomorph AN (Phase1.kernelModelEuclidean _)
  let a (x : B) := heldPrefixNestedIsometry (H x) hj
  have hs : Continuous (fun z : TotalSpace KR Kres => TotalSpace.mk' EN (E := KN) z.proj
      (a z.proj z.snd)) := χ.continuous.comp ψ.continuous
  have hsi : Continuous (fun z : TotalSpace EN KN => TotalSpace.mk' KR (E := Kres) z.proj
      ((a z.proj).symm z.snd)) := ψ.symm.continuous.comp χ.symm.continuous
  have hsa := continuous_prod_trivial_map (fun x => (a x : Kres x → KN x)) hs
  have hsai := continuous_prod_trivial_map (fun x => ((a x).symm : KN x → Kres x)) hsi
  have ht := contMDiff_rieszRowSplitting gP res hres hor
  exact ⟨ht.1.continuous.comp hsai, hsa.comp ht.2.continuous⟩

end CriticalEmbedding.NewBatch05
