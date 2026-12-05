import CriticalEmbedding.Foundations.Phase1.BundleMetricFlat
import CriticalEmbedding.Foundations.Phase1.NestedKernel
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.VectorBundle.Constructions

/-! # Splitting a smooth onto scalar row by its metric dual -/

noncomputable section

open Bundle Manifold Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.NewBatch05

open Phase1

variable {EB HB B S : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  (g : ContMDiffRiemannianMetric I ∞ S V) (L : (x : B) → V x →L[ℝ] ℝ)

private abbrev rieszRowDual (x : B) : V x := (bundleMetricFlat g x).symm (L x)

local notation "u" => rieszRowDual g L

/-- The prescribed metric identifies an onto scalar row with a vector on
which the row is strictly positive. -/
theorem rieszRow_pair_pos (hs : ∀ x, Function.Surjective (L x)) (x : B) :
    0 < L x (u x) := by
  have hflat : bundleMetricFlat g x (u x) = L x := (bundleMetricFlat g x).apply_symm_apply _
  have hn : u x ≠ 0 := by
    intro hz
    have hL : L x = 0 := by rw [← hflat, hz, map_zero]
    obtain ⟨v, hv⟩ := hs x 1
    simp [hL] at hv
  calc
    0 < g.inner x (u x) (u x) := g.pos x _ hn
    _ = L x (u x) := congrArg (fun f : StrongDual ℝ (V x) => f (u x)) hflat

/-- The normalized dual is the canonical section on which the scalar row reads one. -/
def rieszRowLift (x : B) : V x := (L x (u x))⁻¹ • u x

theorem rieszRowLift_read (hs : ∀ x, Function.Surjective (L x)) (x : B) :
    L x (rieszRowLift g L x) = 1 := by
  simp [rieszRowLift, smul_eq_mul, (rieszRow_pair_pos g L hs x).ne']

private def rieszRowLinearLift (x : B) : ℝ →L[ℝ] V x :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (rieszRowLift g L x)

private theorem rieszRow_rightInverse (hs : ∀ x, Function.Surjective (L x)) (x : B) :
    Function.RightInverse (rieszRowLinearLift g L x) (L x) := by
  intro a
  change L x (a • rieszRowLift g L x) = a
  simp [rieszRowLift_read g L hs]

/-- Mathlib's split equivalence, ordered with the kernel first. -/
def rieszRowSplitting (hs : ∀ x, Function.Surjective (L x)) (x : B) :
    ((L x).ker × ℝ) ≃L[ℝ] V x :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans
    (ContinuousLinearEquiv.equivOfRightInverse (L x) (rieszRowLinearLift g L x)
      (rieszRow_rightInverse g L hs x)).symm

theorem rieszRowSplitting_apply (hs : ∀ x, Function.Surjective (L x)) (x : B)
    (z : (L x).ker × ℝ) :
    rieszRowSplitting g L hs x z = (z.1 : V x) + z.2 • rieszRowLift g L x := by
  change z.2 • rieszRowLift g L x + (z.1 : V x) = _
  rw [add_comm]

theorem rieszRowSplitting_symm_apply (hs : ∀ x, Function.Surjective (L x)) (x : B) (v : V x) :
    (((rieszRowSplitting g L hs x).symm v).1 : V x) = v - (L x v) • rieszRowLift g L x ∧
      ((rieszRowSplitting g L hs x).symm v).2 = L x v := ⟨rfl, rfl⟩

theorem contMDiff_rieszRowLift
    (hL : ContMDiff I (I.prod 𝓘(ℝ, StrongDual ℝ S)) ∞
      (fun x => TotalSpace.mk' (StrongDual ℝ S) x (L x)))
    (hs : ∀ x, Function.Surjective (L x)) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun x => TotalSpace.mk' S x (rieszRowLift g L x)) := by
  have hu : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun x => TotalSpace.mk' S x (u x)) :=
    ContMDiff.clm_bundle_apply (F₁ := StrongDual ℝ S) (E₁ := fun x => StrongDual ℝ (V x))
      (F₂ := S) (E₂ := V) (IB := I) (b := id)
      (ϕ := fun x => (bundleMetricFlat g x).symm.toContinuousLinearMap) (v := L)
      (contMDiff_bundleMetricSharp g) hL
  have hpair : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => L x (u x)) := by
    have ht := ContMDiff.clm_bundle_apply (F₁ := S) (E₁ := V)
      (F₂ := ℝ) (E₂ := Bundle.Trivial B ℝ) (IB := I)
      (b := fun x : B => x) (ϕ := L) (v := fun x => rieszRowDual g L x) hL hu
    exact fun x => (contMDiffAt_totalSpace.mp (ht x)).2
  exact (hpair.inv₀ fun x => (rieszRow_pair_pos g L hs x).ne').smul_section hu

omit [FiniteDimensional ℝ S] in
/-- Addition of a scalar multiple of a second vector over a common moving base. -/
private theorem smooth_add_smul_over
    {EY HY Y : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    [TopologicalSpace Y] [ChartedSpace HY Y] {J : ModelWithCorners ℝ EY HY}
    {b : Y → B} {v w : (y : Y) → V (b y)} {a : Y → ℝ}
    (hv : ContMDiff J (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S (b y) (v y)))
    (ha : ContMDiff J 𝓘(ℝ, ℝ) ∞ a)
    (hw : ContMDiff J (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S (b y) (w y))) :
    ContMDiff J (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S (b y) (v y + a y • w y)) := by
  intro p
  obtain ⟨hb, hv'⟩ := contMDiffAt_totalSpace.mp (hv p)
  have hw' := (contMDiffAt_totalSpace.mp (hw p)).2
  refine contMDiffAt_totalSpace.mpr ⟨hb, ?_⟩
  apply (hv'.add ((ha p).smul hw')).congr_of_eventuallyEq
  let e := trivializationAt S V (b p)
  have he : ∀ᶠ y in 𝓝 p, b y ∈ e.baseSet :=
    hb.continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt S V (b p)))
  filter_upwards [he] with y hy
  exact ((e.linear ℝ hy).map_add _ _).trans
    (congrArg _ ((e.linear ℝ hy).map_smul (a y) (w y)))

section KernelAtlas

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E I]
  (m : ContMDiffRiemannianMetric I ∞ F E) (l : (x : B) → E x →L[ℝ] ℝ)
  (hl : ContMDiff I (I.prod 𝓘(ℝ, StrongDual ℝ F)) ∞
    (fun x => TotalSpace.mk' (StrongDual ℝ F) x (l x)))
  (ho : ∀ x, Function.Surjective (l x))

private abbrev scalarRowKernel (x : B) : Type _ := (l x).ker

local notation "K" => scalarRowKernel l
local notation "Kₘ" => KernelAtlasModel F ℝ
local notation "A" => bundleKernelPrebundle F ℝ I E (Bundle.Trivial B ℝ) l hl ho
local notation "St" => K ×ᵇ Bundle.Trivial B ℝ

/-- Both total-space maps of the same split equivalence are smooth for
the actual kernel atlas and its fiberwise product with the scalar line. -/
theorem contMDiff_rieszRowSplitting :
    letI := (A).totalSpaceTopology
    letI := (A).toFiberBundle
    ContMDiff (I.prod 𝓘(ℝ, Kₘ × ℝ)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace (Kₘ × ℝ) St => TotalSpace.mk' F z.proj (rieszRowSplitting m l ho z.proj z.snd)) ∧
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, Kₘ × ℝ)) ∞
      (fun z : TotalSpace F E => TotalSpace.mk' (Kₘ × ℝ) (E := St) z.proj
        ((rieszRowSplitting m l ho z.proj).symm z.snd)) := by
  let _ := (A).totalSpaceTopology
  let _ := (A).toFiberBundle
  let hr := contMDiff_rieszRowLift m l hl ho
  constructor
  · let D := TotalSpace (Kₘ × ℝ) St
    let J := I.prod 𝓘(ℝ, Kₘ × ℝ)
    have hi : ContMDiff J J ∞ (id : D → D) := contMDiff_id
    have hπ : ContMDiff J I ∞ (fun z : D => z.proj) := contMDiff_proj St
    have hk : ContMDiff J (I.prod 𝓘(ℝ, Kₘ)) ∞
        (fun z : D => TotalSpace.mk' Kₘ z.proj z.snd.1) := by
      intro p
      exact contMDiffAt_totalSpace.mpr ⟨hπ p, (ContinuousLinearMap.fst ℝ Kₘ ℝ).contDiff.comp_contMDiffAt (contMDiffAt_totalSpace.mp (hi p)).2⟩
    have ha : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z : D => z.snd.2) :=
      fun p => (ContinuousLinearMap.snd ℝ Kₘ ℝ).contDiff.comp_contMDiffAt (contMDiffAt_totalSpace.mp (hi p)).2
    have hv := (bundleKernel_param_contMDiff_iff I F ℝ E (Bundle.Trivial B ℝ) l hl ho J _).mp hk
    simpa only [rieszRowSplitting_apply] using
      smooth_add_smul_over (V := E) hv ha (hr.comp hπ)
  · let J := I.prod 𝓘(ℝ, F)
    have hi : ContMDiff J J ∞ (id : TotalSpace F E → _) := contMDiff_id
    have hπ : ContMDiff J I ∞ (fun z : TotalSpace F E => z.proj) := contMDiff_proj E
    have ha : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z : TotalSpace F E => l z.proj z.snd) := by
      have ht := ContMDiff.clm_bundle_apply (F₁ := F) (E₁ := E)
        (F₂ := ℝ) (E₂ := Bundle.Trivial B ℝ) (IB := I)
        (b := fun z : TotalSpace F E => z.proj) (ϕ := fun z => l z.proj)
        (v := fun z => z.snd) (hl.comp hπ) hi
      exact fun p => (contMDiffAt_totalSpace.mp (ht p)).2
    let κ (z : TotalSpace F E) := ((rieszRowSplitting m l ho z.proj).symm z.snd).1
    have hk : ContMDiff J (I.prod 𝓘(ℝ, Kₘ)) ∞
        (fun z : TotalSpace F E => TotalSpace.mk' Kₘ (E := K) z.proj (κ z)) := by
      apply (bundleKernel_param_contMDiff_iff I F ℝ E (Bundle.Trivial B ℝ) l hl ho J _).mpr
      change ContMDiff J (I.prod 𝓘(ℝ, F)) ∞ (fun z : TotalSpace F E =>
        TotalSpace.mk' F z.proj (z.snd - l z.proj z.snd • rieszRowLift m l z.proj))
      simpa only [neg_smul, sub_eq_add_neg] using
        smooth_add_smul_over (V := E) (b := fun z : TotalSpace F E => z.proj)
          (v := fun z => z.snd) hi ha.neg (hr.comp hπ)
    intro p
    exact contMDiffAt_totalSpace.mpr
      ⟨hπ p, ((contMDiffAt_totalSpace.mp (hk p)).2.prodMk_space (ha p))⟩

end KernelAtlas

end CriticalEmbedding.NewBatch05
