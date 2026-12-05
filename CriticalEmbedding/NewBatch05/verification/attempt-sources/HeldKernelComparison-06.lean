import CriticalEmbedding.NewBatch05.FiniteLineCancellation
import CriticalEmbedding.NewBatch05.HeldPrefixStableSplitting
import CriticalEmbedding.NewBatch05.PullbackKernelAtlas
import CriticalEmbedding.Foundations.Phase1.PullbackMetric
import Mathlib.Geometry.Manifold.Instances.Real

/-! # Comparison of the actual moving and reference held kernels

The moving row is defined on the closed pulse interval and takes values
on the pullback of the original ambient bundle. Its reference row is one
smooth surjection over the compact base. The target of both rows is the
same finite Euclidean space. An independently supplied smooth metric on
the ambient bundle induces the reference-prefix metrics used for each
line cancellation. The two final total spaces have their original
Euclidean-model kernel atlases.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold

namespace CriticalEmbedding.NewBatch05

set_option backward.isDefEq.respectTransparency false

section BundleMaps

variable {B : Type*} [TopologicalSpace B]

/-- Bundle equivalences together with continuity of both actual actions. -/
private structure Comparison (S F : Type*) (U E : B → Type*)
    [∀ b, TopologicalSpace (U b)] [∀ b, AddCommMonoid (U b)] [∀ b, Module ℝ (U b)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace S U)] [TopologicalSpace (TotalSpace F E)] where
  fiber : (b : B) → U b ≃L[ℝ] E b
  forward : Continuous (fun z : TotalSpace S U => TotalSpace.mk' F z.proj (fiber z.proj z.snd))
  reverse : Continuous (fun z : TotalSpace F E => TotalSpace.mk' S z.proj ((fiber z.proj).symm z.snd))

variable {S T F : Type*} {U V W : B → Type*}
  [∀ b, NormedAddCommGroup (U b)] [∀ b, NormedSpace ℝ (U b)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [∀ b, NormedAddCommGroup (W b)] [∀ b, NormedSpace ℝ (W b)]
  [TopologicalSpace (TotalSpace S U)] [TopologicalSpace (TotalSpace T V)]
  [TopologicalSpace (TotalSpace F W)]

private def Comparison.reversed (C : Comparison S T U V) : Comparison T S V U :=
  ⟨fun b => (C.fiber b).symm, C.reverse, C.forward⟩

private def Comparison.followedBy (C : Comparison S T U V) (D : Comparison T F V W) :
    Comparison S F U W :=
  ⟨fun b => (C.fiber b).trans (D.fiber b), D.forward.comp C.forward, C.reverse.comp D.reverse⟩

private local instance comparisonNormed {A : Type*} {E : A → Type*}
    [∀ a, NormedAddCommGroup (E a)] (f : B → A) (b : B) :
    NormedAddCommGroup ((f *ᵖ E) b) := inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance comparisonSpace {A : Type*} {E : A → Type*}
    [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] (f : B → A) (b : B) :
    NormedSpace ℝ ((f *ᵖ E) b) := inferInstanceAs (NormedSpace ℝ (E (f b)))

private def Comparison.pulled {X : Type*} [TopologicalSpace X] (C : Comparison S T U V)
    (f : X → B) : Comparison S T (f *ᵖ U) (f *ᵖ V) :=
  ⟨fun x => C.fiber (f x),
    (inducing_pullbackTotalSpaceEmbedding T V f).continuous_iff.mpr
      ((Pullback.continuous_proj S U f).prodMk (C.forward.comp (Pullback.continuous_lift S U f))),
    (inducing_pullbackTotalSpaceEmbedding S U f).continuous_iff.mpr
      ((Pullback.continuous_proj T V f).prodMk (C.reverse.comp (Pullback.continuous_lift T V f)))⟩

private def Comparison.homeomorph (C : Comparison S T U V) : TotalSpace S U ≃ₜ TotalSpace T V where
  toFun z := ⟨z.proj, C.fiber z.proj z.snd⟩
  invFun z := ⟨z.proj, (C.fiber z.proj).symm z.snd⟩
  left_inv z := congrArg (TotalSpace.mk' S z.proj) ((C.fiber z.proj).symm_apply_apply z.snd)
  right_inv z := congrArg (TotalSpace.mk' T z.proj) ((C.fiber z.proj).apply_symm_apply z.snd)
  continuous_toFun := C.forward
  continuous_invFun := C.reverse

end BundleMaps

attribute [local instance] comparisonNormed comparisonSpace

private abbrev HeldTarget (j : ℕ) := EuclideanSpace ℝ (Fin j)

private abbrev KernelModel (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (HeldTarget j)))

section Prefixes

variable {D C B F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace C]
  {I : ModelWithCorners ℝ D C} [TopologicalSpace B] [ChartedSpace C B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, NormedAddCommGroup (V b)] [∀ b, NormedSpace ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {q : ℕ}
  (H : (b : B) → V b →L[ℝ] HeldTarget q)
  (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] HeldTarget q)) ∞
    (fun b => TotalSpace.mk' (F →L[ℝ] HeldTarget q) b (H b)))
  (ho : ∀ b, Function.Surjective (H b))

private abbrev prefixOperator (j : Fin (q + 1)) (b : B) :=
  heldPrefixRow (H b) (Nat.le_of_lt_succ j.isLt)

private abbrev prefixFiber (j : Fin (q + 1)) (b : B) : Type _ := (prefixOperator H j b).ker

private abbrev prefixNative (j : Fin (q + 1)) :=
  Phase1.bundleKernelPrebundle F (HeldTarget j) I V (Bundle.Trivial B (HeldTarget j))
    (prefixOperator H j) (contMDiff_heldPrefixRow H hH (Nat.le_of_lt_succ j.isLt))
    (fun b => heldPrefixRow_surjective (H b) (ho b) (Nat.le_of_lt_succ j.isLt))

private abbrev prefixEuclidean (j : Fin (q + 1)) := Phase1.euclideanModelPrebundle (prefixNative H hH ho j)

private abbrev fullNative :=
  Phase1.bundleKernelPrebundle F (HeldTarget q) I V (Bundle.Trivial B (HeldTarget q)) H hH ho

private abbrev fullEuclidean := Phase1.euclideanModelPrebundle (fullNative H hH ho)

private def prefixZeroComparison :
    letI : TopologicalSpace (TotalSpace (KernelModel F 0) (prefixFiber H 0)) :=
      (prefixEuclidean H hH ho 0).totalSpaceTopology
    Comparison (KernelModel F 0) F (prefixFiber H 0) V := by
  let P := fun b => heldPrefixRow (H b) (Nat.zero_le q)
  let N := Phase1.bundleKernelPrebundle F (HeldTarget 0) I V (Bundle.Trivial B (HeldTarget 0))
    P (contMDiff_heldPrefixRow H hH (Nat.zero_le q))
    (fun b => heldPrefixRow_surjective (H b) (ho b) (Nat.zero_le q))
  letI := N.totalSpaceTopology
  letI := N.toFiberBundle
  letI := (Phase1.euclideanModelPrebundle N).totalSpaceTopology
  let α := Phase1.recoordTotalHomeomorph N (Phase1.kernelModelEuclidean _)
  let β := heldPrefixZeroDiffeomorph H hH ho
  exact ⟨fun b => (LinearIsometryEquiv.ofTop (V b) _ (heldPrefixRow_zero_ker (H b))).toContinuousLinearEquiv,
    β.continuous.comp α.symm.continuous, α.continuous.comp β.symm.continuous⟩

private def prefixFullComparison :
    letI : TopologicalSpace (TotalSpace (KernelModel F q) (prefixFiber H (Fin.last q))) :=
      (prefixEuclidean H hH ho (Fin.last q)).totalSpaceTopology
    letI : TopologicalSpace (TotalSpace (KernelModel F q) (fun b => (H b).ker)) :=
      (fullEuclidean H hH ho).totalSpaceTopology
    Comparison (KernelModel F q) (KernelModel F q)
      (prefixFiber H (Fin.last q)) (fun b => (H b).ker) := by
  let P := fun b => heldPrefixRow (H b) (Nat.le_refl q)
  let N := Phase1.bundleKernelPrebundle F (HeldTarget q) I V (Bundle.Trivial B (HeldTarget q))
    P (contMDiff_heldPrefixRow H hH (Nat.le_refl q))
    (fun b => heldPrefixRow_surjective (H b) (ho b) (Nat.le_refl q))
  let A := Phase1.bundleKernelPrebundle F (HeldTarget q) I V (Bundle.Trivial B (HeldTarget q)) H hH ho
  letI := N.totalSpaceTopology
  letI := N.toFiberBundle
  letI := A.totalSpaceTopology
  letI := A.toFiberBundle
  letI := (Phase1.euclideanModelPrebundle N).totalSpaceTopology
  letI := (Phase1.euclideanModelPrebundle A).totalSpaceTopology
  let α := Phase1.recoordTotalHomeomorph N (Phase1.kernelModelEuclidean _)
  let β := heldPrefixFullDiffeomorph H hH ho
  let γ := Phase1.recoordTotalHomeomorph A (Phase1.kernelModelEuclidean _)
  exact ⟨fun b => (LinearIsometryEquiv.ofEq _ _ (heldPrefixRow_full_ker (H b))).toContinuousLinearEquiv,
    γ.continuous.comp (β.continuous.comp α.symm.continuous),
    α.continuous.comp (β.symm.continuous.comp γ.symm.continuous)⟩

private theorem smoothPrefix (j : Fin (q + 1)) :
    letI := (prefixEuclidean H hH ho j).totalSpaceTopology
    letI := (prefixEuclidean H hH ho j).toFiberBundle
    letI := (prefixEuclidean H hH ho j).toVectorBundle
    ContMDiffVectorBundle ∞ (KernelModel F j) (prefixFiber H j) I := by
  let := (prefixEuclidean H hH ho j).totalSpaceTopology
  let := (prefixEuclidean H hH ho j).toFiberBundle
  let := (prefixEuclidean H hH ho j).toVectorBundle
  let := Phase1.bundleKernelPrebundle_isContMDiff F (HeldTarget j) I V (Bundle.Trivial B (HeldTarget j))
    (prefixOperator H j) (contMDiff_heldPrefixRow H hH (Nat.le_of_lt_succ j.isLt))
    (fun b => heldPrefixRow_surjective (H b) (ho b) (Nat.le_of_lt_succ j.isLt))
  let := Phase1.euclideanModelPrebundle_isContMDiff I (prefixNative H hH ho j) (k := ∞)
  exact (prefixEuclidean H hH ho j).contMDiffVectorBundle (n := ∞) I

private def metricPrefix (g : ContMDiffRiemannianMetric I ∞ F V) (j : Fin (q + 1)) :
    letI := (prefixEuclidean H hH ho j).totalSpaceTopology
    letI := (prefixEuclidean H hH ho j).toFiberBundle
    letI := (prefixEuclidean H hH ho j).toVectorBundle
    ContMDiffRiemannianMetric I ∞ (KernelModel F j) (prefixFiber H j) :=
  Phase1.euclideanHeldKernelMetric I F (HeldTarget j) V (Bundle.Trivial B (HeldTarget j))
    (prefixOperator H j) (contMDiff_heldPrefixRow H hH (Nat.le_of_lt_succ j.isLt))
    (fun b => heldPrefixRow_surjective (H b) (ho b) (Nat.le_of_lt_succ j.isLt)) g

end Prefixes

section MetricCancellation

open scoped unitInterval

variable {q : ℕ} {G A : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [T2Space A] [CompactSpace A]
  (M : Fin (q + 1) → Type*) [∀ j, NormedAddCommGroup (M j)] [∀ j, NormedSpace ℝ (M j)]
  [∀ j, FiniteDimensional ℝ (M j)]
  (U : Fin (q + 1) → A × I → Type*) (T : Fin (q + 1) → A → Type*)
  [∀ j b, NormedAddCommGroup (U j b)] [∀ j b, NormedSpace ℝ (U j b)]
  [∀ j a, NormedAddCommGroup (T j a)] [∀ j a, NormedSpace ℝ (T j a)]
  [∀ j, TopologicalSpace (TotalSpace (M j) (U j))]
  [∀ j, FiberBundle (M j) (U j)] [∀ j, VectorBundle ℝ (M j) (U j)]
  [∀ j, TopologicalSpace (TotalSpace (M j) (T j))]
  [∀ j, FiberBundle (M j) (T j)] [∀ j, VectorBundle ℝ (M j) (T j)]
  [∀ j, ContMDiffVectorBundle ∞ (M j) (T j) 𝓘(ℝ,G)]

local notation "pull" => (Prod.fst : A × I → A)

/-- Carry out the metric-dependent induction on abstract fibers with the already fixed atlases. -/
private theorem independentMetricCancellation
    (m : ∀ j, ContMDiffRiemannianMetric 𝓘(ℝ,G) ∞ (M j) (T j))
    (J : (j : Fin q) → (b : A × I) → (U j.succ b × ℝ) ≃L[ℝ] U j.castSucc b)
    (K : (j : Fin q) → (a : A) → (T j.succ a × ℝ) ≃L[ℝ] T j.castSucc a)
    (hJ : ∀ j : Fin q, Continuous (fun z : TotalSpace (M j.succ × ℝ) (U j.succ ×ᵇ Bundle.Trivial (A × I) ℝ) =>
      TotalSpace.mk' (M j.castSucc) z.proj (J j z.proj z.snd)))
    (hJi : ∀ j : Fin q, Continuous (fun z : TotalSpace (M j.castSucc) (U j.castSucc) =>
      TotalSpace.mk' (M j.succ × ℝ) (E := U j.succ ×ᵇ Bundle.Trivial (A × I) ℝ)
        z.proj ((J j z.proj).symm z.snd)))
    (hK : ∀ j : Fin q, Continuous (fun z : TotalSpace (M j.succ × ℝ) (T j.succ ×ᵇ Bundle.Trivial A ℝ) =>
      TotalSpace.mk' (M j.castSucc) z.proj (K j z.proj z.snd)))
    (hKi : ∀ j : Fin q, Continuous (fun z : TotalSpace (M j.castSucc) (T j.castSucc) =>
      TotalSpace.mk' (M j.succ × ℝ) (E := T j.succ ×ᵇ Bundle.Trivial A ℝ)
        z.proj ((K j z.proj).symm z.snd)))
    (hRank : ∀ j : Fin q, Module.finrank ℝ G + 1 < Module.finrank ℝ (M j.castSucc))
    (first : Comparison (M 0) (M 0) (U 0) (pull *ᵖ (T 0))) :
    Nonempty (Comparison (M (Fin.last q)) (M (Fin.last q)) (U (Fin.last q)) (pull *ᵖ (T (Fin.last q)))) := by
  let : ∀ j, RiemannianBundle (T j) := fun j => ⟨(m j).toRiemannianMetric⟩
  let : ∀ j a, NormedAddCommGroup (T j a) := fun j a =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := T j) a
  let : ∀ j a, InnerProductSpace ℝ (T j a) := fun j a =>
    Bundle.instInnerProductSpaceReal (E := T j) a
  let : ∀ j, IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ (M j) (T j) :=
    fun j => ⟨(m j).inner, (m j).contMDiff, fun _ _ _ => rfl⟩
  obtain ⟨last, hf, hi, _⟩ := exists_finite_line_cancellation M M U T J K hJ hJi hK hKi
    hRank first.fiber first.forward first.reverse
  exact ⟨⟨last, hf, hi⟩⟩

end MetricCancellation

section Cylinder

open scoped unitInterval

variable {G A F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [T2Space A] [CompactSpace A]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,G)] {q : ℕ}

local notation "BaseModel" => 𝓘(ℝ,G)
local notation "CylinderModel" => ModelWithCorners.prod (𝓘(ℝ,G)) (𝓡∂ 1)
local notation "pulseProjection" => (Prod.fst : A × I → A)
local notation "Ambient" => pulseProjection *ᵖ E

private def smoothPulseProjection : ContMDiffMap CylinderModel BaseModel (A × I) A ∞ :=
  ⟨Prod.fst, contMDiff_fst⟩

private local instance heldAmbientFiber : FiberBundle F Ambient :=
  FiberBundle.pullback (B' := A × I) (F := F) (E := E)
    (⟨Prod.fst, continuous_fst⟩ : C(A × I, A))

private local instance heldAmbientVector : VectorBundle ℝ F Ambient :=
  VectorBundle.pullback (B' := A × I) (𝕜 := ℝ) (F := F) (E := E)
    (⟨Prod.fst, continuous_fst⟩ : C(A × I, A))

private local instance heldAmbientSmooth : ContMDiffVectorBundle ∞ F Ambient CylinderModel :=
  ContMDiffVectorBundle.pullback F E CylinderModel (smoothPulseProjection (A := A) (G := G))

/-- The kernels of the two full held rows admit one continuous bundle equivalence
over the cylinder. The reference kernel is pulled back from the base. The
displayed homeomorphism acts by the very same fiber maps in both directions. -/
theorem exists_held_kernel_comparison
    (g : ContMDiffRiemannianMetric BaseModel ∞ F E)
    (H : (b : A × I) → Ambient b →L[ℝ] HeldTarget q)
    (R : (a : A) → E a →L[ℝ] HeldTarget q)
    (hH : ContMDiff CylinderModel ((CylinderModel).prod 𝓘(ℝ,F →L[ℝ] HeldTarget q)) ∞
      (fun b => TotalSpace.mk' (F →L[ℝ] HeldTarget q) b (H b)))
    (hR : ContMDiff BaseModel ((BaseModel).prod 𝓘(ℝ,F →L[ℝ] HeldTarget q)) ∞
      (fun a => TotalSpace.mk' (F →L[ℝ] HeldTarget q) a (R a)))
    (ho : ∀ b, Function.Surjective (H b)) (ro : ∀ a, Function.Surjective (R a))
    (hdim : Module.finrank ℝ G < Module.finrank ℝ F - q) :
    letI : TopologicalSpace (TotalSpace (KernelModel F q) (fun b => (H b).ker)) :=
      (fullEuclidean H hH ho).totalSpaceTopology
    letI : TopologicalSpace (TotalSpace (KernelModel F q) (fun a => (R a).ker)) :=
      (fullEuclidean R hR ro).totalSpaceTopology
    let W : A → Type _ := fun a => (R a).ker
    ∃ D : (b : A × I) → (H b).ker ≃L[ℝ] W b.1,
      Continuous (fun z : TotalSpace (KernelModel F q) (fun b => (H b).ker) =>
        TotalSpace.mk' (KernelModel F q) (E := pulseProjection *ᵖ W) z.proj (D z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace (KernelModel F q) (pulseProjection *ᵖ W) =>
        TotalSpace.mk' (KernelModel F q) (E := fun b => (H b).ker) z.proj ((D z.proj).symm z.snd)) ∧
      ∃ Ψ : TotalSpace (KernelModel F q) (fun b => (H b).ker) ≃ₜ
          TotalSpace (KernelModel F q) (pulseProjection *ᵖ W),
        (∀ z, Ψ z = TotalSpace.mk' (KernelModel F q) (E := pulseProjection *ᵖ W) z.proj
          (D z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' (KernelModel F q) (E := fun b => (H b).ker) z.proj
          ((D z.proj).symm z.snd) := by
  let : TopologicalSpace (TotalSpace (KernelModel F q) (fun b => (H b).ker)) :=
    (fullEuclidean H hH ho).totalSpaceTopology
  let : TopologicalSpace (TotalSpace (KernelModel F q) (fun a => (R a).ker)) :=
    (fullEuclidean R hR ro).totalSpaceTopology
  let M (j : Fin (q + 1)) := KernelModel F j.val
  let U (j : Fin (q + 1)) := prefixFiber H j
  let T (j : Fin (q + 1)) := prefixFiber R j
  let : ∀ j, TopologicalSpace (TotalSpace (M j) (U j)) := fun j => (prefixEuclidean H hH ho j).totalSpaceTopology
  let : ∀ j, FiberBundle (M j) (U j) := fun j => (prefixEuclidean H hH ho j).toFiberBundle
  let : ∀ j, VectorBundle ℝ (M j) (U j) := fun j => (prefixEuclidean H hH ho j).toVectorBundle
  let : ∀ j, TopologicalSpace (TotalSpace (M j) (T j)) := fun j => (prefixEuclidean R hR ro j).totalSpaceTopology
  let : ∀ j, FiberBundle (M j) (T j) := fun j => (prefixEuclidean R hR ro j).toFiberBundle
  let : ∀ j, VectorBundle ℝ (M j) (T j) := fun j => (prefixEuclidean R hR ro j).toVectorBundle
  let : ∀ j, ContMDiffVectorBundle ∞ (M j) (T j) BaseModel := fun j => smoothPrefix R hR ro j
  let gH := Phase1.pullbackRiemannianMetric g (smoothPulseProjection (A := A) (G := G))
  let J (j : Fin q) := heldPrefixStableSplitting H hH ho gH j.isLt
  let K (j : Fin q) := heldPrefixStableSplitting R hR ro g j.isLt
  have hJ (j : Fin q) := continuous_heldPrefixStableSplitting H hH ho gH j.isLt
  have hK (j : Fin q) := continuous_heldPrefixStableSplitting R hR ro g j.isLt
  let : TopologicalSpace (TotalSpace (KernelModel F 0) (prefixFiber H 0)) :=
    (prefixEuclidean H hH ho 0).totalSpaceTopology
  let : TopologicalSpace (TotalSpace (KernelModel F 0) (prefixFiber R 0)) :=
    (prefixEuclidean R hR ro 0).totalSpaceTopology
  let : TopologicalSpace (TotalSpace (KernelModel F q) (prefixFiber H (Fin.last q))) :=
    (prefixEuclidean H hH ho (Fin.last q)).totalSpaceTopology
  let : TopologicalSpace (TotalSpace (KernelModel F q) (prefixFiber R (Fin.last q))) :=
    (prefixEuclidean R hR ro (Fin.last q)).totalSpaceTopology
  let first : Comparison (KernelModel F 0) (KernelModel F 0) (prefixFiber H 0)
      (pulseProjection *ᵖ (prefixFiber R 0)) := (prefixZeroComparison H hH ho).followedBy
    ((prefixZeroComparison R hR ro).reversed.pulled pulseProjection)
  have hRank (j : Fin q) : Module.finrank ℝ G + 1 < Module.finrank ℝ (M j.castSucc) := by
    change Module.finrank ℝ G + 1 < Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (EuclideanSpace ℝ (Fin j.val)))))
    simp only [finrank_euclideanSpace_fin]
    have := j.isLt
    omega
  obtain ⟨endComparison⟩ := independentMetricCancellation (G := G) M U T
    (metricPrefix R hR ro g) J K
    (fun j => (hJ j).1) (fun j => (hJ j).2) (fun j => (hK j).1) (fun j => (hK j).2)
    hRank first
  let C := ((prefixFullComparison H hH ho).reversed.followedBy endComparison).followedBy
    ((prefixFullComparison R hR ro).pulled pulseProjection)
  exact ⟨C.fiber, C.forward, C.reverse, C.homeomorph, fun _ => rfl, fun _ => rfl⟩

#print axioms exists_held_kernel_comparison

end Cylinder
end CriticalEmbedding.NewBatch05
