import CriticalEmbedding.Coefficients.NativeFrozenNormalEpi
import CriticalEmbedding.Foundations.Phase1.NormalGeometry
import CriticalEmbedding.NewBatch05.ChecksMaterialFloor
import CriticalEmbedding.NewBatch05.TorusSmoothness
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The physical held row and its frozen normal reading

The integer-character held row is smooth on material points, the normalized pulse
interval and the torus of radian angles. Restricting the normal reading to the
true frozen kernel uses the kernel and normal bundles' original smooth atlases.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Matrix Set Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.NewBatch05

open Coefficients Coefficients.FlagStarRows Coefficients.FlagStarRows.HeldHomotopy
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance closedSquare {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _

private local instance nativeSquareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private local instance nativeSquareInner {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : InnerProductSpace ℝ (SymmetricSquare U) :=
  Submodule.instQuotientInnerProductSpace (symmetricSquareRelations U)

private abbrev AM := EuclideanSpace ℝ (Fin 1)
private local instance : ChartedSpace AM Real.Angle := realAngleChartedSpace
private local instance (P : Type*) [Fintype P] : ChartedSpace (P → AM) (P → Real.Angle) :=
  freeFiniteProductChartedSpace (fun _ : P => AM) (fun _ : P => Real.Angle)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M] {pos : 0<n}

local notation "GM" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,GM)
local notation "F" => SymmetricSquare GM
local notation "V" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Ang" => Fin (n/20) → Real.Angle
local notation "IT" => 𝓘(ℝ, Fin (n/20) → AM)
local notation "Z" => (M × unitInterval) × (Fin (n/20) → Real.Angle)
local notation "IZ" => ModelWithCorners.prod (ModelWithCorners.prod IM (𝓡∂ 1)) IT

private local instance nativeOldNorm (x : M) : NormedAddCommGroup (V x) :=
  inferInstanceAs (NormedAddCommGroup F)
private local instance nativeOldSpace (x : M) : NormedSpace ℝ (V x) :=
  inferInstanceAs (NormedSpace ℝ F)
private local instance nativeCoreSmooth : (stressBundleCore IM M).IsContMDiff IM ∞ :=
  stressBundleCore_isContMDiff IM M
private abbrev nativeMatProjection : ContMDiffMap IZ IM Z M ∞ :=
  ⟨fun z => z.1.1, contMDiff_fst.comp contMDiff_fst⟩
local notation "pZ" => nativeMatProjection (n:=n) (M:=M)
local notation "VZ" => (pZ : Z → M) *ᵖ V
private local instance nativePulledNorm (u : Z) : NormedAddCommGroup (VZ u) :=
  inferInstanceAs (NormedAddCommGroup (V u.1.1))
private local instance nativePulledSpace (u : Z) : NormedSpace ℝ (VZ u) :=
  inferInstanceAs (NormedSpace ℝ (V u.1.1))
private local instance : FiberBundle F VZ := FiberBundle.pullback (B':=Z) («F»:=F) (E:=V) pZ
private local instance : VectorBundle ℝ F VZ := VectorBundle.pullback (B':=Z) (𝕜:=ℝ) («F»:=F) (E:=V) pZ

local notation "RowModel" q:max => EuclideanSpace ℝ (Fin q)
local notation "FixedModel" q:max =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (RowModel q)))
local notation "G" => KernelAtlasModel (ReferenceAmbient n) (StrongDual ℝ GM)

set_option maxHeartbeats 1600000 in
private theorem nativeSquareRow_smooth (s : M → ℝ) (hs : ContMDiff IM 𝓘(ℝ,ℝ) ∞ s) :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,F →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] ℝ)
        (E := fun y => V y →L[ℝ] (Bundle.Trivial M ℝ) y) x
        (NativeStress.originalSquare (I := IM) x (mvfderiv IM s x))) := by
  let b : Module.Basis (Fin n) ℝ GM := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  intro c
  apply Phase1.contMDiffAt_bundleHom_of_frame_evaluations (I := IM) (S := F) (T := ℝ)
    («F» := V) (D := Bundle.Trivial M ℝ)
    (fun x : M => NativeStress.originalSquare (I := IM) x (mvfderiv IM s x)) c
  intro v
  apply (Bundle.contMDiffAt_section c).mpr
  let vY := NativeStress.coordinateEquiv b v
  change ContMDiffAt IM 𝓘(ℝ,ℝ) ∞
    (fun x => NativeStress.originalSquare (I := IM) x (mvfderiv IM s x)
      ((trivializationAt F V c).symmL ℝ x v)) c
  have hc : c ∈ (extChartAt IM c).source := mem_extChartAt_source (I := IM) c
  have ht := (isOpen_extChartAt_target (I := IM) c).mem_nhds ((extChartAt IM c).map_source hc)
  have he : ContMDiffAt IM 𝓘(ℝ,GM) ∞ (extChartAt IM c) c :=
    contMDiffAt_extChartAt (I := IM) (x := c)
  have hv : ContDiffAt ℝ ∞ (fun y : GM => heldChartSquare (I := IM) b c s y vY) (extChartAt IM c c) :=
    ((heldChartSquare_smooth b c s hs).contDiffAt ht).clm_apply (contDiffAt_const (c := vY))
  apply (hv.comp_contMDiffAt he).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := IM) c).mem_nhds hc] with x hx
  change NativeStress.originalSquare (I := IM) x (mvfderiv IM s x)
      ((trivializationAt F V c).symmL ℝ x v) = heldChartSquare (I := IM) b c s (extChartAt IM c x) vY
  simpa only [vY, originalStressFrame_apply, ContinuousLinearEquiv.symm_apply_apply] using
    (heldChartSquare_original b c s hs x hx vY).symm

private theorem nativePublicCosSin {R U : Type*} [Fintype R] [Fintype U]
    (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20)) (elem : Fin 2 → Bank n × R → ℤ)
    (a : Fin 2) (l : Fin (count n)) (i : Fin 2) :
    ContMDiff IT 𝓘(ℝ,ℝ) ∞ (fun φ : Ang => (publicAngle axis elem a l i φ).cos) ∧
    ContMDiff IT 𝓘(ℝ,ℝ) ∞ (fun φ : Ang => (publicAngle axis elem a l i φ).sin) := by
  have hπ (pick : R → Fin (n/20)) : ContMDiff IT 𝓘(ℝ, R → AM) ∞
      (fun φ : Ang => fun j : R => φ (pick j)) := by
    rw [← free_finite_product_model_eq (fun _ : R => AM),
      ← free_finite_product_model_eq (fun _ : Fin (n/20) => AM)]
    apply contMDiff_pi_iff.mpr
    intro j
    exact contMDiff_apply (Ii := fun _ : Fin (n/20) => 𝓡 1)
      (Mi := fun _ : Fin (n/20) => Real.Angle) (i := pick j)
  have hχ := (contMDiff_integerRowCharacter_and_torusPolynomial R ∞).1
    (fun j : R => elem a (.inr (l,i),j))
  unfold publicAngle
  exact ⟨hχ.2.1.comp (hπ _), hχ.2.2.comp (hπ _)⟩

private theorem nativePhysicalPulse_smooth {lo hi : ℝ} (hseg : lo < hi) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞
      (fun t : unitInterval => ((iccHomeoI lo hi hseg).symm t : ℝ)) := by
  letI : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ,ℝ) ∞ (fun t : unitInterval => (t : ℝ)) :=
    contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)
  simpa only [iccHomeoI_symm_apply_coe, Pi.mul_def, Pi.add_def] using
    ((contMDiff_const (c := hi-lo)).mul ht).add (contMDiff_const (c := lo))

private abbrev nativeNormalReadAmbient
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (f : M → ReferenceAmbient n)
    (T : (Probe (I := IM) (M := M) «D».atlas → ℝ) →L[ℝ] ReferenceAmbient n) (x : M) :
    V x →L[ℝ] ReferenceAmbient n :=
  (normalSpace (I := IM) f x).starProjection.comp (T.comp (originalProbes (I := IM) (M := M) «D».atlas x))

set_option maxHeartbeats 1600000 in
private theorem nativeNormalReadAmbient_contMDiff
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (f : M → ReferenceAmbient n)
    (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (T : (Probe (I := IM) (M := M) «D».atlas → ℝ) →L[ℝ] ReferenceAmbient n) :
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,F →L[ℝ] ReferenceAmbient n)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] ReferenceAmbient n)
        (E := fun y => V y →L[ℝ] (Bundle.Trivial M (ReferenceAmbient n)) y)
        x (nativeNormalReadAmbient «D» f T x)) := by
  let b : Module.Basis (Fin n) ℝ GM := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  intro c
  apply contMDiffAt_bundleHom_of_frame_evaluations («I» := IM) (k := ∞)
    (S := F) (T := ReferenceAmbient n) («F» := V) (D := Bundle.Trivial M (ReferenceAmbient n))
    (nativeNormalReadAmbient «D» f T) c
  intro v
  apply (contMDiffAt_section c).mpr
  change ContMDiffAt IM 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x : M =>
    nativeNormalReadAmbient «D» f T x ((trivializationAt F V c).symmL ℝ x v)) c
  have hp : ContMDiffAt IM 𝓘(ℝ,StressCoordinateModel n →L[ℝ] (Probe (I := IM) (M := M) «D».atlas → ℝ)) ∞
      (fun x : M => chartProbes (I := IM) (M := M) «D».atlas b c (extChartAt IM c x)) c :=
    ((chartProbes_smooth (I := IM) (M := M) «D».atlas b c).contDiffAt
      ((isOpen_extChartAt_target (I := IM) c).mem_nhds (mem_extChartAt_target c))).comp_contMDiffAt
        (contMDiffAt_extChartAt (I := IM) (x := c))
  have hu := T.contDiff.comp_contMDiffAt
    (hp.clm_apply (contMDiffAt_const (c := NativeStress.coordinateEquiv b v)))
  apply (((smooth_immersion_normal_projection f hf hinj) c).clm_apply hu).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := IM) c).mem_nhds (mem_extChartAt_source c)] with x hx
  have hh := chartProbes_original (I := IM) (M := M) «D».atlas b c x hx (NativeStress.coordinateEquiv b v)
  rw [originalStressFrame_apply, ContinuousLinearEquiv.symm_apply_apply] at hh
  exact congrArg (fun u => (normalSpace (I := IM) f x).starProjection (T u)) hh.symm

attribute [local instance] normalCotangentModelInner

private local instance nativeReadCotangentNorm (x : M) :
    NormedAddCommGroup (StrongDual ℝ (TangentSpace IM x)) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual ℝ GM))

private local instance nativeReadCotangentSpace (x : M) :
    NormedSpace ℝ (StrongDual ℝ (TangentSpace IM x)) :=
  inferInstanceAs (NormedSpace ℝ (StrongDual ℝ GM))

set_option maxHeartbeats 1600000 in
private theorem nativeNormalRead_contMDiff
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (f : M → ReferenceAmbient n)
    (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (T : (Probe (I := IM) (M := M) «D».atlas → ℝ) →L[ℝ] ReferenceAmbient n) :
    let N := immersionNormalPrebundle (I := IM) f hf hinj
    letI := N.totalSpaceTopology
    letI := N.toFiberBundle
    letI := N.toVectorBundle
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,F →L[ℝ] G)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] G)
        (E := fun y => V y →L[ℝ] ↥(normalSpace (I := IM) f y)) x
        (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x)) := by
  let L := nativeNormalReadAmbient «D» f T
  let Pred := fun (K : M → Submodule ℝ (ReferenceAmbient n))
      (p : VectorPrebundle ℝ G (fun x => K x)) =>
    ∀ hc : ∀ x w, L x w ∈ K x,
      letI := p.totalSpaceTopology
      letI := p.toFiberBundle
      letI := p.toVectorBundle
      ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,F →L[ℝ] G)) ∞
        (fun x => TotalSpace.mk' (F →L[ℝ] G) (E := fun y => V y →L[ℝ] K y)
          x ((L x).codRestrict (K x) (hc x)))
  have hn : Pred (normalSpace (I := IM) f) (immersionNormalPrebundle f hf hinj) := by
    apply immersionNormalPrebundle_induction f hf hinj Pred
    intro hc
    exact bundleKernelCodRestrict_contMDiff IM (ReferenceAmbient n) (StrongDual ℝ GM)
      (Bundle.Trivial M (ReferenceAmbient n)) (fun x => StrongDual ℝ (TangentSpace IM x))
      (immersionNormalRow (I := IM) f) (contMDiff_immersionNormalRow f hf)
      (fun x => immersionNormalRow_surjective f x (hinj x)) F V L hc
      (nativeNormalReadAmbient_contMDiff «D» f hf hinj T)
  have hm : ∀ x w, L x w ∈ normalSpace (I := IM) f x := fun x w =>
    (normalSpace (I := IM) f x).starProjection_apply_mem _
  have heq : FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T = (fun x =>
      (L x).codRestrict (normalSpace (I := IM) f x) (hm x)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    rfl
  rw [heq]
  exact hn hm

set_option maxHeartbeats 1600000 in
private theorem nativeFixedKernelNormalRead_contMDiff
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (f : M → ReferenceAmbient n)
    (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (T : (Probe (I := IM) (M := M) «D».atlas → ℝ) →L[ℝ] ReferenceAmbient n)
    (H₀ : (x : M) → V x →L[ℝ] (RowModel («D».beforePulse+1)))
    (h₀ : ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,F →L[ℝ] (RowModel («D».beforePulse+1)))) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] (RowModel («D».beforePulse+1)))
        (E := fun y => V y →L[ℝ] (Bundle.Trivial M (RowModel («D».beforePulse+1))) y) x (H₀ x)))
    (ho₀ : ∀ x, Surjective (H₀ x)) :
    let B₀ := euclideanModelPrebundle (bundleKernelPrebundle F (RowModel («D».beforePulse+1)) IM V (Bundle.Trivial M (RowModel («D».beforePulse+1))) H₀ h₀ ho₀)
    letI := B₀.totalSpaceTopology
    letI := B₀.toFiberBundle
    letI := B₀.toVectorBundle
    let N := immersionNormalPrebundle (I := IM) f hf hinj
    letI := N.totalSpaceTopology
    letI := N.toFiberBundle
    letI := N.toVectorBundle
    ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,(FixedModel («D».beforePulse+1)) →L[ℝ] G)) ∞ (fun x => TotalSpace.mk' ((FixedModel («D».beforePulse+1)) →L[ℝ] G)
      (E := fun y => (H₀ y).ker →L[ℝ] ↥(normalSpace (I := IM) f y)) x
      ((FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x).comp (H₀ x).ker.subtypeL)) := by
  let K := fun x => (H₀ x).ker
  let a₀ := bundleKernelPrebundle F (RowModel («D».beforePulse+1)) IM V (Bundle.Trivial M (RowModel («D».beforePulse+1))) H₀ h₀ ho₀
  let a := euclideanModelPrebundle a₀
  let _ : TopologicalSpace (TotalSpace (FixedModel («D».beforePulse+1)) (fun x => K x)) := a.totalSpaceTopology
  let _ : FiberBundle (FixedModel («D».beforePulse+1)) (fun x => K x) := a.toFiberBundle
  let _ : VectorBundle ℝ (FixedModel («D».beforePulse+1)) (fun x => K x) := a.toVectorBundle
  let N := immersionNormalPrebundle (I := IM) f hf hinj
  let _ := N.totalSpaceTopology
  let _ := N.toFiberBundle
  let _ := N.toVectorBundle
  let rows := fun x => (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x).comp (H₀ x).ker.subtypeL
  have hn := nativeNormalRead_contMDiff «D» f hf hinj T
  have hraw :
      letI := a₀.totalSpaceTopology
      letI := a₀.toFiberBundle
      letI := a₀.toVectorBundle
      ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,KernelAtlasModel F (RowModel («D».beforePulse+1)) →L[ℝ] G)) ∞ (fun x =>
        TotalSpace.mk' (KernelAtlasModel F (RowModel («D».beforePulse+1)) →L[ℝ] G)
          (E := fun y => (H₀ y).ker →L[ℝ] ↥(normalSpace (I := IM) f y)) x (rows x)) := by
    let _ := a₀.totalSpaceTopology
    let _ := a₀.toFiberBundle
    let _ := a₀.toVectorBundle
    let _ := bundleKernelPrebundle_isContMDiff F (RowModel («D».beforePulse+1)) IM V (Bundle.Trivial M (RowModel («D».beforePulse+1))) H₀ h₀ ho₀
    let _ : ContMDiffVectorBundle ∞ (KernelAtlasModel F (RowModel («D».beforePulse+1))) (fun x => K x) IM :=
      a₀.contMDiffVectorBundle (n := ∞) IM
    exact contMDiff_bundle_comp (S := KernelAtlasModel F (RowModel («D».beforePulse+1))) (T := F) (U := G)
      («F» := fun x => K x) (D := V) («G» := fun x => ↥(normalSpace (I := IM) f x))
      (fun x => (H₀ x).ker.subtypeL) (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T)
      (bundleKernelSubtype_contMDiff IM F (RowModel («D».beforePulse+1)) V (Bundle.Trivial M (RowModel («D».beforePulse+1))) H₀ h₀ ho₀) hn
  exact recoord_hom_source_contMDiff («W» := G) (D := fun x => ↥(normalSpace (I := IM) f x))
    IM a₀ (kernelModelEuclidean _) rows hraw

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

set_option maxHeartbeats 3200000 in
private theorem nativeIntegerHeld_contMDiff
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) {lo hi : ℝ}
    (hseg : lo < hi)
    (hraw : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n)))
        ds (fun (x : M) (i : Fin («D».beforePulse+1)) =>
          restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε)) :
    let Hold : (k : PaidMark n M lo hi) → V k.1 →L[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
      originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
    let mark : Z → PaidMark n M lo hi := fun u => (u.1.1,u.2,(iccHomeoI lo hi hseg).symm u.1.2)
    let e := kernelModelEuclidean («D».beforePulse+1)
    ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ,F →L[ℝ] (RowModel («D».beforePulse+1)))) ∞ (fun u : Z => TotalSpace.mk' (F →L[ℝ] (RowModel («D».beforePulse+1)))
      (E := fun s => VZ s →L[ℝ] (Bundle.Trivial Z (RowModel («D».beforePulse+1))) s) u (e.toContinuousLinearMap.comp (Hold (mark u)))) := by
  classical
  intro Hold mark e
  apply (contMDiff_bundleHom_iff_totalSpace («F» := F) («G» := (RowModel («D».beforePulse+1)))
    (U := VZ) («V» := Bundle.Trivial Z (RowModel («D».beforePulse+1))) (I := IZ)
    (fun u : Z => e.toContinuousLinearMap.comp (Hold (mark u)))).mpr
  let Y := TotalSpace F VZ
  let IY := ModelWithCorners.prod IZ 𝓘(ℝ,F)
  let x (y : Y) : M := y.proj.1.1
  let t (y : Y) : ℝ := ((iccHomeoI lo hi hseg).symm y.proj.1.2 : ℝ)
  let φ (y : Y) : Ang := y.proj.2
  have hz : ContMDiff IY IZ ∞ (fun y : Y => y.proj) := Bundle.contMDiff_proj VZ
  have hx : ContMDiff IY IM ∞ x := (pZ).contMDiff.comp hz
  have hφ : ContMDiff IY IT ∞ φ := contMDiff_snd.comp hz
  have ht : ContMDiff IY 𝓘(ℝ,ℝ) ∞ t :=
    (nativePhysicalPulse_smooth hseg).comp ((contMDiff_snd.comp contMDiff_fst).comp hz)
  have hlift : ContMDiff IY (ModelWithCorners.prod IM 𝓘(ℝ,F)) ∞
      (fun y : Y => Pullback.lift (pZ : Z → M) y) :=
    ((contMDiff_into_pullback_iff («F» := F) (E := V) IY pZ (fun y : Y => y)).mp contMDiff_id).2
  let square (s : M → ℝ) (y : Y) : ℝ :=
    NativeStress.originalSquare (I := IM) (x y) (mvfderiv IM s (x y)) y.snd
  have hsquare (s : M → ℝ) (hs : ContMDiff IM 𝓘(ℝ,ℝ) ∞ s) :
      ContMDiff IY 𝓘(ℝ,ℝ) ∞ (square s) := by
    have h := (contMDiff_bundleHom_iff_totalSpace («F» := F) («G» := ℝ)
      (U := V) («V» := Bundle.Trivial M ℝ) (I := IM)
      (fun x => NativeStress.originalSquare (I := IM) x (mvfderiv IM s x))).mp
        (nativeSquareRow_smooth s hs)
    intro y
    exact (Bundle.contMDiffAt_totalSpace.mp ((h.comp hlift) y)).2
  let layout := (CoupledQuint.measuring pos «D».name
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n)))
  let base := (fun (x : M) (i : Fin («D».beforePulse+1)) =>
          restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x)
  let solv (j : Fin («D».beforePulse+1)) (w : M) := solvedScalarFamily layout ds base ε w j
  have hsolv (j) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (solv j) :=
    (ContinuousLinearMap.proj j : (Fin («D».beforePulse+1) → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hsol
  let axis := fundedTorusAxis n
  let pub := publicScalar (I₀ := Fin «D».ordinaryCount) (M := M) (n := n) (pos := pos) (Nmin := Nmin) axis z raw
  have hpub (a l i) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (pub a l i) :=
    linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  let α (a l i) (y : Y) := publicAngle axis z.elementary a l i (φ y)
  have hc (a l i) : ContMDiff IY 𝓘(ℝ,ℝ) ∞ (fun y => (α a l i y).cos) :=
    (nativePublicCosSin axis z.elementary a l i).1.comp hφ
  have hs (a l i) : ContMDiff IY 𝓘(ℝ,ℝ) ∞ (fun y => (α a l i y).sin) :=
    (nativePublicCosSin axis z.elementary a l i).2.comp hφ
  let harm (a l) (y : Y) :=
    -(α a l 0 y).cos * square (pub a l 0) y +
      -(α a l 1 y).cos * square (pub a l 1) y +
      -(α a l 0 y + α a l 1 y).cos * square (pub a l 0 + pub a l 1) y
  have hharm (a l) : ContMDiff IY 𝓘(ℝ,ℝ) ∞ (harm a l) := by
    have hadd : ContMDiff IY 𝓘(ℝ,ℝ) ∞ (fun y => (α a l 0 y + α a l 1 y).cos) := by
      simp only [Real.Angle.cos_add]
      exact ((hc a l 0).mul (hc a l 1)).sub ((hs a l 0).mul (hs a l 1))
    exact ((((hc a l 0).neg.mul (hsquare _ (hpub a l 0))).add
      ((hc a l 1).neg.mul (hsquare _ (hpub a l 1)))).add
      (hadd.neg.mul (hsquare _ ((hpub a l 0).add (hpub a l 1)))))
  let recv := fundedReceiver «D».name
  let coeff := restoredMasterCode (n := n) (q := «D».beforePulse+1) (m := colors n)
    (I₀ := Fin «D».ordinaryCount) (pos := pos) (Nmin := Nmin) z «D».name recv (rowCode code)
  have hplain : ContMDiff IY 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
      (fun y : Y => (Hold (mark y.proj)) y.snd) := by
    apply contMDiff_pi_module_iff.mpr
    intro j
    have hdiag : ContMDiff IY 𝓘(ℝ,ℝ) ∞
        (fun y => pulseDiagonal (Fin.last «D».beforePulse) (t y) j) := by
      by_cases hj : j = Fin.last «D».beforePulse
      · simpa only [pulseDiagonal, if_pos hj] using ht
      · simp only [pulseDiagonal, if_neg hj]
        exact contMDiff_const
    have hamp : ContMDiff IY 𝓘(ℝ,ℝ) ∞ (fun y => siteAmplitude upperSiteLabel d j (x y)) :=
      (siteAmplitude_contMDiff upperSiteLabel d hd j).comp hx
    have hsum : ContMDiff IY 𝓘(ℝ,ℝ) ∞ (fun y =>
        ∑ l, C.mulVec (coeff j) l * harm (recv j) l y) :=
      ContMDiff.sum (t := Finset.univ) (fun l _ =>
        (contMDiff_const (c := C.mulVec (coeff j) l)).mul (hharm (recv j) l))
    simp only [Hold, originalIntegerHeld, NativeStress.originalHeld, originalPublicHarmonic, paidPulse,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, smul_eq_mul, (show (CoupledQuint.measuring pos «D».name
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))).target = upperSiteLabel by rfl)]
    exact (hdiag.mul (hsquare _ (hsolv j))).add (((contMDiff_const (c := δ)).mul hamp).mul hsum)
  have hEuclidean : ContMDiff IY 𝓘(ℝ,(RowModel («D».beforePulse+1))) ∞ (fun y : Y => e ((Hold (mark y.proj)) y.snd)) :=
    e.contDiff.contMDiff.comp hplain
  intro y
  exact Bundle.contMDiffAt_totalSpace.mpr ⟨hz y, hEuclidean y⟩

set_option maxHeartbeats 3200000 in
/-- The actual integer held row is smooth, and the same fixed parameter gives a smooth
normal reading on its frozen kernel in the Euclidean-model kernel atlas. -/
theorem originalIntegerHeld_and_frozenNormalRead_contMDiff
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε : ℝ) {lo hi : ℝ}
    (hseg : lo < hi) (f : M → ReferenceAmbient n) (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (T : (Probe (I := IM) (M := M) «D».atlas → ℝ) →L[ℝ] ReferenceAmbient n)
    (hraw : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
      (solvedScalarFamily (CoupledQuint.measuring pos «D».name
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n)))
        ds (fun (x : M) (i : Fin («D».beforePulse+1)) =>
          restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
    (ho : ∀ k : PaidMark n M lo hi, Surjective
      (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε k)) :
    let Hold : (k : PaidMark n M lo hi) → V k.1 →L[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
      originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
    let mark : Z → PaidMark n M lo hi := fun u => (u.1.1,u.2,(iccHomeoI lo hi hseg).symm u.1.2)
    let e := kernelModelEuclidean («D».beforePulse+1)
    let H : (u : Z) → V u.1.1 →L[ℝ] (RowModel («D».beforePulse+1)) := fun u : Z => e.toContinuousLinearMap.comp (Hold (mark u))
    ∃ hH : ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ,F →L[ℝ] (RowModel («D».beforePulse+1)))) ∞ (fun u : Z => TotalSpace.mk' (F →L[ℝ] (RowModel («D».beforePulse+1)))
      (E := fun s => VZ s →L[ℝ] (Bundle.Trivial Z (RowModel («D».beforePulse+1))) s) u (H u)),
      let H₀ (x : M) := H ((x,0),0)
      let h₀ := (contMDiff_material_fixed_mark_rows («F» := F) («W» := (RowModel («D».beforePulse+1))) («V» := V)
        («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) H hH 0 0).1
      let B₀ := euclideanModelPrebundle (bundleKernelPrebundle F (RowModel («D».beforePulse+1)) IM V (Bundle.Trivial M (RowModel («D».beforePulse+1))) H₀ h₀
        (fun x => e.surjective.comp (ho (mark ((x,0),0)))))
      letI := B₀.totalSpaceTopology
      letI := B₀.toFiberBundle
      letI := B₀.toVectorBundle
      let N := immersionNormalPrebundle (I:=IM) f hf hinj
      letI := N.totalSpaceTopology
      letI := N.toFiberBundle
      letI := N.toVectorBundle
      ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,(FixedModel («D».beforePulse+1)) →L[ℝ] G)) ∞ (fun x => TotalSpace.mk' ((FixedModel («D».beforePulse+1)) →L[ℝ] G)
        (E:=fun u => (H₀ u).ker →L[ℝ] ↥(normalSpace (I:=IM) f u)) x
        ((FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x).comp (H₀ x).ker.subtypeL)) := by
  intro Hold mark e H
  have hH := nativeIntegerHeld_contMDiff (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε hseg hraw hd hsol
  refine ⟨hH, ?_⟩
  exact nativeFixedKernelNormalRead_contMDiff «D» f hf hinj T (fun x => H ((x,0),0))
    (contMDiff_material_fixed_mark_rows («F» := F) («W» := (RowModel («D».beforePulse+1))) («V» := V) («IM» := IM) (ID := 𝓡∂ 1)
      («IT» := IT) H hH 0 0).1 (fun x => e.surjective.comp (ho (mark ((x,0),0))))

end CriticalEmbedding.NewBatch05
