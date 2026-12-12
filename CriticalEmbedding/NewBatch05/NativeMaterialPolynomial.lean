import CriticalEmbedding.NewBatch05.NativeMaterialHom
import CriticalEmbedding.Coefficients.NativeEnlargedEndpoint
import CriticalEmbedding.Foundations.Phase1.ProjectionDerivative
import CriticalEmbedding.Installation.TangentLift
import CriticalEmbedding.NewBatch05.MaterialPolynomialApproximation
import CriticalEmbedding.NewBatch05.KernelRiemannianStructure
import CriticalEmbedding.NewBatch10.StabilizedNormalColumns
import CriticalEmbedding.Foundations.Phase1.ConstantRankKernelMetric
import CriticalEmbedding.Foundations.Phase1.StressGeometry

/-! # The material polynomial on a paid held window

For each sufficiently small positive coupling, a single polynomial on the true normal and
stress bundles retains half a common restricted-adjoint lower bound at all marked points.
The tangent metric determines the stress metric, and the normal fibers carry their ambient
Euclidean inner products.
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

open CriticalEmbedding.Installation.TerminalHaar

attribute [local instance] normalCotangentModelInner

private local instance : CompactSpace Real.Angle := CriticalEmbedding.Installation.TerminalHaar.compactAngle
private local instance : IsManifold (𝓡 1) ∞ Real.Angle := realAngle_isManifold ∞
private local instance : IsManifold IT ∞ Ang :=
  free_finite_product_isManifold (fun _ : Fin (n/20) => AM) (fun _ : Fin (n/20) => Real.Angle) ∞

local notation "AngIdx" => Fin (n/20)
local notation "Slow" => M × unitInterval
local notation "IK" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "Amb" => ReferenceAmbient n
local notation "G" => KernelAtlasModel Amb (StrongDual ℝ GM)
local notation "FG" => F →L[ℝ] G

private abbrev slowProjection : ContMDiffMap IK IM Slow M ∞ := ⟨Prod.fst, contMDiff_fst⟩
local notation "πM" => slowProjection (n := n) (M := M)

set_option maxHeartbeats 1600000 in
private def nativeNormalMetric (f : M → Amb) (hf : ContMDiff IM 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x)) :
    let N := immersionNormalPrebundle (I := IM) f hf hinj
    letI := N.totalSpaceTopology
    letI := N.toFiberBundle
    letI := N.toVectorBundle
    ContMDiffRiemannianMetric IM ∞ G (fun x : M => ↥(normalSpace (I := IM) f x)) := by
  let N := immersionNormalPrebundle (I := IM) f hf hinj
  let _ := N.totalSpaceTopology
  let _ := N.toFiberBundle
  let _ := N.toVectorBundle
  let _ : N.IsContMDiff IM ∞ := immersionNormalPrebundle_isContMDiff f hf hinj
  let _ := N.contMDiffVectorBundle (n := ∞) IM
  let L (x : M) := (normalSpace (I := IM) f x).subtypeL
  have hL := (contMDiff_bundleHom_iff_totalSpace («F» := G) («G» := Amb)
    (U := fun x : M => ↥(normalSpace (I := IM) f x)) («V» := Bundle.Trivial M Amb)
    (I := IM) (k := ∞) L).mpr
      (NewBatch10.contMDiff_normalTotalInclusion (n := n) (m := 2*n-1) f hf hinj)
  exact smoothSubmoduleRiemannianMetric (IB := IM) (S := Amb) (J := G) («V» := Bundle.Trivial M Amb)
    (fun x : M => normalSpace (I := IM) f x)
    (compatibleSmoothMetric (I := IM) («F» := Amb) (E := Bundle.Trivial M Amb)) hL

local notation "RowModel" q:max => EuclideanSpace ℝ (Fin q)
set_option quotPrecheck false in
local notation "Eν" fn:max => (fun x : M => ↥(normalSpace (I := IM) fn x))
local notation "EZ" fn:max => (pZ : Z → M) *ᵖ (Eν fn)
local notation "Us" fn:max => (πM : Slow → M) *ᵖ (fun x : M => V x →L[ℝ] (Eν fn) x)

private local instance pulledNormalNorm (f : M → Amb) (u : Z) : NormedAddCommGroup ((EZ f) u) :=
  inferInstanceAs (NormedAddCommGroup ((Eν f) u.1.1))
private local instance pulledNormalSpace (f : M → Amb) (u : Z) : NormedSpace ℝ ((EZ f) u) :=
  inferInstanceAs (NormedSpace ℝ ((Eν f) u.1.1))

private theorem paidDimension («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (basis : Module.Basis (Fin n) ℝ GM) (hn : 4 ≤ n) :
    Module.finrank ℝ GM + Module.finrank ℝ (AngIdx → AM) <
      Module.finrank ℝ F - («D».beforePulse + 1) := by
  have hGM : Module.finrank ℝ GM = n := finrank_euclideanSpace_fin
  have hGT : Module.finrank ℝ (AngIdx → AM) = n / 20 := by
    rw [Module.finrank_pi_fintype ℝ (M := fun _ : AngIdx => AM)]
    simp [AM, finrank_euclideanSpace_fin]
  have hF : Module.finrank ℝ F = (n + 1).choose 2 :=
    (NativeStress.coordinateEquiv basis).toLinearEquiv.finrank_eq.trans
      (show Module.finrank ℝ (StressCoordinateModel n) = (n+1).choose 2 from finrank_euclideanSpace_fin)
  rw [hGM, hGT, hF, «D».heldCount]
  have hcount := stressHeldCount pos
  omega

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private abbrev fiberUniformity (U : Type*) [NormedAddCommGroup U] : UniformSpace U :=
  inferInstance

private theorem completeFiber (U : Type*) [normU : NormedAddCommGroup U]
    [ipU : InnerProductSpace ℝ U] [FiniteDimensional ℝ U] : CompleteSpace U :=
  FiniteDimensional.complete ℝ U

local notation "HeldModel" q:max =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ (RowModel q)))

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 6200000 in
/-- The projection, extension and Fourier comparison only use an abstract smooth
surjective row. In particular no coordinate of the integer program needs to reduce. -/
private theorem nativeAbstractRowPolynomial
    (q : ℕ) (g : ContMDiffRiemannianMetric IM ∞ GM (TangentSpace IM : M → Type _))
    (f : M → Amb) (hf : ContMDiff IM 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (H : (u : Z) → V u.1.1 →L[ℝ] (RowModel q))
    (hoH : ∀ u, Surjective (H u))
    (hH : ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ,F →L[ℝ] (RowModel q))) ∞
      (fun u : Z => TotalSpace.mk' (F →L[ℝ] (RowModel q))
        (E := fun s => VZ s →L[ℝ] (Bundle.Trivial Z (RowModel q)) s) u (H u)))
    (dim : Module.finrank ℝ GM + Module.finrank ℝ (AngIdx → AM) < Module.finrank ℝ F - q)
    (paid : (u : Z) → V u.1.1 → Prop)
    (hpaid : ∀ (u : Z) (w : (H u).ker), paid u w.val)
    {B : Type*} (read : B → (x : M) → V x →L[ℝ] (Eν f) x) (T : B)
    (hR : let H₀ (x : M) := H ((x,0),0)
          let h₀ := (contMDiff_material_fixed_mark_rows («F» := F) («W» := (RowModel q))
            («V» := V) («IM» := IM) (ID := 𝓡∂ 1) («IT» := IT) H hH 0 0).1
          let B₀ := euclideanModelPrebundle
            (bundleKernelPrebundle F (RowModel q) IM V (Bundle.Trivial M (RowModel q)) H₀ h₀
              (fun x => hoH ((x,0),0)))
          letI := B₀.totalSpaceTopology
          letI := B₀.toFiberBundle
          letI := B₀.toVectorBundle
          let N := immersionNormalPrebundle (I:=IM) f hf hinj
          letI := N.totalSpaceTopology
          letI := N.toFiberBundle
          letI := N.toVectorBundle
          ContMDiff IM (ModelWithCorners.prod IM 𝓘(ℝ,(HeldModel q) →L[ℝ] G)) ∞
            (fun x => TotalSpace.mk' ((HeldModel q) →L[ℝ] G)
              (E:=fun u => (H₀ u).ker →L[ℝ] ↥(normalSpace (I:=IM) f u)) x
              ((read T x).comp (H₀ x).ker.subtypeL)))
    (honto : ∀ x : M, Surjective ((read T x).comp (H ((x,0),0)).ker.subtypeL)) :
    let Npre := immersionNormalPrebundle (I := IM) f hf hinj
    letI := Npre.totalSpaceTopology
    letI := Npre.toFiberBundle
    letI := Npre.toVectorBundle
    letI : FiberBundle G (EZ f) := FiberBundle.pullback (B' := Z) («F» := G) (E := (Eν f)) pZ
    letI : VectorBundle ℝ G (EZ f) := VectorBundle.pullback (B' := Z) (𝕜 := ℝ) («F» := G) (E := (Eν f)) pZ
    letI : FiberBundle FG (Us f) := FiberBundle.pullback (B' := Slow) («F» := FG)
      (E := fun x : M => V x →L[ℝ] (Eν f) x) πM
    let gS := stressRiemannianMetric g
    let gN := nativeNormalMetric f hf hinj
    let gZ := pullbackRiemannianMetric gS pZ
    let H₀ (x : M) := H ((x,0),0)
    let Pker (u : Z) := (bundleMetricProjection gZ (RowModel (q)) (D := Bundle.Trivial Z (RowModel (q))) H u).codRestrict
      (H u).ker (bundleMetricProjection_mem gZ (RowModel (q)) (D := Bundle.Trivial Z (RowModel (q))) H u (hoH u))
    ∃ (T : B) (S : (u : Z) → (H u).ker ≃L[ℝ] (H₀ u.1.1).ker)
      (Dstar : (u : Z) → (Eν f) u.1.1 →L[ℝ] (H u).ker) (κ : ℝ),
      let R (x : M) := (read T x).comp (H₀ x).ker.subtypeL
      let A (u : Z) : V u.1.1 →L[ℝ] (Eν f) u.1.1 := ((R u.1.1).comp (S u).toContinuousLinearMap).comp (Pker u)
      (∀ x, Surjective (R x)) ∧ 0 < κ ∧
      ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FG)) ∞ (fun u =>
        TotalSpace.mk' FG (E := fun v => VZ v →L[ℝ] (EZ f) v) u (A u)) ∧
      (∀ (u : Z) (w : (H u).ker), A u w.val = R u.1.1 (S u w)) ∧
      (∀ (u : Z) (y : (Eν f) u.1.1) (w : (H u).ker),
        gS.inner u.1.1 (Dstar u y).val w.val = gN.inner u.1.1 y (A u w.val)) ∧
      (∀ (u : Z) (y : (Eν f) u.1.1), κ * Real.sqrt (gN.inner u.1.1 y y) ≤
        Real.sqrt (gS.inner u.1.1 (Dstar u y).val (Dstar u y).val)) ∧
      ∃ (m' : ℕ) (τ : Fin m' → Ang)
        (p : Fin m' → ((AngIdx → ℤ) →₀ ℝ) × ((AngIdx → ℤ) →₀ ℝ)) (freqs : Finset (AngIdx → ℤ)),
        let a (l : AngIdx → ℤ) (k : Slow) : V k.1 →L[ℝ] (Eν f) k.1 :=
          ∑ j, (p j).1 l • A (k, τ j)
        let d' (l : AngIdx → ℤ) (k : Slow) : V k.1 →L[ℝ] (Eν f) k.1 :=
          ∑ j, (p j).2 l • A (k, τ j)
        let Q (k : Slow) (φ : Ang) : V k.1 →L[ℝ] (Eν f) k.1 :=
          ∑ l ∈ freqs, ((integerRowCharacter l φ).cos • a l k + (integerRowCharacter l φ).sin • d' l k)
        (∀ j, (p j).1.support ⊆ freqs ∧ (p j).2.support ⊆ freqs) ∧
        (∀ j, ContMDiff IT 𝓘(ℝ, ℝ) ω (torusPolynomial (p j))) ∧
        (∀ l : AngIdx → ℤ,
          ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞ (fun k => TotalSpace.mk' FG (E := (Us f)) k (a l k)) ∧
          ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞ (fun k => TotalSpace.mk' FG (E := (Us f)) k (d' l k))) ∧
        ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FG)) ∞ (fun u : Z =>
          TotalSpace.mk' FG (E := fun v => VZ v →L[ℝ] (EZ f) v) u (Q u.1 u.2)) ∧
        (∀ (k : Slow) (φ : Ang), Q k φ = ∑ j, torusPolynomial (p j) φ • A (k, τ j)) ∧
        (letI : RiemannianBundle V := ⟨gS.toContinuousRiemannianMetric.toRiemannianMetric⟩
         letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
           Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
             (E := V) x
         letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
           Bundle.instInnerProductSpaceReal (E := V) x
         letI : RiemannianBundle (Eν f) := ⟨gN.toContinuousRiemannianMetric.toRiemannianMetric⟩
         letI normalNorm : ∀ x, NormedAddCommGroup ((Eν f) x) := fun x =>
           Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
             (E := (Eν f)) x
         letI : ∀ x, SeminormedAddCommGroup ((Eν f) x) := fun x =>
           (normalNorm x).toSeminormedAddCommGroup
         letI normalInner : ∀ x, @InnerProductSpace ℝ ((Eν f) x) _ (normalNorm x).toSeminormedAddCommGroup := fun x =>
           Bundle.instInnerProductSpaceReal (E := (Eν f)) x
         letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
         letI : ∀ x, FiniteDimensional ℝ ((Eν f) x) := fun x => VectorBundle.finiteDimensional ℝ G (Eν f) x
         letI : ∀ x, @CompleteSpace ((Eν f) x) (@fiberUniformity _ (normalNorm x)) :=
           fun x => completeFiber ((Eν f) x) (normU := normalNorm x) (ipU := normalInner x)
         let Qker (u : Z) : (H u).ker →L[ℝ] (Eν f) u.1.1 := (Q u.1 u.2).comp (H u).ker.subtypeL
         ∃ r : C(Z, ℝ), (∀ u : Z, r u = ‖Q u.1 u.2 - A u‖) ∧
           (∀ (k : Slow) (φ : Ang), ‖Q k φ - A (k, φ)‖ < κ / 2) ∧ ‖r‖ < κ / 2 ∧
           ∀ u : Z, (∀ y : (Eν f) u.1.1, (κ / 2) * Real.sqrt (gN.inner u.1.1 y y) ≤
             Real.sqrt (gS.inner u.1.1 ((Qker u).adjoint y).val ((Qker u).adjoint y).val)) ∧
             Surjective (Qker u) ∧ Surjective (Q u.1 u.2) ∧
             ∀ y : (Eν f) u.1.1, ∃ w : V u.1.1, paid u w ∧ Q u.1 u.2 w = y) := by
  classical
  let Npre := immersionNormalPrebundle (I := IM) f hf hinj
  let _ := Npre.totalSpaceTopology
  let _ := Npre.toFiberBundle
  let _ := Npre.toVectorBundle
  let _ : Npre.IsContMDiff IM ∞ := immersionNormalPrebundle_isContMDiff f hf hinj
  let _ := Npre.contMDiffVectorBundle (n := ∞) IM
  let _ : FiberBundle G (EZ f) := FiberBundle.pullback (B' := Z) («F» := G) (E := (Eν f)) pZ
  let _ : VectorBundle ℝ G (EZ f) := VectorBundle.pullback (B' := Z) (𝕜 := ℝ) («F» := G) (E := (Eν f)) pZ
  let _ : FiberBundle FG (Us f) := FiberBundle.pullback (B' := Slow) («F» := FG)
    (E := fun x : M => V x →L[ℝ] (Eν f) x) πM
  let gS := stressRiemannianMetric g
  let gN := nativeNormalMetric f hf hinj
  let H₀ (x : M) := H ((x,0),0)
  let R (x : M) := (read T x).comp (H₀ x).ker.subtypeL
  obtain ⟨S, extended⟩ := ChecksMaterialFloor.original_material_extension_with_uniform_floor
    («GM» := GM) (GT := AngIdx → AM) (Θ := Ang) (q := q)
    («F» := F) («G» := G) («V» := V) (E := (Eν f))
    H hH hoH (0 : unitInterval) (0 : Ang) gS dim
  have rows := extended.2.2.choose_spec.2.2
  obtain ⟨Dstar, hpair, regular⟩ := rows R (pullbackRiemannianMetric gN pZ).toContinuousRiemannianMetric
  obtain ⟨hA, hrest, κ, hκ, hfloor⟩ := regular hR honto
  refine ⟨T, S, Dstar, κ, ?_⟩
  intro R₀ A
  refine ⟨honto, hκ, hA, hrest, hpair, hfloor, ?_⟩
  as_aux_lemma =>
    obtain ⟨m', τ, p, freqs, hpoly⟩ :=
      exists_smooth_material_polynomial_with_kernel_adjoint_floor
        («IM» := IM) («IK» := IK) («F» := F) («G» := G) («V» := V) (E := (Eν f)) («W» := (RowModel (q)))
        AngIdx πM A hA
        gS.toContinuousRiemannianMetric gN.toContinuousRiemannianMetric H Dstar hpair κ hκ hfloor
    refine ⟨m', τ, p, freqs, ?_⟩
    intro a d' Q
    refine ⟨hpoly.1, hpoly.2.1, hpoly.2.2.1, hpoly.2.2.2.1, hpoly.2.2.2.2.1, ?_⟩
    obtain ⟨r, hr, hpoint, hsup, hmark⟩ := hpoly.2.2.2.2.2
    refine ⟨r, hr, hpoint, hsup, ?_⟩
    intro u
    have atMark := hmark u
    have hlower := atMark.1
    have hontoKer := atMark.2.1
    have hontoFull := atMark.2.2
    refine ⟨hlower, hontoKer, hontoFull, ?_⟩
    intro y
    obtain ⟨w, hw⟩ := hontoKer y
    exact ⟨w.val, hpaid u w, hw⟩

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 7800000 in
/-- For every sufficiently small positive coupling from the given exact held window, choose the
frozen normal reading, extend the transported row in the prescribed stress metric, and approximate
that extension by one angular polynomial. Its restriction surjects on the original held kernel
and retains half the common adjoint floor throughout the compact marked space. -/
theorem native_exact_held_window_polynomial_half_floor
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (basis : Module.Basis (Fin n) ℝ GM)
    (g : ContMDiffRiemannianMetric IM ∞ GM (TangentSpace IM : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ) (hn : 4 ≤ n) (hseg : lo < hi)
    (f : M → Amb) (hf : ContMDiff IM 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (hraw : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d j))
    (win : NativeExactHeldWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds basis g lo hi δ C) :
    let Npre := immersionNormalPrebundle (I := IM) f hf hinj
    letI := Npre.totalSpaceTopology
    letI := Npre.toFiberBundle
    letI := Npre.toVectorBundle
    letI : FiberBundle G (EZ f) := FiberBundle.pullback (B' := Z) («F» := G) (E := (Eν f)) pZ
    letI : VectorBundle ℝ G (EZ f) := VectorBundle.pullback (B' := Z) (𝕜 := ℝ) («F» := G) (E := (Eν f)) pZ
    letI : FiberBundle FG (Us f) := FiberBundle.pullback (B' := Slow) («F» := FG)
      (E := fun x : M => V x →L[ℝ] (Eν f) x) πM
    let gS := stressRiemannianMetric g
    let gN := nativeNormalMetric f hf hinj
    let gZ := pullbackRiemannianMetric gS pZ
    ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioc 0 η,
      let mark : Z → PaidMark n M lo hi := fun u => (u.1.1, u.2, (iccHomeoI lo hi hseg).symm u.1.2)
      let e := kernelModelEuclidean («D».beforePulse + 1)
      let Hold : (k : PaidMark n M lo hi) → V k.1 →L[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
        originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
      let H (u : Z) : V u.1.1 →L[ℝ] (RowModel («D».beforePulse+1)) := e.toContinuousLinearMap.comp (Hold (mark u))
      let H₀ (x : M) := H ((x, 0), 0)
      ∃ hoH : ∀ u, Surjective (H u),
        let Pker (u : Z) := (bundleMetricProjection gZ (RowModel («D».beforePulse+1)) (D := Bundle.Trivial Z (RowModel («D».beforePulse+1))) H u).codRestrict
          (H u).ker (bundleMetricProjection_mem gZ (RowModel («D».beforePulse+1)) (D := Bundle.Trivial Z (RowModel («D».beforePulse+1))) H u (hoH u))
        ∃ (T : (Probe (I := IM) (M := M) «D».atlas → ℝ) →L[ℝ] Amb) (S : (u : Z) → (H u).ker ≃L[ℝ] (H₀ u.1.1).ker)
          (Dstar : (u : Z) → (Eν f) u.1.1 →L[ℝ] (H u).ker) (κ : ℝ),
          let R (x : M) := (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x).comp (H₀ x).ker.subtypeL
          let A (u : Z) : V u.1.1 →L[ℝ] (Eν f) u.1.1 := ((R u.1.1).comp (S u).toContinuousLinearMap).comp (Pker u)
          (∀ x, Surjective (R x)) ∧ 0 < κ ∧
          ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FG)) ∞ (fun u =>
            TotalSpace.mk' FG (E := fun v => VZ v →L[ℝ] (EZ f) v) u (A u)) ∧
          (∀ (u : Z) (w : (H u).ker), A u w.val = R u.1.1 (S u w)) ∧
          (∀ (u : Z) (y : (Eν f) u.1.1) (w : (H u).ker),
            gS.inner u.1.1 (Dstar u y).val w.val = gN.inner u.1.1 y (A u w.val)) ∧
          (∀ (u : Z) (y : (Eν f) u.1.1), κ * Real.sqrt (gN.inner u.1.1 y y) ≤
            Real.sqrt (gS.inner u.1.1 (Dstar u y).val (Dstar u y).val)) ∧
          ∃ (m' : ℕ) (τ : Fin m' → Ang)
            (p : Fin m' → ((AngIdx → ℤ) →₀ ℝ) × ((AngIdx → ℤ) →₀ ℝ)) (freqs : Finset (AngIdx → ℤ)),
            let a (l : AngIdx → ℤ) (k : Slow) : V k.1 →L[ℝ] (Eν f) k.1 :=
              ∑ j, (p j).1 l • A (k, τ j)
            let d' (l : AngIdx → ℤ) (k : Slow) : V k.1 →L[ℝ] (Eν f) k.1 :=
              ∑ j, (p j).2 l • A (k, τ j)
            let Q (k : Slow) (φ : Ang) : V k.1 →L[ℝ] (Eν f) k.1 :=
              ∑ l ∈ freqs, ((integerRowCharacter l φ).cos • a l k + (integerRowCharacter l φ).sin • d' l k)
            (∀ j, (p j).1.support ⊆ freqs ∧ (p j).2.support ⊆ freqs) ∧
            (∀ j, ContMDiff IT 𝓘(ℝ, ℝ) ω (torusPolynomial (p j))) ∧
            (∀ l : AngIdx → ℤ,
              ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞ (fun k => TotalSpace.mk' FG (E := (Us f)) k (a l k)) ∧
              ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞ (fun k => TotalSpace.mk' FG (E := (Us f)) k (d' l k))) ∧
            ContMDiff IZ (ModelWithCorners.prod IZ 𝓘(ℝ, FG)) ∞ (fun u : Z =>
              TotalSpace.mk' FG (E := fun v => VZ v →L[ℝ] (EZ f) v) u (Q u.1 u.2)) ∧
            (∀ (k : Slow) (φ : Ang), Q k φ = ∑ j, torusPolynomial (p j) φ • A (k, τ j)) ∧
            (letI : RiemannianBundle V := ⟨gS.toContinuousRiemannianMetric.toRiemannianMetric⟩
             letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
               Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
                 (E := V) x
             letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
               Bundle.instInnerProductSpaceReal (E := V) x
             letI : RiemannianBundle (Eν f) := ⟨gN.toContinuousRiemannianMetric.toRiemannianMetric⟩
             letI normalNorm : ∀ x, NormedAddCommGroup ((Eν f) x) := fun x =>
               Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
                 (E := (Eν f)) x
             letI : ∀ x, SeminormedAddCommGroup ((Eν f) x) := fun x =>
               (normalNorm x).toSeminormedAddCommGroup
             letI normalInner : ∀ x, @InnerProductSpace ℝ ((Eν f) x) _ (normalNorm x).toSeminormedAddCommGroup := fun x =>
               Bundle.instInnerProductSpaceReal (E := (Eν f)) x
             letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
             letI : ∀ x, FiniteDimensional ℝ ((Eν f) x) := fun x => VectorBundle.finiteDimensional ℝ G (Eν f) x
             letI : ∀ x, @CompleteSpace ((Eν f) x) (@fiberUniformity _ (normalNorm x)) :=
               fun x => completeFiber ((Eν f) x) (normU := normalNorm x) (ipU := normalInner x)
             let Qker (u : Z) : (H u).ker →L[ℝ] (Eν f) u.1.1 := (Q u.1 u.2).comp (H u).ker.subtypeL
             ∃ r : C(Z, ℝ), (∀ u : Z, r u = ‖Q u.1 u.2 - A u‖) ∧
               (∀ (k : Slow) (φ : Ang), ‖Q k φ - A (k, φ)‖ < κ / 2) ∧ ‖r‖ < κ / 2 ∧
               ∀ u : Z, (∀ y : (Eν f) u.1.1, (κ / 2) * Real.sqrt (gN.inner u.1.1 y y) ≤
                 Real.sqrt (gS.inner u.1.1 ((Qker u).adjoint y).val ((Qker u).adjoint y).val)) ∧
                 Surjective (Qker u) ∧ Surjective (Q u.1 u.2) ∧
                 ∀ y : (Eν f) u.1.1, ∃ w : V u.1.1, Hold (mark u) w = 0 ∧ Q u.1 u.2 w = y) := by
  classical
  let Npre := immersionNormalPrebundle (I := IM) f hf hinj
  let _ := Npre.totalSpaceTopology
  let _ := Npre.toFiberBundle
  let _ := Npre.toVectorBundle
  let _ : Npre.IsContMDiff IM ∞ := immersionNormalPrebundle_isContMDiff f hf hinj
  let _ := Npre.contMDiffVectorBundle (n := ∞) IM
  let _ : FiberBundle G (EZ f) := FiberBundle.pullback (B' := Z) («F» := G) (E := (Eν f)) pZ
  let _ : VectorBundle ℝ G (EZ f) := VectorBundle.pullback (B' := Z) (𝕜 := ℝ) («F» := G) (E := (Eν f)) pZ
  let _ : FiberBundle FG (Us f) := FiberBundle.pullback (B' := Slow) («F» := FG)
    (E := fun x : M => V x →L[ℝ] (Eν f) x) πM
  let gS := stressRiemannianMetric g
  let gN := nativeNormalMetric f hf hinj
  obtain ⟨_, _, η, _, hη, _, _, _, _, _, works, paid⟩ := win
  refine ⟨η, hη, ?_⟩
  intro ε he
  as_aux_lemma =>
    have hsol := (works ε (by rw [abs_of_pos he.1]; exact he.2)).1
    let Hold : (k : PaidMark n M lo hi) → V k.1 →L[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
      originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
    have ho (u : PaidMark n M lo hi) : Surjective (Hold u) := ((paid ε he).2.2.2 u).1.1
    let s₀ : Icc lo hi := (iccHomeoI lo hi hseg).symm (0 : unitInterval)
    let mark : Z → PaidMark n M lo hi := fun u => (u.1.1, u.2, (iccHomeoI lo hi hseg).symm u.1.2)
    let e := kernelModelEuclidean («D».beforePulse + 1)
    let H (u : Z) : V u.1.1 →L[ℝ] (RowModel («D».beforePulse+1)) := e.toContinuousLinearMap.comp (Hold (mark u))
    let H₀ (x : M) := H ((x, 0), 0)
    have hoH (u : Z) : Surjective (H u) := e.surjective.comp (ho (mark u))
    refine ⟨hoH, ?_⟩
    obtain ⟨v, hv⟩ := (FrozenNormal.ae_good (I := IM) (M := M) (n := n) (pos := pos)
      (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) basis «D» raw z m ρ θ d ds δ C ε f hn hraw hd
      hsol ho hf hinj s₀).exists
    let T := FrozenNormal.parameters (I := IM) (M := M) (n := n) (pos := pos) «D» v
    obtain ⟨hH, hR⟩ := originalIntegerHeld_and_frozenNormalRead_contMDiff
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ θ d ds δ C ε
      hseg f hf hinj T hraw hd hsol ho
    let R (x : M) := (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x).comp (H₀ x).ker.subtypeL
    have honto (x : M) : Surjective (R x) := by
      intro y
      obtain ⟨w, hw, hread⟩ := hv x y
      refine ⟨⟨w, ?_⟩, hread⟩
      change e (Hold (x, 0, s₀) w) = 0
      exact (congrArg (fun a => e a) hw).trans (map_zero e)
    have hpaid (u : Z) (w : (H u).ker) : Hold (mark u) w.val = 0 := by
      apply e.injective
      have h : H u w.val = 0 := w.property
      exact h.trans (map_zero e).symm
    exact nativeAbstractRowPolynomial («D».beforePulse + 1) g f hf hinj H hoH hH
      (paidDimension «D» basis hn) (fun u w => Hold (mark u) w = 0) hpaid
      (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f) T hR honto

private theorem heldGramLift {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [normY : NormedAddCommGroup Y] [ipY : InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [CompleteSpace Y]
    (B : X →L[ℝ] Y) (onto : Surjective B) {c : ℝ} (hc : 0 < c)
    (floor : ∀ y : Y, c * Real.sqrt (inner ℝ y y) ≤
      Real.sqrt (inner ℝ (B.adjoint y) (B.adjoint y))) :
    ∃ L : Y →L[ℝ] X, RightInverse L B ∧ ∀ y,
      Real.sqrt (inner ℝ (L y) (L y)) ≤ Real.sqrt (inner ℝ y y) / c := by
  have lower (y : Y) : c * ‖y‖ ≤ ‖B.adjoint y‖ := by
    rw [norm_eq_sqrt_real_inner y, norm_eq_sqrt_real_inner (B.adjoint y)]
    exact floor y
  refine ⟨freeGramRightInverse B.adjoint, ?_, ?_⟩
  · intro y
    exact DFunLike.congr_fun (row_gram_right_inverse B onto) y
  · intro y
    have hjet : B.adjoint ∈ FirstJetClass.firstJets ‖B.adjoint‖ c := ⟨le_rfl, lower⟩
    rw [← norm_eq_sqrt_real_inner, ← norm_eq_sqrt_real_inner]
    simpa only [dualTangentLift, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map]
      using norm_dualTangentLift_le hjet hc (InnerProductSpace.toDual ℝ Y y)

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3200000 in
/-- A common finite frequency set on the paid interval gives a linear right inverse
of the original probe trial on each held kernel. Its bound uses the stress and normal
metrics and is uniform over the material point, angle and pulse. -/
theorem native_polynomial_trial_uniform_right_inverse
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (basis : Module.Basis (Fin n) ℝ GM)
    (g : ContMDiffRiemannianMetric IM ∞ GM (TangentSpace IM : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ) (hn : 4 ≤ n) (hseg : lo < hi)
    (f : M → Amb) (hf : ContMDiff IM 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (hraw : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d j))
    (win : NativeExactHeldWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds basis g lo hi δ C) :
    let Npre := immersionNormalPrebundle (I := IM) f hf hinj
    letI := Npre.totalSpaceTopology
    letI := Npre.toFiberBundle
    letI := Npre.toVectorBundle
    letI : FiberBundle FG (Us f) := FiberBundle.pullback (B' := Slow) («F» := FG)
      (E := fun x : M => V x →L[ℝ] (Eν f) x) πM
    let gS := stressRiemannianMetric g
    let gN := nativeNormalMetric f hf hinj
    ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioc 0 η,
      let Hold : (k : PaidMark n M lo hi) → V k.1 →L[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
        originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
      ∃ (κ : ℝ) (freqs : Finset (AngIdx → ℤ))
        (a b : (AngIdx → ℤ) → (k : Slow) → V k.1 →L[ℝ] (Eν f) k.1),
        0 < κ ∧
        (∀ l : AngIdx → ℤ,
          ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Us f) k (a l k)) ∧
          ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Us f) k (b l k))) ∧
        (∀ l ∉ freqs, ∀ k : Slow, a l k = 0 ∧ b l k = 0) ∧
        let Q (k : PaidMark n M lo hi) : V k.1 →L[ℝ] (Eν f) k.1 :=
          let s := (k.1, iccHomeoI lo hi hseg k.2.2)
          ∑ l ∈ freqs, ((integerRowCharacter l k.2.1).cos • a l s +
            (integerRowCharacter l k.2.1).sin • b l s)
        ∀ k : PaidMark n M lo hi, ∃ J : (Eν f) k.1 →L[ℝ] (Hold k).ker,
          RightInverse J ((Q k).comp (Hold k).ker.subtypeL) ∧
          RightInverse J (EnlargedEndpoint.trial (I := IM) (M := M) (n := n) (pos := pos)
            (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε f
            (ProbeRetraction.shadow (I := IM) (M := M) (n := n) (pos := pos)
              (lo := lo) (hi := hi) «D» f Q) k) ∧
          ∀ y, Real.sqrt (gS.inner k.1 (J y).val (J y).val) ≤
            Real.sqrt (gN.inner k.1 y y) / (κ / 2) := by
  classical
  let Npre := immersionNormalPrebundle (I := IM) f hf hinj
  let _ := Npre.totalSpaceTopology
  let _ := Npre.toFiberBundle
  let _ := Npre.toVectorBundle
  let gS := stressRiemannianMetric g
  let gN := nativeNormalMetric f hf hinj
  let gZ := pullbackRiemannianMetric gS pZ
  obtain ⟨η, hη, paid⟩ := native_exact_held_window_polynomial_half_floor
    (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    «D» raw z m ρ sf θ d ds basis g lo hi δ C hn hseg f hf hinj hraw hd win
  refine ⟨η, hη, ?_⟩
  intro ε he Hold
  obtain ⟨hoH, T, S, _, κ, _, hκ, _, _, _, _, m', τ, p, freqs, hpoly⟩ := paid ε he
  let mark : Z → PaidMark n M lo hi := fun u => (u.1.1, u.2, (iccHomeoI lo hi hseg).symm u.1.2)
  let e := kernelModelEuclidean («D».beforePulse + 1)
  let H (u : Z) : V u.1.1 →L[ℝ] (RowModel («D».beforePulse+1)) := e.toContinuousLinearMap.comp (Hold (mark u))
  let H₀ (x : M) := H ((x, 0), 0)
  let Pker (u : Z) := (bundleMetricProjection gZ (RowModel («D».beforePulse+1)) (D := Bundle.Trivial Z (RowModel («D».beforePulse+1))) H u).codRestrict
    (H u).ker (bundleMetricProjection_mem gZ (RowModel («D».beforePulse+1)) (D := Bundle.Trivial Z (RowModel («D».beforePulse+1))) H u (hoH u))
  let R (x : M) := (FrozenNormal.normalRead (I := IM) (M := M) (n := n) (pos := pos) «D» f T x).comp (H₀ x).ker.subtypeL
  let A (u : Z) : V u.1.1 →L[ℝ] (Eν f) u.1.1 := ((R u.1.1).comp (S u).toContinuousLinearMap).comp (Pker u)
  let a (l : AngIdx → ℤ) (k : Slow) : V k.1 →L[ℝ] (Eν f) k.1 :=
    ∑ j, (p j).1 l • A (k, τ j)
  let d' (l : AngIdx → ℤ) (k : Slow) : V k.1 →L[ℝ] (Eν f) k.1 :=
    ∑ j, (p j).2 l • A (k, τ j)
  obtain ⟨hsupp, _, hcoeff, _, _, _, _, _, _, hmark⟩ := hpoly
  refine ⟨κ, freqs, a, d', hκ, hcoeff, ?_, ?_⟩
  · intro l hl k
    constructor
    · unfold a
      apply Finset.sum_eq_zero
      intro j _
      have hz : (p j).1 l = 0 := Finsupp.notMem_support_iff.mp fun h => hl ((hsupp j).1 h)
      rw [hz]
      exact zero_smul ℝ (A (k, τ j))
    · unfold d'
      apply Finset.sum_eq_zero
      intro j _
      have hz : (p j).2 l = 0 := Finsupp.notMem_support_iff.mp fun h => hl ((hsupp j).2 h)
      rw [hz]
      exact zero_smul ℝ (A (k, τ j))
  intro Q k
  have covers : Surjective mark := by
    rintro ⟨x, φ, s⟩
    refine ⟨((x, iccHomeoI lo hi hseg s), φ), ?_⟩
    simp only [mark, Homeomorph.symm_apply_apply]
  obtain ⟨u, rfl⟩ := covers k
  let q : V u.1.1 →L[ℝ] (Eν f) u.1.1 :=
    ∑ l ∈ freqs, ((integerRowCharacter l u.2).cos • a l u.1 +
      (integerRowCharacter l u.2).sin • d' l u.1)
  have hq : Q (mark u) = q := by
    let evalAt : unitInterval → V u.1.1 →L[ℝ] (Eν f) u.1.1 := fun t =>
      ∑ l ∈ freqs, ((integerRowCharacter l u.2).cos • a l (u.1.1, t) +
        (integerRowCharacter l u.2).sin • d' l (u.1.1, t))
    exact congrArg evalAt ((iccHomeoI lo hi hseg).apply_symm_apply u.1.2)

  letI : RiemannianBundle V := ⟨gS.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : ∀ x, NormedAddCommGroup (V x) := fun x =>
     Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
       (E := V) x
  letI : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
     Bundle.instInnerProductSpaceReal (E := V) x
  letI : RiemannianBundle (Eν f) := ⟨gN.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI normalNorm : ∀ x, NormedAddCommGroup ((Eν f) x) := fun x =>
     Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
       (E := (Eν f)) x
  letI : ∀ x, SeminormedAddCommGroup ((Eν f) x) := fun x =>
     (normalNorm x).toSeminormedAddCommGroup
  letI normalInner : ∀ x, @InnerProductSpace ℝ ((Eν f) x) _ (normalNorm x).toSeminormedAddCommGroup := fun x =>
     Bundle.instInnerProductSpaceReal (E := (Eν f)) x
  letI : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  letI : ∀ x, FiniteDimensional ℝ ((Eν f) x) := fun x => VectorBundle.finiteDimensional ℝ G (Eν f) x
  letI : ∀ x, @CompleteSpace ((Eν f) x) (@fiberUniformity _ (normalNorm x)) :=
    fun x => completeFiber ((Eν f) x) (normU := normalNorm x) (ipU := normalInner x)
  let B : (H u).ker →L[ℝ] (Eν f) u.1.1 := q.comp (H u).ker.subtypeL
  have atMark := hmark u
  obtain ⟨L, right, price⟩ := heldGramLift (X := (H u).ker) (Y := (Eν f) u.1.1)
    (normY := normalNorm u.1.1) (ipY := normalInner u.1.1) B atMark.2.1 (half_pos hκ) atMark.1
  have ker (y : (Eν f) u.1.1) : (L y).val ∈ (Hold (mark u)).ker := by
    change Hold (mark u) (L y).val = 0
    apply e.injective
    have h : H u (L y).val = 0 := (L y).property
    exact h.trans (map_zero e).symm
  let J := ((H u).ker.subtypeL.comp L).codRestrict (Hold (mark u)).ker ker
  have solve (y : (Eν f) u.1.1) : Q (mark u) (J y).val = y := by
    rw [hq]
    exact right y
  refine ⟨J, solve, ?_, price⟩
  · intro y
    refine (EnlargedEndpoint.trial_shadow (I := IM) (M := M) (n := n) (pos := pos)
      (Nmin := Nmin) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ θ d ds δ C ε f Q (mark u) (J y)).trans ?_
    exact solve y

private theorem scaledTrialLift {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (p : X → ℝ) {c C s : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hs : C < s * c)
    (T R : X →L[ℝ] Y) (J : Y →L[ℝ] X) (right : RightInverse J T)
    (price : ∀ y, p (J y) ≤ ‖y‖ / c) (err : ∀ w, ‖R w‖ ≤ C * p w) :
    ∃ L : Y →L[ℝ] X, RightInverse L (R + s • T) ∧
      ∀ y, p (L y) ≤ ‖y‖ / (s * c - C) := by
  let U := (R + s • T).comp J
  have spos : 0 < s := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hc.le)) (hC.trans_lt hs)
  have lower (y : Y) : (s * c - C) * ‖y‖ ≤ ‖U y‖ * c := by
    have h : U y - R (J y) = s • y := by
      change R (J y) + s • T (J y) - R (J y) = _
      rw [right y, add_sub_cancel_left]
    have h₁ := norm_sub_le (U y) (R (J y))
    rw [h, norm_smul, Real.norm_of_nonneg spos.le] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (err (J y)) hc.le
    have h₃ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mp (price y)) hC
    linarith only [mul_le_mul_of_nonneg_right h₁ hc.le, h₂, h₃]
  have inj : Injective U := by
    intro y z he
    by_contra hne
    have h := lower (y - z)
    rw [map_sub, he, sub_self, norm_zero, zero_mul] at h
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hs) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let e := (LinearEquiv.ofBijective U.toLinearMap
    ⟨inj, (LinearMap.injective_iff_surjective (f := U.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  have hit (y : Y) : U (e.symm y) = y := e.apply_symm_apply y
  refine ⟨J.comp e.symm.toContinuousLinearMap, hit, ?_⟩
  intro y
  have h := lower (e.symm y)
  rw [hit] at h
  refine (price (e.symm y)).trans ?_
  exact (div_le_div_iff₀ hc (sub_pos.mpr hs)).mpr ((mul_comm _ _).trans_le h)

set_option maxRecDepth 8192 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 3200000 in
/-- For the same finite polynomial and all marked points, absorb a bounded normal
term while retaining a linear lift with an explicit stress bound. -/
theorem native_polynomial_trial_large_multiple
    («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ)
    (basis : Module.Basis (Fin n) ℝ GM)
    (g : ContMDiffRiemannianMetric IM ∞ GM (TangentSpace IM : M → Type _))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ) (hn : 4 ≤ n) (hseg : lo < hi)
    (f : M → Amb) (hf : ContMDiff IM 𝓘(ℝ, Amb) ∞ f)
    (hinj : ∀ x, Injective (mfderiv IM 𝓘(ℝ, Amb) f x))
    (hraw : ∀ i, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff IM 𝓘(ℝ, ℝ) ∞ (d j))
    (win : NativeExactHeldWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z m ρ sf θ d ds basis g lo hi δ C) :
    let Npre := immersionNormalPrebundle (I := IM) f hf hinj
    letI := Npre.totalSpaceTopology
    letI := Npre.toFiberBundle
    letI := Npre.toVectorBundle
    letI : FiberBundle FG (Us f) := FiberBundle.pullback (B' := Slow) («F» := FG)
      (E := fun x : M => V x →L[ℝ] (Eν f) x) πM
    let gS := stressRiemannianMetric g
    ∃ η : ℝ, 0 < η ∧ ∀ ε ∈ Ioc 0 η,
      let Hold : (k : PaidMark n M lo hi) → V k.1 →L[ℝ] (Fin («D».beforePulse+1) → ℝ) :=
        originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
      ∃ (κ : ℝ) (freqs : Finset (AngIdx → ℤ))
        (a b : (AngIdx → ℤ) → (k : Slow) → V k.1 →L[ℝ] (Eν f) k.1),
        0 < κ ∧
        (∀ l : AngIdx → ℤ,
          ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Us f) k (a l k)) ∧
          ContMDiff IK (ModelWithCorners.prod IK 𝓘(ℝ, FG)) ∞
            (fun k => TotalSpace.mk' FG (E := Us f) k (b l k))) ∧
        (∀ l ∉ freqs, ∀ k : Slow, a l k = 0 ∧ b l k = 0) ∧
        let Q (k : PaidMark n M lo hi) : V k.1 →L[ℝ] (Eν f) k.1 :=
          let s := (k.1, iccHomeoI lo hi hseg k.2.2)
          ∑ l ∈ freqs, ((integerRowCharacter l k.2.1).cos • a l s +
            (integerRowCharacter l k.2.1).sin • b l s)
        let Trial := EnlargedEndpoint.trial (I := IM) (M := M) (n := n) (pos := pos)
          (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε f
          (ProbeRetraction.shadow (I := IM) (M := M) (n := n) (pos := pos)
            (lo := lo) (hi := hi) «D» f Q)
        ∀ (B s : ℝ), 0 ≤ B → B < s * (κ / 2) →
          ∀ (k : PaidMark n M lo hi) (R : V k.1 →L[ℝ] (Eν f) k.1),
          (∀ w : (Hold k).ker, ‖R w.val‖ ≤ B * Real.sqrt (gS.inner k.1 w.val w.val)) →
          ∃ L : (Eν f) k.1 →L[ℝ] (Hold k).ker,
            RightInverse L (R.comp (Hold k).ker.subtypeL + s • Trial k) ∧
            ∀ y, Real.sqrt (gS.inner k.1 (L y).val (L y).val) ≤
              ‖y‖ / (s * (κ / 2) - B) := by
  classical
  let Npre := immersionNormalPrebundle (I := IM) f hf hinj
  let _ := Npre.totalSpaceTopology
  let _ := Npre.toFiberBundle
  let _ := Npre.toVectorBundle
  let gS := stressRiemannianMetric g
  obtain ⟨η,hη,paid⟩ := native_polynomial_trial_uniform_right_inverse
    (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
    «D» raw z m ρ sf θ d ds basis g lo hi δ C hn hseg f hf hinj hraw hd win
  refine ⟨η,hη,?_⟩
  intro ε he Hold
  obtain ⟨κ,freqs,a,b,hκ,smooth,supp,lifts⟩ := paid ε he
  refine ⟨κ,freqs,a,b,hκ,smooth,supp,?_⟩
  intro Q Trial B s hB hs k R err
  obtain ⟨J,_,right,price⟩ := lifts k
  let p (w : (Hold k).ker) := Real.sqrt (gS.inner k.1 w.val w.val)
  refine scaledTrialLift p (half_pos hκ) hB hs (Trial k) (R.comp (Hold k).ker.subtypeL)
    J right ?_ err
  intro y
  rw [norm_eq_sqrt_real_inner y]
  exact price y

end CriticalEmbedding.NewBatch05
