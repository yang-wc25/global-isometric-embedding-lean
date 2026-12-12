import CriticalEmbedding.Coefficients.NativeRegularSignedGroups

/-! # The two signed group elections for the original material pencil

The original prescribed-stress signs are read on the same positive
coupling interval as the paid geometry. The chart coordinate change
preserves the definite subspaces of each nominated stress. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology MeasureTheory

section SignTransfer

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Transport an actual positive or negative subspace through the
cotangent equivalence. Both quadratic readings are evaluated on the
same vector. -/
theorem signed_index_of_reindex (e : X ≃ₗ[ℝ] Y) (A : QuadraticForm ℝ X) (B : QuadraticForm ℝ Y)
    (agree : ∀ x,A x=B (e x)) (sign : ℝ) : signedInertiaIndex B sign≤signedInertiaIndex A sign := by
  obtain ⟨«D»,dim,positive⟩ := exists_definite_testPlane_of_index B sign (le_refl (signedInertiaIndex B sign))
  let H := «D».map e.symm.toLinearMap
  have dimH : finrank ℝ H=finrank ℝ «D» := («D».equivMapOfInjective e.symm.toLinearMap e.symm.injective).finrank_eq.symm
  have good : ∀ x∈H,x≠0 → 0<sign*A x := by
    rintro x ⟨y,hy,rfl⟩ ne
    change 0 < sign * A (e.symm y)
    have nz : y ≠ 0 := fun h => ne ((congrArg e.symm h).trans (map_zero e.symm))
    have value := (agree (e.symm y)).trans (congrArg B (e.apply_symm_apply y))
    exact (positive y hy nz).trans_eq (congrArg (fun t : ℝ => sign * t) value.symm)
  exact (dim.symm.trans dimH.symm).le.trans (definite_testPlane_finrank_le_index A sign H good)

end SignTransfer

open Bundle Manifold Matrix CriticalEmbedding.Phase1
open scoped BigOperators InnerProductSpace Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem signedIndexAtEitherSign {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {n : ℕ} (e : X ≃ₗ[ℝ] Y) (A : QuadraticForm ℝ X) (B : QuadraticForm ℝ Y)
    (agree : ∀ x,A x=B (e x)) (bounds : n/8≤sigPos B ∧ n/8≤sigNeg B)
    (sign : ℝ) (sg : sign=1 ∨ sign= -1) : n/9≤signedInertiaIndex A sign := by
  have transfer := signed_index_of_reindex e A B agree sign
  have hk : n/9≤n/8 := by omega
  rcases sg with rfl | rfl
  · rw [signedInertiaIndex_one_eq_sigPos] at transfer
    exact (hk.trans bounds.1).trans transfer
  · rw [signedInertiaIndex_neg_one_eq_sigNeg] at transfer
    exact (hk.trans bounds.2).trans transfer

private theorem cubicDimensionAtTail {n k : ℕ} (tail : 1000000000000≤n) (dim : k=n) :
    n-1-96*96+1+96*96=k := by omega

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem forgetRegularMarks {X E J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    (P : Submodule ℝ X) (β : J → X) (mask : J → ℝ) (n : ℕ)
    (groups : ∃ hC : Surjective C,∀ τ : C.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ X) (j : Fin (finrank ℝ X)),finrank ℝ A=n/9 ∧
        Nonempty (RegularSignedGroupFamily W C hC τ sign A P (originalMaterialPivot (X := X) j) β mask n)) :
    ∃ hC : Surjective C,∀ τ : C.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ X) (j : Fin (finrank ℝ X)),finrank ℝ A=n/9 ∧
        signedCubicGroups W C hC τ sign (univ∩(A:Set X)∩{x | (originalMaterialPivot (X := X) j).read x=1})
          β mask n := by
  obtain ⟨hC,elect⟩ := groups
  refine ⟨hC,?_⟩
  intro τ ht sign choice
  obtain ⟨A,i,d,⟨marks⟩⟩ := elect τ ht sign choice
  exact ⟨A,i,d,marks.to_signed⟩

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

local notation "Runtime" => NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code ε

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


local notation "Mark" => PaidMark n M lo hi
local notation "OldHeld" e':arg y:arg => nativeOriginalHeldOperator
  (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi)
  (code := code) «D» raw z m ρ θ d ds δ C e' y

def originalMaterialSigns (e' : ℝ) : Prop :=
  ∀ y : Mark,∀ Q : originalHeldForms (I := IM) y.1 (OldHeld e' y),Q≠0 →
    n/8≤sigPos Q.val.toQuadraticMap ∧ n/8≤sigNeg Q.val.toQuadraticMap

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- On every positive coupling in the original paid interval the
actual held pencil has both sign bounds at all material, angle and
pulse marks. The output retains the original geometry at that same
coupling. -/
theorem original_material_signature_window
    (window : NativeMainlineWindow (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a κ : ℝ,0<a ∧ 0<κ ∧ ∀ e'∈Ioc 0 a,
      NativeMainlineGeometry (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin) «D» raw z m ρ sf θ d ds b g lo hi δ C code e' κ ∧
      originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) e' := by
  let foot : Mark → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := IM) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := IM) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver «D».name
  let det := restoredMasterCode z «D».name recv (rowCode code)
  let A := CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
  let angles (a l i) (mark : Mark) := publicAngle axis z.elementary a l i mark.2.1
  let pub := publicScalar axis z raw
  let orig := originalPublicHarmonic (I := IM) foot angles pub
  let diag := paidPulse (n := n) (Fin.last «D».beforePulse) (lo := lo) (hi := hi) (M := M)
  have same : NativeStress.pullbackHarmonics (I := IM) b foot continuous_fst orig =
      publicHarmonic (I := IM) (n := n) (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
        foot σ angles pub :=
    funext fun w => funext fun a => funext fun l => (publicHarmonic_is_pullback (I := IM) (n := n) foot angles pub b continuous_fst g w a l).symm
  refine Exists.elim window ?_
  intro κ hk
  refine Exists.elim hk.2 ?_
  intro t cover
  refine Exists.elim cover ?_
  intro K interval
  refine Exists.elim interval ?_
  intro a bound
  refine Exists.elim bound ?_
  intro ρ₀ cert
  refine ⟨a,κ,cert.1,hk.1,?_⟩
  intro e' he
  have combined := cert.2.2.2.2.2.2.2 e' he
  refine ⟨combined.2,?_⟩
  have signEq := congrArg (fun H =>
    HeldStressInertia (I := IM) (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
      foot σ (coupledPhysicalHeld (I := IM) (n := n)
        (V := (NativeStress.core (I := IM) b foot continuous_fst).Fiber)
        foot σ A ds d base recv diag δ C det H) (n/8) e') same
  have held := originalHeld_signature (I := IM) (n := n) g b foot continuous_fst A ds d base recv diag
    δ C det orig e' (signEq.mpr combined.1.1.1.2.2.1)
  intro y
  exact originalHeldForms_inertia (I := IM) y.1 (OldHeld e' y) (n/8) (held y)

section Patch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Dim₄" => (n-1-96*96)
local notation "Dirs" => (Fin 4 → RealRowCoordinates Cov)
local notation "RegSpace" P:arg s:arg => Submodule.span ℝ (Set.range (MaterialKernelPatch.cubicBeta P s))


set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- Every nonzero nominated stress in the actual compression inherits
both original definite subspaces in these same material coordinates. -/
theorem MaterialKernelPatch.original_material_signed_indices
    (signs : originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    ∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      n/9≤signedInertiaIndex (kernelForm W C₀ τ).toQuadraticMap sign := by
  intro W hs C₀ τ ht sign sg
  let e := P.cotangentReindex s hs
  let t := P.toOriginalForm b s hs
  let Q := t τ.val
  have ne : Q ≠ 0 := by
    intro h
    apply ht
    exact Subtype.ext (t.injective (h.trans (map_zero t).symm))
  exact signedIndexAtEitherSign (n := n) e (kernelForm W C₀ τ).toQuadraticMap Q.val.toQuadraticMap
    (fun x => P.toOriginalForm_apply b s hs τ.val x x) (signs (Kmark s) Q ne) sign sg

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- The regular cubic failures at a single prescribed pivot are covered
by the charts of the actual compression, with the same raw rotation,
moving frame and mask on every regular patch. -/
private theorem MaterialKernelPatch.regularCubicAtPivot
    (tail : 1000000000000≤n) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {κ : ℝ} (geom : Runtime κ) (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource)
    (second : (P.rawRead (q,s.1)).2=s.2)
    (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (pivot : CubicWitnessPivot Cov ℝ)
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,(q,φ w)∉P.ambientFailures b (fun _ => pivot) univ imm) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    differentiableImageCover
      (regularCubicFailures W C₀ (RegSpace P s) pivot 96 (P.cubicBeta s) (P.cubicMask s)) Dim₄ := by
  intro W hs C₀
  have geo := P.original_direction_geometry b g ((by decide : 2≤1000000000000).trans tail)
    imm geom q s hq onto
  have square : finrank ℝ C₀.ker = finrank ℝ Cov := geo.2.2.1.trans geo.1.symm
  have dim : Dim₄ + 1 + 96*96 = finrank ℝ Cov := cubicDimensionAtTail tail geo.1
  refine ambient_regular_cubic_image_cover (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
    (d := Dim₄) W C₀ (RegSpace P s) pivot 96
    (P.cubicBeta s) (P.cubicMask s) square dim ?_
  intro U φ openU analytic immersed regular
  exact P.original_intrinsic_cubic_bad_charts b g ((by decide : 1000000000≤1000000000000).trans tail)
    imm geom q s hq second onto pivot fiber U openU φ analytic immersed
    (fun y hy => (regular y hy).1) (fun y hy => (regular y hy).2.1)
    (fun y hy => (regular y hy).2.2)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- On the original compression, the elected directions belong to the
parametrized sheet where the restricted and registered Schur maps are
submersions. Both incidences use the same original raw rotation. -/
theorem MaterialKernelPatch.original_material_regular_groups
    (tail : 1000000000000≤n) (topology : signedHighNodeThreshold96≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (signs : originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε)
    (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) (second : (P.rawRead (q,s.1)).2=s.2)
    (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,∀ j : Fin (finrank ℝ Cov),(q,φ w)∉P.ambientFailures b (fun _ => originalMaterialPivot (X := Cov) j) univ imm)
    {a : ℕ} (fee : a+(pencilTestDim 96 n+1)≤n) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    (∀ j : Fin (finrank ℝ Cov),differentiableImageCover
      (highRegisteredSchurFailure W C₀ (RegSpace P s) (originalMaterialPivot (X := Cov) j) 96) a) →
    ∃ hC : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      Nonempty (RegularSignedGroupFamily W C₀ hC τ sign A (RegSpace P s) (originalMaterialPivot (X := Cov) j)
        (P.cubicBeta s) (P.cubicMask s) n) := by
  intro W hs C₀ high
  have geo := P.original_direction_geometry b g ((by decide : 2≤1000000000000).trans tail)
    imm geom q s hq onto
  have hC : Surjective C₀ := (P.normalCoord s imm).surjective.comp (P.formCompression_onto b
    (materialRawDecode (n := n) q) s hs onto)
  have cubic (j : Fin (finrank ℝ Cov)) : differentiableImageCover
      (regularCubicFailures W C₀ (RegSpace P s) (originalMaterialPivot (X := Cov) j) 96
        (P.cubicBeta s) (P.cubicMask s)) Dim₄ := by
    refine P.regularCubicAtPivot b g tail imm geom q s hq second onto (originalMaterialPivot (X := Cov) j) ?_
    intro T ψ v op hv smooth inj
    exact Exists.elim (fiber T ψ v op hv smooth inj) fun w hw => ⟨w,hw.1,hw.2 j⟩
  have dimension : finrank ℝ (Fin (n-1) → ℝ)=n-1 := by simp
  refine ⟨hC,?_⟩
  intro τ ht sign choice
  have definite := P.original_material_signed_indices b signs imm q s hq τ ht sign choice
  exact original_regular_groups_of_two_incidence_covers (X := Cov) (E := Fin (n-1) → ℝ)
    (J := Label) (n := n) (a := a) W C₀ tail topology geo.1 geo.2.1 dimension geo.2.2.1 hC
    (RegSpace P s) (P.cubicBeta s) (P.cubicMask s) geo.2.2.2.1 geo.2.2.2.2.2.1 geo.2.2.2.2.2.2
    τ sign definite high fee cubic

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
/-- All actual signed group data at one elected compression. The only
remaining exceptional-image input concerns the normalized high
directions where the registered normal fails. The cubic image cover,
both signs and the high-node election are produced inside. -/
theorem MaterialKernelPatch.original_material_signed_groups
    (tail : 1000000000000≤n) (topology : signedHighNodeThreshold96≤n)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) {κ : ℝ} (geom : Runtime κ)
    (signs : originalMaterialSigns «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε)
    (q : Parameter) (s : Point P) (hq : (q,s.1)∈P.rawSource) (second : (P.rawRead (q,s.1)).2=s.2)
    (onto : Surjective (MC radius B (materialRawDecode (n := n) q) (Kmark s)))
    (fiber : ∀ (T : Set (Fin 4 → RealChartSpace Dim₄))
      (φ : (Fin 4 → RealChartSpace Dim₄) → Dirs) (z : Fin 4 → RealChartSpace Dim₄),
      IsOpen T → z∈T → ContDiffAt ℝ ∞ φ z → Injective (fderiv ℝ φ z) →
        ∃ w∈T,∀ j : Fin (finrank ℝ Cov),(q,φ w)∉P.ambientFailures b (fun _ => originalMaterialPivot (X := Cov) j) univ imm)
    {a : ℕ} (fee : a+(pencilTestDim 96 n+1)≤n) :
    let W := Forms b P s
    let hs := P.within_support (materialRawDecode (n := n) q,s.1) hq
    let C₀ := P.cubicCompression b q s hs imm
    (∀ j : Fin (finrank ℝ Cov),differentiableImageCover
      (highRegisteredSchurFailure W C₀ (RegSpace P s) (originalMaterialPivot (X := Cov) j) 96) a) →
    ∃ hC : Surjective C₀,∀ τ : C₀.ker,τ≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (A : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),finrank ℝ A=n/9 ∧
      signedCubicGroups W C₀ hC τ sign (univ∩(A:Set Cov)∩{x | (originalMaterialPivot (X := Cov) j).read x=1})
        (P.cubicBeta s) (P.cubicMask s) n := by
  intro W hs C₀ high
  exact forgetRegularMarks (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) W C₀ (RegSpace P s) (P.cubicBeta s) (P.cubicMask s) n
    (P.original_material_regular_groups b g tail topology imm geom signs q s hq second onto fiber fee high)

end Patch

#print axioms signed_index_of_reindex
#print axioms originalMaterialSigns
#print axioms original_material_signature_window
#print axioms MaterialKernelPatch.original_material_signed_indices
#print axioms MaterialKernelPatch.original_material_regular_groups
#print axioms MaterialKernelPatch.original_material_signed_groups

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
