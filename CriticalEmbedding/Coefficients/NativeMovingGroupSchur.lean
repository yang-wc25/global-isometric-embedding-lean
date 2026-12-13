import CriticalEmbedding.Coefficients.NativeSchurAlgebra
import CriticalEmbedding.Coefficients.NativeSchurPersistence
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import CriticalEmbedding.Coefficients.NativeMovingSchurReadings

/-! The same continued high direction remains Schur-regular for both the normalized direction plane and the varying register. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead intrinsicTerminalSchur SignedPencilScratch.pencilAt
  coefficientPair
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

-- Read both bases at one material point. The chart program only enters
-- when this pointwise identity is specialized to its moving fields.
set_option maxHeartbeats 1100000 in
private theorem MaterialKernelPatch.movingSchurRows
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov)
    (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (actual : P.rawSchurGroupAt b q a ha p x hx imm v sign plane pivot u r l) (j : G)
    {J I : Type*} [Fintype I] (T : Submodule ℝ Cov) (d₀ : J → Cov) (mem : ∀ h,d₀ h∈T)
    (A : Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ (AtCompression q a ha imm).ker))
    (read : ∀ y,
      let C' := AtCompression p x hx imm
      let W' := Forms b P (MarkAt p x)
      (A y).ker=rightAt W' C' y ∧
        ∀ z Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ (AtCompression q a ha imm).ker)).symm (A y z) Q =
          pencilAt W' C' y z (P.varyingStressEquiv b q a ha p x hx imm Q))
    (r₀ : Module.Basis I ℝ (A (u j)).ker) :
    let rows := fun h i k => coefficientPair (AtCompression q a ha imm).ker
      (A (d₀ h) (r₀ k : Cov)) (l j i)
    let S := Surjective (intrinsicTerminalSchur (Forms b P (MarkAt p x)) T
      (AtCompression p x hx imm) (u j))
    (S → Submodule.span ℝ (range (fun h => (⟨d₀ h,mem h⟩ : T)))=⊤ →
      Submodule.span ℝ (range rows)=⊤) ∧
    (Submodule.span ℝ (range rows)=⊤ → S) := by
  let W' := Forms b P (MarkAt p x)
  let C' := AtCompression p x hx imm
  let frame := (actual.2.2 j).2.2.2.2.2
  let overSpace := representedSchurRows (I := I) (J := J) (AtCompression q a ha imm).ker W' T
    (E := NormalCoordinates)
  let overMap := overSpace C' (u j) (fun h => ⟨d₀ h,mem h⟩)
  let overChart := overMap (P.varyingStressEquiv b q a ha p x hx imm)
    (fun h z => A (d₀ h) z)
  let overReading := overChart (fun h => (read (d₀ h)).2) (l j) (U₁ := (A (u j)).ker)
  let overKernel := overReading r₀ (read (u j)).1
  let represented := overKernel frame
  exact represented

section Programs

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation "center₀" => ((q,a),cubicKernelCoordinatesEquiv (C₀).ker τ)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (MarkAt (w).1.1 (w).1.2)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Continue a finite collection of tangent axes spanning the requested
plane at the center. At a later point membership of the axes in the
allowed plane suffices, including at jumps of the register dimension. -/
private theorem one_group_schur_window (L : P.RawSignedProgram b q a ha imm F) (j : G)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    {J : Type*} (T : Z → Submodule ℝ Cov) (axes : Z → J → Cov)
    (belongs : ∀ w i,axes w i∈T w) (sm : ∀ i,ContDiffOn ℝ ∞ (fun w => axes w i) L.region)
    (full : Submodule.span ℝ (range (fun i => (⟨axes center₀ i,belongs center₀ i⟩ : T center₀)))=⊤)
    (atCenter : Surjective (intrinsicTerminalSchur (Forms b P (MarkAt q a)) (T center₀) C₀ (L.u j center₀))) :
    ∃ O : Set Z,IsOpen O ∧ center₀∈O ∧ O⊆L.region ∧ ∀ w∈O,∃ hx : w.1∈P.rawSource,
      Surjective (intrinsicTerminalSchur (W_at w) (T w) (C_at w hx) (L.u j w)) := by
  classical
  let c : Z := center₀
  let ux := L.u j
  have hx (w : Z) (hw : w∈L.region) : w.1∈P.rawSource := (L.physical w hw).choose
  have group (w : Z) (hw : w∈L.region) := (L.physical w hw).choose_spec.1.2.2 j
  refine Exists.elim (P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite) ?_
  intro A cert
  have read := cert.2.2.1
  let op (w : Z) := A (w.1.1,w.1.2) (ux w)
  have opKer (w : Z) (hw : w∈L.region) :=
    (read w.1.1 w.1.2 (hx w hw) (ux w)).1
  have sop := schurAxisSmooth (U := L.region) (u := ux) A cert.1 hx (L.smooth j).1
  have rank (w : Z) (hw : w∈L.region) :=
    (congrArg (fun K : Submodule ℝ Cov => finrank ℝ K) (opKer w hw)).trans (group w hw).2.2.2.1
  let κ := Fin (finrank ℝ (op c).ker)
  let axisOp (w : Z) (h : J) := A (w.1.1,w.1.2) (axes w h)
  let pairing := coefficientPair (C₀).ker
  have rows (w : Z) (hw : w∈L.region) (r : Module.Basis κ ℝ (op w).ker) :=
    P.movingSchurRows b q a ha w.1.1 w.1.2 (hx w hw) imm w.2 sign plane pivot
      (fun i => L.u i w) (fun i => L.right i w) (fun i => L.left i w)
      (L.physical w hw).choose_spec.1 j (T w) (axes w) (belongs w)
      (A (w.1.1,w.1.2)) (read w.1.1 w.1.2 (hx w hw)) r
  have central (r : Module.Basis κ ℝ (op c).ker) :=
    (rows c L.center r).1 atCenter full
  have constDim (w : Z) (hw : w ∈ L.region) :=
    (rank w hw).trans (rank c L.center).symm
  have along := fun h : J => schurAxisSmooth (U := L.region) (u := fun w => axes w h) A cert.1 hx (sm h)
  have frameSmooth := (L.smooth j).2.2
  have nearSpace := schur_columns_near («ι» := Fin 96) (J := J)
    (K := CubicKernelCoordinates (C₀).ker) op L.region L.opened c L.center
  have nearSmooth := nearSpace sop
  have nearRank := nearSmooth constDim
  have nearAxes := nearRank axisOp along
  have nearFrame := nearAxes (L.left j) frameSmooth
  have nearPair := nearFrame pairing
  have window := nearPair central
  let M₁ := fun w : Z => ∃ hw : w.1∈P.rawSource,
    Surjective (intrinsicTerminalSchur (W_at w) (T w) (C_at w hw) (L.u j w))
  have pass (w : Z) (hw : w∈L.region) (r : Module.Basis κ ℝ (op w).ker)
      (top : Submodule.span ℝ (range (fun h i k =>
        pairing (axisOp w h (r k : Cov)) (L.left j w i)))=⊤) : M₁ w := by
    have law := rows w hw r
    have surj := law.2 top
    exact Exists.intro (hx w hw) surj
  have result := schurWindow_map window M₁ pass
  exact result

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On one open set about the original tested stress the complete
projective and registered Schur differentials at every previously
chosen direction are onto for the actual varying compression. -/
theorem MaterialKernelPatch.RawSignedProgram.regular_schur_window
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ center₀∈O ∧ O⊆L.region ∧ ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,
      Surjective (intrinsicTerminalSchur (W_at w) (plane⊓pivot.read.ker) (C_at w hx) (L.u j w)) ∧
      Surjective (intrinsicTerminalSchur (W_at w) (Reg (mark₀ w)) (C_at w hx) (L.u j w)) := by
  classical
  let c : Z := center₀
  let H := plane⊓pivot.read.ker
  let S (w : Z) := mark₀ w
  let R (w : Z) := Reg (S w)
  let reg := materialSchurAxes P.cubicBeta (S c)
  obtain ⟨atC,mem,sm⟩ := P.registered_schur_axes b (S c) hf hflag hsite
  have admitted (w : Z) (hw : w∈L.region) := (L.physical w hw).choose
  have rs := P.raw_submersion.2.1.comp (contDiffOn_fst : ContDiffOn ℝ ∞ Prod.fst L.region) admitted
  have ss : ContDiffOn ℝ ∞ S L.region := contDiff_fst.snd.contDiffOn.prodMk rs.snd
  have inChart := (P.cubic_inputs b hf hflag hsite).2.2.2.2
  let haAxis (_ : Z) (i : Fin (finrank ℝ H)) := (finBasis ℝ H i : Cov)
  let regAxis (w : Z) := reg (S w)
  have hMem (w : Z) (i) : haAxis w i∈H := (finBasis ℝ H i).property
  have rMem (w : Z) (i) : regAxis w i∈R w := mem (S w) i
  have hSpan : Submodule.span ℝ (range (fun i => (⟨haAxis c i,hMem c i⟩ : H)))=⊤ :=
    (finBasis ℝ H).span_eq
  have rSpan : Submodule.span ℝ (range (fun i => (⟨regAxis c i,rMem c i⟩ : R c)))=⊤ := by
    have equal : (fun i => (⟨regAxis c i,rMem c i⟩ : R c))=finBasis ℝ (R c) :=
      funext fun i => Subtype.ext (atC i)
    rw [equal]
    exact (finBasis ℝ (R c)).span_eq
  have rsmooth (i) : ContDiffOn ℝ ∞ (fun w => regAxis w i) L.region :=
    (sm i).comp ss (fun w hw => inChart w.1 (admitted w hw))
  have centerNormal (j : G) :
      Surjective (intrinsicTerminalSchur (W_at c) H C₀ (L.u j c)) ∧
        Surjective (intrinsicTerminalSchur (W_at c) (R c) C₀ (L.u j c)) := by
    rw [show L.u j c = (F.mark j).u from (L.initial j).1]
    exact (RegularSignedGroupFamily.at_mark (W := Forms b P (MarkAt q a)) (C := C₀) F j).2
  have hProgram (j : G) := one_group_schur_window L j width spray hf hflag hsite
    (fun _ => H) haAxis hMem (fun _ => contDiffOn_const) hSpan (centerNormal j).1
  have rProgram (j : G) := one_group_schur_window L j width spray hf hflag hsite
    R regAxis rMem rsmooth rSpan (centerNormal j).2
  exact simultaneous_schur_windows (J := G) L.region L.opened c L.center
    (fun w => w.1 ∈ P.rawSource) admitted
    (fun w hx j => Surjective (intrinsicTerminalSchur (W_at w) H (C_at w hx) (L.u j w)))
    (fun w hx j => Surjective (intrinsicTerminalSchur (W_at w) (R w) (C_at w hx) (L.u j w)))
    hProgram rProgram

end Programs
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.regular_schur_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
