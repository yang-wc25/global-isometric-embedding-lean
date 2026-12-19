import CriticalEmbedding.Coefficients.NativeOrdinaryReserveReadings
import CriticalEmbedding.Coefficients.NativeOrdinaryElectedSnd
import CriticalEmbedding.Coefficients.NativeOrdinaryScalarEntries
import CriticalEmbedding.Coefficients.NativeOriginalOrdinaryOpening

/-!
# An ordinary interval on the original winning group

The selected raw mark determines the stress equivalence, covectors,
right pair and all 96 left coordinates. Both the Schur opening and the
two multilinear readings use exactly that choice.
-/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter
open scoped Classical ContDiff BigOperators Topology

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

-- Reuse the canonical norm and keep the original tensor equivalence opaque.
-- The physical equalities below are supplied by the native reading lemmas.
set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.gaussianLeftTensor
  MaterialKernelPatch.gaussianNormalRead MaterialKernelPatch.movingGaussianMatrices
  MaterialKernelPatch.openedReadTables originalOpeningRiesz cubicKernelCoordinatesEquiv
  physicalFastCovector OriginalOpeningReserve
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] phaseRowGram physicalReadingForms columnsOfRealImag

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation "Two" => (Fin 2 → ℝ)

private theorem winning_pair_transport {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d d' : (Fin 2 → Matrix I J ℝ) × (Fin 2 → Matrix I J ℝ)}
    (same : d = d')
    (h : let X := columnsOfRealImag (d.1 0) (d.1 1)
         let V := columnsOfRealImag (d.2 0) (d.2 1)
         9 ≤ ((phaseRowGram X V).map Complex.re).rank ∧
          ∃ v : J → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    let X := columnsOfRealImag (d'.1 0) (d'.1 1)
    let V := columnsOfRealImag (d'.2 0) (d'.2 1)
    9 ≤ ((phaseRowGram X V).map Complex.re).rank ∧
      ∃ v : J → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v) := by
  subst d'
  exact h

set_option maxHeartbeats 200000 in
private theorem step_opening
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hw : w ∈ L.region) (hx : w.1 ∈ P.rawSource) (j : G)
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    let u := L.u j w
    let τnow := (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm)
      ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
    let native := Native w hx
    let cot := Cot w hx
    let k := sprayMark ord (μ w.1.2)
    let K := chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      radius B (materialRawDecode (n := n) w.1.1) k
    let selected := fun i => (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm)
      ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))
    let polar := fun (v v' : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v v'
    let sq := fun (v : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
      originalSquare (I := IM) k.1 v t.val
    physicalOpeningReadings (X := Cov) (E₀ := Fin (n-1) → ℝ)
      (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K) (W_at w) (C_at w hx) cot native polar sq
      plane pivot.read u τnow sign (L.right j w) selected :=
  L.ordinary_opening_of_schur w hw hx j schur

set_option maxHeartbeats 200000 in
private theorem step_apply_reserve
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hw : w ∈ L.region) (hx : w.1 ∈ P.rawSource) (j : G)
    {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (test : ↥Tang → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:Tang), ∀ g : Prop, g → test v g)
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9 ≤ ((phaseRowGram X V).map Complex.re).rank ∧
        ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    let u := L.u j w
    let τnow := (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm)
      ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
    let native := Native w hx
    let cot := Cot w hx
    let k := sprayMark ord (μ w.1.2)
    let K := chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      radius B (materialRawDecode (n := n) w.1.1) k
    let selected := fun i => (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm)
      ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))
    let polar := fun (v v' : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
      HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1) t.val v v'
    let sq := fun (v : TangentSpace IM k.1 →L[ℝ] ℝ) (t : K) =>
      originalSquare (I := IM) k.1 v t.val
    let tab := P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)
    ∃ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → Cov) (l : ℝ × ℝ → Fin 2 → Y_at w hx)
      (d₂ : Two), (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      let ξ (y : ℝ × ℝ) := u + (ψ y : Cov)
      let right (y : ℝ × ℝ) := (rightAt (W_at w) (C_at w hx) (ξ y)).map cot.toLinearMap
      let left (y : ℝ × ℝ) (i : Fin 2) := native ((RieszAt w hx).symm (l y i))
      let t (y : ℝ × ℝ) := tab (ξ y) (r y) (l y)
      (∀ s, ξ (0,s) = u ∧ r (0,s) = L.right j w) ∧
      ∃ (a₀ c₀ c₁ : Fin 96 → ℝ) (radius gain : ℝ),
        LinearIndependent ℝ ![a₀,c₀] ∧ 0 < radius ∧ 0 < gain ∧
        (∀ s : ℝ, |s| ≤ radius → ∀ v : Fin 2 → ℝ, ‖v‖ = 1 →
          gain ≤ ‖∑ i, v i • ![a₀, c₀ + s • c₁] i‖) ∧
        ((∀ s : ℝ,
          let ref := fun i => (RieszAt w hx) (selected i)
          l (0,s) = ![∑ i, a₀ i • ref i, ∑ i, (c₀ + s • c₁) i • ref i]) ∧
         (∀ y ∈ Metric.ball ((0,0):ℝ × ℝ) radius,
           ContDiffAt ℝ ∞ ψ y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) y) ∧
             (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
             (∀ i, cot (r y i) ∈ right y) ∧
             ∀ i η, polar (cot (ξ y)) η (left y i) = 0)) ∧
        ∀ α : ℝ, 0 < α → OriginalOpeningReserve (fun y => (t y).1) (fun y => (t y).2)
          ![Pi.single 0 (1:ℝ), d₂] (fun y => test (ψ y) (ξ y ∈ plane ∧ pivot.read (ξ y) = 1 ∧
            0 < sign * sq (cot (ξ y)) (native τnow) ∧ finrank ℝ (right y) = 2 ∧
            (∀ i, cot (r y i) ∈ right y) ∧ (∀ η, η ∈ right y ↔ ∀ Q : K, polar (cot (ξ y)) η Q = 0) ∧
            (∀ i η, polar (cot (ξ y)) η (left y i) = 0) ∧
            Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (ξ y)))) (min α radius) := by
  intro u τnow native cot k K selected polar sq tab
  let km := μ w.1.2
  let pair := P.movingGaussianMatrices b q a ha imm names normal basis w.1.1 w.1.2 hx
    u (L.right j w) (L.left j w)
  let read : Y_at w hx → Old km.1.1 := fun y =>
    (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm ((RieszAt w hx).symm y)).val
  let row (i : Fin n) (v : Cov) (s : Old km.1.1) : ℝ :=
    (basis w.1.2).coord i (gaussianPolarTangent (n := n) (M := M) km.1.1 s (cot v))
  let speed (i : Fin n) (ξ v : Cov) (s : Old km.1.1) : ℝ :=
    physicalFastCovector «D» raw z sf d ds δ C code km.1.1 s km.2
      (gaussianValueColumn (f := f) ord radius B km w.1.1) names (normal w.1.2)
      (P.gaussianNormalRead w.1.1 w.1.2 hx names (normal w.1.2) ξ v) (basis w.1.2 i)
  let original (t : Fin 96) : Old km.1.1 :=
    P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hx (L.left j w t)
  have equal : L.gaussianMatrices b P names normal basis w j = pair := by
    unfold MaterialKernelPatch.RawSignedProgram.gaussianMatrices
    exact dite_eq_left hx
  have opening := step_opening L w hw hx j schur
  have hSame : ∀ t, read ((RieszAt w hx) (selected t)) = original t := fun t =>
    P.ordinary_original_tensor b q a ha w.1.1 w.1.2 hx imm (L.left j w t)
  have hLin := P.opening_entries_scalar_linear b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)
  have hPair1 := P.elected_pair_fst_eq b q a ha w.1.1 w.1.2 hx imm names normal basis u (L.right j w) (L.left j w)
  have hPair2 := P.elected_pair_snd_eq b q a ha w.1.1 w.1.2 hx imm names normal basis u (L.right j w) (L.left j w)
  have hTab1 := P.elected_opened_fst_eq b w.1.1 w.1.2 hx imm names normal basis
  have hTab2 := P.elected_opened_snd_eq b w.1.1 w.1.2 hx imm names normal basis
  have hGood := winning_pair_transport equal good
  exact reserve_of_physical_opening_from_scalar (I := Fin n) (X := Cov) (E₀ := Fin (n-1) → ℝ)
    (V := TangentSpace IM k.1 →L[ℝ] ℝ) (K := ↥K)
    (W_at w) (C_at w hx) cot native polar sq plane pivot.read
    u τnow sign (L.right j w) selected
    native.injective opening pair tab
    read row speed original hSame hLin hPair1 hPair2 hTab1 hTab2 test keep hGood

set_option maxHeartbeats 200000 in
/-- Apply the physical opening and the two table identifications to
this mark before restricting the angular neighborhood. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_reserve_from_germ
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (test : ↥Tang → Prop → Prop) (keep : ∀ᶠ v in 𝓝 (0:Tang),∀ g : Prop,g → test v g)
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧ ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  let _ := hf
  exact step_apply_reserve L w hw hx j names normal basis schur test keep good

end Program
end MaterialPatchProofs

#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_reserve_from_germ

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
