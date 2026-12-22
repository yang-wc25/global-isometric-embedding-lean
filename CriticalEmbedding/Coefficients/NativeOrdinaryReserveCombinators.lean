import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData
import CriticalEmbedding.Coefficients.NativeOrdinaryReserveUpgrade

/-!
# Opaque combinators on `MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere`

Wraps the polymorphic `OrdinaryReserveWitness` combinators from
`NativeOrdinaryReserveUpgrade` directly at the `ordinaryReserveWhere` interface
using the exact same canonical instances as `NativeOrdinarySpectrumData`, so
downstream Pass 1–2 files keep `ordinaryReserveWhere` locally irreducible and
never trigger cross-module `OrdinaryReserveWitness` unfolding.
-/

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 260000
set_option profiler true
set_option profiler.threshold 50
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option warn.classDefReducibility false in
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
attribute [local irreducible] MaterialKernelPatch.openedReadTables
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur originalOpeningRiesz cubicKernelCoordinatesEquiv
  OriginalOpeningReserve OriginalOpeningSpectrum physicalFastCovector
  materialRawDecode originalSquare materialCompression originalIntegerHeld
  retainedPlaneExponent materialSpray materialCubicForm
  Stress.referenceNormalSprayStressQuadratic

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)}
  {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n))
    (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)
    onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)
local notation:max "LeftAt" w:arg hx:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w hx).ker)

theorem MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere_upgrade_germ_and
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1))
    {P₀ P₁ : ↥Tang → Prop}
    (paid : L.ordinaryReserveWhere w hx j names normal basis (fun v g => P₀ v ∧ g))
    (Q : ↥Tang → (Fin 2 → Cov) → Prop)
    (hgerm : ∀ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → Cov),
      L.u j w + (ψ (0, 0) : Cov) = L.u j w → r (0, 0) = L.right j w →
      ContDiffAt ℝ ∞ ψ (0, 0) → (∀ i, ContDiffAt ℝ ∞ (fun z => r z i) (0, 0)) →
      ∀ᶠ y in 𝓝 ((0, 0) : ℝ × ℝ), Q (ψ y) (r y))
    (hstep : ∀ (v : ↥Tang) (r : Fin 2 → Cov),
      Q v r →
      finrank ℝ (rightAt (W_at w) (C_at w hx) (L.u j w + (v : Cov))) = 2 →
      (∀ i, r i ∈ rightAt (W_at w) (C_at w hx) (L.u j w + (v : Cov))) →
      P₁ v) :
    L.ordinaryReserveWhere w hx j names normal basis (fun v g => P₀ v ∧ g ∧ P₁ v) :=
  ordinaryReserveWitness_upgrade_germ_and (P₀ := P₀) (P₁ := P₁) paid Q hgerm hstep

theorem MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere_map_and_right
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1))
    {P₀ P₁ : ↥Tang → Prop}
    (paid : L.ordinaryReserveWhere w hx j names normal basis (fun v g => P₀ v ∧ g))
    (hstep : ∀ v : ↥Tang, P₀ v → finrank ℝ (rightAt (W_at w) (C_at w hx) (L.u j w + (v : Cov))) = 2 → P₁ v) :
    L.ordinaryReserveWhere w hx j names normal basis (fun v g => P₁ v ∧ g) :=
  ordinaryReserveWitness_map_and_right (P₀ := P₀) (P₁ := P₁) paid hstep

theorem MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere_map_and_moving
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1))
    {P₀ P₁ : ↥Tang → Prop}
    (paid : L.ordinaryReserveWhere w hx j names normal basis (fun v g => P₀ v ∧ g))
    (hstep : ∀ v : ↥Tang, P₀ v → pivot.read (L.u j w + (v : Cov)) = 1 →
      0 < sign * originalSquare (I := IM) (k₀ w).1 ((Cot w hx) (L.u j w + (v : Cov)))
        ((Native w hx) ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))).val →
      Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w + (v : Cov))) → P₁ v) :
    L.ordinaryReserveWhere w hx j names normal basis (fun v g => (P₀ v ∧ g) ∧ P₁ v) :=
  ordinaryReserveWitness_map_and_moving
    (W := W_at w) (C := C_at w hx) (cot := Cot w hx) (nat := Native w hx)
    (polar := fun v₁ v₂ t => packetPolarRow (n := n) (M := M) (k₀ w).1 v₁ v₂ t.val)
    (squareRead := fun v₁ t => originalSquare (I := IM) (k₀ w).1 v₁ t.val)
    (plane := plane) (p := pivot.read) (u := L.u j w)
    (τ := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
    (sign := sign) (r₀ := L.right j w)
    (selected := fun i => (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
    (tables := P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis)
    (P₀ := P₀) (P₁ := P₁) paid hstep

theorem MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere_extract_moving_rows
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1))
    {P₀ P₁ : ↥Tang → Prop}
    {P₂ : (ℝ × ℝ → ↥Tang) → (ℝ × ℝ → Fin 2 → Cov) → (ℝ × ℝ → Fin 2 → LeftAt w hx) → ℝ × ℝ → Prop}
    (paid : L.ordinaryReserveWhere w hx j names normal basis (fun v g => (P₀ v ∧ g) ∧ P₁ v))
    (hrow : ∀ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → Cov) (l : ℝ × ℝ → Fin 2 → LeftAt w hx) (y : ℝ × ℝ),
      Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w + (ψ y : Cov))) →
      (∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
        (∀ i, (Cot w hx) (r t i) ∈ (rightAt (W_at w) (C_at w hx) (L.u j w + (ψ t : Cov))).map (Cot w hx).toLinearMap) ∧
        ∀ i η, packetPolarRow (n := n) (M := M) (k₀ w).1 ((Cot w hx) (L.u j w + (ψ t : Cov))) η
          ((Native w hx) ((RieszAt w hx).symm (l t i))).val = 0) →
      P₂ ψ r l y) :
    ∃ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → Cov) (l : ℝ × ℝ → Fin 2 → LeftAt w hx) (d₂ : Fin 2 → ℝ),
      (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      ∀ α : ℝ, 0 < α →
        OriginalOpeningReserve
          (fun y => (P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis (L.u j w + (ψ y : Cov)) (r y) (l y)).1)
          (fun y => (P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis (L.u j w + (ψ y : Cov)) (r y) (l y)).2)
          ![Pi.single 0 (1 : ℝ), d₂]
          (fun y => P₀ (ψ y) ∧ P₁ (ψ y) ∧ P₂ ψ r l y) α :=
  ordinaryReserveWitness_extract_moving_rows
    (W := W_at w) (C := C_at w hx) (cot := Cot w hx) (nat := Native w hx)
    (polar := fun v₁ v₂ t => packetPolarRow (n := n) (M := M) (k₀ w).1 v₁ v₂ t.val)
    (squareRead := fun v₁ t => originalSquare (I := IM) (k₀ w).1 v₁ t.val)
    (plane := plane) (p := pivot.read) (u := L.u j w)
    (τ := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
    (sign := sign) (r₀ := L.right j w)
    (selected := fun i => (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
    (tables := P.openedReadTables b w.1.1 w.1.2 hx imm names normal basis)
    (P₀ := P₀) (P₁ := P₁) (P₂ := P₂) paid hrow

end Program
end MaterialPatchProofs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
