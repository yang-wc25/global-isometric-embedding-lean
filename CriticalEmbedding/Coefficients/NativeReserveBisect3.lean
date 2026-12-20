import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas
import Lean

open Lean Meta in
partial def bisectFindExprDiffs (e1 e2 : Expr) (fuel : Nat := 15) (path : String := "") : MetaM (List String) := do
  if fuel == 0 || e1 == e2 then return []
  if (← isProof e1) && (← isProof e2) then return []
  match e1, e2 with
  | .mdata _ x1, x2 => bisectFindExprDiffs x1 x2 fuel path
  | x1, .mdata _ x2 => bisectFindExprDiffs x1 x2 fuel path
  | .app f1 a1, .app f2 a2 =>
    let d1 ← bisectFindExprDiffs f1 f2 fuel (path ++ ".f")
    if d1.length >= fuel then return d1
    let d2 ← bisectFindExprDiffs a1 a2 (fuel - d1.length) (path ++ ".a")
    return d1 ++ d2
  | .lam n t1 b1 bi, .lam _ t2 b2 _ =>
    let d1 ← bisectFindExprDiffs t1 t2 fuel (path ++ ".lt")
    if d1.length >= fuel then return d1
    withLocalDecl n bi t1 fun x => do
      let d2 ← bisectFindExprDiffs (b1.instantiate1 x) (b2.instantiate1 x) (fuel - d1.length) (path ++ ".lb")
      return d1 ++ d2
  | .forallE n t1 b1 bi, .forallE _ t2 b2 _ =>
    let d1 ← bisectFindExprDiffs t1 t2 fuel (path ++ ".ft")
    if d1.length >= fuel then return d1
    withLocalDecl n bi t1 fun x => do
      let d2 ← bisectFindExprDiffs (b1.instantiate1 x) (b2.instantiate1 x) (fuel - d1.length) (path ++ ".fb")
      return d1 ++ d2
  | .letE n t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
    let d0 := if nd1 != nd2 then [s!"DIFF nondep at {path}: {nd1} vs {nd2}"] else []
    let d1 ← bisectFindExprDiffs t1 t2 (fuel - d0.length) (path ++ ".zt")
    let d2 ← if d0.length + d1.length >= fuel then pure [] else bisectFindExprDiffs v1 v2 (fuel - d0.length - d1.length) (path ++ ".zv")
    if d0.length + d1.length + d2.length >= fuel then return d0 ++ d1 ++ d2
    withLetDecl n t1 v1 fun x => do
      let d3 ← bisectFindExprDiffs (b1.instantiate1 x) (b2.instantiate1 x) (fuel - d0.length - d1.length - d2.length) (path ++ ".zb")
      return d0 ++ d1 ++ d2 ++ d3
  | _, _ =>
    return [s!"DIFF at {path}: ({e1.ctorName}) {e1.getAppFn}  VS  ({e2.ctorName}) {e2.getAppFn}"]

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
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
open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.openedReadTables originalOpeningRiesz
  cubicKernelCoordinatesEquiv OriginalOpeningReserve
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm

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

section Program
set_option maxHeartbeats 250000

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
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)

theorem bisect3_only_cent
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (test : ↥Tang → Prop → Prop)
    (paid : L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  obtain ⟨ψ,r,l,d₂,dir,cent,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,⟨hl,hball⟩,buy⟩ := paid
  have cent' : ∀ t, L.u j w + (ψ (0, t) : Cov) = L.u j w ∧ r (0, t) = L.right j w := cent
  have htest_hl : (∀ t : ℝ,
      let ref := fun i : Fin 96 => originalOpeningRiesz (W_at w) (C_at w hx)
        (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
      l (0, t) = ![∑ i, a₀ i • ref i, ∑ i, (c₀ + t • c₁) i • ref i]) → True := fun _ => trivial
  have _ : True := by
    run_tac Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.MonadLCtx.getLCtx
      let some d1 := lctx.findFromUserName? `hl | throwError "no hl"
      let some d2 := lctx.findFromUserName? `htest_hl | throwError "no htest_hl"
      let t2 := d2.type.bindingDomain!
      let diffs ← _root_.bisectFindExprDiffs d1.type t2 20 ""
      Lean.logInfo m!"FOUND {diffs.length} DIFFS:\n{String.intercalate "\n" diffs}"
    trivial
  exact ⟨ψ,r,l,d₂,dir,cent',a₀,c₀,c₁,radius,gain,ind,pr,pg,low,⟨hl,hball⟩,buy⟩

end Program
end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
