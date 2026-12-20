import CriticalEmbedding.Coefficients.NativeGroupReserveReadings
import Lean

open Lean Meta in
private partial def walkUnique (e1 e2 : Expr) :
    StateM (Std.HashSet (UInt64 × UInt64) × Std.HashSet String × Nat) Unit := do
  let e1 := e1.consumeMData.headBeta
  let e2 := e2.consumeMData.headBeta
  if e1 == e2 then return
  let (vis, diffs, steps) ← get
  if steps > 200000 || diffs.size > 80 then return
  let key := (hash e1, hash e2)
  if vis.contains key then return
  set (vis.insert key, diffs, steps + 1)
  match e1, e2 with
  | .letE _ _ v1 b1 _, e2 => walkUnique (b1.instantiate1 v1) e2
  | e1, .letE _ _ v2 b2 _ => walkUnique e1 (b2.instantiate1 v2)
  | .app f1 a1, .app f2 a2 =>
    if f1.getAppFn == f2.getAppFn && e1.getAppNumArgs == e2.getAppNumArgs then
      walkUnique f1 f2
      walkUnique a1 a2
    else
      let s1 := toString f1.getAppFn
      let s2 := toString f2.getAppFn
      let msg := s!"APP_DIFF: ({e1.getAppNumArgs}) {s1}  VS  ({e2.getAppNumArgs}) {s2}"
      modify fun (v, d, s) => (v, d.insert msg, s)
  | .lam _ t1 b1 _, .lam _ t2 b2 _ =>
    walkUnique t1 t2
    walkUnique b1 b2
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ =>
    walkUnique t1 t2
    walkUnique b1 b2
  | _, _ =>
    let s1 := toString e1.getAppFn
    let s2 := toString e2.getAppFn
    let msg := s!"NODE_DIFF: ({e1.ctorName}) {s1}  VS  ({e2.ctorName}) {s2}"
    modify fun (v, d, s) => (v, d.insert msg, s)

open Lean Meta in
private def collectDiffs (e1 e2 : Expr) : List String :=
  let (_, (_, diffs, _)) := (walkUnique e1 e2).run ({}, {}, 0)
  diffs.toList

open Lean Meta in
private partial def peelLet : Expr → Expr
  | .letE _ _ v b _ => peelLet (b.instantiate1 v)
  | .mdata _ e => peelLet e
  | e => e

open Lean Meta in
private def peelExists (e : Expr) (arg : Expr) : MetaM Expr := do
  match peelLet e with
  | .app (.app (.const ``Exists _) _) (.lam _ _ b _) => pure (b.instantiate1 arg)
  | other => throwError "expected Exists, got {other.ctorName} / {other.getAppFn}"

open Lean Meta in
private def peelAnd (e : Expr) : MetaM (Expr × Expr) := do
  match peelLet e with
  | .app (.app (.const ``And _) a) b => pure (a, b)
  | other => throwError "expected And, got {other.ctorName} / {other.getAppFn}"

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
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup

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
local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program
set_option maxHeartbeats 200000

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

theorem bisect3_diff_witness_vs_reserve
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (test : ↥Tang → Prop → Prop)
    (wit : OrdinaryReserveWitness (I := Fin n) (X := Cov) (E₀ := Fin (n - 1) → ℝ)
      (V := TangentSpace IM (sprayMark ord (μ w.1.2)).1 →L[ℝ] ℝ)
      (K := ↥(NativeKer radius B (materialRawDecode (n := n) w.1.1) (sprayMark ord (μ w.1.2))))
      (W_at w) (C_at w hx)
      (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx))
      (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm)
      (fun v₁ v₂ t => packetPolarRow (n := n) (M := M) (sprayMark ord (μ w.1.2)).1 v₁ v₂ t.val)
      (fun v₁ t => originalSquare (I := IM) (sprayMark ord (μ w.1.2)).1 v₁ t.val)
      plane pivot.read (L.u j w)
      (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
        ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
      sign (L.right j w)
      (fun i => P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
        ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i)))
      (P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)) test) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  let ψ := wit.ψ
  let r := wit.r
  let l := wit.l
  let d₂ := wit.d₂
  let a₀ := wit.a₀
  let c₀ := wit.c₀
  let c₁ := wit.c₁
  let gR := wit.gainRadius
  let gn := wit.gain
  have w_cent := wit.center
  have w_hl := wit.hl
  have w_hball := wit.hball
  have w_hres := wit.hres
  run_tac Lean.Elab.Tactic.withMainContext do
    let lctx ← Lean.MonadLCtx.getLCtx
    let getVal (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
      let some d := lctx.findFromUserName? nm | throwError "missing {nm}"
      pure (d.value?.getD d.toExpr)
    let getTy (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
      let some d := lctx.findFromUserName? nm | throwError "missing {nm}"
      pure d.type
    let goal ← Lean.Elab.Tactic.getMainTarget
    let some unfolded ← Lean.Meta.unfoldDefinition? goal | throwError "could not unfold goal"
    let e ← _root_.peelExists unfolded (← getVal `ψ)
    let e ← _root_.peelExists e (← getVal `r)
    let e ← _root_.peelExists e (← getVal `l)
    let e ← _root_.peelExists e (← getVal `d₂)
    let (_, e) ← _root_.peelAnd e
    let (s_cent, e) ← _root_.peelAnd e
    let e ← _root_.peelExists e (← getVal `a₀)
    let e ← _root_.peelExists e (← getVal `c₀)
    let e ← _root_.peelExists e (← getVal `c₁)
    let e ← _root_.peelExists e (← getVal `gR)
    let e ← _root_.peelExists e (← getVal `gn)
    let (_, e) ← _root_.peelAnd e
    let (_, e) ← _root_.peelAnd e
    let (_, e) ← _root_.peelAnd e
    let (_, e) ← _root_.peelAnd e
    let (s_rows, s_res) ← _root_.peelAnd e
    let (s_hl, s_hball) ← _root_.peelAnd s_rows
    for (tag, sE, wNm) in [("cent", s_cent, `w_cent), ("hl", s_hl, `w_hl), ("hball", s_hball, `w_hball), ("hres", s_res, `w_hres)] do
      let wE ← getTy wNm
      let diffs := _root_.collectDiffs sE wE
      Lean.logInfo m!"WIT_VS_RES {tag} ({diffs.length}):\n{String.intercalate "\n" diffs}"
    throwError "BISECT3_DONE"

end Program
end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
