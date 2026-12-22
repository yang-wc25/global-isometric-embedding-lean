import Lean
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

private theorem cast_prop_dep.{u} {α : Type u} {P : α → Prop} {Q : ∀ x, P x → Prop}
    {a₁ a₂ : α} (ha : a₁ = a₂) {h₁ : P a₁} {h₂ : P a₂} (hq : Q a₁ h₁) : Q a₂ h₂ := by
  subst ha; exact hq

open Lean Meta Elab Tactic in
private partial def replaceTwo (p₁ hx : Expr) (e : Expr) : Expr :=
  (go 0 e).run {} |>.1
where
  go (d : Nat) (e : Expr) : StateM (Std.HashMap (Expr × Nat) Expr) Expr := do
    if e == p₁ then return .bvar (d + 1)
    if e == hx then return .bvar d
    if let some r := (← get).get? (e, d) then return r
    let r ← match e with
      | .app f a => pure (.app (← go d f) (← go d a))
      | .lam n t b bi => pure (.lam n (← go d t) (← go (d + 1) b) bi)
      | .forallE n t b bi => pure (.forallE n (← go d t) (← go (d + 1) b) bi)
      | .letE n t v b nd => pure (.letE n (← go d t) (← go d v) (← go (d + 1) b) nd)
      | .mdata m b => pure (.mdata m (← go d b))
      | .proj n i b => pure (.proj n i (← go d b))
      | _ => pure e
    modify (·.insert (e, d) r)
    return r

open Lean Meta Elab Tactic in
private def extractW1 (e : Expr) : Option Expr := do
  let e := e.consumeMData
  let rhs := e.getAppArgs[3]? |>.map (·.consumeMData)
  let c1 := (← rhs).getAppArgs[4]? |>.map (·.consumeMData)
  let c2 := (← c1).getAppArgs[4]? |>.map (·.consumeMData)
  let x := (← c2).getAppArgs.back? |>.map (·.consumeMData)
  let sp := (← x).getAppArgs[2]? |>.map (·.consumeMData)
  let muApp := (← sp).getAppArgs.back? |>.map (·.consumeMData)
  let snd := (← muApp).getAppArgs[0]? |>.map (·.consumeMData)
  (← snd).getAppArgs[2]?

open Lean Meta Elab Tactic in
private def headTag (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => s!"{n}[{e.consumeMData.getAppNumArgs}]"
  | .fvar _ => s!"fvar[{e.consumeMData.getAppNumArgs}]"
  | .bvar i => s!"bvar({i})[{e.consumeMData.getAppNumArgs}]"
  | .mvar _ => s!"mvar[{e.consumeMData.getAppNumArgs}]"
  | .sort _ => "sort"
  | .lam n _ _ _ => s!"lam({n})[{e.consumeMData.getAppNumArgs}]"
  | .forallE n _ _ _ => s!"pi({n})[{e.consumeMData.getAppNumArgs}]"
  | .letE n _ _ _ _ => s!"let({n})[{e.consumeMData.getAppNumArgs}]"
  | .lit _ => "lit"
  | .proj n i _ => s!"proj({n}.{i})[{e.consumeMData.getAppNumArgs}]"
  | _ => "other"

open Lean Meta Elab Tactic in
private def testDefEqBounded (label : String) (a b : Expr) : MetaM Unit := do
  if a == b then
    logInfo m!"CHECK {label}: SYNTACTIC_EQ L={headTag a}"
    return
  let t0 ← IO.monoMsNow
  let h0 ← IO.getNumHeartbeats
  let ok ← withoutModifyingState do
    MonadExcept.tryCatch
      (withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := h0, maxHeartbeats := 2000000 }) do
        withTransparency .all do
          let res ← isDefEq a b
          pure (Except.ok res))
      (fun _ => pure (Except.error "MAXHB"))
  let t1 ← IO.monoMsNow
  let h1 ← IO.getNumHeartbeats
  let dh := (h1 - h0) / 1000
  match ok with
  | .ok true => logInfo m!"CHECK {label}: OK ({dh} khb, {t1 - t0} ms) L={headTag a} R={headTag b}"
  | .ok false => logInfo m!"CHECK {label}: FALSE ({dh} khb, {t1 - t0} ms) L={headTag a} R={headTag b}"
  | .error _ => logInfo m!"CHECK {label}: SLOW ({dh} khb, {t1 - t0} ms) L={headTag a} R={headTag b}"

open Lean Meta Elab Tactic in
elab "subst_w1 " hsrcId:ident hxId:ident outId:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let some dsrc := lctx.findFromUserName? hsrcId.getId | throwError "no hsrc"
    let some dhx := lctx.findFromUserName? hxId.getId | throwError "no hx"
    let tsrc ← instantiateMVars dsrc.type
    let tgt ← instantiateMVars (← g.getType)
    let some p₁ := extractW1 tsrc | throwError "extractW1 failed on hsrc"
    let some p₂ := extractW1 tgt | throwError "extractW1 failed on tgt"
    logInfo m!"SUBST_W1 p1={headTag p₁} p2={headTag p₂} eq={p₁ == p₂}"
    let tp₁ ← inferType p₁
    let thx ← instantiateMVars dhx.type
    let Pbody := replaceTwo p₁ (mkFVar dhx.fvarId) thx
    let Pfun := Expr.lam `p tp₁ (Pbody.lowerLooseBVars 1 1) .default
    let Qbody := replaceTwo p₁ (mkFVar dhx.fvarId) tsrc
    let Qfun := Expr.lam `p tp₁ (Expr.lam `h (mkApp Pfun (.bvar 0)) Qbody .default) .default
    let newTy := (mkApp2 Qfun p₂ (mkFVar dhx.fvarId)).headBeta
    let hp ← mkEqRefl p₁
    let castTerm ← mkAppOptM ``cast_prop_dep #[some tp₁, some Pfun, some Qfun, some p₁, some p₂, some hp, some (mkFVar dhx.fvarId), some (mkFVar dhx.fvarId), some (mkFVar dsrc.fvarId)]
    let (_, g') ← g.note outId.getId castTerm (some newTy)
    replaceMainGoal [g']

open Lean Meta Elab Tactic in
elab "diag_all" : tactic => do
  let gs ← getGoals
  logInfo m!"DIAG open goals count = {gs.length}"
  let diffsRef ← IO.mkRef (#[] : Array (String × MVarId × Expr × Expr))
  let mut idx := 0
  for g in gs do
    let tag ← g.getTag
    let name := s!"g{idx}:{tag}"
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let ty := ty.consumeMData
      if ty.isAppOfArity ``Eq 3 then
        let args := ty.getAppArgs
        if args[1]! == args[2]! then
          logInfo m!"SYNTAX {name}: EQ L={headTag args[1]!}"
        else
          logInfo m!"SYNTAX {name}: DIFF L={headTag args[1]!} R={headTag args[2]!}"
          diffsRef.modify (·.push (name, g, args[1]!, args[2]!))
      else if ty.isAppOfArity ``HEq 4 then
        let args := ty.getAppArgs
        let tyEq := args[0]! == args[2]!
        let valEq := args[1]! == args[3]!
        if tyEq && valEq then
          logInfo m!"SYNTAX {name}: EQ L={headTag args[1]!}"
        else
          logInfo m!"SYNTAX {name}: DIFF(tyEq={tyEq},valEq={valEq}) L={headTag args[1]!} R={headTag args[3]!}"
          if !tyEq then diffsRef.modify (·.push (name ++ ".ty", g, args[0]!, args[2]!))
          if !valEq then diffsRef.modify (·.push (name ++ ".val", g, args[1]!, args[3]!))
      else
        logInfo m!"SYNTAX {name}: OTHER {headTag ty}"
    idx := idx + 1
  let diffs ← diffsRef.get
  for (name, g, a, b) in diffs.reverse do
    g.withContext do
      testDefEqBounded name a b
  setGoals []
  throwError "DIAG_DONE"

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings` using `.choose`/`.choose_spec`
(matching `NativeGaussianFullShapeGroup`) without re-elaborating `Z`, `oldNorm`, or `CLM`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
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
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private theorem mem_pred_heq.{u, v} {α₁ α₂ : Type u} {γ₁ γ₂ : Type v}
    {inst₁ : Membership α₁ γ₁} {inst₂ : Membership α₂ γ₂}
    {s₁ : γ₁} {s₂ : γ₂}
    (hα : α₁ = α₂) (hγ : γ₁ = γ₂) (hinst : HEq inst₁ inst₂) (hs : HEq s₁ s₂) :
    HEq (fun x : α₁ => @Membership.mem α₁ γ₁ inst₁ s₁ x)
        (fun x : α₂ => @Membership.mem α₂ γ₂ inst₂ s₂ x) := by
  subst hα; subst hγ; cases eq_of_heq hinst; cases eq_of_heq hs; rfl

private theorem subtype_val_heq.{u} {α₁ α₂ : Type u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
    {a₁ : Subtype P₁} {a₂ : Subtype P₂}
    (hα : α₁ = α₂) (hP : HEq P₁ P₂) (ha : HEq a₁ a₂) :
    HEq a₁.val a₂.val := by
  subst hα
  cases eq_of_heq hP
  cases eq_of_heq ha
  rfl

private theorem dfunLike_coe_heq.{u, v, w}
    {F₁ F₂ : Type u} {α₁ α₂ : Type v} {β₁ : α₁ → Type w} {β₂ : α₂ → Type w}
    {inst₁ : DFunLike F₁ α₁ β₁} {inst₂ : DFunLike F₂ α₂ β₂}
    {f₁ : F₁} {f₂ : F₂} {a₁ : α₁} {a₂ : α₂}
    (hF : F₁ = F₂) (hα : α₁ = α₂) (hβ : HEq β₁ β₂)
    (hinst : HEq inst₁ inst₂) (hf : HEq f₁ f₂) (ha : HEq a₁ a₂) :
    HEq (@DFunLike.coe F₁ α₁ β₁ inst₁ f₁ a₁)
        (@DFunLike.coe F₂ α₂ β₂ inst₂ f₂ a₂) := by
  subst hF; subst hα
  cases eq_of_heq hβ
  cases eq_of_heq hinst
  cases eq_of_heq hf
  cases eq_of_heq ha
  rfl

private theorem bilin_sum_mono.{z, u, v, w} {Idx : Type z}
    {FI₁ FI₂ : Fintype Idx}
    {V₁ V₂ : Type u}
    {F₁ F₂ : Type v} {G₁ G₂ : Type w}
    {instA₁ : DFunLike F₁ V₁ (fun _ => G₁)} {instA₂ : DFunLike F₂ V₂ (fun _ => G₂)}
    {instB₁ : DFunLike G₁ V₁ (fun _ => ℝ)} {instB₂ : DFunLike G₂ V₂ (fun _ => ℝ)}
    {M₁ : AddCommMonoid V₁} {M₂ : AddCommMonoid V₂}
    {S₁ : HSMul ℝ V₁ V₁} {S₂ : HSMul ℝ V₂ V₂}
    {b₁ : F₁} {b₂ : F₂}
    (t : Idx → ℝ) {f₁ : Idx → V₁} {f₂ : Idx → V₂}
    (hFI : FI₁ = FI₂) (hV : V₁ = V₂) (hF : F₁ = F₂) (hG : G₁ = G₂)
    (hA : HEq instA₁ instA₂) (hB : HEq instB₁ instB₂)
    (hM : HEq M₁ M₂) (hS : HEq S₁ S₂)
    (hb : HEq b₁ b₂) (hf : ∀ i, HEq (f₁ i) (f₂ i))
    {κ a₀ : ℝ} (hle : κ ≤ a₀)
    (h : a₀ ≤ @DFunLike.coe G₁ V₁ (fun _ => ℝ) instB₁
                (@DFunLike.coe F₁ V₁ (fun _ => G₁) instA₁ b₁
                  (@Finset.sum Idx V₁ M₁ (@Finset.univ Idx FI₁) (fun i => @HSMul.hSMul ℝ V₁ V₁ S₁ (t i) (f₁ i))))
                (@Finset.sum Idx V₁ M₁ (@Finset.univ Idx FI₁) (fun i => @HSMul.hSMul ℝ V₁ V₁ S₁ (t i) (f₁ i)))) :
    κ ≤ @DFunLike.coe G₂ V₂ (fun _ => ℝ) instB₂
          (@DFunLike.coe F₂ V₂ (fun _ => G₂) instA₂ b₂
            (@Finset.sum Idx V₂ M₂ (@Finset.univ Idx FI₂) (fun i => @HSMul.hSMul ℝ V₂ V₂ S₂ (t i) (f₂ i))))
          (@Finset.sum Idx V₂ M₂ (@Finset.univ Idx FI₂) (fun i => @HSMul.hSMul ℝ V₂ V₂ S₂ (t i) (f₂ i))) := by
  subst hFI; subst hV; subst hF; subst hG
  cases eq_of_heq hA
  cases eq_of_heq hB
  cases eq_of_heq hM
  cases eq_of_heq hS
  cases eq_of_heq hb
  have hfeq : f₁ = f₂ := funext fun i => eq_of_heq (hf i)
  subst hfeq
  exact hle.trans h

private theorem clm_norm_le_op_to_normed {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ a₀ : ℝ} (hle : κ ≤ a₀) (T : E →L[ℝ] F)
    (h : a₀ ≤ ‖T‖) :
    κ ≤ @Norm.norm (E →L[ℝ] F)
      (@SeminormedAddCommGroup.toNorm _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ ContinuousLinearMap.toNormedAddCommGroup)) T :=
  hle.trans h

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

open CategoryTheory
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

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt
  materialPencilRead

theorem paid_room_core_from_group_norms
    (width : lo < hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
    (imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (q : Parameter) (sign : ℝ)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)} {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)} {piv : Fin (Module.finrank ℝ (Model →L[ℝ] ℝ))}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv)
      (P.cubicBeta (SiteAt P q a)) (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot (X := Model →L[ℝ] ℝ) piv) F)
    (j : Fin (n / (17 * 96))) (v : Fin 96 → ℝ)
    (K : Set ((Parameter × ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker))
    (kc : IsCompact K) (ks : K ⊆ L.region)
    (r : ℝ) (hr : 0 < r)
    (hball : ∀ w ∈ K, ∀ a₀ : ℝ, Metric.closedBall
      (P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) L.u L.right L.left w j) (min a₀ (r / 2))
      ⊆ gaussianSuccessWindow v)
    (hschur : ∀ w ∈ K, ∃ hx : w.1 ∈ P.rawSource,
      let s'' := SiteAt P w.1.1 w.1.2
      let W'' := materialCubicHeld (P.cubicOperator b s'')
      let C'' := Cmp P w.1.1 w.1.2 hx imm
      Surjective (intrinsicTerminalSchur W'' (plane ⊓ (originalMaterialPivot (X := Model →L[ℝ] ℝ) piv).read.ker) C'' (L.u j w)) ∧
      Surjective (intrinsicTerminalSchur W'' (Submodule.span ℝ (Set.range (P.cubicBeta s''))) C'' (L.u j w))) :
    ∃ κ : ℝ, 0 < κ ∧ L.gaussianCoreReadings g j v K κ := by
  have hn := L.compact_original_group_norms g width spray hf hflag hsite hinner hsol K kc ks
  let a₀ := hn.choose
  have ha₀ : 0 < a₀ := hn.choose_spec.1
  have hbounds := hn.choose_spec.2
  have hle : min a₀ (r / 2) ≤ a₀ := min_le_left _ _
  refine ⟨min a₀ (r / 2), lt_min ha₀ (half_pos hr), fun w hw => ?_⟩
  have hx := (hbounds w hw).choose
  have sp := (hbounds w hw).choose_spec
  have two := (hschur w hw).choose_spec
  have hweak := sp.2.2
  have sur := hweak.choose
  have hright := hweak.choose_spec
  have right := hright.choose
  have weak := hright.choose_spec
  exact ⟨hx, hball w hw a₀, two.1, two.2, L.floorAt_mono hle sp.1,
    fun t ht => by
      have hsrc := sp.2.1 t ht
      subst_w1 hsrc hx hsrc'
      refine bilin_sum_mono t rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ hle hsrc'
      intro i
      refine subtype_val_heq ?hα0 ?hP0
        (dfunLike_coe_heq ?hF1 ?hα1 ?hβ1 ?hinst1 ?hf1
          (dfunLike_coe_heq ?hF2 ?hα2 ?hβ2 ?hinst2 ?hf2
            (dfunLike_coe_heq ?hF3 ?hα3 ?hβ3 ?hinst3 ?hf3 ?ha3)))
      diag_all,
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
