import Lean
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings` using `Exists.elim`,
1-step `SignedProgramData.left` projection congruence (`congr_fn_real`), and
an O(DAG) `have`-shared structural `HEq` bridge (`mkBridgeHEq`). -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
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

private theorem congr_fn_real {α : Type} (F : α → ℝ) {x y : α} (h : x = y) : F x = F y :=
  congrArg F h

private theorem le_trans_of_three_eq {κ a₀ x₁ y₁ y₂ x₂ : ℝ}
    (hle : κ ≤ a₀) (h1 : x₁ = y₁) (hm : y₁ = y₂) (h2 : x₂ = y₂) (hx : a₀ ≤ x₁) : κ ≤ x₂ :=
  h2.symm ▸ hm ▸ h1 ▸ hle.trans hx

private theorem prop_heq (P : Prop) (a b : P) : HEq a b := HEq.rfl

private theorem proof_heq_of_type_eq {P Q : Prop} (h : P = Q) (p : P) (q : Q) : HEq p q := by
  subst h; exact heq_of_eq (Subsingleton.elim p q)

private theorem heq_rec_step.{u} {α : Sort u} {P : α → Prop} {x y : α}
    (h : HEq x y) (py : P y) : P x :=
  (eq_of_heq h).symm ▸ py

private theorem lam_heq.{u, v}
    {α₁ α₂ : Sort u} {β₁ : α₁ → Sort v} {β₂ : α₂ → Sort v}
    {f₁ : ∀ x : α₁, β₁ x} {f₂ : ∀ x : α₂, β₂ x}
    (hα : α₁ = α₂)
    (hβ : ∀ (x₁ : α₁) (x₂ : α₂), HEq x₁ x₂ → β₁ x₁ = β₂ x₂)
    (hf : ∀ (x₁ : α₁) (x₂ : α₂), HEq x₁ x₂ → HEq (f₁ x₁) (f₂ x₂)) :
    HEq f₁ f₂ := by
  subst hα
  have hβeq : β₁ = β₂ := funext fun x => hβ x x HEq.rfl
  subst hβeq
  exact heq_of_eq (funext fun x => eq_of_heq (hf x x HEq.rfl))

private theorem forall_eq.{u, v}
    {α₁ α₂ : Sort u} {β₁ : α₁ → Sort v} {β₂ : α₂ → Sort v}
    (hα : α₁ = α₂)
    (hβ : ∀ (x₁ : α₁) (x₂ : α₂), HEq x₁ x₂ → β₁ x₁ = β₂ x₂) :
    (∀ x : α₁, β₁ x) = (∀ x : α₂, β₂ x) := by
  subst hα
  have hβeq : β₁ = β₂ := funext fun x => hβ x x HEq.rfl
  subst hβeq; rfl

private def moduleSmul.{u, v} {R : Type u} {X : Type v} {S : Semiring R} {A : AddCommMonoid X}
    (M : @Module R X S A) (r : R) (x : X) : X := @SMul.smul R X M.toSMul r x

private theorem module_heq_of_smul_same.{u, v} {R : Type u} {S₁ S₂ : Semiring R}
    {X : Type v} {A₁ A₂ : AddCommMonoid X}
    {M₁ : @Module R X S₁ A₁} {M₂ : @Module R X S₂ A₂}
    (hS : S₁ = S₂) (hA : A₁ = A₂)
    (hsmul : ∀ (r : R) (x : X), moduleSmul M₁ r x = moduleSmul M₂ r x) :
    HEq M₁ M₂ := by
  subst hS; subst hA
  exact heq_of_eq (Module.ext (funext fun r => funext fun x => hsmul r x))

private theorem dfunLike_coe_heq.{u, v, w}
    {F₁ F₂ : Sort u} {α₁ α₂ : Sort v}
    {β₁ : α₁ → Sort w} {β₂ : α₂ → Sort w}
    {inst₁ : DFunLike F₁ α₁ β₁} {inst₂ : DFunLike F₂ α₂ β₂}
    {f₁ : F₁} {f₂ : F₂} {a₁ : α₁} {a₂ : α₂}
    (hF : F₁ = F₂) (hα : α₁ = α₂) (hβ : HEq β₁ β₂)
    (hinst : HEq inst₁ inst₂) (hf : HEq f₁ f₂) (ha : HEq a₁ a₂) :
    HEq (@DFunLike.coe F₁ α₁ β₁ inst₁ f₁ a₁) (@DFunLike.coe F₂ α₂ β₂ inst₂ f₂ a₂) := by
  subst hF; subst hα; cases eq_of_heq hβ; cases eq_of_heq hinst; cases eq_of_heq hf; cases eq_of_heq ha; rfl

private theorem subtype_val_heq.{u} {α₁ α₂ : Sort u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
    {a₁ : Subtype P₁} {a₂ : Subtype P₂}
    (hα : α₁ = α₂) (hP : HEq P₁ P₂) (ha : HEq a₁ a₂) :
    HEq (@Subtype.val α₁ P₁ a₁) (@Subtype.val α₂ P₂ a₂) := by
  subst hα; cases eq_of_heq hP; cases eq_of_heq ha; rfl

private theorem hsmul_heq.{u, v, w}
    {α₁ α₂ : Type u} {β₁ β₂ : Type v} {γ₁ γ₂ : Type w}
    {inst₁ : HSMul α₁ β₁ γ₁} {inst₂ : HSMul α₂ β₂ γ₂}
    {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hγ : γ₁ = γ₂)
    (hinst : HEq inst₁ inst₂) (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (@HSMul.hSMul α₁ β₁ γ₁ inst₁ a₁ b₁) (@HSMul.hSMul α₂ β₂ γ₂ inst₂ a₂ b₂) := by
  subst hα; subst hβ; subst hγ; cases eq_of_heq hinst; cases eq_of_heq ha; cases eq_of_heq hb; rfl

private theorem finset_sum_heq.{u, v}
    {ι₁ ι₂ : Type u} {β₁ β₂ : Type v}
    {M₁ : AddCommMonoid β₁} {M₂ : AddCommMonoid β₂}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {f₁ : ι₁ → β₁} {f₂ : ι₂ → β₂}
    (hι : ι₁ = ι₂) (hβ : β₁ = β₂) (hM : HEq M₁ M₂)
    (hs : HEq s₁ s₂) (hf : HEq f₁ f₂) :
    HEq (@Finset.sum ι₁ β₁ M₁ s₁ f₁) (@Finset.sum ι₂ β₂ M₂ s₂ f₂) := by
  subst hι; subst hβ; cases eq_of_heq hM; cases eq_of_heq hs; cases eq_of_heq hf; rfl

private theorem cubicEquiv_heq.{u}
    {Y₁ Y₂ : Type u}
    {G₁ : AddCommGroup Y₁} {G₂ : AddCommGroup Y₂}
    {M₁ : @Module ℝ Y₁ _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y₂ _ G₂.toAddCommMonoid}
    {F₁ : @Module.Finite ℝ Y₁ _ G₁.toAddCommMonoid M₁}
    {F₂ : @Module.Finite ℝ Y₂ _ G₂.toAddCommMonoid M₂}
    (hY : Y₁ = Y₂) (hG : HEq G₁ G₂) (hM : HEq M₁ M₂) :
    HEq (@cubicKernelCoordinatesEquiv Y₁ G₁ M₁ F₁)
        (@cubicKernelCoordinatesEquiv Y₂ G₂ M₂ F₂) := by
  subst hY
  have hGeq : G₁ = G₂ := eq_of_heq hG; subst hGeq
  have hMeq : M₁ = M₂ := eq_of_heq hM; subst hMeq
  rfl

open Lean Meta Elab Tactic in
private def decLevel (l : Level) : Level :=
  match l with | .succ w => w | w => w

open Lean Meta Elab Tactic in
private def say (s : String) : MetaM Unit := do
  logInfo s
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

open Lean Meta Elab Tactic in
private def headDesc (e : Expr) : String :=
  let c := e.consumeMData
  match c.getAppFn with
  | .const n _ => s!"{n}[{c.getAppNumArgs}]"
  | .fvar _ => s!"fvar[{c.getAppNumArgs}]"
  | .bvar k => s!"bvar{k}[{c.getAppNumArgs}]"
  | .proj n i _ => s!"proj({n}.{i})[{c.getAppNumArgs}]"
  | .lam n _ _ _ => s!"lam({n})"
  | .forallE n _ _ _ => s!"forall({n})"
  | _ => "other"

open Lean Meta Elab Tactic in
private def isFormGroupHead (e : Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .const n _ =>
    let s := n.toString
    s.endsWith ".atlasTableFormGroup" || s.endsWith ".formGroup"
  | _ => false

open Lean Meta Elab Tactic in
private def expandProj (e : Expr) : MetaM (Option Expr) := do
  match e with
  | .proj structName idx s =>
    let env ← getEnv
    let some info := getStructureInfo? env structName | return none
    let some fieldInfo := info.fieldInfo[idx]? | return none
    let ts ← inferType s
    let ts' ← if ts.consumeMData.isAppOf structName then pure ts.consumeMData else do
      pure (← whnf ts).consumeMData
    let .const _ lvls := ts'.getAppFn | return none
    return some (mkAppN (.const fieldInfo.projFn lvls) (ts'.getAppArgs.push s))
  | _ => return none

open Lean Meta Elab Tactic in
private structure BridgeState where
  globalCache : Std.HashMap (Expr × Expr) Expr := {}
  globalBinds : Array (FVarId × Expr × Expr) := #[]
  localCache : Std.HashMap (Expr × Expr) Expr := {}
  localBinds : Array (FVarId × Expr × Expr) := #[]
  localFVars : Std.HashSet FVarId := {}

open Lean Meta Elab Tactic in
private def usesAnyFVar (s : Std.HashSet FVarId) (e : Expr) : Bool :=
  if s.isEmpty || !e.hasFVar then false
  else (e.find? fun sub => match sub with | .fvar id => s.contains id | _ => false).isSome

open Lean Meta Elab Tactic in
private def wrapHaves (binds : Array (FVarId × Expr × Expr)) (body : Expr) : Expr :=
  if binds.isEmpty then body
  else Id.run do
    let fvs : Array Expr := binds.map (fun (fv, _, _) => Expr.fvar fv)
    let mut acc := body.abstract fvs
    for idx in [:binds.size] do
      let k := binds.size - 1 - idx
      let (_, ty, pf) := binds[k]!
      let pfAbs := if k == 0 then pf else pf.abstract (fvs.extract 0 k)
      acc := .letE (Name.mkSimple s!"h_{k}") ty pfAbs acc true
    return acc

open Lean Meta Elab Tactic in
private partial def mkBridgeHEq (e1 e2 : Expr) : StateRefT BridgeState MetaM Expr := do
  let mut a := e1.consumeMData
  let mut b := e2.consumeMData
  let mut changed := true
  while changed do
    changed := false
    if a.isHeadBetaTarget then a := a.headBeta.consumeMData; changed := true
    if b.isHeadBetaTarget then b := b.headBeta.consumeMData; changed := true
    if let .letE _ _ v body _ := a then a := (body.instantiate1 v).consumeMData; changed := true
    if let .letE _ _ v body _ := b then b := (body.instantiate1 v).consumeMData; changed := true
    if a.isAppOf ``SignedProgramData.left && a.getAppNumArgs ≥ 16 then
      let args := a.getAppArgs
      a := mkAppN (.proj ``SignedProgramData 3 args[15]!) (args.extract 16 args.size)
      changed := true
    if b.isAppOf ``SignedProgramData.left && b.getAppNumArgs ≥ 16 then
      let args := b.getAppArgs
      b := mkAppN (.proj ``SignedProgramData 3 args[15]!) (args.extract 16 args.size)
      changed := true
  let st0 ← get
  if let some h := st0.localCache.get? (a, b) then return h
  if let some h := st0.globalCache.get? (a, b) then return h
  if a == b then
    let ta ← inferType a
    let u ← getLevel ta
    return mkAppN (.const ``HEq.refl [u]) #[ta, a]
  let res ← compute a b
  let ta ← inferType a
  let tb ← inferType b
  let u ← getLevel ta
  let heqTy := mkAppN (.const ``HEq [u]) #[ta, a, tb, b]
  let fv ← mkFreshFVarId
  let fvExpr := Expr.fvar fv
  let st1 ← get
  let isLocal :=
    usesAnyFVar st1.localFVars a ||
    usesAnyFVar st1.localFVars b ||
    usesAnyFVar st1.localFVars res
  if isLocal then
    modify fun st =>
      { st with
        localCache := st.localCache.insert (a, b) fvExpr
        localBinds := st.localBinds.push (fv, heqTy, res)
        localFVars := st.localFVars.insert fv }
  else
    modify fun st =>
      { st with
        globalCache := st.globalCache.insert (a, b) fvExpr
        globalBinds := st.globalBinds.push (fv, heqTy, res) }
  return fvExpr
where
  mkBridgeEq (x y : Expr) : StateRefT BridgeState MetaM Expr := do
    let x := x.consumeMData
    let y := y.consumeMData
    if x == y then
      let tx ← inferType x
      let u ← getLevel tx
      return mkAppN (.const ``Eq.refl [u]) #[tx, x]
    let h ← mkBridgeHEq x y
    let tx ← inferType x
    let u ← getLevel tx
    return mkAppN (.const ``eq_of_heq [u]) #[tx, x, y, h]
  compute (a b : Expr) : StateRefT BridgeState MetaM Expr := do
    -- 1. Proof irrelevance
    let ta ← inferType a
    if (← isProp ta) then
      let tb ← inferType b
      if ta == tb then
        return mkAppN (.const ``prop_heq []) #[ta, a, b]
      else
        let hT ← mkBridgeEq ta tb
        return mkAppN (.const ``proof_heq_of_type_eq []) #[ta, tb, hT, a, b]
    -- 2. Private formGroup / atlasTableFormGroup wrappers -> 1 delta step to Module.addCommMonoidToAddCommGroup
    if isFormGroupHead a || isFormGroupHead b then
      let a' ← if isFormGroupHead a then
        match ← unfoldDefinition? a with
        | some u => pure u
        | none => throwError "unfold failed on {headDesc a}"
      else pure a
      let b' ← if isFormGroupHead b then
        match ← unfoldDefinition? b with
        | some u => pure u
        | none => throwError "unfold failed on {headDesc b}"
      else pure b
      return ← mkBridgeHEq a' b'
    -- 2b. Prod.fst α β₁ p vs Prod.fst α β₂ p with same α, p -> both reduce in 1 step to p.1!
    if a.isAppOfArity ``Prod.fst 3 && b.isAppOfArity ``Prod.fst 3 &&
       a.getAppArgs[0]! == b.getAppArgs[0]! && a.getAppArgs[2]! == b.getAppArgs[2]! then
      let α := a.getAppArgs[0]!
      let p := a.getAppArgs[2]!
      let u ← getLevel α
      return mkAppN (.const ``HEq.refl [u]) #[α, .proj ``Prod 0 p]
    -- 2c. 1-step congruence lemmas for hot outer spines (avoids multi-level heq_rec_step motives!)
    if a.isAppOfArity ``DFunLike.coe 6 && b.isAppOfArity ``DFunLike.coe 6 then
      let a1 := a.getAppArgs; let a2 := b.getAppArgs
      let hF ← mkBridgeEq a1[0]! a2[0]!
      let hα ← mkBridgeEq a1[1]! a2[1]!
      let hβ ← mkBridgeHEq a1[2]! a2[2]!
      let hinst ← mkBridgeHEq a1[3]! a2[3]!
      let hf ← mkBridgeHEq a1[4]! a2[4]!
      let ha ← mkBridgeHEq a1[5]! a2[5]!
      let u ← getLevel a1[0]!
      let v ← getLevel a1[1]!
      let w ← getLevel ta
      return mkAppN (.const ``dfunLike_coe_heq [u, v, w])
        #[a1[0]!, a2[0]!, a1[1]!, a2[1]!, a1[2]!, a2[2]!, a1[3]!, a2[3]!,
          a1[4]!, a2[4]!, a1[5]!, a2[5]!, hF, hα, hβ, hinst, hf, ha]
    if a.isAppOfArity ``Subtype.val 3 && b.isAppOfArity ``Subtype.val 3 then
      let a1 := a.getAppArgs; let a2 := b.getAppArgs
      let hα ← mkBridgeEq a1[0]! a2[0]!
      let hP ← mkBridgeHEq a1[1]! a2[1]!
      let ha ← mkBridgeHEq a1[2]! a2[2]!
      let u ← getLevel a1[0]!
      return mkAppN (.const ``subtype_val_heq [u])
        #[a1[0]!, a2[0]!, a1[1]!, a2[1]!, a1[2]!, a2[2]!, hα, hP, ha]
    if a.isAppOfArity ``HSMul.hSMul 6 && b.isAppOfArity ``HSMul.hSMul 6 then
      let a1 := a.getAppArgs; let a2 := b.getAppArgs
      let hα ← mkBridgeEq a1[0]! a2[0]!
      let hβ ← mkBridgeEq a1[1]! a2[1]!
      let hγ ← mkBridgeEq a1[2]! a2[2]!
      let hinst ← mkBridgeHEq a1[3]! a2[3]!
      let ha ← mkBridgeHEq a1[4]! a2[4]!
      let hb ← mkBridgeHEq a1[5]! a2[5]!
      let u := decLevel (← getLevel a1[0]!)
      let v := decLevel (← getLevel a1[1]!)
      let w := decLevel (← getLevel a1[2]!)
      return mkAppN (.const ``hsmul_heq [u, v, w])
        #[a1[0]!, a2[0]!, a1[1]!, a2[1]!, a1[2]!, a2[2]!, a1[3]!, a2[3]!,
          a1[4]!, a2[4]!, a1[5]!, a2[5]!, hα, hβ, hγ, hinst, ha, hb]
    if a.isAppOfArity ``Finset.sum 5 && b.isAppOfArity ``Finset.sum 5 then
      let a1 := a.getAppArgs; let a2 := b.getAppArgs
      let hι ← mkBridgeEq a1[0]! a2[0]!
      let hβ ← mkBridgeEq a1[1]! a2[1]!
      let hM ← mkBridgeHEq a1[2]! a2[2]!
      let hs ← mkBridgeHEq a1[3]! a2[3]!
      let hf ← mkBridgeHEq a1[4]! a2[4]!
      let u := decLevel (← getLevel a1[0]!)
      let v := decLevel (← getLevel a1[1]!)
      return mkAppN (.const ``finset_sum_heq [u, v])
        #[a1[0]!, a2[0]!, a1[1]!, a2[1]!, a1[2]!, a2[2]!, a1[3]!, a2[3]!,
          a1[4]!, a2[4]!, hι, hβ, hM, hs, hf]
    if a.isAppOfArity ``cubicKernelCoordinatesEquiv 4 && b.isAppOfArity ``cubicKernelCoordinatesEquiv 4 then
      let a1 := a.getAppArgs; let a2 := b.getAppArgs
      let hY ← mkBridgeEq a1[0]! a2[0]!
      let hG ← mkBridgeHEq a1[1]! a2[1]!
      let hM ← mkBridgeHEq a1[2]! a2[2]!
      let u := decLevel (← getLevel a1[0]!)
      return mkAppN (.const ``cubicEquiv_heq [u])
        #[a1[0]!, a2[0]!, a1[1]!, a2[1]!, a1[2]!, a2[2]!, a1[3]!, a2[3]!, hY, hG, hM]
    -- 3. Structural recursion
    match a, b with
    | .app _ _, .app _ _ =>
      let h1 := a.getAppFn
      let h2 := b.getAppFn
      let args1 := a.getAppArgs
      let args2 := b.getAppArgs
      if h1 == h2 && args1.size == args2.size then
        bridgeAppSameHead h1 args1 args2 b
      else if ((← get).localCache.contains (h1, h2) || (← get).globalCache.contains (h1, h2)) && args1.size == args2.size then
        bridgeAppDiffHead h1 h2 args1 args2 b
      else
        fallback a b ta
    | .lam n1 α₁ b1 _, .lam n2 α₂ b2 _ =>
      let hα ← mkBridgeEq α₁ α₂
      let u ← getLevel α₁
      withLocalDeclD n1 α₁ fun x1 =>
        withLocalDeclD n2 α₂ fun x2 => do
          let heqTy := mkAppN (.const ``HEq [u]) #[α₁, x1, α₂, x2]
          withLocalDeclD `hx heqTy fun hx => do
            let e1' := b1.instantiate1 x1
            let e2' := b2.instantiate1 x2
            let tb1 ← inferType e1'
            let tb2 ← inferType e2'
            let v ← getLevel tb1
            let savedLocalCache := (← get).localCache
            let savedLocalBinds := (← get).localBinds
            let savedLocalFVars := (← get).localFVars
            let baseLocalFVars := savedLocalFVars |>.insert x1.fvarId! |>.insert x2.fvarId! |>.insert hx.fvarId!
            let baseLocalCache := savedLocalCache.insert (x1, x2) hx
            modify fun st => { st with localCache := baseLocalCache, localBinds := #[], localFVars := baseLocalFVars }
            let hβBody ← mkBridgeEq tb1 tb2
            let betaBinds := (← get).localBinds
            let hβWrapped := wrapHaves betaBinds hβBody
            modify fun st => { st with localCache := baseLocalCache, localBinds := #[], localFVars := baseLocalFVars }
            let hfBody ← mkBridgeHEq e1' e2'
            let bodyBinds := (← get).localBinds
            if n1.toString == "i" then
              let gBinds := (← get).globalBinds
              let origGFVs := gBinds.map (fun (id, _, _) => Expr.fvar id)
              let origLFVs := bodyBinds.map (fun (id, _, _) => Expr.fvar id)
              say s!"LAMI_DIAG bodyBinds={bodyBinds.size} globalBinds={origGFVs.size}"
              let rec chkG (gk : Nat) (gfvs : Array Expr) : MetaM Unit := do
                if gk >= origGFVs.size then
                  let rec chkL (lk : Nat) (lfvs : Array Expr) : MetaM Unit := do
                    if lk >= bodyBinds.size then
                      say "LAMI_DIAG_DONE"
                      return
                    let (_, ty, pf) := bodyBinds[lk]!
                    let args := ty.getAppArgs
                    let ea := if args.size >= 4 then args[1]! else ty
                    let eb := if args.size >= 4 then args[3]! else ty
                    let pf1 := pf.replaceFVars origGFVs gfvs
                    let pfRep := pf1.replaceFVars (origLFVs.extract 0 lk) lfvs
                    say s!"LAMI[{lk}] {headDesc ea} vs {headDesc eb} pfHead={headDesc pfRep}"
                    try
                      let t0 ← IO.monoMsNow
                      let hb0 ← IO.getNumHeartbeats
                      withTheReader Core.Context (fun c => { c with initHeartbeats := hb0, maxHeartbeats := 80000 * 1000 }) do
                        let ta0 ← IO.monoMsNow; check ea; let dta := (← IO.monoMsNow) - ta0
                        let tb0 ← IO.monoMsNow; check eb; let dtb := (← IO.monoMsNow) - tb0
                        let tp0 ← IO.monoMsNow; check pfRep; let dtp := (← IO.monoMsNow) - tp0
                        let ti0 ← IO.monoMsNow; let pTy ← inferType pfRep; let ok ← isDefEq pTy ty; let dti := (← IO.monoMsNow) - ti0
                        say s!"LAMI[{lk}] OK a={dta}ms b={dtb}ms pf={dtp}ms eq={dti}ms ok={ok} tot={(← IO.monoMsNow) - t0}ms"
                    catch e =>
                      say s!"LAMI[{lk}] ERR: {← e.toMessageData.toString}"
                    withLocalDeclD (Name.mkSimple s!"lh_{lk}") ty fun hfv =>
                      chkL (lk + 1) (lfvs.push hfv)
                  termination_by bodyBinds.size - lk
                  chkL 0 #[]
                  return
                let (_, ty, _) := gBinds[gk]!
                withLocalDeclD (Name.mkSimple s!"gh_{gk}") ty fun hfv =>
                  chkG (gk + 1) (gfvs.push hfv)
              termination_by origGFVs.size - gk
              chkG 0 #[]
            let hfWrapped := wrapHaves bodyBinds hfBody
            modify fun st => { st with localCache := savedLocalCache, localBinds := savedLocalBinds, localFVars := savedLocalFVars }
            let β₁ := Expr.lam n1 α₁ (tb1.abstract #[x1]) .default
            let β₂ := Expr.lam n2 α₂ (tb2.abstract #[x2]) .default
            let heqTyAbs := heqTy.abstract #[x1, x2]
            let hβLam :=
              Expr.lam n1 α₁
                (Expr.lam n2 α₂
                  (Expr.lam `hx heqTyAbs (hβWrapped.abstract #[x1, x2, hx]) .default)
                  .default)
                .default
            let hfLam :=
              Expr.lam n1 α₁
                (Expr.lam n2 α₂
                  (Expr.lam `hx heqTyAbs (hfWrapped.abstract #[x1, x2, hx]) .default)
                  .default)
                .default
            return mkAppN (.const ``lam_heq [u, v]) #[α₁, α₂, β₁, β₂, a, b, hα, hβLam, hfLam]
    | .forallE n1 α₁ b1 _, .forallE n2 α₂ b2 _ =>
      let hα ← mkBridgeEq α₁ α₂
      let u ← getLevel α₁
      withLocalDeclD n1 α₁ fun x1 =>
        withLocalDeclD n2 α₂ fun x2 => do
          let heqTy := mkAppN (.const ``HEq [u]) #[α₁, x1, α₂, x2]
          withLocalDeclD `hx heqTy fun hx => do
            let e1' := b1.instantiate1 x1
            let e2' := b2.instantiate1 x2
            let v ← getLevel e1'
            let savedLocalCache := (← get).localCache
            let savedLocalBinds := (← get).localBinds
            let savedLocalFVars := (← get).localFVars
            let baseLocalFVars := savedLocalFVars |>.insert x1.fvarId! |>.insert x2.fvarId! |>.insert hx.fvarId!
            let baseLocalCache := savedLocalCache.insert (x1, x2) hx
            modify fun st => { st with localCache := baseLocalCache, localBinds := #[], localFVars := baseLocalFVars }
            let hβBody ← mkBridgeEq e1' e2'
            let betaBinds := (← get).localBinds
            let hβWrapped := wrapHaves betaBinds hβBody
            modify fun st => { st with localCache := savedLocalCache, localBinds := savedLocalBinds, localFVars := savedLocalFVars }
            let β₁ := Expr.lam n1 α₁ (e1'.abstract #[x1]) .default
            let β₂ := Expr.lam n2 α₂ (e2'.abstract #[x2]) .default
            let heqTyAbs := heqTy.abstract #[x1, x2]
            let hβLam :=
              Expr.lam n1 α₁
                (Expr.lam n2 α₂
                  (Expr.lam `hx heqTyAbs (hβWrapped.abstract #[x1, x2, hx]) .default)
                  .default)
                .default
            let hEq := mkAppN (.const ``forall_eq [u, v]) #[α₁, α₂, β₁, β₂, hα, hβLam]
            let sortLevel := Level.imax u v
            let sortTy := Expr.sort sortLevel
            return mkAppN (.const ``heq_of_eq [sortLevel.succ]) #[sortTy, a, b, hEq]
    | .proj s1 i1 _, .proj s2 i2 _ =>
      if s1 == s2 && i1 == i2 then
        let some a' ← expandProj a | fallback a b ta
        let some b' ← expandProj b | fallback a b ta
        mkBridgeHEq a' b'
      else
        fallback a b ta
    | _, _ => fallback a b ta
  fallback (a b ta : Expr) : StateRefT BridgeState MetaM Expr := do
    let tb ← inferType b
    let taC := ta.consumeMData
    let tbC := tb.consumeMData
    -- Module ℝ X instance mismatch (NormedSpace.toModule vs WithLp.instModule)
    if taC.isAppOfArity ``_root_.Module 4 && tbC.isAppOfArity ``_root_.Module 4 &&
       (a.isAppOf ``WithLp.instModule || b.isAppOf ``WithLp.instModule) then
      let args1 := taC.getAppArgs
      let args2 := tbC.getAppArgs
      if (← withTransparency .all (isDefEq args1[0]! args2[0]!)) &&
         (← withTransparency .all (isDefEq args1[1]! args2[1]!)) then
        let R := args1[0]!
        let X := args1[1]!
        let S₁ := args1[2]!; let S₂ := args2[2]!
        let A₁ := args1[3]!; let A₂ := args2[3]!
        let hS ← mkBridgeEq S₁ S₂
        let hA ← mkBridgeEq A₁ A₂
        let u ← getLevel R
        let v ← getLevel X
        let u' := match u with | .succ w => w | w => w
        let v' := match v with | .succ w => w | w => w
        let hsmulPf ← withLocalDeclD `r R fun r => withLocalDeclD `x X fun x => do
          let lhs := mkAppN (.const ``moduleSmul [u', v']) #[R, X, S₁, A₁, a, r, x]
          mkLambdaFVars #[r, x] (mkAppN (.const ``Eq.refl [v]) #[X, lhs])
        return mkAppN (.const ``module_heq_of_smul_same [u', v']) #[R, S₁, S₂, X, A₁, A₂, a, b, hS, hA, hsmulPf]
    -- Safe small type aliases (EuclideanSpace / ReferenceAmbient / CriticalEmbedding.E vs WithLp)
    if ta == tb && taC.isSort then
      let isKnownTyAlias :=
        a.isAppOf ``EuclideanSpace || b.isAppOf ``EuclideanSpace ||
        a.isAppOf ``ReferenceAmbient || b.isAppOf ``ReferenceAmbient ||
        a.isAppOf ``CriticalEmbedding.E || b.isAppOf ``CriticalEmbedding.E
      if isKnownTyAlias then
        let ok ← withTransparency .all (isDefEq a b)
        if ok then
          let u ← getLevel ta
          return mkAppN (.const ``HEq.refl [u]) #[ta, a]
    -- Safe small ℝ / WithLp defeq instances ONLY (never unfold Submodule/SymmetricSquare!)
    let isRealOnlyClass :=
      (taC.getAppNumArgs == 1 && taC.getAppArgs[0]!.consumeMData.isConstOf ``Real) ||
      (taC.getAppNumArgs ≥ 2 && taC.getAppArgs[0]!.consumeMData.isConstOf ``Real &&
        taC.getAppArgs[1]!.consumeMData.isConstOf ``Real)
    let safeClass :=
      isRealOnlyClass ||
      taC.isAppOf ``Semiring || taC.isAppOf ``SeminormedAddCommGroup ||
      taC.isAppOf ``NormedSpace || taC.isAppOf ``AddCommGroup ||
      taC.isAppOf ``AddCommMonoid || taC.isAppOf ``NormedField
    let isKnownSafe :=
      isRealOnlyClass ||
      a.isAppOf ``WithLp.instAddCommGroup || b.isAppOf ``WithLp.instAddCommGroup ||
      a.isAppOf ``WithLp.instModule || b.isAppOf ``WithLp.instModule ||
      taC.getAppArgs.any (fun arg =>
        let ac := arg.consumeMData
        ac.isConstOf ``Real || ac.isAppOf ``WithLp || ac.isAppOf ``EuclideanSpace ||
        ac.isAppOf ``ReferenceAmbient || ac.isAppOf ``CriticalEmbedding.E)
    if safeClass && isKnownSafe then
      let tyOk ← if ta == tb then pure true else withTransparency .all (isDefEq ta tb)
      if tyOk then
        let ok ← withTransparency .all (isDefEq a b)
        if ok then
          let u ← getLevel ta
          return mkAppN (.const ``HEq.refl [u]) #[ta, a]
    throwError "mkBridgeHEq failed on {headDesc a} vs {headDesc b} (types {headDesc ta} vs {headDesc tb})"
  bridgeAppSameHead (hd : Expr) (args1 args2 : Array Expr) (rhs : Expr) :
      StateRefT BridgeState MetaM Expr := do
    let k := args1.size
    let mut d := 0
    while d < k && args1[d]! == args2[d]! do
      d := d + 1
    let baseFn := mkAppN hd (args1.extract 0 d)
    let baseTy ← inferType baseFn
    -- Precompute target domain types and rhsTy by walking args2[d..k-1]
    let mut targetDomTys : Array Expr := Array.mkEmpty (k - d)
    let mut curTy := baseTy
    for j in [d:k] do
      if !curTy.isForall then curTy ← whnf curTy
      let .forallE _ A body _ := curTy | throwError "bridgeAppSameHead: not forall at {j} of {headDesc hd}"
      targetDomTys := targetDomTys.push A
      curTy := body.instantiate1 args2[j]!
    let rhsTy := curTy
    let rhsLevel ← getLevel rhsTy
    -- Compute argument proofs first
    let mut argPfs : Array Expr := Array.mkEmpty (k - d)
    for j in [d:k] do
      let hj ← mkBridgeHEq args1[j]! args2[j]!
      argPfs := argPfs.push hj
    -- Build Q and Step linearly
    let rec buildQ (idx : Nat) (curFn curTy : Expr) : MetaM Expr := do
      if idx == k then
        return mkAppN (.const ``HEq [rhsLevel]) #[curTy, curFn, rhsTy, rhs]
      let curTy' ← if curTy.isForall then pure curTy else whnf curTy
      let .forallE name A body _ := curTy' | throwError "buildQ: not forall at {idx}"
      let u ← getLevel A
      let y := args2[idx]!
      let tyY := targetDomTys[idx - d]!
      withLocalDeclD name A fun z => do
        let hzTy := mkAppN (.const ``HEq [u]) #[A, z, tyY, y]
        withLocalDeclD `hz hzTy fun hz => do
          let innerQ ← buildQ (idx + 1) (.app curFn z) (body.instantiate1 z)
          mkForallFVars #[z, hz] innerQ
    let rec buildStep (idx : Nat) (curFn curTy : Expr) : MetaM Expr := do
      if idx == k then
        return mkAppN (.const ``HEq.refl [rhsLevel]) #[rhsTy, rhs]
      let curTy' ← if curTy.isForall then pure curTy else whnf curTy
      let .forallE name A body _ := curTy' | throwError "buildStep: not forall at {idx}"
      let u ← getLevel A
      let y := args2[idx]!
      let subPf ← buildStep (idx + 1) (.app curFn y) (body.instantiate1 y)
      let P ← withLocalDeclD name A fun z => do
        let q ← buildQ (idx + 1) (.app curFn z) (body.instantiate1 z)
        mkLambdaFVars #[z] q
      withLocalDeclD name A fun z => do
        let hzTy := mkAppN (.const ``HEq [u]) #[A, z, A, y]
        withLocalDeclD `hz hzTy fun hz => do
          let appStep := mkAppN (.const ``heq_rec_step [u]) #[A, P, z, y, hz, subPf]
          mkLambdaFVars #[z, hz] appStep
    let mut pf ← buildStep d baseFn baseTy
    for j in [d:k] do
      pf := .app (.app pf args1[j]!) argPfs[j - d]!
    return pf
  bridgeAppDiffHead (h1 h2 : Expr) (args1 args2 : Array Expr) (rhs : Expr) :
      StateRefT BridgeState MetaM Expr := do
    -- Both h1 and h2 are fvars with (h1, h2) in cache!
    let stCur ← get
    let hh := match stCur.localCache.get? (h1, h2) with
      | some h => h
      | none => stCur.globalCache.get! (h1, h2)
    let th2 ← inferType h2
    let th1 ← inferType h1
    let k := args1.size
    let mut targetDomTys : Array Expr := Array.mkEmpty k
    let mut curTy := th2
    for j in [:k] do
      if !curTy.isForall then curTy ← whnf curTy
      let .forallE _ A body _ := curTy | throwError "bridgeAppDiffHead: not forall at {j}"
      targetDomTys := targetDomTys.push A
      curTy := body.instantiate1 args2[j]!
    let rhsTy := curTy
    let rhsLevel ← getLevel rhsTy
    let mut argPfs : Array Expr := Array.mkEmpty k
    for j in [:k] do
      let hj ← mkBridgeHEq args1[j]! args2[j]!
      argPfs := argPfs.push hj
    let rec buildQ (idx : Nat) (curFn curTy : Expr) : MetaM Expr := do
      if idx == k then
        return mkAppN (.const ``HEq [rhsLevel]) #[curTy, curFn, rhsTy, rhs]
      let curTy' ← if curTy.isForall then pure curTy else whnf curTy
      let .forallE name A body _ := curTy' | throwError "buildQ(diff): not forall at {idx}"
      let u ← getLevel A
      let y := args2[idx]!
      let tyY := targetDomTys[idx]!
      withLocalDeclD name A fun z => do
        let hzTy := mkAppN (.const ``HEq [u]) #[A, z, tyY, y]
        withLocalDeclD `hz hzTy fun hz => do
          let innerQ ← buildQ (idx + 1) (.app curFn z) (body.instantiate1 z)
          mkForallFVars #[z, hz] innerQ
    let rec buildStep (idx : Nat) (curFn curTy : Expr) : MetaM Expr := do
      if idx == k then
        return mkAppN (.const ``HEq.refl [rhsLevel]) #[rhsTy, rhs]
      let curTy' ← if curTy.isForall then pure curTy else whnf curTy
      let .forallE name A body _ := curTy' | throwError "buildStep(diff): not forall at {idx}"
      let u ← getLevel A
      let y := args2[idx]!
      let subPf ← buildStep (idx + 1) (.app curFn y) (body.instantiate1 y)
      let P ← withLocalDeclD name A fun z => do
        let q ← buildQ (idx + 1) (.app curFn z) (body.instantiate1 z)
        mkLambdaFVars #[z] q
      withLocalDeclD name A fun z => do
        let hzTy := mkAppN (.const ``HEq [u]) #[A, z, A, y]
        withLocalDeclD `hz hzTy fun hz => do
          let appStep := mkAppN (.const ``heq_rec_step [u]) #[A, P, z, y, hz, subPf]
          mkLambdaFVars #[z, hz] appStep
    let uF ← getLevel th2
    let stepAtH2 ← buildStep 0 h2 th2
    let P_f ← withLocalDeclD `f th2 fun f => do
      let q ← buildQ 0 f th2
      mkLambdaFVars #[f] q
    let stepForF ← withLocalDeclD `f th2 fun f => do
      let hfTy := mkAppN (.const ``HEq [uF]) #[th2, f, th2, h2]
      withLocalDeclD `hf hfTy fun hf => do
        let appStep := mkAppN (.const ``heq_rec_step [uF]) #[th2, P_f, f, h2, hf, stepAtH2]
        mkLambdaFVars #[f, hf] appStep
    let mut pf ←
      if th1 == th2 then
        pure (.app (.app stepForF h1) hh)
      else
        throwError "bridgeAppDiffHead th1 != th2"
    for j in [:k] do
      pf := .app (.app pf args1[j]!) argPfs[j]!
    return pf

open Lean Meta Elab Tactic in
private partial def findSignedLeft (e : Expr) : Option Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashSet Expr) (Option Expr) := do
    if (← get).contains e then return none
    modify (·.insert e)
    if e.isAppOfArity ``SignedProgramData.left 16 && !e.hasLooseBVars then
      return some e
    match e with
    | .app f a =>
      if let some r ← go f then return some r
      go a
    | .lam _ t b _ =>
      if let some r ← go t then return some r
      go b
    | .forallE _ t b _ =>
      if let some r ← go t then return some r
      go b
    | .letE _ t v b _ =>
      if let some r ← go t then return some r
      if let some r ← go v then return some r
      go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => return none

open Lean Meta Elab Tactic in
private partial def replaceExact (target : Expr) (e : Expr) : Expr :=
  (go 0 e).run' {}
where
  go (d : Nat) (e : Expr) : StateM (Std.HashMap (Expr × Nat) Expr) Expr := do
    if e == target then return .bvar d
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
private partial def proveReduceSignedLeft (raw : Expr) : MetaM (Expr × Expr) := do
  let realTy := mkConst ``Real
  let mut cur := raw
  let mut eqPf := mkAppN (.const ``Eq.refl [Level.one]) #[realTy, raw]
  let mut first := true
  while true do
    let some target := findSignedLeft cur | break
    let selfExpr := target.getAppArgs[15]!
    let reducedTarget := Expr.proj ``SignedProgramData 3 selfExpr
    let T ← inferType target
    let body := replaceExact target cur
    let F := Expr.lam `leftFn T body .default
    let next := body.instantiate1 reducedTarget
    let hTarget := mkAppN (.const ``Eq.refl [Level.one]) #[T, reducedTarget]
    let stepEq := mkAppN (.const ``congr_fn_real []) #[T, F, target, reducedTarget, hTarget]
    if first then
      eqPf := stepEq
      first := false
    else
      eqPf := mkAppN (.const ``Eq.trans [Level.one]) #[realTy, raw, cur, next, eqPf, stepEq]
    cur := next
  return (cur, eqPf)

open Lean Meta Elab Tactic in
elab "bridge_le " hleId:ident hsrcId:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let some dhle := lctx.findFromUserName? hleId.getId | throwError "no hle"
    let some dsrc := lctx.findFromUserName? hsrcId.getId | throwError "no hsrc"
    let tsrc := (← instantiateMVars dsrc.type).consumeMData
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let some a₀ := tsrc.getAppArgs[2]? | throwError "tsrc not LE"
    let some rhs1Raw := tsrc.getAppArgs[3]? | throwError "tsrc no rhs"
    let some κ := tgt.getAppArgs[2]? | throwError "tgt not LE"
    let some rhs2Raw := tgt.getAppArgs[3]? | throwError "tgt no rhs"
    let (rhs1, h1) ← proveReduceSignedLeft rhs1Raw
    let (rhs2, h2) ← proveReduceSignedLeft rhs2Raw
    let (hHEqCore, st) ← (mkBridgeHEq rhs1 rhs2).run {}
    let nB := st.globalBinds.size
    say s!"BUILT globalBinds={nB}"
    let origFVs := st.globalBinds.map (fun (id, _, _) => Expr.fvar id)
    let rec chkTail (k : Nat) (fvs : Array Expr) : MetaM Unit := do
      if k >= nB then
        say "TAIL_OK"
        return
      let (_, ty, pf) := st.globalBinds[k]!
      if k + 6 >= nB then
        let args := ty.getAppArgs
        let ea := if args.size >= 4 then args[1]! else ty
        let eb := if args.size >= 4 then args[3]! else ty
        let pfRep := pf.replaceFVars (origFVs.extract 0 k) fvs
        say s!"FINAL[{k}/{nB}] START {headDesc ea} vs {headDesc eb} pfHead={headDesc pfRep}"
        try
          let t0 ← IO.monoMsNow
          let hb0 ← IO.getNumHeartbeats
          withTheReader Core.Context (fun c => { c with initHeartbeats := hb0, maxHeartbeats := 80000 * 1000 }) do
            check pfRep
            let pTy ← inferType pfRep
            let ok ← isDefEq pTy ty
            say s!"FINAL[{k}/{nB}] OK isDefEq={ok} ({(← IO.monoMsNow) - t0}ms)"
        catch e =>
          say s!"FINAL[{k}/{nB}] ERR: {← e.toMessageData.toString}"
      withLocalDeclD (Name.mkSimple s!"h_{k}") ty fun hfv =>
        chkTail (k + 1) (fvs.push hfv)
    termination_by nB - k
    chkTail 0 #[]
    say "CHK_H1_START"
    try
      let t1 ← IO.monoMsNow
      let hb1 ← IO.getNumHeartbeats
      withTheReader Core.Context (fun c => { c with initHeartbeats := hb1, maxHeartbeats := 80000 * 1000 }) do
        check h1
      say s!"CHK_H1_OK ({(← IO.monoMsNow) - t1}ms)"
    catch e =>
      say s!"CHK_H1_ERR: {← e.toMessageData.toString}"
    say "CHK_H2_START"
    try
      let t2 ← IO.monoMsNow
      let hb2 ← IO.getNumHeartbeats
      withTheReader Core.Context (fun c => { c with initHeartbeats := hb2, maxHeartbeats := 80000 * 1000 }) do
        check h2
      say s!"CHK_H2_OK ({(← IO.monoMsNow) - t2}ms)"
    catch e =>
      say s!"CHK_H2_ERR: {← e.toMessageData.toString}"
    let hHEq := wrapHaves st.globalBinds hHEqCore
    let hm := mkAppN (.const ``eq_of_heq [Level.one]) #[mkConst ``Real, rhs1, rhs2, hHEq]
    let pf := mkAppN (.const ``le_trans_of_three_eq [])
      #[κ, a₀, rhs1Raw, rhs1, rhs2, rhs2Raw, mkFVar dhle.fvarId, h1, hm, h2, mkFVar dsrc.fvarId]
    say "CHK_HHEQ_START"
    try
      let t3 ← IO.monoMsNow
      let hb3 ← IO.getNumHeartbeats
      withTheReader Core.Context (fun c => { c with initHeartbeats := hb3, maxHeartbeats := 150000 * 1000 }) do
        check hHEq
      say s!"CHK_HHEQ_OK ({(← IO.monoMsNow) - t3}ms)"
    catch e =>
      say s!"CHK_HHEQ_ERR: {← e.toMessageData.toString}"
    say "CHK_PF_START"
    try
      let t4 ← IO.monoMsNow
      let hb4 ← IO.getNumHeartbeats
      withTheReader Core.Context (fun c => { c with initHeartbeats := hb4, maxHeartbeats := 150000 * 1000 }) do
        check pf
      say s!"CHK_PF_OK ({(← IO.monoMsNow) - t4}ms)"
    catch e =>
      say s!"CHK_PF_ERR: {← e.toMessageData.toString}"
    throwError "TIMING_DONE"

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
  refine Exists.elim (hbounds w hw) fun hx sp => ?_
  have two := (hschur w hw).choose_spec
  have hweak := sp.2.2
  have sur := hweak.choose
  have hright := hweak.choose_spec
  have right := hright.choose
  have weak := hright.choose_spec
  exact ⟨hx, hball w hw a₀, two.1, two.2, L.floorAt_mono hle sp.1,
    fun t ht => by
      have hsrc := sp.2.1 t ht
      bridge_le hle hsrc,
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
