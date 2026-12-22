import Lean
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings` using `.choose`/`.choose_spec`
(matching `NativeGaussianFullShapeGroup`) without triggering kernel `whnf` on
`Membership.mem` / `Submodule` / `LinearEquiv.symm` / `VectorBundleCore`. -/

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

private theorem proof_heq {P₁ P₂ : Prop} (hP : P₁ = P₂) (p₁ : P₁) (p₂ : P₂) : HEq p₁ p₂ := by
  subst hP; rfl

private theorem app_nd_heq.{u, v}
    {α₁ α₂ : Sort u} {β₁ β₂ : Sort v}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {a₁ : α₁} {a₂ : α₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (hf : HEq f₁ f₂) (ha : HEq a₁ a₂) :
    HEq (f₁ a₁) (f₂ a₂) := by
  subst hα; subst hβ; cases eq_of_heq hf; cases eq_of_heq ha; rfl

private theorem app_heq.{u, v}
    {α₁ α₂ : Sort u} {β₁ : α₁ → Sort v} {β₂ : α₂ → Sort v}
    {f₁ : ∀ x, β₁ x} {f₂ : ∀ x, β₂ x} {a₁ : α₁} {a₂ : α₂}
    (hα : α₁ = α₂) (hβ : HEq β₁ β₂) (hf : HEq f₁ f₂) (ha : HEq a₁ a₂) :
    HEq (f₁ a₁) (f₂ a₂) := by
  subst hα; cases eq_of_heq hβ; cases eq_of_heq hf; cases eq_of_heq ha; rfl

private theorem lam_nd_heq.{u, v}
    {α₁ α₂ : Sort u} {β₁ β₂ : Sort v}
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂)
    (hf : ∀ (x₁ : α₁) (x₂ : α₂), HEq x₁ x₂ → HEq (f₁ x₁) (f₂ x₂)) :
    HEq f₁ f₂ := by
  subst hα; subst hβ
  exact heq_of_eq (funext fun x => eq_of_heq (hf x x HEq.rfl))

private theorem lam_heq.{u, v}
    {α₁ α₂ : Sort u} {β₁ : α₁ → Sort v} {β₂ : α₂ → Sort v}
    {f₁ : ∀ x, β₁ x} {f₂ : ∀ x, β₂ x}
    (hα : α₁ = α₂) (hβ : HEq β₁ β₂)
    (hf : ∀ (x₁ : α₁) (x₂ : α₂), HEq x₁ x₂ → HEq (f₁ x₁) (f₂ x₂)) :
    HEq f₁ f₂ := by
  subst hα; cases eq_of_heq hβ
  exact heq_of_eq (funext fun x => eq_of_heq (hf x x HEq.rfl))

private theorem tele_step.{u} {α : Sort u} {P : α → Prop}
    {a b : α} (h : a = b) (hb : P b) : P a :=
  h ▸ hb

private theorem pi_struct_eq.{u, v}
    {α₁ α₂ : Sort u} {β₁ : α₁ → Sort v} {β₂ : α₂ → Sort v}
    (hα : α₁ = α₂)
    (hβ : ∀ (x₁ : α₁) (x₂ : α₂), HEq x₁ x₂ → β₁ x₁ = β₂ x₂) :
    (∀ x : α₁, β₁ x) = (∀ x : α₂, β₂ x) := by
  subst hα
  have h : β₁ = β₂ := funext fun x => hβ x x HEq.rfl
  subst h
  rfl

section StructuralCongr
open Lean Meta Elab Tactic

private def headTag (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => s!"{n}[{e.consumeMData.getAppNumArgs}]"
  | .fvar _ => s!"fvar[{e.consumeMData.getAppNumArgs}]"
  | .lam n _ _ _ => s!"lam({n})[{e.consumeMData.getAppNumArgs}]"
  | .forallE n _ _ _ => s!"pi({n})[{e.consumeMData.getAppNumArgs}]"
  | .sort _ => "sort"
  | .proj n i _ => s!"proj({n}.{i})[{e.consumeMData.getAppNumArgs}]"
  | _ => "other"

private structure CongrCtx where
  env : Array (FVarId × FVarId × Expr) := #[]
  cache : IO.Ref (Std.HashMap (Expr × Expr) Expr)
  eqCache : IO.Ref (Std.HashMap (Expr × Expr) Expr)
  leaves : IO.Ref (Array (String × Expr × Expr))
  leafKeys : IO.Ref (Std.HashMap String Unit)

private def CongrCtx.hasBoundFVar (ctx : CongrCtx) (e : Expr) : Bool :=
  if ctx.env.isEmpty then false
  else e.hasAnyFVar fun fv => ctx.env.any fun (a, b, _) => a == fv || b == fv

private def CongrCtx.findEnv? (ctx : CongrCtx) (a b : Expr) : Option Expr :=
  match a, b with
  | .fvar fv1, .fvar fv2 =>
    ctx.env.findSome? fun (x1, x2, hx) => if x1 == fv1 && x2 == fv2 then some hx else none
  | _, _ => none

private def ensureForall (t : Expr) : MetaM Expr := do
  let t := t.consumeMData.headBeta
  if t.isForall then return t
  let t' ← withTransparency .reducible <| whnf t
  if t'.isForall then return t'
  whnf t'

private def mkHEqReflFast (a : Expr) : MetaM Expr := do
  let ta ← inferType a
  let u ← getLevel ta
  return mkApp2 (mkConst ``HEq.refl [u]) ta a

private def mkEqReflFast (a : Expr) : MetaM Expr := do
  let ta ← inferType a
  let u ← getLevel ta
  return mkApp2 (mkConst ``Eq.refl [u]) ta a

mutual
private partial def mkEqStruct (ctx : CongrCtx) (a b : Expr) : MetaM Expr := do
  let a := a.consumeMData.headBeta
  let b := b.consumeMData.headBeta
  if a == b then return ← mkEqReflFast a
  if let .letE _ _ v body _ := a then return ← mkEqStruct ctx (body.instantiate1 v) b
  if let .letE _ _ v body _ := b then return ← mkEqStruct ctx a (body.instantiate1 v)
  let canCache := !ctx.hasBoundFVar a && !ctx.hasBoundFVar b
  if canCache then
    if let some cached := (← ctx.eqCache.get).get? (a, b) then return cached
  let res ← match a, b with
  | .forallE n1 α1 b1 _, .forallE n2 α2 b2 _ =>
    let u ← getLevel α1
    let hα ← mkEqStruct ctx α1 α2
    let β1 := Expr.lam n1 α1 b1 .default
    let β2 := Expr.lam n2 α2 b2 .default
    let (v, hβ) ← withLocalDeclD n1 α1 fun x1 =>
      withLocalDeclD n2 α2 fun x2 => do
        let v ← getLevel (b1.instantiate1 x1)
        let hxTy := mkApp4 (mkConst ``HEq [u]) α1 x1 α2 x2
        withLocalDeclD `hx hxTy fun hx => do
          let ctx' := { ctx with env := ctx.env.push (x1.fvarId!, x2.fvarId!, hx) }
          let hb ← mkEqStruct ctx' (b1.instantiate1 x1) (b2.instantiate1 x2)
          let hβ ← mkLambdaFVars #[x1, x2, hx] hb
          return (v, hβ)
    pure (mkAppN (mkConst ``pi_struct_eq [u, v]) #[α1, α2, β1, β2, hα, hβ])
  | _, _ =>
    let h ← mkHEqStruct ctx a b
    let ta ← inferType a
    let u ← getLevel ta
    pure (mkApp4 (mkConst ``eq_of_heq [u]) ta a b h)
  if canCache then
    ctx.eqCache.modify (·.insert (a, b) res)
  return res

private partial def mkHEqStruct (ctx : CongrCtx) (a b : Expr) : MetaM Expr := do
  let a := a.consumeMData.headBeta
  let b := b.consumeMData.headBeta
  if a == b then return ← mkHEqReflFast a
  if let some hx := ctx.findEnv? a b then return hx
  if let .letE _ _ v body _ := a then return ← mkHEqStruct ctx (body.instantiate1 v) b
  if let .letE _ _ v body _ := b then return ← mkHEqStruct ctx a (body.instantiate1 v)
  let canCache := !ctx.hasBoundFVar a && !ctx.hasBoundFVar b
  if canCache then
    if let some cached := (← ctx.cache.get).get? (a, b) then return cached
  let res ← do
    let pa ← isProof a
    let pb ← isProof b
    if pa && pb then
      let ta ← inferType a
      let tb ← inferType b
      let ht ← mkEqStruct ctx ta tb
      pure (mkAppN (mkConst ``proof_heq) #[ta, tb, ht, a, b])
    else match a, b with
    | .forallE .., .forallE .. =>
      let heq ← mkEqStruct ctx a b
      let ta ← inferType a
      let u ← getLevel ta
      pure (mkApp4 (mkConst ``heq_of_eq [u]) ta a b heq)
    | .lam n1 α1 b1 _, .lam n2 α2 b2 _ =>
      let u ← getLevel α1
      let hα ← mkEqStruct ctx α1 α2
      let (v, β1, β2, dep, hf) ← withLocalDeclD n1 α1 fun x1 =>
        withLocalDeclD n2 α2 fun x2 => do
          let hxTy := mkApp4 (mkConst ``HEq [u]) α1 x1 α2 x2
          withLocalDeclD `hx hxTy fun hx => do
            let ctx' := { ctx with env := ctx.env.push (x1.fvarId!, x2.fvarId!, hx) }
            let bx1 := b1.instantiate1 x1
            let bx2 := b2.instantiate1 x2
            let t1 ← inferType bx1
            let t2 ← inferType bx2
            let v ← getLevel t1
            let hb ← mkHEqStruct ctx' bx1 bx2
            let hf ← mkLambdaFVars #[x1, x2, hx] hb
            let dep := t1.containsFVar x1.fvarId! || t2.containsFVar x2.fvarId!
            if dep then
              let β1 ← mkLambdaFVars #[x1] t1
              let β2 ← mkLambdaFVars #[x2] t2
              return (v, β1, β2, true, hf)
            else
              return (v, t1, t2, false, hf)
      if dep then
        let hβ ← mkHEqStruct ctx β1 β2
        pure (mkAppN (mkConst ``lam_heq [u, v]) #[α1, α2, β1, β2, a, b, hα, hβ, hf])
      else
        let hβ ← mkEqStruct ctx β1 β2
        pure (mkAppN (mkConst ``lam_nd_heq [u, v]) #[α1, α2, β1, β2, a, b, hα, hβ, hf])
    | .app .., .app .. =>
      let fn1 := a.getAppFn.consumeMData
      let fn2 := b.getAppFn.consumeMData
      let args1 := a.getAppArgs
      let args2 := b.getAppArgs
      if fn1 == fn2 && args1.size == args2.size then
        let mut firstDiff := args1.size
        for i in [:args1.size] do
          if args1[i]! != args2[i]! then
            firstDiff := i
            break
        if firstDiff == args1.size then
          mkHEqReflFast a
        else
          let base := mkAppN fn1 (args1.extract 0 firstDiff)
          let as := args1.extract firstDiff args1.size
          let bs := args2.extract firstDiff args2.size
          let m := as.size
          let baseTy ← inferType base
          let (keptIdxs, prf) ← forallBoundedTelescope baseTy (some m) fun xs ret => do
            if xs.size != m then
              throwError "forallBoundedTelescope short: {xs.size} != {m} for {headTag a}"
            let mut kept : Array Nat := #[]
            let mut keptFVars : Array FVarId := #[]
            let mut fixedXs : Array Expr := #[]
            let mut fixedBs : Array Expr := #[]
            let mut uArr : Array Level := #[]
            let mut axArr : Array Expr := #[]
            let mut abArr : Array Expr := #[]
            for j in [:m] do
              let axRaw ← inferType xs[j]!
              let ax := axRaw.replaceFVars fixedXs fixedBs
              let depOnKept := !keptFVars.isEmpty && ax.hasAnyFVar (fun fv => keptFVars.contains fv)
              if as[j]! == bs[j]! && !depOnKept then
                fixedXs := fixedXs.push xs[j]!
                fixedBs := fixedBs.push bs[j]!
              else
                let kXs := kept.map fun idx => xs[idx]!
                let kBs := kept.map fun idx => bs[idx]!
                kept := kept.push j
                keptFVars := keptFVars.push xs[j]!.fvarId!
                uArr := uArr.push (← getLevel ax)
                axArr := axArr.push ax
                abArr := abArr.push (ax.replaceFVars kXs kBs)
            let k := kept.size
            let kXs := kept.map fun idx => xs[idx]!
            let kBs := kept.map fun idx => bs[idx]!
            let retFixed := ret.replaceFVars fixedXs fixedBs
            let uRet ← getLevel retFixed
            let retB := retFixed.replaceFVars kXs kBs
            let lhsX := (mkAppN base xs).replaceFVars fixedXs fixedBs
            let rhsB := mkAppN base bs
            let mut propX := mkApp4 (mkConst ``HEq [uRet]) retFixed lhsX retB rhsB
            let mut curPrf := mkApp2 (mkConst ``HEq.refl [uRet]) retB rhsB
            for rev in [:k] do
              let p := k - 1 - rev
              let j := kept[p]!
              let u := uArr[p]!
              let ax := axArr[p]!
              let ab := abArr[p]!
              let bj := bs[j]!
              let kXsPre := kXs.extract 0 p
              let kBsPre := kBs.extract 0 p
              let pjBody := (propX.replaceFVars kXsPre kBsPre).abstract #[xs[j]!]
              let pj := Expr.lam `z ab pjBody .default
              let hzTy := mkApp4 (mkConst ``HEq [u]) ab (.bvar 0) ab bj
              let eqTerm := mkApp4 (mkConst ``eq_of_heq [u]) ab (.bvar 1) bj (.bvar 0)
              let stepBody := mkAppN (mkConst ``tele_step [u]) #[ab, pj, .bvar 1, bj, eqTerm, curPrf]
              curPrf := Expr.lam `z ab (Expr.lam `hz hzTy stepBody .default) .default
              let hxTyX := mkApp4 (mkConst ``HEq [u]) ax (.bvar 0) ab bj
              let propShifted := (propX.abstract #[xs[j]!]).liftLooseBVars 0 1
              propX := Expr.forallE `x ax (Expr.forallE `hx hxTyX propShifted .default) .default
            return (kept, curPrf)
          let mut callArgs : Array Expr := Array.mkEmpty (2 * keptIdxs.size)
          for j in keptIdxs do
            callArgs := callArgs.push as[j]!
            callArgs := callArgs.push (← mkHEqStruct ctx as[j]! bs[j]!)
          pure (mkAppN prf callArgs)
      else if let some hf := ctx.findEnv? fn1 fn2 then
        if args1.size == args2.size then
          let mut cur1 := fn1
          let mut cur2 := fn2
          let mut hcur := hf
          for idx in [:args1.size] do
            let a1 := args1[idx]!
            let a2 := args2[idx]!
            let t1 ← ensureForall (← inferType cur1)
            let t2 ← ensureForall (← inferType cur2)
            let .forallE n1 α1 body1 _ := t1 | throwError "expected forall on LHS"
            let .forallE n2 α2 body2 _ := t2 | throwError "expected forall on RHS"
            let u ← getLevel α1
            let hα ← mkEqStruct ctx α1 α2
            let ha ← mkHEqStruct ctx a1 a2
            if !body1.hasLooseBVars && !body2.hasLooseBVars then
              let v ← getLevel body1
              let hβ ← mkEqStruct ctx body1 body2
              hcur := mkAppN (mkConst ``app_nd_heq [u, v]) #[α1, α2, body1, body2, cur1, cur2, a1, a2, hα, hβ, hcur, ha]
            else
              let β1 := Expr.lam n1 α1 body1 .default
              let β2 := Expr.lam n2 α2 body2 .default
              let v ← withLocalDeclD n1 α1 fun x => getLevel (body1.instantiate1 x)
              let hβ ← mkHEqStruct ctx β1 β2
              hcur := mkAppN (mkConst ``app_heq [u, v]) #[α1, α2, β1, β2, cur1, cur2, a1, a2, hα, hβ, hcur, ha]
            cur1 := mkApp cur1 a1
            cur2 := mkApp cur2 a2
          pure hcur
        else
          let key := s!"{headTag a} vs {headTag b}"
          if !(← ctx.leafKeys.get).contains key then
            ctx.leafKeys.modify (·.insert key ())
            ctx.leaves.modify (·.push (key, a, b))
            logInfo m!"LEAF_DIFF: {key}"
          mkHEqReflFast a
      else
        let key := s!"{headTag a} vs {headTag b}"
        if !(← ctx.leafKeys.get).contains key then
          ctx.leafKeys.modify (·.insert key ())
          ctx.leaves.modify (·.push (key, a, b))
          logInfo m!"LEAF_DIFF: {key}"
        mkHEqReflFast a
    | _, _ =>
      let key := s!"{headTag a} vs {headTag b}"
      if !(← ctx.leafKeys.get).contains key then
        ctx.leafKeys.modify (·.insert key ())
        ctx.leaves.modify (·.push (key, a, b))
        logInfo m!"LEAF_DIFF: {key}"
      mkHEqReflFast a
  if canCache then
    ctx.cache.modify (·.insert (a, b) res)
  return res
end

elab "structural_congr_heq" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t0 ← IO.monoMsNow
    let ty ← instantiateMVars (← g.getType)
    let ty := ty.consumeMData
    if !ty.isAppOfArity ``HEq 4 then
      throwError "structural_congr_heq expects an HEq goal"
    let args := ty.getAppArgs
    let cache ← IO.mkRef ({} : Std.HashMap (Expr × Expr) Expr)
    let eqCache ← IO.mkRef ({} : Std.HashMap (Expr × Expr) Expr)
    let leaves ← IO.mkRef (#[] : Array (String × Expr × Expr))
    let leafKeys ← IO.mkRef ({} : Std.HashMap String Unit)
    let ctx : CongrCtx := { env := #[], cache := cache, eqCache := eqCache, leaves := leaves, leafKeys := leafKeys }
    let prf ← mkHEqStruct ctx args[1]! args[3]!
    let t1 ← IO.monoMsNow
    logInfo m!"STRUCT_CONGR_HEQ built in {t1 - t0} ms (cache={(← cache.get).size}, eqCache={(← eqCache.get).size}, leaves={(← leaves.get).size})"
    let t3 ← IO.monoMsNow
    let prfTy ← inferType prf
    let t4 ← IO.monoMsNow
    logInfo m!"STRUCT_CONGR_HEQ inferType(prf) in {t4 - t3} ms, head={headTag prfTy}"
    let t5 ← IO.monoMsNow
    Lean.Meta.check prf
    let t6 ← IO.monoMsNow
    logInfo m!"STRUCT_CONGR_HEQ Meta.check(prf) OK in {t6 - t5} ms!"
    let lvs ← leaves.get
    for (k, la, lb) in lvs do
      let tl0 ← IO.monoMsNow
      let ok ← withTransparency .all <| isDefEq la lb
      let tl1 ← IO.monoMsNow
      logInfo m!"LEAF_DEFEQ {k}: ok={ok} ({tl1 - tl0} ms)"
    setGoals []
    throwError "DIAG_CONGR_OK"

end StructuralCongr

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
      refine bilin_sum_mono t rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ hle hsrc
      intro i
      structural_congr_heq,
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
