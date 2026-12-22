import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

private partial def shallowExpr (d : Nat) (e : Lean.Expr) : String :=
  let e := e.consumeMData
  match e with
  | .const nm _ => toString nm
  | .fvar id => s!"fvar({id.name})"
  | .bvar n => s!"#{n}"
  | .mvar id => s!"?{id.name}"
  | .sort _ => "Sort"
  | .lit _ => "lit"
  | .mdata _ x => shallowExpr d x
  | .proj nm i s =>
    if d == 0 then s!"({nm}.{i} ..)" else s!"({nm}.{i} {shallowExpr (d - 1) s})"
  | .lam nm _ b _ =>
    if d == 0 then s!"(fun {nm} => ..)" else s!"(fun {nm} => {shallowExpr (d - 1) b})"
  | .forallE nm _ b _ =>
    if d == 0 then s!"(forall {nm}, ..)" else s!"(forall {nm}, {shallowExpr (d - 1) b})"
  | .letE nm _ v b _ =>
    if d == 0 then s!"(let {nm} := ..)" else s!"(let {nm} := {shallowExpr (d - 1) v} in {shallowExpr (d - 1) b})"
  | .app _ _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if d == 0 then s!"({shallowExpr 0 fn} [{args.size}])"
    else
      let parts := args.toList.map (shallowExpr (d - 1))
      s!"({shallowExpr (d - 1) fn} {String.intercalate " " parts})"

private partial def stripWrap (e : Lean.Expr) : Lean.Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => stripWrap (b.instantiate1 v)
  | x => x

private def argAt (e : Lean.Expr) (i : Nat) : Lean.Expr :=
  let args := (stripWrap e).getAppArgs
  if h : i < args.size then args[i] else Lean.Expr.const `OUT_OF_BOUNDS []

private partial def diffExpr (seen : IO.Ref (List String)) (fuel : Nat) (path : String) (a b : Lean.Expr) : Lean.Meta.MetaM Unit := do
  let cur ← seen.get
  if cur.length >= 60 then return
  let a := (stripWrap a).headBeta
  let b := (stripWrap b).headBeta
  if a == b then return
  let pa ← try Lean.Meta.isProof a catch _ => pure false
  let pb ← try Lean.Meta.isProof b catch _ => pure false
  if pa && pb then return
  if fuel == 0 then
    let key := s!"FUEL:{shallowExpr 0 a} vs {shallowExpr 0 b}"
    if !cur.contains key then
      seen.set (key :: cur)
      Lean.logInfo s!"DIFF(fuel) {path}:\n  L: {shallowExpr 1 a}\n  R: {shallowExpr 1 b}"
    return
  match a, b with
  | .app _ _, .app _ _ =>
    let fn1 := a.getAppFn.consumeMData
    let fn2 := b.getAppFn.consumeMData
    let args1 := a.getAppArgs
    let args2 := b.getAppArgs
    if fn1 == fn2 && args1.size == args2.size then
      let tag := shallowExpr 0 fn1
      if tag == "CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.sprayMark" then
        let key := s!"SPRAY:{path}"
        if !cur.contains key then
          seen.set (key :: cur)
          Lean.logInfo s!"DIFF(sprayMark) {path}"
        return
      for i in List.range args1.size do
        if h1 : i < args1.size then
          if h2 : i < args2.size then
            diffExpr seen (fuel - 1) s!"{path}/{tag}[{i}]" args1[i] args2[i]
    else
      let key := s!"APP:{shallowExpr 0 fn1} vs {shallowExpr 0 fn2}"
      if !cur.contains key then
        seen.set (key :: cur)
        Lean.logInfo s!"DIFF {path}:\n  L: {shallowExpr 2 a}\n  R: {shallowExpr 2 b}"
        let env ← Lean.getEnv
        if let .const n1 _ := fn1 then
          if let some ci := env.find? n1 then
            if let some v := ci.value? then
              Lean.logInfo s!"  def L {n1} := {shallowExpr 2 v}"
        if let .const n2 _ := fn2 then
          if let some ci := env.find? n2 then
            if let some v := ci.value? then
              Lean.logInfo s!"  def R {n2} := {shallowExpr 2 v}"
  | .proj n1 i1 s1, .proj n2 i2 s2 =>
    if n1 == n2 && i1 == i2 then
      diffExpr seen (fuel - 1) s!"{path}/.{n1}.{i1}" s1 s2
    else
      let key := s!"PROJ:{n1}.{i1} vs {n2}.{i2}"
      if !cur.contains key then
        seen.set (key :: cur)
        Lean.logInfo s!"DIFF {path}:\n  L: {shallowExpr 1 a}\n  R: {shallowExpr 1 b}"
  | .lam n1 t1 b1 _, .lam _ t2 b2 _ =>
    diffExpr seen (fuel - 1) s!"{path}/lamT" t1 t2
    Lean.Meta.withLocalDeclD n1 t1 fun fv =>
      diffExpr seen (fuel - 1) s!"{path}/lamB" (b1.instantiate1 fv) (b2.instantiate1 fv)
  | .forallE n1 t1 b1 _, .forallE _ t2 b2 _ =>
    diffExpr seen (fuel - 1) s!"{path}/piT" t1 t2
    Lean.Meta.withLocalDeclD n1 t1 fun fv =>
      diffExpr seen (fuel - 1) s!"{path}/piB" (b1.instantiate1 fv) (b2.instantiate1 fv)
  | _, _ =>
    let key := s!"OTHER:{shallowExpr 0 a} vs {shallowExpr 0 b}"
    if !cur.contains key then
      seen.set (key :: cur)
      Lean.logInfo s!"DIFF {path}:\n  L: {shallowExpr 1 a}\n  R: {shallowExpr 1 b}"

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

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

private abbrev cubicCoordsOf {Y : Type*} (G : AddCommGroup Y)
    (M : @Module ℝ Y _ G.toAddCommMonoid) : Type _ :=
  @CubicKernelCoordinates Y G M

private abbrev cubicSymmOf {Y : Type*} (G : AddCommGroup Y)
    (M : @Module ℝ Y _ G.toAddCommMonoid)
    (F : @Module.Finite ℝ Y _ G.toAddCommMonoid M)
    (x : @CubicKernelCoordinates Y G M) : Y :=
  (@cubicKernelCoordinatesEquiv Y G M F).symm x

private theorem prod_fst_heq.{u, v} {α : Type u} {β₁ β₂ : Type v} (hβ : β₁ = β₂)
    (w₁ : α × β₁) (w₂ : α × β₂) (hw : HEq w₁ w₂) : w₁.1 = w₂.1 := by
  subst hβ
  cases eq_of_heq hw
  rfl

private theorem cubicCoords_eq_of_group {Y : Type*}
    {G₁ G₂ : AddCommGroup Y}
    {M₁ : @Module ℝ Y _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y _ G₂.toAddCommMonoid}
    (hG : G₁ = G₂) (hM : HEq M₁ M₂) :
    cubicCoordsOf G₁ M₁ = cubicCoordsOf G₂ M₂ := by
  subst hG
  cases eq_of_heq hM
  rfl

private theorem cubicSymm_eq_of_group {Y : Type*}
    {G₁ G₂ : AddCommGroup Y}
    {M₁ : @Module ℝ Y _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y _ G₂.toAddCommMonoid}
    {F₁ : @Module.Finite ℝ Y _ G₁.toAddCommMonoid M₁}
    {F₂ : @Module.Finite ℝ Y _ G₂.toAddCommMonoid M₂}
    (hG : G₁ = G₂) (hM : HEq M₁ M₂)
    {x₁ : cubicCoordsOf G₁ M₁} {x₂ : cubicCoordsOf G₂ M₂}
    (hx : HEq x₁ x₂) :
    cubicSymmOf G₁ M₁ F₁ x₁ = cubicSymmOf G₂ M₂ F₂ x₂ := by
  subst hG
  cases eq_of_heq hM
  cases eq_of_heq hx
  rfl

private theorem dep_pair_mem_heq {α β : Type*} {Dom : α × β → Prop} {A : Type*}
    {B : β → Type*}
    (F : ∀ (x : α) (y : β), Dom (x, y) → A → B y)
    {p₁ p₂ : α × β} (hp : p₁ = p₂)
    (h₁ : Dom p₁) (h₂ : Dom p₂)
    {a₁ a₂ : A} (ha : a₁ = a₂) :
    HEq (F p₁.1 p₁.2 h₁ a₁) (F p₂.1 p₂.2 h₂ a₂) := by
  subst hp
  subst ha
  rfl

private theorem stress_quad_mono {α : Type*} {Idx : Type*} [Fintype Idx]
    {F : α → Type*} [∀ x, AddCommMonoid (F x)] [∀ x, Module ℝ (F x)]
    (B : ∀ x, F x → F x → ℝ)
    {x₁ x₂ : α} (hx : x₁ = x₂)
    (t : Idx → ℝ) {f₁ : Idx → F x₁} {f₂ : Idx → F x₂}
    (hf : ∀ i, HEq (f₁ i) (f₂ i))
    {κ a₀ : ℝ} (hle : κ ≤ a₀)
    (h : a₀ ≤ B x₁ (∑ i, t i • f₁ i) (∑ i, t i • f₁ i)) :
    κ ≤ B x₂ (∑ i, t i • f₂ i) (∑ i, t i • f₂ i) := by
  subst hx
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
      let hquad_proto := @stress_quad_mono M (Fin (n / (17 * 96)) × Fin 96) _ _ _ _ (fun x u v => stressMetricForm g x u v)
      let f_local := fun i : Fin (n / (17 * 96)) × Fin 96 =>
        (P.nativeStressAtMark b w.1.1 w.1.2 hx imm
          (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
            ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm (L.left i.1 w i.2)))).val
      run_tac Lean.Elab.Tactic.withMainContext do
        let d ← Lean.Meta.getLocalDeclFromUserName `hsrc
        let t1 := stripWrap (← Lean.instantiateMVars d.type)
        let t2 := stripWrap (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget))
        Lean.logInfo s!"t1_head={shallowExpr 1 t1}\nt2_head={shallowExpr 1 t2}"
        let sum1 := argAt (argAt t1 3) 5
        let sum2 := argAt (argAt t2 3) 5
        let m1 := argAt sum1 2
        let m2 := argAt sum2 2
        Lean.logInfo s!"M1={shallowExpr 2 m1}\nM2={shallowExpr 2 m2}"
        let seen1 ← IO.mkRef ([] : List String)
        diffExpr seen1 25 "M1_M2" m1 m2
        let dq ← Lean.Meta.getLocalDeclFromUserName `hquad_proto
        if let some vq := dq.value? then
          let vq ← Lean.instantiateMVars vq
          Lean.logInfo s!"M_quad={shallowExpr 2 (argAt vq 4)}\nMod_quad={shallowExpr 2 (argAt vq 5)}"
          let x1 := argAt (argAt (argAt (argAt t1 3) 4) 4) 11
          Lean.logInfo s!"x1_guess={shallowExpr 1 x1}"
        let lam1 := stripWrap (argAt sum1 4)
        let lam2 := stripWrap (argAt sum2 4)
        if let .lam n1 ty1 b1 _ := lam1 then
          if let .lam _ _ b2 _ := lam2 then
            Lean.Meta.withLocalDeclD n1 ty1 fun fv => do
              let b1' := stripWrap (b1.instantiate1 fv)
              let b2' := stripWrap (b2.instantiate1 fv)
              let s1 := argAt b1' 3
              let s2 := argAt b2' 3
              Lean.logInfo s!"S1={shallowExpr 3 s1}\nS2={shallowExpr 3 s2}"
              let seenS ← IO.mkRef ([] : List String)
              diffExpr seenS 25 "S1_S2" s1 s2
              let f1 := (stripWrap (argAt b1' 5)).headBeta
              let f2 := (stripWrap (argAt b2' 5)).headBeta
              Lean.logInfo s!"F1={shallowExpr 2 f1}\nF2={shallowExpr 2 f2}"
              let seenF ← IO.mkRef ([] : List String)
              diffExpr seenF 40 "F1_F2" f1 f2
              let df ← Lean.Meta.getLocalDeclFromUserName `f_local
              if let some vf := df.value? then
                let fl := (Lean.Expr.app (← Lean.instantiateMVars vf) fv).headBeta
                let seenL1 ← IO.mkRef ([] : List String)
                diffExpr seenL1 40 "FL_F1" fl f1
                let seenL2 ← IO.mkRef ([] : List String)
                diffExpr seenL2 40 "FL_F2" fl f2
      exact (),
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
