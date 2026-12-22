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

private partial def diffExpr (fuel : Nat) (path : String) (a b : Lean.Expr) : Lean.Meta.MetaM Unit := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return
  let pa ← try Lean.Meta.isProof a catch _ => pure false
  let pb ← try Lean.Meta.isProof b catch _ => pure false
  if pa && pb then return
  if fuel == 0 then
    Lean.logInfo s!"DIFF(fuel) {path}:\n  L: {shallowExpr 2 a}\n  R: {shallowExpr 2 b}"
    return
  match a, b with
  | .app _ _, .app _ _ =>
    let fn1 := a.getAppFn.consumeMData
    let fn2 := b.getAppFn.consumeMData
    let args1 := a.getAppArgs
    let args2 := b.getAppArgs
    if fn1 == fn2 && args1.size == args2.size then
      let tag := shallowExpr 0 fn1
      for i in List.range args1.size do
        diffExpr (fuel - 1) s!"{path}/{tag}[{i}]" args1[i]! args2[i]!
    else
      Lean.logInfo s!"DIFF {path}:\n  L: {shallowExpr 3 a}\n  R: {shallowExpr 3 b}"
      let env ← Lean.getEnv
      if let .const n1 _ := fn1 then
        if let some ci := env.find? n1 then
          if let some v := ci.value? then
            Lean.logInfo s!"  def L {n1} := {shallowExpr 3 v}"
      if let .const n2 _ := fn2 then
        if let some ci := env.find? n2 then
          if let some v := ci.value? then
            Lean.logInfo s!"  def R {n2} := {shallowExpr 3 v}"
  | .proj n1 i1 s1, .proj n2 i2 s2 =>
    if n1 == n2 && i1 == i2 then
      diffExpr (fuel - 1) s!"{path}/.{n1}.{i1}" s1 s2
    else
      Lean.logInfo s!"DIFF {path}:\n  L: {shallowExpr 3 a}\n  R: {shallowExpr 3 b}"
  | .lam n1 t1 b1 _, .lam _ t2 b2 _ =>
    diffExpr (fuel - 1) s!"{path}/lamT" t1 t2
    Lean.Meta.withLocalDeclD n1 t1 fun fv =>
      diffExpr (fuel - 1) s!"{path}/lamB" (b1.instantiate1 fv) (b2.instantiate1 fv)
  | .forallE n1 t1 b1 _, .forallE _ t2 b2 _ =>
    diffExpr (fuel - 1) s!"{path}/piT" t1 t2
    Lean.Meta.withLocalDeclD n1 t1 fun fv =>
      diffExpr (fuel - 1) s!"{path}/piB" (b1.instantiate1 fv) (b2.instantiate1 fv)
  | .letE n1 t1 v1 b1 _, .letE _ _ v2 b2 _ =>
    diffExpr (fuel - 1) s!"{path}/letV" v1 v2
    Lean.Meta.withLocalDeclD n1 t1 fun fv =>
      diffExpr (fuel - 1) s!"{path}/letB" (b1.instantiate1 fv) (b2.instantiate1 fv)
  | _, _ =>
    Lean.logInfo s!"DIFF {path}:\n  L: {shallowExpr 3 a}\n  R: {shallowExpr 3 b}"

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings` using `.choose`/`.choose_spec`
(matching `NativeGaussianFullShapeGroup`) without re-elaborating `Z`, `oldNorm`, or `CLM`. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 200000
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

section CanonSq
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance canonRelClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance canonSqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private abbrev canonSqAddMonoid (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    AddCommMonoid (SymmetricSquare V) :=
  (Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)).toAddCommGroup.toAddCommMonoid
private abbrev canonSqSMul (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    SMul ℝ (SymmetricSquare V) :=
  (inferInstanceAs (NormedSpace ℝ (SymmetricSquare V))).toModule.toSMul
end CanonSq

section CanonForm
private local instance canonFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
private abbrev canonKerAddCommGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (K : Submodule ℝ W) : AddCommGroup K :=
  inferInstance
private abbrev canonKerModule {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (K : Submodule ℝ W) :
    @Module ℝ K _ (canonKerAddCommGroup W K).toAddCommMonoid :=
  inferInstance
end CanonForm

private theorem inspect_instances {Idx V : Type*} [Fintype Idx]
    (B : V → V → ℝ) {M₁ M₂ : AddCommMonoid V} {S₁ S₂ : SMul ℝ V}
    (t : Idx → ℝ) (v₁ v₂ : Idx → V) {κ a₀ : ℝ}
    (h : a₀ ≤ B (@Finset.sum Idx V M₁ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ S₁) (t i) (v₁ i)))
                (@Finset.sum Idx V M₁ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ S₁) (t i) (v₁ i))))
    (hdbg : (M₁ = M₁) → (M₂ = M₂) → (S₁ = S₁) → (S₂ = S₂) → (v₁ = v₁) → (v₂ = v₂) → False) :
    κ ≤ B (@Finset.sum Idx V M₂ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ S₂) (t i) (v₂ i)))
          (@Finset.sum Idx V M₂ Finset.univ (fun i => @HSMul.hSMul ℝ V V (@instHSMul _ _ S₂) (t i) (v₂ i))) :=
  (hdbg rfl rfl rfl rfl rfl rfl).elim

private theorem cubic_equiv_symm_via_canon {Y : Type*}
    (G₀ : AddCommGroup Y) (M₀ : @Module ℝ Y _ G₀.toAddCommMonoid)
    {G₁ G₂ : AddCommGroup Y}
    {M₁ : @Module ℝ Y _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y _ G₂.toAddCommMonoid}
    {F₁ : @Module.Finite ℝ Y _ G₁.toAddCommMonoid M₁}
    {F₂ : @Module.Finite ℝ Y _ G₂.toAddCommMonoid M₂}
    (x₁ : @CubicKernelCoordinates Y G₁ M₁)
    (x₂ : @CubicKernelCoordinates Y G₂ M₂)
    (hG₁ : G₁ = G₀) (hG₂ : G₂ = G₀)
    (hM₁ : HEq M₁ M₀) (hM₂ : HEq M₂ M₀)
    (hx : HEq x₁ x₂) :
    (@cubicKernelCoordinatesEquiv Y G₁ M₁ F₁).symm x₁ =
    (@cubicKernelCoordinatesEquiv Y G₂ M₂ F₂).symm x₂ := by
  have hG : G₁ = G₂ := hG₁.trans hG₂.symm
  subst hG
  have hM : M₁ = M₂ := eq_of_heq (hM₁.trans hM₂.symm)
  subst hM
  have hx' : x₁ = x₂ := eq_of_heq hx
  subst hx'
  rfl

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
    fun t ht => inspect_instances
      (fun u u' => stressMetricForm g (sprayMark width.le (μ w.1.2)).1 u u')
      t _ _ (sp.2.1 t ht) (by
        intro hM1 hM2 hS1 hS2 hv1 hv2
        run_tac Lean.Elab.Tactic.withMainContext do
          let getLhs (nm : Lean.Name) : Lean.Meta.MetaM Lean.Expr := do
            let d ← Lean.Meta.getLocalDeclFromUserName nm
            let ty ← Lean.Meta.instantiateMVars d.type
            return (ty.getAppArgs)[1]!
          let m1 ← getLhs `hM1; let m2 ← getLhs `hM2
          let s1 ← getLhs `hS1; let s2 ← getLhs `hS2
          let v1 ← getLhs `hv1; let v2 ← getLhs `hv2
          Lean.logInfo s!"M1 = {shallowExpr 3 m1}\nM2 = {shallowExpr 3 m2}"
          diffExpr 30 "M" m1 m2
          Lean.logInfo s!"S1 = {shallowExpr 3 s1}\nS2 = {shallowExpr 3 s2}"
          diffExpr 30 "S" s1 s2
          Lean.logInfo s!"v1 = {shallowExpr 3 v1}\nv2 = {shallowExpr 3 v2}"
          diffExpr 30 "v" v1 v2
        exact ()),
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
