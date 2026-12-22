import Lean
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

open Lean Meta Elab Tactic in
private def headTag (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => s!"{n}[{e.consumeMData.getAppNumArgs}]"
  | .fvar _ => s!"fvar[{e.consumeMData.getAppNumArgs}]"
  | .lam n _ _ _ => s!"lam({n})[{e.consumeMData.getAppNumArgs}]"
  | .forallE n _ _ _ => s!"pi({n})[{e.consumeMData.getAppNumArgs}]"
  | _ => "other"

open Lean Meta Elab Tactic in
private def runBoundedDefEq (label : String) (a b : Expr) : MetaM Unit := do
  if a == b then
    logInfo m!"CHECK {label}: SYNTACTIC_EQ {headTag a}"
    return
  logInfo m!"START {label}: L={headTag a} R={headTag b}"
  let t0 ← IO.monoMsNow
  let h0 ← IO.getNumHeartbeats
  let ok ← withoutModifyingState do
    withTheReader Core.Context (fun ctx => { ctx with initHeartbeats := h0, maxHeartbeats := 1000000 }) do
      withTransparency .all do
        isDefEq a b
  let t1 ← IO.monoMsNow
  let h1 ← IO.getNumHeartbeats
  logInfo m!"DONE {label}: ok={ok} ({(h1 - h0) / 1000} khb, {t1 - t0} ms)"

open Lean Meta Elab Tactic in
elab "diag_apply_match " lbl:str t:tactic : tactic => do
  let s := lbl.getString
  let t0 ← IO.monoMsNow
  let g0 ← getMainGoal
  let origTy ← g0.withContext do instantiateMVars (← g0.getType)
  evalTactic t
  let t1 ← IO.monoMsNow
  logInfo m!"AFTER_REFINE {s}: {t1 - t0} ms"
  g0.withContext do
    let val ← instantiateMVars (mkMVar g0)
    let valTy ← inferType val
    let oArgs := origTy.consumeMData.getAppArgs
    let vArgs := valTy.consumeMData.getAppArgs
    runBoundedDefEq (s ++ ".LHS.ty") vArgs[0]! oArgs[0]!
    runBoundedDefEq (s ++ ".LHS.val") vArgs[1]! oArgs[1]!
    runBoundedDefEq (s ++ ".RHS.ty") vArgs[2]! oArgs[2]!
    runBoundedDefEq (s ++ ".RHS.val") vArgs[3]! oArgs[3]!

open Lean Meta Elab Tactic in
elab "diag_goals" : tactic => do
  let gs ← getGoals
  logInfo m!"DIAG_GOALS count={gs.length}"
  let mut idx := 0
  for g in gs do
    let tag ← g.getTag
    let name := s!"g{idx}:{tag}"
    g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let ty := ty.consumeMData
      if ty.isAppOfArity ``Eq 3 then
        let args := ty.getAppArgs
        runBoundedDefEq name args[1]! args[2]!
      else if ty.isAppOfArity ``HEq 4 then
        let args := ty.getAppArgs
        runBoundedDefEq (name ++ ".val") args[1]! args[3]!
        runBoundedDefEq (name ++ ".ty") args[0]! args[2]!
      else
        logInfo m!"CHECK {name}: OTHER {headTag ty}"
    idx := idx + 1
  setGoals []
  throwError "DIAG_7_DONE"

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings` using `.choose`/`.choose_spec`
(matching `NativeGaussianFullShapeGroup`) without re-elaborating `Z`, `oldNorm`, or `CLM`
and without triggering kernel `whnf` on `Membership.mem`, `LinearEquiv.symm`, or `VectorBundleCore`. -/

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

private theorem apply_dep_heq.{u, v, w}
    {α : Type u} {P : α → Prop} {β : Type v} {γ : α → Type w}
    (F : ∀ p, P p → β → γ p)
    {p₁ p₂ : α} (hp : p₁ = p₂) {h₁ : P p₁} {h₂ : P p₂}
    {x₁ x₂ : β} (hx : HEq x₁ x₂) :
    HEq (F p₁ h₁ x₁) (F p₂ h₂ x₂) := by
  subst hp; cases eq_of_heq hx; rfl

private theorem prod_fst_heq.{u, v} {α : Type u} {β₁ β₂ : Type v} (hβ : β₁ = β₂)
    (w₁ : α × β₁) (w₂ : α × β₂) (hw : HEq w₁ w₂) : w₁.1 = w₂.1 := by
  subst hβ; cases eq_of_heq hw; rfl

private theorem cubicCoords_eq_of_group {Y : Type*}
    {G₁ G₂ : AddCommGroup Y}
    {M₁ : @Module ℝ Y _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y _ G₂.toAddCommMonoid}
    (hG : G₁ = G₂) (hM : HEq M₁ M₂) :
    @CubicKernelCoordinates Y G₁ M₁ = @CubicKernelCoordinates Y G₂ M₂ := by
  subst hG; cases eq_of_heq hM; rfl

private theorem subtype_eq_of_mem.{u, v} {α₁ α₂ : Type u} {γ₁ γ₂ : Type v}
    {inst₁ : Membership α₁ γ₁} {inst₂ : Membership α₂ γ₂} {s₁ : γ₁} {s₂ : γ₂}
    (hα : α₁ = α₂) (hγ : γ₁ = γ₂) (hinst : HEq inst₁ inst₂) (hs : HEq s₁ s₂) :
    Subtype (fun x : α₁ => @Membership.mem α₁ γ₁ inst₁ s₁ x) =
    Subtype (fun x : α₂ => @Membership.mem α₂ γ₂ inst₂ s₂ x) := by
  subst hα; subst hγ; cases eq_of_heq hinst; cases eq_of_heq hs; rfl

private theorem submodule_module_heq.{u} {M₁ M₂ : Type u}
    {sr₁ sr₂ : Semiring ℝ}
    {AM₁ : AddCommMonoid M₁} {AM₂ : AddCommMonoid M₂}
    {Mod₁ : @Module ℝ M₁ sr₁ AM₁} {Mod₂ : @Module ℝ M₂ sr₂ AM₂}
    {S₁ : @Submodule ℝ M₁ sr₁ AM₁ Mod₁} {S₂ : @Submodule ℝ M₂ sr₂ AM₂ Mod₂}
    (hM : M₁ = M₂) (hsr : sr₁ = sr₂) (hAM : HEq AM₁ AM₂)
    (hMod : HEq Mod₁ Mod₂) (hS : HEq S₁ S₂) :
    HEq (@Submodule.module ℝ M₁ sr₁ AM₁ Mod₁ S₁)
        (@Submodule.module ℝ M₂ sr₂ AM₂ Mod₂ S₂) := by
  subst hM; subst hsr; cases eq_of_heq hAM; cases eq_of_heq hMod; cases eq_of_heq hS; rfl

private theorem cubicSymm_from_submodule.{u}
    {M₁ M₂ : Type u}
    {G₁ : AddCommGroup M₁} {G₂ : AddCommGroup M₂}
    {Mod₁ : @Module ℝ M₁ _ G₁.toAddCommMonoid}
    {Mod₂ : @Module ℝ M₂ _ G₂.toAddCommMonoid}
    {S₁ : @Submodule ℝ M₁ _ G₁.toAddCommMonoid Mod₁}
    {S₂ : @Submodule ℝ M₂ _ G₂.toAddCommMonoid Mod₂}
    {F₁ : @Module.Finite ℝ S₁ _ (@Submodule.addCommGroup ℝ M₁ _ G₁ Mod₁ S₁).toAddCommMonoid (@Submodule.module ℝ M₁ _ G₁.toAddCommMonoid Mod₁ S₁)}
    {F₂ : @Module.Finite ℝ S₂ _ (@Submodule.addCommGroup ℝ M₂ _ G₂ Mod₂ S₂).toAddCommMonoid (@Submodule.module ℝ M₂ _ G₂.toAddCommMonoid Mod₂ S₂)}
    {x₁ : @CubicKernelCoordinates S₁ (@Submodule.addCommGroup ℝ M₁ _ G₁ Mod₁ S₁) (@Submodule.module ℝ M₁ _ G₁.toAddCommMonoid Mod₁ S₁)}
    {x₂ : @CubicKernelCoordinates S₂ (@Submodule.addCommGroup ℝ M₂ _ G₂ Mod₂ S₂) (@Submodule.module ℝ M₂ _ G₂.toAddCommMonoid Mod₂ S₂)}
    (hM : M₁ = M₂) (hG : HEq G₁ G₂) (hMod : HEq Mod₁ Mod₂)
    (hS : HEq S₁ S₂) (hx : HEq x₁ x₂) :
    HEq ((@cubicKernelCoordinatesEquiv S₁ (@Submodule.addCommGroup ℝ M₁ _ G₁ Mod₁ S₁) (@Submodule.module ℝ M₁ _ G₁.toAddCommMonoid Mod₁ S₁) F₁).symm x₁)
        ((@cubicKernelCoordinatesEquiv S₂ (@Submodule.addCommGroup ℝ M₂ _ G₂ Mod₂ S₂) (@Submodule.module ℝ M₂ _ G₂.toAddCommMonoid Mod₂ S₂) F₂).symm x₂) := by
  subst hM; cases eq_of_heq hG; cases eq_of_heq hMod; cases eq_of_heq hS; cases eq_of_heq hx; rfl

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
      refine bilin_sum_mono t rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ hle hsrc
      intro i
      diag_apply_match "apply_dep"
        (refine apply_dep_heq
          (fun (p : Parameter × ChartSpace) (h : p ∈ P.rawSource) (x : (Cmp P q a ha imm).ker) =>
            (P.nativeStressAtMark b p.1 p.2 h imm
              (P.varyingStressEquiv b q a ha p.1 p.2 h imm x)).val)
          (prod_fst_heq (cubicCoords_eq_of_group rfl HEq.rfl) w w HEq.rfl) ?_)
      diag_apply_match "cubicSymm"
        (refine cubicSymm_from_submodule
          (subtype_eq_of_mem ?hmα ?hmγ ?hminst ?hms)
          ?hG
          (submodule_module_heq ?hmodM ?hmodSR ?hmodAM ?hmodMod ?hmodS)
          ?hS
          ?hx)
      diag_goals,
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
