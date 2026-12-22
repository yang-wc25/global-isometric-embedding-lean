import Lean
import Mathlib.Algebra.Group.Ext
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

/-! Combine `L.compact_original_group_norms`, pointwise Schur surjectivity, and the
structured-target success ball into `L.gaussianCoreReadings` using `.choose`/`.choose_spec`
(matching `NativeGaussianFullShapeGroup`) and propositional `AddCommGroup`/`Module`
extensionality so the kernel never compares `ContinuousLinearMap.addCommGroup` against
`ContinuousLinearMap.toNormedAddCommGroup` definitionally. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 300000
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

open Lean Elab Tactic Meta in
elab "kcheck " label:str " => " tac:tactic : tactic => do
  let g ← getMainGoal
  let ty ← g.getType
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  logInfo m!"KCHECK_START {label.getString}"
  focus (evalTactic tac)
  let h1 ← IO.getNumHeartbeats
  let t1 ← IO.monoMsNow
  let val ← instantiateMVars (mkMVar g)
  let ok ← g.withContext do
    withTransparency .all do
      check val
      let valTy ← inferType val
      isDefEq valTy ty
  let h2 ← IO.getNumHeartbeats
  let t2 ← IO.monoMsNow
  logInfo m!"KCHECK_END {label.getString}: elab=({(h1-h0)/1000}khb,{t1-t0}ms) kcheck=({(h2-h1)/1000}khb,{t2-t1}ms) ok={ok}"

open Lean Elab Tactic Meta in
elab "kcheck_abort " label:str " => " tac:tactic : tactic => do
  let g ← getMainGoal
  let ty ← g.getType
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  logInfo m!"KCHECK_START {label.getString}"
  focus (evalTactic tac)
  let h1 ← IO.getNumHeartbeats
  let t1 ← IO.monoMsNow
  let val ← instantiateMVars (mkMVar g)
  let ok ← g.withContext do
    withTransparency .all do
      check val
      let valTy ← inferType val
      isDefEq valTy ty
  let h2 ← IO.getNumHeartbeats
  let t2 ← IO.monoMsNow
  logInfo m!"KCHECK_END {label.getString}: elab=({(h1-h0)/1000}khb,{t1-t0}ms) kcheck=({(h2-h1)/1000}khb,{t2-t1}ms) ok={ok}"
  setGoals []
  throwError "KCHECK_ALL_OK"

private theorem addCommGroup_eq_of_add {Y : Type*} {G₁ G₂ : AddCommGroup Y}
    (hadd : ∀ x y : Y, @HAdd.hAdd Y Y Y (@instHAdd Y G₁.toAdd) x y =
                       @HAdd.hAdd Y Y Y (@instHAdd Y G₂.toAdd) x y) : G₁ = G₂ := by
  ext x y
  exact hadd x y

private theorem module_heq_of_smul {Y : Type*}
    {G₁ G₂ : AddCommGroup Y} (hG : G₁ = G₂)
    {M₁ : @Module ℝ Y _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y _ G₂.toAddCommMonoid}
    (hsmul : ∀ (r : ℝ) (y : Y),
      @HSMul.hSMul ℝ Y Y (@instHSMul ℝ Y M₁.toSMul) r y =
      @HSMul.hSMul ℝ Y Y (@instHSMul ℝ Y M₂.toSMul) r y) :
    HEq M₁ M₂ := by
  subst hG
  apply heq_of_eq
  ext r y
  exact hsmul r y

private theorem mem_pred_heq.{u, v} {α₁ α₂ : Type u} {γ₁ γ₂ : Type v}
    {inst₁ : Membership α₁ γ₁} {inst₂ : Membership α₂ γ₂} {s₁ : γ₁} {s₂ : γ₂}
    (hα : α₁ = α₂) (hγ : γ₁ = γ₂) (hinst : HEq inst₁ inst₂) (hs : HEq s₁ s₂) :
    HEq (fun x : α₁ => @Membership.mem α₁ γ₁ inst₁ s₁ x)
        (fun x : α₂ => @Membership.mem α₂ γ₂ inst₂ s₂ x) := by
  subst hα; subst hγ; cases eq_of_heq hinst; cases eq_of_heq hs; rfl

private theorem subtype_val_heq.{u} {α₁ α₂ : Type u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
    {a₁ : Subtype P₁} {a₂ : Subtype P₂}
    (hα : α₁ = α₂) (hP : HEq P₁ P₂) (ha : HEq a₁ a₂) :
    HEq a₁.val a₂.val := by
  subst hα; cases eq_of_heq hP; cases eq_of_heq ha; rfl

private theorem frame_item_heq.{u, v, w, uA, uB, uC}
    {α : Type u} {β : Type v} {P : α → β → Prop} {γ : Sort w}
    {Y : γ → Type uA} {B : ∀ a b, P a b → γ → Type uB} {C : ∀ a b, P a b → γ → Type uC}
    {MY : ∀ c, AddCommMonoid (Y c)} {ModY : ∀ c, @Module ℝ (Y c) _ (MY c)}
    {MB : ∀ a b h c, AddCommMonoid (B a b h c)}
    {MC : ∀ a b h c, AddCommMonoid (C a b h c)}
    {ModB : ∀ a b h c, @Module ℝ (B a b h c) _ (MB a b h c)}
    {ModC : ∀ a b h c, @Module ℝ (C a b h c) _ (MC a b h c)}
    (f_nat : ∀ a b (h : P a b) (c : γ), @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (B a b h c) (C a b h c) (MB a b h c) (MC a b h c) (ModB a b h c) (ModC a b h c))
    (f_var : ∀ a b (h : P a b) (c : γ), @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Y c) (B a b h c) (MY c) (MB a b h c) (ModY c) (ModB a b h c))
    {c : γ}
    {G₁ G₂ : AddCommGroup (Y c)}
    {M₁ : @Module ℝ (Y c) _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ (Y c) _ G₂.toAddCommMonoid}
    {F₁ : @Module.Finite ℝ (Y c) _ G₁.toAddCommMonoid M₁}
    {F₂ : @Module.Finite ℝ (Y c) _ G₂.toAddCommMonoid M₂}
    {w₁ : (α × β) × @CubicKernelCoordinates (Y c) G₁ M₁}
    {w₂ : (α × β) × @CubicKernelCoordinates (Y c) G₂ M₂}
    {h₁ : P w₁.1.1 w₁.1.2} {h₂ : P w₂.1.1 w₂.1.2}
    {x₁ : @CubicKernelCoordinates (Y c) G₁ M₁}
    {x₂ : @CubicKernelCoordinates (Y c) G₂ M₂}
    (hadd : ∀ x y : Y c, @HAdd.hAdd (Y c) (Y c) (Y c) (@instHAdd (Y c) G₁.toAdd) x y =
                         @HAdd.hAdd (Y c) (Y c) (Y c) (@instHAdd (Y c) G₂.toAdd) x y)
    (hsmul : ∀ (r : ℝ) (y : Y c),
      @HSMul.hSMul ℝ (Y c) (Y c) (@instHSMul ℝ (Y c) M₁.toSMul) r y =
      @HSMul.hSMul ℝ (Y c) (Y c) (@instHSMul ℝ (Y c) M₂.toSMul) r y)
    (hw : HEq w₁ w₂) (hx : HEq x₁ x₂) :
    HEq (f_nat w₁.1.1 w₁.1.2 h₁ c (f_var w₁.1.1 w₁.1.2 h₁ c ((@cubicKernelCoordinatesEquiv (Y c) G₁ M₁ F₁).symm x₁)))
        (f_nat w₂.1.1 w₂.1.2 h₂ c (f_var w₂.1.1 w₂.1.2 h₂ c ((@cubicKernelCoordinatesEquiv (Y c) G₂ M₂ F₂).symm x₂))) := by
  have hG : G₁ = G₂ := addCommGroup_eq_of_add hadd
  have hM : HEq M₁ M₂ := module_heq_of_smul hG hsmul
  subst hG
  cases eq_of_heq hM
  cases eq_of_heq hw
  cases eq_of_heq hx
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
      kcheck_abort "WHOLE_6" => (
        refine bilin_sum_mono t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hle hsrc
        · kcheck "hFI" => exact rfl
        · kcheck "hV" => exact rfl
        · kcheck "hF" => exact rfl
        · kcheck "hG" => exact rfl
        · kcheck "hA" => exact HEq.rfl
        · kcheck "hB" => exact HEq.rfl
        · kcheck "hM" => exact HEq.rfl
        · kcheck "hS" => exact HEq.rfl
        · kcheck "hb" => exact HEq.rfl
        · intro i
          refine subtype_val_heq ?_ (mem_pred_heq ?_ ?_ ?_ ?_) ?_
          · kcheck "hα0" => exact rfl
          · kcheck "hmα" => exact rfl
          · kcheck "hmγ" => exact rfl
          · kcheck "hminst" => exact HEq.rfl
          · kcheck "hms" => exact HEq.rfl
          · kcheck "FRAME_ITEM" => (
              refine frame_item_heq (P.nativeStressAtMark b) (P.varyingStressEquiv b q a ha) ?_ ?_ ?_ ?_
              · kcheck "hadd" => (intro x y; exact Subtype.ext (Subtype.ext (LinearMap.ext fun u => LinearMap.ext fun v => rfl)))
              · kcheck "hsmul" => (intro r y; exact Subtype.ext (Subtype.ext (LinearMap.ext fun u => LinearMap.ext fun v => rfl)))
              · kcheck "hw" => exact HEq.rfl
              · kcheck "hx" => exact HEq.rfl)),
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
