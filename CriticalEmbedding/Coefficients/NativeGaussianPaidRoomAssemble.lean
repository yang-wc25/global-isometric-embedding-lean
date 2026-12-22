import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings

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

private abbrev LinEq (A B : Type*) [AddCommMonoid A] [AddCommMonoid B]
    [Module ℝ A] [Module ℝ B] : Type _ := A ≃ₗ[ℝ] B

private abbrev linEqApply {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℝ A] [Module ℝ B] (e : A ≃ₗ[ℝ] B) (x : A) : B := e x

private theorem subtype_val_heq.{u} {α₁ α₂ : Type u} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop}
    {a₁ : Subtype P₁} {a₂ : Subtype P₂}
    (hα : α₁ = α₂) (hP : HEq P₁ P₂) (ha : HEq a₁ a₂) :
    HEq a₁.val a₂.val := by
  subst hα
  cases eq_of_heq hP
  cases eq_of_heq ha
  rfl

private theorem linearEquiv_apply_heq.{u, v}
    {A₁ A₂ : Type u} {B₁ B₂ : Type v}
    {MA₁ : AddCommMonoid A₁} {MA₂ : AddCommMonoid A₂}
    {MB₁ : AddCommMonoid B₁} {MB₂ : AddCommMonoid B₂}
    {ModA₁ : @Module ℝ A₁ _ MA₁} {ModA₂ : @Module ℝ A₂ _ MA₂}
    {ModB₁ : @Module ℝ B₁ _ MB₁} {ModB₂ : @Module ℝ B₂ _ MB₂}
    {e₁ : @LinEq A₁ B₁ MA₁ MB₁ ModA₁ ModB₁}
    {e₂ : @LinEq A₂ B₂ MA₂ MB₂ ModA₂ ModB₂}
    {x₁ : A₁} {x₂ : A₂}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hMA : HEq MA₁ MA₂) (hMB : HEq MB₁ MB₂)
    (hModA : HEq ModA₁ ModA₂) (hModB : HEq ModB₁ ModB₂)
    (he : HEq e₁ e₂) (hx : HEq x₁ x₂) :
    HEq (@linEqApply A₁ B₁ MA₁ MB₁ ModA₁ ModB₁ e₁ x₁)
        (@linEqApply A₂ B₂ MA₂ MB₂ ModA₂ ModB₂ e₂ x₂) := by
  subst hA; subst hB
  cases eq_of_heq hMA; cases eq_of_heq hMB
  cases eq_of_heq hModA; cases eq_of_heq hModB
  cases eq_of_heq he; cases eq_of_heq hx
  rfl

private theorem cubicSymm_heq_of_types.{u} {Y₁ Y₂ : Type u}
    {G₁ : AddCommGroup Y₁} {G₂ : AddCommGroup Y₂}
    {M₁ : @Module ℝ Y₁ _ G₁.toAddCommMonoid}
    {M₂ : @Module ℝ Y₂ _ G₂.toAddCommMonoid}
    {F₁ : @Module.Finite ℝ Y₁ _ G₁.toAddCommMonoid M₁}
    {F₂ : @Module.Finite ℝ Y₂ _ G₂.toAddCommMonoid M₂}
    {x₁ : cubicCoordsOf G₁ M₁} {x₂ : cubicCoordsOf G₂ M₂}
    (hY : Y₁ = Y₂) (hG : HEq G₁ G₂) (hM : HEq M₁ M₂) (hx : HEq x₁ x₂) :
    HEq (cubicSymmOf G₁ M₁ F₁ x₁) (cubicSymmOf G₂ M₂ F₂ x₂) := by
  subst hY
  cases eq_of_heq hG
  cases eq_of_heq hM
  cases eq_of_heq hx
  rfl

private theorem stress_quad_mono {α : Type*} {Idx : Type*} [Fintype Idx]
    {F : α → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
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
      refine stress_quad_mono (B := fun x u v => stressMetricForm g x u v) ?_ t ?_ hle hsrc
      · exact congrArg (fun p : Parameter × ChartSpace => (sprayMark width.le (μ p.2)).1)
          (prod_fst_heq (cubicCoords_eq_of_group rfl HEq.rfl) w w HEq.rfl)
      · intro i
        refine subtype_val_heq rfl HEq.rfl ?_
        refine linearEquiv_apply_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
        refine linearEquiv_apply_heq rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
        exact cubicSymm_heq_of_types rfl HEq.rfl HEq.rfl HEq.rfl,
    sur, right, fun t ht => clm_norm_le_op_to_normed hle _ (weak t ht)⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
