import CriticalEmbedding.Coefficients.NativeFixedValueKernelFrames
import CriticalEmbedding.Coefficients.NativeRegularCubicPencil

/-! A smooth original direction pencil on the raw and material chart.
Its full ordered matrix is constant on each material first-value fiber. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section RawPencilCoordinates
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

local notation "ScalarForm" => LinearMap.BilinForm ℝ X
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "rawCoord" => cubicKernelCoordinatesEquiv (Module.Dual ℝ K)

private def directionOfRawForms (F : K →ₗ[ℝ] ScalarForm) : X →L[ℝ] (X →L[ℝ] Out) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ((rawCoord).toLinearMap.comp (F.flip u).flip).toContinuousLinearMap
      map_add' := fun u v => by
        ext1 w
        change rawCoord ((F.flip (u+v)).flip w)=rawCoord ((F.flip u).flip w)+rawCoord ((F.flip v).flip w)
        rw [←map_add]
        congr 1
        ext t
        exact DFunLike.congr_fun ((F t).map_add u v) w
      map_smul' := fun r u => by
        ext1 w
        change rawCoord ((F.flip (r • u)).flip w)=r • rawCoord ((F.flip u).flip w)
        rw [←map_smul]
        congr 1
        ext t
        exact DFunLike.congr_fun ((F t).map_smul r u) w }

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

private def rawFrameForms (e : K ≃ₗ[ℝ] G) (F : G →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) :
    K →ₗ[ℝ] ScalarForm where
  toFun Q := (F (e Q)).toLinearMap₁₂
  map_add' Q R := by
    ext u v
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_add (F.toLinearMap.comp e.toLinearMap) Q R) u) v
  map_smul' r Q := by
    ext u v
    exact DFunLike.congr_fun (DFunLike.congr_fun (map_smul (F.toLinearMap.comp e.toLinearMap) r Q) u) v

private def rawDirectionReader (e : K ≃ₗ[ℝ] G) :
    (G →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] Out :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F => directionOfRawForms (rawFrameForms e F)
      map_add' := fun F H => by
        ext1 u
        ext1 v
        change rawCoord (((rawFrameForms e (F+H)).flip u).flip v)=
          rawCoord (((rawFrameForms e F).flip u).flip v) + rawCoord (((rawFrameForms e H).flip u).flip v)
        rw [← map_add] <;> rfl
      map_smul' := fun r F => by
        ext1 u
        ext1 v
        change rawCoord (((rawFrameForms e (r • F)).flip u).flip v)=
          r • rawCoord (((rawFrameForms e F).flip u).flip v)
        rw [← map_smul] <;> rfl }

private theorem rawDirectionReader_apply (e : K ≃ₗ[ℝ] G) (F : G →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ)
    (u v : X) (Q : K) :
    (rawCoord).symm (rawDirectionReader e F u v) Q=F (e Q) u v :=
  DFunLike.congr_fun ((rawCoord).symm_apply_apply (((rawFrameForms e F).flip u).flip v)) Q

private theorem rawGraph_smooth {Z J : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    {U : Set Z} {A : Z → G →L[ℝ] J} (sA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun w => (ContinuousLinearMap.id ℝ G).prod (A w)) U := by
  let i := ContinuousLinearMap.inl ℝ G J
  let j := ContinuousLinearMap.inr ℝ G J
  have eq : (fun w => (ContinuousLinearMap.id ℝ G).prod (A w)) =
      (fun w => i + j.comp (A w)) := by
    funext w
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  rw [eq]
  exact contDiffOn_const.add (contDiffOn_const.clm_comp sA)

end RawPencilCoordinates

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))



open CategoryTheory
open scoped Manifold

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

section Patch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation:max "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

set_option maxHeartbeats 1100000 in
private theorem rawDirectionFacts {Z X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (z₀ : Z) (W : Z → Submodule ℝ (LinearMap.BilinForm ℝ X))
    (D₁ : ∀ z, W z →ₗ[ℝ] E)
    (e : ∀ z, (D₁ z₀).ker ≃ₗ[ℝ] (D₁ z).ker)
    (A : Z → X →L[ℝ] X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀).ker))
    (self : ∀ Q,e z₀ Q=Q)
    (actual : ∀ z u v Q,
      (cubicKernelCoordinatesEquiv (Module.Dual ℝ (D₁ z₀).ker)).symm (A z u v) Q =
        pencilAt (W z) (D₁ z) u v (e z Q)) :
    A z₀=originalDirectionOperator (W z₀) (D₁ z₀) ∧
    (∀ z u,(A z u).ker=rightAt (W z) (D₁ z) u ∧
      ∀ v Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ (D₁ z₀).ker)).symm (A z u v) Q =
        pencilAt (W z) (D₁ z) u v (e z Q)) ∧
    ∀ z z',(∀ Q u v,pencilAt (W z) (D₁ z) u v (e z Q) =
      pencilAt (W z') (D₁ z') u v (e z' Q)) → A z=A z' := by
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ (D₁ z₀).ker)
  have extRead {F H : X →L[ℝ] X →L[ℝ]
      CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀).ker)}
      (h : ∀ u v Q,enc.symm (F u v) Q=enc.symm (H u v) Q) : F=H :=
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
      enc.symm.injective (LinearMap.ext (h u v))
  refine ⟨?_,?_,?_⟩
  · apply extRead
    intro u v Q
    let row := pencilAt (W z₀) (D₁ z₀) u v
    exact (actual z₀ u v Q).trans
      ((congrArg row (self Q)).trans
        (DFunLike.congr_fun (enc.symm_apply_apply row) Q).symm)
  · intro z u
    refine ⟨?_,actual z u⟩
    ext v
    change A z u v=0 ↔ pencilAt (W z) (D₁ z) u v=0
    constructor
    · intro h
      apply LinearMap.ext
      intro t
      obtain ⟨Q,rfl⟩ := (e z).surjective t
      have zero : enc.symm (A z u v)=0 :=
        (congrArg enc.symm h).trans enc.symm.map_zero
      exact (actual z u v Q).symm.trans (DFunLike.congr_fun zero Q)
    · intro h
      apply enc.symm.injective
      rw [map_zero]
      exact LinearMap.ext fun Q =>
        (actual z u v Q).trans (DFunLike.congr_fun h (e z Q))
  · intro z z' same
    exact extRead fun u v Q => (actual z u v Q).trans
      ((same Q u v).trans (actual z' u v Q).symm)

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

/-- The common unsheared graph coordinates compare the full stress
kernels of the two original operators, including a change of raw
sphere parameter. -/
def MaterialKernelPatch.varyingStressEquiv (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q a ha imm).ker ≃ₗ[ℝ] (AtCompression p x hx imm).ker :=
  (P.graphFrameEquiv b q a ha imm).symm.trans (P.graphFrameEquiv b p x hx imm)

theorem MaterialKernelPatch.varyingStressEquiv_self (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (Q : (AtCompression q a ha imm).ker) :
    P.varyingStressEquiv b q a ha q a ha imm Q=Q :=
  (P.graphFrameEquiv b q a ha imm).apply_symm_apply Q

set_option maxHeartbeats 1200000 in
/-- Evaluate both arguments of an ordered, transported original
stress. Equal first values give equal slopes of the two kernel graphs.
Evaluate both graphs on the same central coordinate. -/
theorem MaterialKernelPatch.fixed_value_stress_read
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p p' : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (hp' : (p',x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (same : ∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
      materialPairRead z (f := f) ord radius B (μ x) p' i 0)
    (Q : (AtCompression q a ha imm).ker) (u v : Cov) :
    pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hp imm) u v
        (P.varyingStressEquiv b q a ha p x hp imm Q) =
      pencilAt (Forms b P (MarkAt p' x)) (AtCompression p' x hp' imm) u v
        (P.varyingStressEquiv b q a ha p' x hp' imm Q) := by
  let R := (P.graphFrameEquiv b q a ha imm).symm Q
  have slope := (P.fixed_value_graph b width spray (MarkAt p x) imm p p' hp hp' same).1
  have atR := DFunLike.congr_fun slope R
  exact congrArg (fun v₀ => P.cubicOperator b (MarkAt p x) ((Split P) (R,v₀)) u v) atR

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance fieldFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance fieldFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance fieldOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance fieldOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1800000 in
/-- The input of the finite Schur continuation can be taken to be
this actual pencil operator. Consequently a continuation chosen from
this operator pulls back unchanged along each fixed first-value fiber. -/
theorem MaterialKernelPatch.fixed_value_direction_field
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : Parameter × ChartSpace → Cov →L[ℝ] Cov →L[ℝ] Y,
      ContDiffOn ℝ ∞ A P.rawSource ∧ A (q,a)=originalDirectionOperator (Forms b P (MarkAt q a)) C₀ ∧
      (∀ p x (hx : (p,x)∈P.rawSource) u,
        let C' := AtCompression p x hx imm
        let W' := Forms b P (MarkAt p x)
        (A (p,x) u).ker=rightAt W' C' u ∧
          ∀ v Q,(cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A (p,x) u v) Q=
            pencilAt W' C' u v (P.varyingStressEquiv b q a ha p x hx imm Q)) ∧
      ∀ p p' x, (p,x)∈P.rawSource → (p',x)∈P.rawSource →
        (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
          materialPairRead z (f := f) ord radius B (μ x) p' i 0) → A (p,x)=A (p',x) := by
  intro C₀ Y
  let e₀ := P.graphFrameEquiv b q a ha imm
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let split := (Split P).toContinuousLinearMap
  let s (w : Parameter × ChartSpace) := MarkAt w.1 w.2
  let graph (w : Parameter × ChartSpace) :=
    (ContinuousLinearMap.id ℝ (ModelKer P)).prod (P.rawRead w).1
  let T (w : Parameter × ChartSpace) :=
    (P.cubicOperator b (s w)).comp (split.comp (graph w))
  let reader := rawDirectionReader (X := Cov) e₀.symm
  let A (w : Parameter × ChartSpace) := reader (T w)
  have rawSm := P.raw_submersion.2.1
  have ms : ContDiffOn ℝ ∞ s P.rawSource :=
    contDiffOn_snd.prodMk rawSm.snd
  have ci := P.cubic_inputs b hf hflag hsite
  have sg : ContDiffOn ℝ ∞ graph P.rawSource := rawGraph_smooth rawSm.fst
  have st : ContDiffOn ℝ ∞ T P.rawSource :=
    (ci.2.1.comp ms (fun w hw => ci.2.2.2.2 w hw)).clm_comp (contDiffOn_const.clm_comp sg)
  have sa : ContDiffOn ℝ ∞ A P.rawSource :=
    reader.contDiff.comp_contDiffOn st
  have actual (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
      (u v : Cov) (Q : C₀.ker) :
      enc.symm (A (p,x) u v) Q =
        pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u v
          (P.varyingStressEquiv b q a ha p x hx imm Q) :=
    rawDirectionReader_apply e₀.symm (T (p,x)) u v Q
  let z₀ : P.rawSource := ⟨(q,a),ha⟩
  let W (w : P.rawSource) := Forms b P (MarkAt w.val.1 w.val.2)
  let D₁ (w : P.rawSource) := AtCompression w.val.1 w.val.2 w.property imm
  let e (w : P.rawSource) :=
    P.varyingStressEquiv b q a ha w.val.1 w.val.2 w.property imm
  have facts := rawDirectionFacts z₀ W D₁ e (fun w => A w.val)
    (P.varyingStressEquiv_self b q a ha imm)
    (fun w => actual w.val.1 w.val.2 w.property)
  refine ⟨A,sa,facts.1,?_,?_⟩
  · exact fun p x hx u => facts.2.1 ⟨(p,x),hx⟩ u
  · intro p p' x hp hp' same
    exact facts.2.2 ⟨(p,x),hp⟩ ⟨(p',x),hp'⟩
      (P.fixed_value_stress_read b width spray q a ha p p' x hp hp' imm same)

end Patch
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
