import CriticalEmbedding.Installation.TerminalGroupedNominalPacket

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

open MeasureTheory
open scoped MeasureTheory

/-- Zero-context logical combiner keeping the 8-conjunct `BufferedGaussianProgram` tail opaque to the kernel. -/
private theorem grouped_nominal_inner_step
    {Param Chart : Type*} [Zero Param] [TopologicalSpace Param] [MeasurableSpace Param]
    [NormedAddCommGroup Chart] [NormedSpace ℝ Chart] [MeasurableSpace Chart]
    {μP : Measure Param} {μC : Measure Chart}
    {e : Param ≃L[ℝ] Chart} {r : ℝ} (hr : 0 < r)
    {Sel : Chart → Prop} {Acc Cov Nom : Param → Prop} {Tail : Param → Param → Prop}
    (selectedAE : ∀ᵐ c ∂μC, c ∈ Metric.closedBall (0 : Chart) r → Sel c)
    (pullAE : ∀ (P : Chart → Prop) (r' : ℝ),
      (∀ᵐ c ∂μC, c ∈ Metric.closedBall (0 : Chart) r' → P c) →
      ∀ᵐ p ∂μP, e p ∈ Metric.closedBall (0 : Chart) r' → P (e p))
    (shrink : ∀ (r' : ℝ), 0 < r' → ∀ U : Set Param, IsOpen U → (0 : Param) ∈ U →
      ∃ W : Set Param, IsOpen W ∧ (0 : Param) ∈ W ∧ ∀ p ∈ W, p ∈ U ∧ e p ∈ Metric.ball (0 : Chart) r')
    (pick : ∀ extra : Param → Prop, (∀ᵐ p ∂μP, extra p) → ∀ W : Set Param, IsOpen W → (0 : Param) ∈ W →
      ∃ q₀ ∈ W, ∃ p ∈ W, extra p ∧ Tail q₀ p)
    (hSel : ∀ p, Sel (e p) → Acc p ∧ Cov p)
    (hNom : ∀ p, Acc p → Nom p) :
    ∀ extra : Param → Prop, (∀ᵐ p ∂μP, extra p) → ∀ U : Set Param, IsOpen U → (0 : Param) ∈ U →
      ∃ q₀ ∈ U, ∃ p ∈ U, extra p ∧ e p ∈ Metric.ball (0 : Chart) r ∧
        Acc p ∧ Cov p ∧ Nom p ∧ Tail q₀ p := by
  intro extra extraAE U hU origin
  obtain ⟨W, hW, zW, inside⟩ := shrink r hr U hU origin
  have both := extraAE.and (pullAE Sel r selectedAE)
  obtain ⟨q₀, hq₀, p, hp, passes, tail⟩ := pick _ both W hW zW
  have sel : Sel (e p) := passes.2 (Metric.ball_subset_closedBall (inside p hp).2)
  obtain ⟨hAcc, hCov⟩ := hSel p sel
  exact ⟨q₀, (inside q₀ hq₀).1, p, (inside p hp).1, passes.1, (inside p hp).2, hAcc, hCov, hNom p hAcc, tail⟩

/-- Zero-context logical functor mapping the `Nom` predicate inside the inner existential without unfolding `Tail`. -/
private theorem grouped_nominal_inner_mono
    {Param : Type*} [Zero Param] [TopologicalSpace Param] [MeasurableSpace Param] {μP : Measure Param}
    {Ball Acc Cov Nom₁ Nom₂ : Param → Prop} {Tail : Param → Param → Prop}
    (h : ∀ extra : Param → Prop, (∀ᵐ p ∂μP, extra p) → ∀ U : Set Param, IsOpen U → (0 : Param) ∈ U →
      ∃ q₀ ∈ U, ∃ p ∈ U, extra p ∧ Ball p ∧ Acc p ∧ Cov p ∧ Nom₁ p ∧ Tail q₀ p)
    (hmono : ∀ p, Nom₁ p → Nom₂ p) :
    ∀ extra : Param → Prop, (∀ᵐ p ∂μP, extra p) → ∀ U : Set Param, IsOpen U → (0 : Param) ∈ U →
      ∃ q₀ ∈ U, ∃ p ∈ U, extra p ∧ Ball p ∧ Acc p ∧ Cov p ∧ Nom₂ p ∧ Tail q₀ p := by
  intro extra extraAE U hU origin
  obtain ⟨q₀, hq₀, p, hp, h1, h2, h3, h4, h5, h6⟩ := h extra extraAE U hU origin
  exact ⟨q₀, hq₀, p, hp, h1, h2, h3, h4, hmono p h5, h6⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)
private local instance oldNorm (x : M) : NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) : NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable {b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n («D».beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ)
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc (materialPulseLower 4) (materialPulseUpper 4))
local notation "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (materialRawDecode q) y i

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "bCount" => «D».beforePulse

variable {χ : RetainedSite n («D».beforePulse+1) → M → ℝ}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f := f) weight weak}
  (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))

open SignedPencils.P04 Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

local notation "Rnormal" => Fin ((2*n-1)-n)
variable {qFrame : ℕ}
  {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "Shape" => Str →L[ℝ] CriticalEmbedding.E qFrame

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04

local notation "coreCols" Bg:arg =>
  (fun (l : OldLine n) (s₀ : M × ℝ) => energyColumnOperator (Bg s₀ l))
local notation "CoreMark" => HeldChartMark Model (n/20)

variable {GReg GLab GDon GCopy GS GF : Type*} [Fintype GLab] [Fintype GDon] [Fintype GCopy]
  [NormedAddCommGroup GS] [InnerProductSpace ℝ GS] [FiniteDimensional ℝ GS]
  [NormedAddCommGroup GF] [InnerProductSpace ℝ GF] [FiniteDimensional ℝ GF]
  {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}

local notation "GBChart" => Fin (Module.finrank ℝ (OldLine n → FourEnergy →L[ℝ] Amb)) → ℝ
local notation "GBaccepted" T:arg i:arg pr:arg G₀:arg a:arg =>
  nativeExactRegisteredAt (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf T i pr G₀ a
local notation "GBread" B₁:arg sp:arg p:arg mk:arg nm:arg fr:arg hx:arg =>
  native_room_marked_operator («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
    (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (B:=B₁) (spray:=sp) (q:=p) material mk nm fr hx
local notation "GBunits" B₁:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=lowerₚ) (hi:=upperₚ) g radius₁ B₁

set_option backward.isDefEq.respectTransparency false in
include rawSmooth in
/-- The actual parameter of the buffered Gaussian election also reads the full
smooth packet on the open mark charts of the selected sectors. -/
theorem BufferedGaussianProgram.exists_grouped_nominal_open
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball 0 r ∧
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∃ nominal : T.ids → CoreMark → Shape,
            (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.smoothDomain i)) ∧
            (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
            ∀ i a (ha : a∈T.smoothDomain i) (_hpulse : a.2.2∈Icc lowerₚ upperₚ),
              nominal i a = GBread B₁ sp p (T.decode i a) (ord i)
                (frame i (T.decode i a).1) ((extChartAt IM (T.center i:M)).map_target ha.2)) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap := by
  classical
  obtain ⟨E,V,B₁,op,slab,sm,normB,cmp,sp,pick⟩ := program
  obtain ⟨Bg,O,hO,band,agree,reg,unitB,hnA,hA,energy,hΩ,rank,seedAt⟩ :=
    exists_global_physical_pulse_model (spray:=sp) op slab sm normB
  have sameSlab : EqOn Bg B₁ ((univ:Set M) ×ˢ Icc lowerₚ upperₚ) :=
    fun y hy => agree ⟨hy.1,band hy.2⟩
  have hcore := native_finite_exact_registered_rotation
    (N:=2*n-1) (L:=(2*n-1)-n)
    (Reg:=GReg) (Lab:=GLab) (Donor:=GDon) (Copy:=GCopy) (S:=GS) (F:=GF)
    (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
    «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε sf rawSmooth f radius₁ radius₁
    (coreCols Bg) hnA hΩ 27206 (by norm_num) ((le_max_right _ _).trans hlarge)
    (funded_direction_fee_bound pos) (by omega) (by omega) sw choices K₀ O₀ dw sites T H₀ primal terms
    hf imm (fun _ _ => zero_lt_one) (fun _ => contMDiff_const) (fun _ => contMDiff_const) hA energy frame hframe
    (fun _ _ _ _ => rfl)
    (fun i a _ => rank (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => seedAt (T.decode i a))
  obtain ⟨r,hr,selectedAE⟩ := hcore
  obtain ⟨e,decode,pullAE,shrink⟩ := native_grouped_raw_mark_test (n:=n)
  refine ⟨E,V,B₁,op,slab,sm,normB,cmp,sp,Bg,O,hO,band,agree,reg,unitB,hnA,hΩ,e,decode,r,hr,?_⟩
  exact grouped_nominal_inner_step (e:=e) hr selectedAE pullAE shrink pick (fun _ h => h)
    (fun p hAcc => native_room_nominal_packet_family (B:=B₁) (spray:=sp) (q:=p) (material:=material)
      (rawSmooth:=rawSmooth) T H₀ Bg sameSlab hΩ hA hf imm sites.layout.donor_smooth hsf hds
      solved (e p) (decode p) ord frame hframe primal terms hAcc)

set_option backward.isDefEq.respectTransparency false in
include rawSmooth in
/-- The actual parameter of the buffered Gaussian election also reads the full
smooth packet on each selected compact sector. -/
theorem BufferedGaussianProgram.exists_grouped_nominal
    (hlarge : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : Site → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I:=IM) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : NativeCompactMarkAtlas «D».atlas n lowerₚ upperₚ)
    (H₀ : NativeHeldNormalAtlas (V:=CriticalEmbedding.E ((2*n-1)-n))
      «D» raw z b m ρ θ d ds δ C code lowerₚ upperₚ ε f T)
    (primal : T.ids → Module.Basis (Fin n) ℝ Model)
    (terms : ∀ i a (ha : a∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds
      b δ C code ε T i a ha (primal i))
    (ord : T.ids → Fin qFrame ≃ Fin bCount ⊕ (Unit ⊕ Rnormal))
    (frame : T.ids → ∀ x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x)
    (hframe : ∀ i j,ContMDiffOn IM 𝓘(ℝ,Amb) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun Rnormal ℝ j)).val)
      (nativePhysicalFrameWindow (I:=IM) f (H₀.anchor i)))
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l)) (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l))
    (solved : SignedSolvedAt «D» raw z m ρ θ d ds δ C code ε)
    (program : BufferedGaussianProgram b «D» raw z m ρ sf θ d ds ε δ C code seed g χ weight weak fields imm) :
    ∃ E : UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε (lo:=lowerₚ) (hi:=upperₚ),
    ∃ (V : Set (M×ℝ)) (B₁ : M×ℝ → Arr), IsOpen V ∧ (univ:Set M) ×ˢ Icc lowerₚ upperₚ ⊆ V ∧
      ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B₁ V ∧
      (∀ y∈V,∀ l,(∀ v,energyColumnOperator (B₁ y l) v∈Nrm y.1) ∧ ‖B₁ y l‖=1) ∧
      (∀ (y : PhysicalSlow) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
        (nativeGoodPairArrow «D» raw z m ρ sf θ d ds δ C code ε y.1 y.2 E.fourier (fun _ => 1)))) ∧
      ∃ sp : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) orderₚ radius₁ B₁,
      ∃ (Bg : M×ℝ → Arr) (O : Set ℝ), IsOpen O ∧ Icc lowerₚ upperₚ ⊆ O ∧
        EqOn Bg B₁ ((univ:Set M) ×ˢ O) ∧ ContMDiff IS 𝓘(ℝ,Arr) ∞ Bg ∧
        (∀ y l,‖Bg y l‖=1) ∧ (∀ y l v,(coreCols Bg) l y v ∈ Nrm y.1) ∧
      ∃ hΩ : ∀ a y l v,referenceNormalSprayGlobalFamily (I:=IM) f Prod.fst radius₁ radius₁
        (coreCols Bg) a y l v∈Nrm y.1,
      ∃ e : Parameter ≃L[ℝ] GBChart,
        (∀ (p : Parameter) l,originalSprayRawDecode (OldLine n) (2*n-1) (e p) l =
          materialRawDecode (n:=n) p ((sprayLabel n).symm l)) ∧
      ∃ r>0,∀ extra : Parameter → Prop,(∀ᵐ p : Parameter,extra p) →
        ∀ W : Set Parameter,IsOpen W → (0:Parameter)∈W →
        ∃ q₀∈W,∃ p∈W,extra p ∧ e p∈Metric.ball 0 r ∧
          let groupRead := fun (i : T.ids) (a : CoreMark) => nativeFrameFourierRead z f
            radius₁ radius₁ (coreCols Bg) hΩ (T.center i:M) (frame i) 0 (0,e p,a)
          (∀ i a,a∈T.K i → GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∀ mk : PaidMark n M lowerₚ upperₚ,∃ i a,a∈T.K i ∧ T.decode i a=mk ∧
            GBaccepted T i (primal i) (groupRead i a) a) ∧
          (∃ nominal : T.ids → CoreMark → Shape,
            (∀ i,ContDiffOn ℝ ∞ (nominal i) (T.K i)) ∧
            (∀ i a,a∈T.K i → Surjective (nominal i a)) ∧
            ∀ i a (ha : a∈T.K i),nominal i a =
              GBread B₁ sp p (T.decode i a) (ord i) (frame i (T.decode i a).1) (T.K_point i a ha).1) ∧
          OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code orderₚ radius₁ B₁ imm p ∧
          OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B₁ imm p ∧
          (∀ (y : PhysicalSlow) (l : Label),seedColumnEnergy (accel B₁ p y l)=1) ∧
          OriginalGaussianReads («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf)
            (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (χ:=χ)
            (weight:=weight) (weak:=weak) (fields:=fields) sp p ∧
          MaterialPairRegular z (f:=f) orderₚ radius₁ B₁ p ∧
          (∀ y∈GBunits B₁,y.val.1=p → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            OriginalGaussianNeighborhoodAt b «D» raw z m ρ sf θ d ds ε δ C code
              orderₚ radius₁ B₁ imm q₀ sign y) ∧
          (∀ y : MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
            (f:=f) (lo:=lowerₚ) (hi:=upperₚ) radius₁ B₁,y.val.1=p → y.val.2.1.snd≠0 →
            ∀ sign : ℝ,sign=1 ∨ sign= -1 → SignedGaussianDirection (b:=b) (imm:=imm)
              (radius:=radius₁) (B:=B₁) (q:=q₀) (sign:=sign) (ord:=orderₚ) y) ∧
          ∀ order : ℕ,∃ r₁ κ cap : ℝ,0<r₁ ∧ 0<κ ∧ 0<cap ∧ ∀ sign : ℝ,sign=1 ∨ sign= -1 →
            FiniteGaussianRooms b «D» raw z m ρ sf θ d ds ε δ C code g orderₚ radius₁ B₁
              imm q₀ p sign order r₁ κ cap := by
  obtain ⟨E,V,B₁,op,slab,smB,normal,cmp,sp,Bg,O,opO,band,sameB,regB,units,member,hΩ,e,decode,r,hr,pick⟩ :=
    BufferedGaussianProgram.exists_grouped_nominal_open
      (GReg:=GReg) (GLab:=GLab) (GDon:=GDon) (GCopy:=GCopy) (GS:=GS) (GF:=GF)
      (q₁:=q₁) (m₁:=m₁) (s₁:=s₁) (v₁:=v₁) (d₁:=d₁) (p₁:=p₁)
      (material:=material) (rawSmooth:=rawSmooth) hlarge sw choices K₀ O₀ dw sites
      T H₀ primal terms ord frame hframe hf imm hsf hds solved program
  refine ⟨E,V,B₁,op,slab,smB,normal,cmp,sp,Bg,O,opO,band,sameB,regB,units,member,hΩ,e,decode,r,hr,?_⟩
  exact grouped_nominal_inner_mono pick fun p ⟨nom,reg,onto,atPulse⟩ =>
    ⟨nom,fun i => (reg i).mono (T.K_subset_smoothDomain i),onto,
      fun i a ha => atPulse i a (T.K_subset_smoothDomain i ha) (T.K_pulse i a ha)⟩

#print axioms BufferedGaussianProgram.exists_grouped_nominal
#print axioms BufferedGaussianProgram.exists_grouped_nominal_open

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
