import CriticalEmbedding.Coefficients.NativeMeasuredHaarCoordinates

/-! Guard and ordinary ratio estimates used by the anchored Gaussian jets. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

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
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)

variable {«D» raw z m ρ sf θ d ds ε δ C code seed g weight weak fields B spray q}

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] Amb)) → ℝ)
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section OriginalFrozenTarget
section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsOut" => CriticalEmbedding.E qFrame

section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint

section FundedMeanColumns

open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
local notation "pencilShellAt" idx:arg =>
  nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))

section IndexedHaarPrices

variable {names j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  (book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r)

local notation "pShape" h₀:arg => nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "pJet" h₀:arg => nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart h₀) j₀
local notation "value₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pShape h₀ p.1)
local notation "jet₁" h₀:arg => (fun p : HeldChartMark Model (n/20) × Vg => pJet h₀ p.1)

/-- An open domain for differentiating the complete Gaussian at an
address. The translated support remains in the original guard down to
zero angular displacement. -/
theorem OriginalTerminalTemplates.Address.gaussian_guard_domain {side:Bool} (a:book.Address i side) :
    let T:=book.template i side a.room
    let l:=a.haarSheet (registry:=book)
    let cell:=T.cell a.center
    let src:=T.source a.center.val
    let L:=bodies i l cell.d
    let μ:=laws i l cell.d
    let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
        ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((a.mark,a.action),a.nominalJetPair book) r
    IsOpen O ∧ IsOpen cell.guard ∧ cell.smoothOnGuard ∧
      (∀ w∈O,Surjective w.2.1 ∧ cell.works j₀ met eb src μ L w) ∧
      ∀ w∈O,∀ scale∈Icc 0 r,∀ θ∈L,(w,cell.sectionPoint w+scale • θ)∈cell.guard := by
  intro T l cell src L μ O
  let live:a.room.val.core ×ˢ orthogonalOutputActions ObsOut:=⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  obtain ⟨_,_,small,_,op,regular,gate⟩:=T.paid a.center
  have opened:IsOpen O:=
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
      (continuous_fst.comp continuous_snd)).inter Metric.isOpen_ball
  have works (w) (hw:w∈O):cell.works j₀ met eb src μ L w:=by
    obtain ⟨move,pair⟩:=max_lt_iff.mp
      (show _root_.Dist.dist w ((a.mark,a.action),a.nominalJetPair book)<r from hw.2)
    obtain ⟨row,jet⟩:=max_lt_iff.mp pair
    have owns:=gate live a.selected w.1 move.le w.2.1
      (clm_norm_sub_le_of_dist_le row.le) w.2.2 (clm_norm_sub_le_of_dist_le jet.le)
    have atStress:‖a.mark.2-(a.room.val.stress (value₁ i) Prod.snd T.null a.mark:Vg)‖≤r:=by
      rw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
      simpa only [sub_self,norm_zero] using T.positive.le
    exact (owns a.mark.2 atStress (if side then 1 else -1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  refine ⟨opened,op,regular,fun w hw=>⟨hw.1,works w hw⟩,?_⟩
  intro w hw scale hs θ hθ
  have data:=works w hw
  by_cases zero:scale=0
  · simpa only [zero,zero_smul,add_zero] using data.1
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=data
    exact (fiber scale (lt_of_le_of_ne hs.1 (Ne.symm zero)) (hs.2.trans small)).1 hθ

/-- The ordinary ratio of the addressed physical pencil. The Hessian and both
kernel frames are evaluated at the same translated mark as the Gaussian. -/
def OriginalTerminalTemplates.Address.ordinaryRatio {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut)) (z:Model)
    (radius:ℝ) (t:NativeMarkSource 96 (a.haarArity (registry:=book))) : ℝ :=
  let T:=book.template i side a.room
  let cell:=T.cell a.center
  let w:=frozen_mean_jet N₁ stem z
  let pt:=(w,cell.sectionPoint w+radius • t)
  nativePhysicalRatio j₀ met eb (N₁.row z) (fderiv ℝ N₁.row z)
    ((T.source a.center.val).chart (1,cell.angle pt)) (cell.right pt) (cell.left pt) (cell.hessian pt)

def OriginalTerminalTemplates.Address.ordinaryRatioFee {side:Bool} (a:book.Address i side) : ℝ :=
  let cell:=(book.template i side a.room).cell a.center
  cell.constant * (4*(2*(cell.cutoff:ℝ)+3))

open MeasureTheory Endpoint in
/-- The same native source used by the physical Gaussian controls the excluded
integer ratios for every positive angular radius in the purchased interval. -/
theorem OriginalTerminalTemplates.Address.ordinary_ratio_failure_of_works {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))
    (z:Model)
    (works:let T:=book.template i side a.room
           let c:=T.cell a.center
           let key:=a.haarSheet (registry:=book)
           c.works j₀ met eb (T.source a.center.val) (laws i key c.d) (bodies i key c.d)
             (frozen_mean_jet N₁ stem z))
    (radius:ℝ) (positive:0<radius) (small:radius≤r)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    let T:=book.template i side a.room
    let cell:=T.cell a.center
    let key:=a.haarSheet (registry:=book)
    let K:=bodies i key cell.d
    let law:=laws i key cell.d
    let ratio:=a.ordinaryRatio book N₁ stem z radius
    0<a.ordinaryRatioFee book ∧
      (compactMaterialHaar K law) (spectralFailure (fun t:K=>ratio t.val) ε₀)≤
        ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius) := by
  intro T cell key K law ratio
  letI : law.IsAddHaarMeasure:=isHaar key cell.d
  let w:=frozen_mean_jet N₁ stem z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=works
  obtain ⟨_,_,fits,constant,_,_,_⟩:=T.paid a.center
  have cpos:0<cell.constant:=constant
  have feePos:0<a.ordinaryRatioFee book:=by
    change 0<cell.constant*(4*(2*(cell.cutoff:ℝ)+3));positivity
  have bound:=((fiber radius positive (small.trans fits)).2 K (compact key cell.d).measurableSet
    Subset.rfl (fun _=>1) 1 (Filter.Eventually.of_forall (fun _=>le_rfl))).2.2 ε₀ nonneg unit
  have estimate: law.restrict K (spectralFailure ratio ε₀)≤
      ENNReal.ofReal (cell.constant/radius)*ENNReal.ofReal (4*(2*(cell.cutoff:ℝ)+3)*ε₀):=by
    simpa only [MeasureTheory.withDensity_const,ENNReal.coe_one,one_smul,one_mul] using bound
  have prod:ENNReal.ofReal (cell.constant/radius)*ENNReal.ofReal (4*(2*(cell.cutoff:ℝ)+3)*ε₀)=
      ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius):=by
    rw [←ENNReal.ofReal_mul (div_nonneg cpos.le positive.le)]
    congr 1
    change cell.constant/radius*(4*(2*(cell.cutoff:ℝ)+3)*ε₀)=
      cell.constant*(4*(2*(cell.cutoff:ℝ)+3))*ε₀/radius
    ring
  refine ⟨feePos,?_⟩
  exact (spectral_failure_bound_of_source_law (compactMaterialHaar K law) (law.restrict K)
    Subtype.val measurable_subtype_coe (compactMaterialHaar_spec K law (compact key cell.d)).2
    ratio ε₀ _ estimate).trans_eq prod

theorem OriginalTerminalTemplates.Address.ordinary_ratio_failure {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁)
    (stem:(HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))
    (z:Model) (hz:z∈N₁.domain)
    (inside:_root_.Dist.dist (frozen_mean_jet N₁ stem z) ((a.mark,a.action),a.nominalJetPair book)<r)
    (radius:ℝ) (positive:0<radius) (small:radius≤r)
    (isHaar:∀l k,(laws i l k).IsAddHaarMeasure) (compact:∀l k,IsCompact (bodies i l k))
    (ε₀:ℝ) (nonneg:0≤ε₀) (unit:ε₀≤1) :
    let T:=book.template i side a.room
    let cell:=T.cell a.center
    let key:=a.haarSheet (registry:=book)
    let K:=bodies i key cell.d
    let law:=laws i key cell.d
    let ratio:=a.ordinaryRatio book N₁ stem z radius
    0<a.ordinaryRatioFee book ∧
      (compactMaterialHaar K law) (spectralFailure (fun t:K=>ratio t.val) ε₀)≤
        ENNReal.ofReal (a.ordinaryRatioFee book*ε₀/radius) := by
  obtain ⟨_,_,_,raw,_⟩:=a.gaussian_guard_domain book
  exact a.ordinary_ratio_failure_of_works book N₁ stem z
    (raw (frozen_mean_jet N₁ stem z) ⟨N₁.onto z hz,inside⟩).2
    radius positive small isHaar compact ε₀ nonneg unit

end IndexedHaarPrices
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
