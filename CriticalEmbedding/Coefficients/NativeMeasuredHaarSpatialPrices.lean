import CriticalEmbedding.Coefficients.NativeMeasuredHaarCoordinates

/-! Spatial column estimates used by the anchored stress tests. -/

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

/-- Norm of an iterated derivative with a fixed, shared choice of domain and range instances. -/
private abbrev spatialDerivativeNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (fn : X → Y) (x : X) : ℝ := ‖iteratedFDeriv ℝ k fn x‖

/-- The entire joint ball is licensed by the original cell at the live
address. Only surjective rows are used. The stem of a frozen column
may differ from this address inside that ball. -/
theorem OriginalTerminalTemplates.Address.spatial_column_price_at_scale {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (angularScale:ℝ) (hscale:angularScale∈Ioc 0 r) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound J v Z N₁.row R) (drow:WeightedJetBound J v Z (fderiv ℝ N₁.row) R₁)
    (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,spatialDerivativeNorm k (a.jointColumnAtScale (registry:=book) angularScale)
      (frozen_mean_host N₁ stem z)≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumnAtScale (registry:=book) angularScale (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) := by
  let live: a.room.val.core ×ˢ orthogonalOutputActions ObsOut := ⟨(a.mark,a.action),a.inCore,a.orthogonal⟩
  let T := book.template i side a.room
  let cell := T.cell a.center
  let src := T.source a.center.val
  let l := a.haarSheet (registry:=book)
  let μ := laws i l cell.d
  let L := bodies i l cell.d
  letI : μ.IsAddHaarMeasure := haar l cell.d
  let Host := (((HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) ×
    ((Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))) × (ObsOut→L[ℝ]Target)
  let O:Set Host:=(fun z:Host=>z.1.2.1) ⁻¹' {C | Surjective C} ∩
    Prod.fst ⁻¹' Metric.ball ((a.mark,a.action),a.nominalJetPair book) r
  have op:IsOpen O :=
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).inter
      (Metric.isOpen_ball.preimage continuous_fst)
  obtain ⟨_,_,scale,_,og,rg,gate⟩ := T.paid a.center
  have works (z:Host) (hz:z∈O) : cell.works j₀ met eb src μ L z.1 := by
    have hraw : _root_.Dist.dist z.1 ((a.mark,a.action),a.nominalJetPair book)<r := hz.2
    obtain ⟨move,rowJet⟩ := max_lt_iff.mp hraw
    obtain ⟨rowClose,jetClose⟩ := max_lt_iff.mp rowJet
    let owns := gate live a.selected z.1.1 move.le z.1.2.1
      (clm_norm_sub_le_of_dist_le rowClose.le) z.1.2.2
      (clm_norm_sub_le_of_dist_le jetClose.le)
    have stressNear : ‖a.mark.2-(a.room.val.stress ((pShape i) ∘ (Prod.fst : HeldChartMark Model (n/20) × Vg → HeldChartMark Model (n/20))) Prod.snd T.null a.mark:Vg)‖≤r := by
      erw [a.room.val.stress_eq _ _ T.null a.mark a.inCore]
      simpa only [sub_self,norm_zero] using T.positive.le
    exact (owns a.mark.2 stressNear (if side then 1 else -1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  exact jointPhysicalHaarColumn_from_spatial_jet j₀ met eb src cell positive angularScale hscale.1 (hscale.2.trans scale)
    L (compact l cell.d) μ O op og rg (fun _ h=>h.1) works N₁ stem inside
    (fun z hz=>⟨N₁.onto z (inside hz),within z hz⟩) v J R R₁ S price hp row drow frame column

theorem OriginalTerminalTemplates.Address.spatial_column_price_of_jet {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound J v Z N₁.row R) (drow:WeightedJetBound J v Z (fderiv ℝ N₁.row) R₁)
    (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,spatialDerivativeNorm k (a.jointColumn (registry:=book))
      (frozen_mean_host N₁ stem z)≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumn (registry:=book) (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) :=
  a.spatial_column_price_at_scale book N₁ r ⟨(book.template i side a.room).positive,le_rfl⟩
    positive haar compact stem inside within v J R R₁ S price hp row drow frame column

theorem OriginalTerminalTemplates.Address.spatial_column_price {side:Bool} (a:book.Address i side)
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    (N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁) (positive:∀ u:Vg,u≠0→0<met u u)
    (haar:∀ l k,(laws i l k).IsAddHaarMeasure) (compact:∀ l k,IsCompact (bodies i l k))
    (stem:(HeldChartMark Model (n/20) × Vg) × (ObsOut→L[ℝ]ObsOut)) {Z:Set Model}
    (inside:Z⊆N₁.domain) (within:∀ z∈Z,_root_.Dist.dist (stem,(N₁.row z,fderiv ℝ N₁.row z))
      ((a.mark,a.action),a.nominalJetPair book)<r)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R S price:ℝ) (hp:0≤price)
    (row:WeightedJetBound (J+1) v Z N₁.row R) (frame:WeightedJetBound J v Z N₁.frame S)
    (column:∀ z∈Z,∀ k≤J,spatialDerivativeNorm k (a.jointColumn (registry:=book))
      (frozen_mean_host N₁ stem z)≤price) :
    WeightedJetBound J v Z (fun z=>a.jointColumn (registry:=book) (frozen_mean_host N₁ stem z))
      ((J.factorial:ℝ)*price*(1+((J:ℝ)+1)*max (max ‖stem‖ (max R (R/(v:ℝ)))) S)^J) := by
  have first:WeightedJetBound J v Z N₁.row R :=
    ⟨row.1,fun k hk=>row.2 k (hk.trans (Nat.le_succ _))⟩
  exact a.spatial_column_price_of_jet book N₁ positive haar compact stem inside within v J
    R (R/(v:ℝ)) S price hp first (weighted_jet_fderiv N₁.row Z v J row) frame column

end IndexedHaarPrices
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
