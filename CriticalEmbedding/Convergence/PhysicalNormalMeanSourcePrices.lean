import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalTerminalFrameStrength
import GlobalEmbedding.Paper.SymmetricSquareLinearMap

/-! Local prices for the same physical grid, signed mean and already
placed global normal positions. A chart for a localized mean can
originally have a larger compact support than its physical cutoff.
The actual field has the smaller support, and only the occupied cells
are charged. -/

noncomputable section
open Set Filter Function MeasureTheory Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper GlobalEmbedding.Continuation
open scoped ContDiff Topology BigOperators NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing NewBatch09 Installation.NativeAccelerationJets CriticalEmbedding.Phase1

/-- Choose the finite atlas from preferred charts and retain the points
which index those charts, along with the partition and cutoff buffers. -/
theorem Smoothing.exists_bufferedScalarAtlas_with_parents {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (anchor : I → M),
      ∀ i, A.chart i = chartAt (E n) (anchor i) := by
  classical
  let U (x : M) := (chartAt (E n) x).source
  have cover : univ ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.mpr ⟨x,mem_chart_source (E n) x⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (chartAt (E n) x).open_source) cover
  let e (i : I) := chartAt (E n) i.val
  have finiteCover : univ ⊆ ⋃ i : I, (e i).source := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hi,hx'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩
  obtain ⟨part,cutoff,radius,subordinate,positive,buffers⟩ :=
    exists_finite_chart_buffers e (fun i ↦ (e i).source) (fun i ↦ (e i).open_source) finiteCover
      (fun _ ↦ Subset.rfl)
  let A : BufferedScalarAtlas I n M :=
    ⟨e,fun i ↦ chart_mem_maximalAtlas (I := 𝓘(ℝ,E n)) i.val,part,subordinate,cutoff,
      fun i ↦ (buffers i).1,fun i ↦ (buffers i).2.1,fun i ↦ (buffers i).2.2.1,
      radius,positive,fun i ↦ (buffers i).2.2.2.2⟩
  exact ⟨I,A,fun i ↦ i.val,fun _ ↦ rfl⟩

variable {n k : ℕ} {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private local instance meanPricesFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance pnmspChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance pnmspChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

/-- On the attained mixed site the reference used by the terminal row
solver and the reference in each mean chart use the same smoothed position. -/
theorem physicalMixedSite_sourceComparison [DecidableEq κ] (A : BufferedScalarAtlas «ι» n M)
    (windows : MixedPriceGeometry A) (c : «ι» → X) (s : Pos) (hs : (s:ℝ) ≤ 1)
    (block : TransferBlock) (g : Reference.Draft.Metric n M) (F : M → Y)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1)
    (r : ℕ) (fine : ℝ) (hFine : 0 ≤ fine) (smallFine : 2*fine ≤ blockExponent r/4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ) :
    let L := physicalMixedSite A windows c s hs block g F smooth μ positive unit r fine hFine smallFine p phase wave
    L.reference = physicalSourceComparison A s block g F μ p ∧
      ∀ i, L.G ∘ ((L.chart i).symm : X → M) =
        nativeReferenceMap A c s (physicalSourceComparison A s block g F μ p) i := by
  intro L
  let b := p.width*p.amplitude^block.ε
  let σ := (s:ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have pair := smoothedCorrectionPair_eq_physical A c s block.grade hb p.position «D»
  have same : L.reference = physicalSourceComparison A s block g F μ p :=
    congrArg (fun W : M → Y ↦ installedPosition F W σ) (congrArg Prod.fst pair)
  refine ⟨same, fun i ↦ ?_⟩
  change nativeReferenceMap A c s L.reference i = _
  exact congrArg (fun H : M → Y ↦ nativeReferenceMap A c s H i) same

section TerminalMeanScale
open Installation.FirstJetClass Installation.PolarGap Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.DonorGramJets (nativeScale)
open GlobalEmbedding.NormalPolar
variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy] {d₀ q : ℕ}
local notation "Win" => Window Reg Label Donor Copy n d₀ (criticalDim n)
local notation "Model" => X →L[ℝ] X →L[ℝ] E q
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- One terminal purchase supplies both the flexible width and the width
used by the normal mean, with the same transported frame and synthesis floor. -/
theorem exists_terminal_sourceRowGeometry_at_mean_scale (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N : ℕ) (L a R Hf F₀ E₀ Smodel Emax : ℝ) (ha : 0 < a) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ T ab.1 ab.2)) = ⊤) :
    ∃ α radius R₀ framePrice Czero : ℝ, 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ Czero ∧
    ∀ (w : Win) (f : OldFrame n (criticalDim n) q) (J : ℕ), 1 ≤ J → N ≤ J →
      IsOpen w.domain → w.observations ⊆ w.domain → ∀ hs : (w.scale : ℝ) ≤ 1,
      ∀ hμ : 0 < w.μ, w.μ ≤ 1 → ∀ (K₀ KC : ℝ),
      let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i → ∀ oldChart : X → Y,
      EqOn w.old (nativePosition oldChart w.center w.scale) Ω →
      ∀ (F : M → Y), ContMDiff IM IY ∞ F →
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ContDiffOn ℝ ∞ (terminalCarrierFrame w f) Ω → ContDiffOn ℝ ∞ (terminalHeldStrength f w.C) Ω →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w f) F₀ →
      JetBudget J nativeScale w.domain w.observations (terminalHeldStrength f w.C) E₀ →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → (∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale)) x‖ ≤ Hf) →
      let Fbar := physicalSourceComparison A w.scale (blocks r) g F w.μ p
      let G := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      let atScale := fun (ell Δ : ℝ) ↦
        PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N
          (a^2) (max L 1) R₀ (physicalShapeRieszPrice j/(α/4)) framePrice E₀ ∧
        (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow w.μ G
          (physicalShapeColumns frame (terminalHeldStrength f w.C) t) x‖ ≤ Czero) ∧
        (∀ x ∈ Ω, ∀ z : E q, (α/4)*‖z‖ ≤
          ‖normalRowSynthesis w.μ G (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖)
      (∀ (ell : Pos) (Δ : ℝ), (ell:ℝ) ≤ b → (ell:ℝ) ≤ Δ → atScale ell Δ) ∧
      (PhysicalIterationStandard A c w.scale hs blocks g F ((w.scale:ℝ)*w.μ) r p →
        (blocks r).ε = blockExponent r/2048 → ∀ _P : PhysicalFeedbackParameters n r,
        let v := Real.sqrt (p.amplitude^(blockExponent r))
        v ≤ b ∧ v ≤ 1 ∧ atScale v v) := by
  obtain ⟨α,radius,R₀,framePrice,Czero,hα,hr,hr1,hR,hFp,hC,buy⟩ :=
    exists_terminal_sourceRowGeometry_with_values (Reg := Reg) (Label := Label) (Donor := Donor)
      (Copy := Copy) (d₀ := d₀) A g m N L a R Hf F₀ E₀ Smodel Emax ha hF₀ hE₀ models compact span
  refine ⟨α,radius,R₀,framePrice,Czero,hα,hr,hr1,hR,hFp,hC,?_⟩
  intro w f J hJ order domain obs hs hμ hμ1 K₀ KC fee small budget residual model reader contains
    i c center Ω Z hopen sampled inside observed oldChart old F hF installed relative lowRef frameReg strengthReg
    frameTab strengthTab blocks r p ρ hm source low b hbuf hess Fbar G frame S _ _ _ j atScale
  have available (ell : Pos) (Δ : ℝ) (eb : (ell:ℝ) ≤ b) (ed : (ell:ℝ) ≤ Δ) : atScale ell Δ :=
    buy w f J hJ order domain obs hs hμ hμ1 K₀ KC small budget residual model reader
      (fun y _ ↦ terminalCarrierReader_absorbs w f hμ y) contains i c center Ω Z hopen sampled inside observed
      oldChart old F hF installed relative lowRef frameReg strengthReg frameTab strengthTab
      blocks r p ρ hm source low hbuf ell Δ eb ed hess j
  refine ⟨available,?_⟩
  intro std exp P v
  have windows := std.feedback_windows exp P (C := 1) (Δ := p.amplitude^P.detLoss) (x := blockExponent r)
    zero_lt_one (by rw [one_mul]) (Or.inl rfl)
  let scale : Pos := ⟨v,Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
  exact ⟨windows.2.2.1,windows.2.2.1.trans windows.2.2.2.1,available scale v windows.2.2.1 le_rfl⟩
/-- At the attained mixed site the same terminal purchase bounds the transported
rows, their values and synthesis at the width used for the normal mean. -/
theorem exists_physicalMixedSite_terminal_sourceRowGeometry [DecidableEq κ]
    (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N : ℕ) (L a R Hf F₀ E₀ Smodel Emax : ℝ) (ha : 0 < a) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ T ab.1 ab.2)) = ⊤) :
    ∃ α radius R₀ framePrice Czero : ℝ, 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ Czero ∧
    ∀ (w : Win) (f : OldFrame n (criticalDim n) q) (J : ℕ), 1 ≤ J → N ≤ J →
      IsOpen w.domain → w.observations ⊆ w.domain → ∀ hs : (w.scale : ℝ) ≤ 1,
      ∀ (hμ : 0 < w.μ) (hμ1 : w.μ ≤ 1), ∀ (K₀ KC : ℝ),
      let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i → ∀ oldChart : X → Y,
      EqOn w.old (nativePosition oldChart w.center w.scale) Ω →
      ∀ (F : M → Y) (hF : ContMDiff IM IY ∞ F),
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ContDiffOn ℝ ∞ (terminalCarrierFrame w f) Ω → ContDiffOn ℝ ∞ (terminalHeldStrength f w.C) Ω →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w f) F₀ →
      JetBudget J nativeScale w.domain w.observations (terminalHeldStrength f w.C) E₀ →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → (∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale)) x‖ ≤ Hf) →
      PhysicalIterationStandard A c w.scale hs blocks g F ((w.scale:ℝ)*w.μ) r p →
      (blocks r).ε = blockExponent r/2048 → PhysicalFeedbackParameters n r →
      ∀ (windows : MixedPriceGeometry A) (fine : ℝ) (hFine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
      let site := physicalMixedSite A windows c w.scale hs (blocks r) g F hF w.μ hμ hμ1
        r fine hFine smallFine p phase wave
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      let v := Real.sqrt (site.amplitude^(blockExponent r))
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      v ≤ b ∧ v ≤ 1 ∧
        PhysicalSourceRowGeometry j site.slope G frame (terminalHeldStrength f w.C) Ω Z v v N
          (a^2) (max L 1) R₀ (physicalShapeRieszPrice j/(α/4)) framePrice E₀ ∧
        (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow site.slope G
          (physicalShapeColumns frame (terminalHeldStrength f w.C) t) x‖ ≤ Czero) ∧
        (∀ x ∈ Ω, ∀ z : E q, (α/4)*‖z‖ ≤
          ‖normalRowSynthesis site.slope G (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖) := by
  obtain ⟨α,radius,R₀,framePrice,Czero,hα,hr,hr1,hR,hFp,hC,buy⟩ :=
    exists_terminal_sourceRowGeometry_at_mean_scale (Reg := Reg) (Label := Label) (Donor := Donor)
      (Copy := Copy) (d₀ := d₀) A g m N L a R Hf F₀ E₀ Smodel Emax ha hF₀ hE₀ models compact span
  refine ⟨α,radius,R₀,framePrice,Czero,hα,hr,hr1,hR,hFp,hC,?_⟩
  intro w f J hJ order domain obs hs hμ hμ1 K₀ KC fee small budget residual model reader contains
    i c center Ω Z hopen sampled inside observed oldChart old F hF installed relative lowRef frameReg strengthReg
    frameTab strengthTab blocks r p ρ hm source low b hbuf hess std exp P windows fine hFine smallFine
    phase wave site G frame v S _ _ _ j
  have native := (buy w f J hJ order domain obs hs hμ hμ1 K₀ KC small budget residual model reader contains
    i c center Ω Z hopen sampled inside observed oldChart old F hF installed relative lowRef frameReg strengthReg
    frameTab strengthTab blocks r p ρ hm source low hbuf hess j).2 std exp P
  have same : G = nativeReferenceMap A c w.scale (physicalSourceComparison A w.scale (blocks r) g F w.μ p) i :=
    (physicalMixedSite_sourceComparison A windows c w.scale hs (blocks r) g F hF w.μ hμ hμ1
      r fine hFine smallFine p phase wave).2 i
  refine ⟨native.1,native.2.1,?_⟩
  have slope_read : site.slope = w.μ := rfl
  have amp_read : site.amplitude = p.amplitude := rfl
  simpa only [frame, same, v, slope_read, amp_read] using native.2.2
/-- At the attained mean scale the original terminal history pays the installed
Hessian and the separate frame and strength prices for this cell. -/
theorem exists_physicalMixedSite_terminal_sourceRowGeometry_of_history [DecidableEq κ]
    (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N J : ℕ) (hJ : 1 ≤ J) (order : N ≤ J) (hist : ShapePrices)
    (basisCost cutoffCost : Fin q → ℝ≥0) (L a R Smodel Emax : ℝ) (ha : 0 < a)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun uv : X × X ↦ T uv.1 uv.2)) = ⊤) :
    ∃ η α radius R₀ framePrice strengthPrice Czero : ℝ, 0 < η ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ strengthPrice ∧ 0 ≤ Czero ∧
      ∀ (K U : Set X) (initial : MainPacket.Event Label d₀ → ℝ) (w : Win)
        (f : OldFrame n (criticalDim n) q) (history : ShapeInputs J K U initial hist w f), w.μ ≤ η →
      TerminalOldOperatorMaterials J w.domain w.observations f basisCost cutoffCost →
      ∀ K₀ KC : ℝ, let fee := K₀/w.C^2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax → JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i →
      ∀ (F : M → Y) (hF : ContMDiff IM IY ∞ F),
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate history.physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius →
      PhysicalIterationStandard A c w.scale history.valid.scale_le blocks g F ((w.scale:ℝ)*w.μ) r p →
      (blocks r).ε = blockExponent r/2048 → PhysicalFeedbackParameters n r →
      ∀ (windows : MixedPriceGeometry A) (fine : ℝ) (hFine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
      let site := physicalMixedSite A windows c w.scale history.valid.scale_le (blocks r) g F hF
        w.μ history.valid.μ_pos history.valid.μ_le r fine hFine smallFine p phase wave
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      let v := Real.sqrt (site.amplitude^(blockExponent r))
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      v ≤ b ∧ v ≤ 1 ∧
        PhysicalSourceRowGeometry j site.slope G frame (terminalHeldStrength f w.C) Ω Z v v N
          (a^2) (max L 1) R₀ (physicalShapeRieszPrice j/(α/4)) framePrice strengthPrice ∧
        (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow site.slope G
          (physicalShapeColumns frame (terminalHeldStrength f w.C) t) x‖ ≤ Czero) ∧
        (∀ x ∈ Ω, ∀ z : E q, (α/4)*‖z‖ ≤
          ‖normalRowSynthesis site.slope G (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖) := by
  obtain ⟨η,α,radius,R₀,F₀,E₀,Czero,hη,hα,hr,hr₁,hR₀,hF₀,hE₀,hCzero,buy⟩ :=
    exists_terminal_material_sourceRowGeometry_of_history (Reg := Reg) (Id := Label)
      (Donor := Donor) (Copy := Copy) (d := d₀) A g m N J hJ order hist basisCost cutoffCost
      L a R Smodel Emax ha models compact span
  refine ⟨η,α,radius,R₀,F₀,E₀,Czero,hη,hα,hr,hr₁,hR₀,hF₀,hE₀,hCzero,?_⟩
  intro K U initial w f history small material K₀ KC fee half bound residual model belongs
    i c center Ω Z openΩ sample inside body F hF installed relative lowRef blocks r p ρ
    hm source low b hbuf std exp P windows fine hFine smallFine phase wave site G frame v S _ _ _ j
  have widths := std.feedback_windows exp P (C := 1) (Δ := p.amplitude^P.detLoss) (x := blockExponent r)
    zero_lt_one (by rw [one_mul]) (Or.inl rfl)
  let width : Pos := ⟨v, Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
  have native := buy K U initial w f history small material K₀ KC half bound residual model belongs
    i c center Ω Z openΩ sample inside body F hF installed relative lowRef blocks r p ρ
    hm source low hbuf width v widths.2.2.1 le_rfl j
  have same : G = nativeReferenceMap A c w.scale (physicalSourceComparison A w.scale (blocks r) g F w.μ p) i :=
    (physicalMixedSite_sourceComparison A windows c w.scale history.valid.scale_le (blocks r) g F hF
      w.μ history.valid.μ_pos history.valid.μ_le r fine hFine smallFine p phase wave).2 i
  refine ⟨widths.2.2.1, widths.2.2.1.trans widths.2.2.2.1, ?_⟩
  have slope_read : site.slope = w.μ := rfl
  have amp_read : site.amplitude = p.amplitude := rfl
  simpa only [frame, same, width, v, slope_read, amp_read] using native
end TerminalMeanScale

section LastWaveMeanScale
open Installation.FiniteStageMetricBudget Installation.TerminalMetricBudget TerminalMetricBudget.InstalledPacket
open Installation.TerminalShapeBudget GlobalEmbedding.NormalPolar
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {«W» : E n → Type*} [∀ x : E n, NormedAddCommGroup («W» x)]
  [∀ x : E n, InnerProductSpace ℝ («W» x)] [∀ x : E n, CompleteSpace («W» x)]
variable {I Labels : Type*} [Fintype I] [Fintype Labels] {q d : ℕ}
variable (T₁ : Labels → TerminalFourierData Reg Res Mode (E n) «W»)
  (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site (E n))
  (mat : ∀ l, FourPartEntryMaterial (W := «W») (T₁ l) (base l))
local notation "Scale" => {u : ℝ // 0 < u}
local notation "Debit" => CriticalEmbedding.Phase1.CovariantTwoTensorField n M
local notation "Mt" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "Q" => E q

private theorem lastWave_mixedSite_widths {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X}
    {s : Scale} {hs : (s:ℝ) ≤ 1} {B : ℕ → TransferBlock} {g : Mt} {F : M → Y} {σ : ℝ} {r : ℕ} {p : State}
    (std : PhysicalIterationStandard A c s hs B g F σ r p) (atScale : ℝ → ℝ → Prop)
    (available : ∀ (ell : Scale) (Δ : ℝ), (ell:ℝ) ≤ p.width*p.amplitude^(B r).ε → (ell:ℝ) ≤ Δ → atScale ell Δ) :
    (∀ (ell : Scale) (Δ : ℝ), (ell:ℝ) ≤ p.width*p.amplitude^(B r).ε → (ell:ℝ) ≤ Δ → atScale ell Δ) ∧
      ((B r).ε = blockExponent r/2048 → ∀ _P : PhysicalFeedbackParameters n r,
        let v := Real.sqrt (p.amplitude^(blockExponent r))
        v ≤ p.width*p.amplitude^(B r).ε ∧ v ≤ 1 ∧ atScale v v) := by
  refine ⟨available,?_⟩
  intro exp feedback v
  have widths := std.feedback_windows exp feedback (C := 1) (Δ := p.amplitude^feedback.detLoss)
    (x := blockExponent r) zero_lt_one (by rw [one_mul]) (Or.inl rfl)
  let meanScale : Scale := ⟨v,Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
  exact ⟨widths.2.2.1,widths.2.2.1.trans widths.2.2.2.1,available meanScale v widths.2.2.1 le_rfl⟩

/-- The attained mixed site reads the last wave in the receiving chart, with
its translated frame and held strength. One material purchase pays every
eligible scale and, under the feedback window, the normal mean scale. -/
theorem exists_uniformLastWave_mixedSite_sourceRowGeometry_with_values [DecidableEq κ]
    (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (U : LastWaveMaterialMenu I n (criticalDim n) q) (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels) :
    ∃ μCap radius R₀ F₀ E₀ Czero : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Czero ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      ∀ entrance : QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs,
      shapeTol ≤ U.conorm/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      AppliedLastMaterialGerms U w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      ∀ (windows : MixedPriceGeometry A) (fine : ℝ) (hFine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
      let slopeEq : w.window.μ = a*rFinal := w.geometry.amplitude
      let pos : 0 < a*rFinal := slopeEq ▸ w.shape.valid.μ_pos
      let unit : a*rFinal ≤ 1 := slopeEq ▸ w.shape.valid.μ_le
      let site := physicalMixedSite A windows c s hs (B r) g (F (m+1)) entrance.reference_regular.2
        (a*rFinal) pos unit r fine hFine smallFine p phase wave
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      let atScale := fun (ell Δ : ℝ) ↦ PhysicalShapeRowSource site.slope (U.conorm/4) G frame strength Ω ∧
        PhysicalSourceRowGeometry j site.slope G frame strength Ω Z ell Δ N (γ^2) (max L 1)
          R₀ (physicalShapeRieszPrice j/(U.conorm/4)) F₀ E₀ ∧
        (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow site.slope G
          (physicalShapeColumns frame strength t) x‖ ≤ Czero) ∧
        (∀ x ∈ Ω, ∀ v : Q, (U.conorm/4)*‖v‖ ≤
          ‖normalRowSynthesis site.slope G (physicalShapeColumns frame strength) x v‖)
      (∀ (ell : Scale) (Δ : ℝ), (ell:ℝ) ≤ b → (ell:ℝ) ≤ Δ → atScale ell Δ) ∧
        ((B r).ε = blockExponent r/2048 → ∀ _P : PhysicalFeedbackParameters n r,
          let v := Real.sqrt (site.amplitude^(blockExponent r))
          v ≤ b ∧ v ≤ 1 ∧ atScale v v) := by
  obtain ⟨μCap,radius,R₀,F₀,E₀,Czero,hμ,hr,hr₁,hR,hF,hE,hC,buy⟩ :=
    exists_uniformLastWave_sourceRowGeometry_with_values (W := «W») (Donor := Donor) (Copy := Copy) (d := d)
      T₁ base mat A g U J N grade m hN hNJ L γ hγ history sh bg rFinal l
  refine ⟨μCap,radius,R₀,F₀,E₀,Czero,hμ,hr,hr₁,hR,hF,hE,hC,?_⟩
  intro B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
    run entrance half small orders h₀
  obtain ⟨cap,zero,positive,applyRoom⟩ :=
    buy B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
      run entrance half small
  refine ⟨cap,zero,positive,?_⟩
  intro i z w material τ elected
  obtain ⟨error,width,ratio,slope,scale,next⟩ := applyRoom i z w material τ elected
  refine ⟨error,width,ratio,slope,scale,?_⟩
  intro r p hm nOrder capAt std low b buffer Ω Z op sub observed shift inside windows fine hFine smallFine
    phase wave slopeEq pos unit site G oldFrame strength frame S _ _ _ j atScale
  have same : G = nativeReferenceMap A c s (physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p) i :=
    (physicalMixedSite_sourceComparison A windows c s hs (B r) g (F (m+1)) entrance.reference_regular.2
      (a*rFinal) pos unit r fine hFine smallFine p phase wave).2 i
  apply lastWave_mixedSite_widths (p := p) std atScale
  intro ell Δ eb ed
  have native := next r p hm nOrder capAt std low buffer ell Δ eb ed Ω Z op sub observed inside j
  have slope_read : site.slope = a*rFinal := rfl
  simpa only [atScale,frame,same,slope_read,oldFrame,strength,shift] using native

/-- Read the actual last wave on its translated mixed-site chart. The old model
sheets and the compact spanning set of full-model values pay the component
bounds and the common row floor at every eligible width. -/
theorem exists_uniformLastWave_mixedSite_sourceRowGeometry_of_old_model_sheets [DecidableEq κ]
    (A : BufferedScalarAtlas «ι» n M) (g : Mt)
    (U : LastWaveOldMaterialSheets I n (criticalDim n) q)
    (models : Set (X →L[ℝ] X →L[ℝ] E q)) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun ab : X × X ↦ H ab.1 ab.2)) = ⊤)
    (J N grade m : ℕ) (hN : 1 ≤ N) (hNJ : N ≤ J)
    (L γ : ℝ) (hγ : 0 < γ) (history : Labels → HistoryPrices) (sh : Labels → ShapePrices)
    (bg : Labels → TerminalBackground Ord X) (rFinal : ℝ) (l : Labels) :
    ∃ α > (0:ℝ), ∃ μCap radius R₀ F₀ E₀ Czero : ℝ, 0 < μCap ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ F₀ ∧ 0 ≤ E₀ ∧ 0 ≤ Czero ∧
    ∀ (B : ℕ → TransferBlock) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hi : ∀ r, 0 < initial r)
      (returns : ℕ → ℕ) (aux : Mt) (R : Y →L[ℝ] E d) (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ)
      (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Scale) (hs : (s : ℝ) ≤ 1)
      (F P : ℕ → M → Y) («D» : ℕ → Debit) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W := «W») (T := T₁) (base := base) (S := mat) (Donor := Donor) (Copy := Copy)
        A B initial ρ hρ hi g aux R cb db J q m C δ shapeTol gainPrice gainTol history sh bg rFinal a err oldWidth fee
        c s hs F P «D» sl →
      ∀ entrance : QuarticSourceEntrance A B initial ρ hρ hi returns g (F (m+1)) (a*rFinal) L γ c s hs,
      shapeTol ≤ α/2 → a*rFinal ≤ μCap →
      let orders := fun r ↦ quarticFeedbackOrder (B (r+1)).grade (returns r)
      let h₀ := physicalInitialAmplitude A B initial ρ hρ
      ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ (i : «ι») (z : X) (w : AppliedLastWaveform (W := «W») (Donor := Donor) (Copy := Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m C a (fee l) err oldWidth F «D» sl (A.chart i) (c i) z s),
      AppliedLastOldMaterialGerms U models w → ∀ τ : ℝ, (s : ℝ) = τ*oldWidth →
      w.window.eOld ≤ min err δ ∧ (w.shape.previousWidth : ℝ) = oldWidth ∧ w.window.t = τ ∧
      sl m = a*rFinal ∧ w.window.scale = s ∧
      ∀ (r : ℕ) (p : State), (B r).grade = grade → N = orders r → p.amplitude ≤ cap r →
      PhysicalIterationStandard A c s hs B g (F (m+1)) ((s : ℝ)*(a*rFinal)) r p → ‖p.low A c s‖ ≤ min ρ radius →
      let b := p.width*p.amplitude^(B r).ε
      2*b ≤ A.radius → ∀ Ω Z : Set X, IsOpen Ω → Z ⊆ Ω → Ω ⊆ A.observationSet c s i →
      let shift := fun x ↦ lastWaveOffset w.window.center (c i) s+x
      MapsTo shift Ω w.window.observations →
      ∀ (windows : MixedPriceGeometry A) (fine : ℝ) (hFine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (phase : «ι» → κ → X → ℝ) (wave : «ι» → κ → ℝ),
      let slopeEq : w.window.μ = a*rFinal := w.geometry.amplitude
      let pos : 0 < a*rFinal := slopeEq ▸ w.shape.valid.μ_pos
      let unit : a*rFinal ≤ 1 := slopeEq ▸ w.shape.valid.μ_le
      let site := physicalMixedSite A windows c s hs (B r) g (F (m+1)) entrance.reference_regular.2
        (a*rFinal) pos unit r fine hFine smallFine p phase wave
      let G := site.G ∘ ((site.chart i).symm : X → M)
      let oldFrame := terminalCarrierFrame w.window w.frame ∘ shift
      let strength := terminalHeldStrength w.frame w.window.C ∘ shift
      let frame := carrierTransportedFrame (nativeReferenceMap A c s (F (m+1)) i) G oldFrame
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      let atScale := fun (ell Δ : ℝ) ↦ PhysicalShapeRowSource site.slope (α/4) G frame strength Ω ∧
        PhysicalSourceRowGeometry j site.slope G frame strength Ω Z ell Δ N (γ^2) (max L 1)
          R₀ (physicalShapeRieszPrice j/(α/4)) F₀ E₀ ∧
        (∀ t : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow site.slope G
          (physicalShapeColumns frame strength t) x‖ ≤ Czero) ∧
        (∀ x ∈ Ω, ∀ v : Q, (α/4)*‖v‖ ≤
          ‖normalRowSynthesis site.slope G (physicalShapeColumns frame strength) x v‖)
      (∀ (ell : Scale) (Δ : ℝ), (ell:ℝ) ≤ b → (ell:ℝ) ≤ Δ → atScale ell Δ) ∧
        ((B r).ε = blockExponent r/2048 → ∀ _P : PhysicalFeedbackParameters n r,
          let v := Real.sqrt (site.amplitude^(blockExponent r))
          v ≤ b ∧ v ≤ 1 ∧ atScale v v) := by
  obtain ⟨α,hα,μCap,radius,R₀,F₀,E₀,Czero,hμ,hr,hr₁,hR,hF,hE,hC,buy⟩ :=
    exists_uniformLastWave_sourceRowGeometry_of_old_model_sheets (W := «W») (Donor := Donor) (Copy := Copy) (d := d)
      T₁ base mat A g U models compact span J N grade m hN hNJ L γ hγ history sh bg rFinal l
  refine ⟨α,hα,μCap,radius,R₀,F₀,E₀,Czero,hμ,hr,hr₁,hR,hF,hE,hC,?_⟩
  intro B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
    run entrance half small orders h₀
  obtain ⟨cap,zero,positive,applyRoom⟩ :=
    buy B initial ρ hρ hi returns aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F P «D» sl
      run entrance half small
  refine ⟨cap,zero,positive,?_⟩
  intro i z w material τ elected
  obtain ⟨error,width,ratio,slope,scale,next⟩ := applyRoom i z w material τ elected
  refine ⟨error,width,ratio,slope,scale,?_⟩
  intro r p hm nOrder capAt std low b buffer Ω Z op sub observed shift inside windows fine hFine smallFine
    phase wave slopeEq pos unit site G oldFrame strength frame S _ _ _ j atScale
  have same : G = nativeReferenceMap A c s (physicalSourceComparison A s (B r) g (F (m+1)) (a*rFinal) p) i :=
    (physicalMixedSite_sourceComparison A windows c s hs (B r) g (F (m+1)) entrance.reference_regular.2
      (a*rFinal) pos unit r fine hFine smallFine p phase wave).2 i
  apply lastWave_mixedSite_widths (p := p) std atScale
  intro ell Δ eb ed
  have native := next r p hm nOrder capAt std low buffer ell Δ eb ed Ω Z op sub observed inside j
  have slope_read : site.slope = a*rFinal := rfl
  simpa only [atScale,frame,same,slope_read,oldFrame,strength,shift] using native

#print axioms exists_uniformLastWave_mixedSite_sourceRowGeometry_of_old_model_sheets

end LastWaveMeanScale

section TerminalRowPurchase
open Metric Correction.IntegerCarriers
variable {q : ℕ} {J S F : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Choose the common grid using the same three early books as the coarse
terminal carriers. The feedback exponents and mesh use their respective
inverse and kernel entries before the reached state's cap is tested. -/
theorem PhysicalIterationStandard.exists_common_material_grid_of_terminal_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (row : Fin 3 → ℝ≥0) (cost : NativeGridSeedCosts) (r m : ℕ)
    (L : MixedPhysicalSite κ «ι» n M) {blocks : ℕ → TransferBlock}
    {g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
    {Fstar : M → Y} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}
    (standard : PhysicalIterationStandard L.atlas L.center L.scale L.smallScale blocks g Fstar σ r p)
    (same : L.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048) :
    let books := fun i ↦ terminalMaterialRowBooks (inverse i) (kernel i) (row i)
    let rates := fun i ↦ (books i).1
    let kernels := fun i ↦ (books i).2
    let windows := (⟨L.window,L.closed,L.inside⟩ : MixedPriceGeometry L.atlas)
    let feedback := pricedGridParameters (κ := κ) (q := q) j β u L.atlas windows r m
      (fun i ↦ MaterialGridKernelCosts.rates u (rates i)) cost
    let fraction := commonMaterialMeshFraction j β u rates kernels cost L.atlas
    L.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u rates kernels cost L.atlas windows r m →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing L.amplitude p.width (blocks r).ε feedback.detLoss fraction ∧
      (b:ℝ) ≤ 1 ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*feedback.β → Real.sqrt (L.amplitude^y) ≤ b) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ c z, z ∈ tsupport (L.atlas.part c) →
        gridCardinalStencil (nativeChart (L.chart c) (o c) b z) ⊆ box,
        ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L o b box j β u (rates i) (kernels i)
          (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) i)
          (L.amplitude^feedback.detLoss) (cost.det i) stencil := by
  intro books rates kernels windows feedback fraction cap
  exact standard.exists_common_material_grid j β u rates kernels cost L m same exp cap

/-- Recover both native radii and the cutoff scale from the spacing identity
returned by the finite law, for the same reached state and mesh. -/
theorem PhysicalIterationStandard.common_material_mesh_bounds
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) (L : MixedPhysicalSite κ «ι» n M) (m : ℕ)
    {blocks : ℕ → TransferBlock} {r : ℕ}
    {g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
    {Fstar : M → Y} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}
    (std : PhysicalIterationStandard L.atlas L.center L.scale L.smallScale blocks g Fstar σ r p)
    (same : L.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048) :
    let windows := (⟨L.window,L.closed,L.inside⟩ : MixedPriceGeometry L.atlas)
    let P := pricedGridParameters (κ := κ) (q := q) j β u L.atlas windows r m
      (fun i ↦ MaterialGridKernelCosts.rates u (inverse i)) cost
    let fraction := commonMaterialMeshFraction j β u inverse kernel cost L.atlas
    L.amplitude ≤ commonMaterialGridCap (κ := κ) (q := q) j β u inverse kernel cost L.atlas windows r m →
    ∀ b : Pos, (b:ℝ) = physicalGridSpacing L.amplitude p.width (blocks r).ε P.detLoss fraction →
      (b:ℝ) ≤ 1 ∧ ∀ y : ℝ, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (L.amplitude^y) ≤ b := by
  intro windows P fraction cap b hb
  have meshCap : p.amplitude ≤ physicalFeedbackEntryCap r (fraction:ℝ)⁻¹ 1 := by
    rw [← same]
    exact cap.trans (commonMaterialGridCap_spec (κ := κ) (q := q)
      j β u inverse kernel cost L.atlas windows r m).2.2.1
  obtain ⟨_,small,_,fits,_⟩ := std.material_grid_spacing exp P
    (commonMaterialSpectralFraction (fun i ↦ (kernel i).spectralFraction j β u (inverse i)))
    (commonMaterialDeterminantPrice cost.determinant) meshCap
  rw [same] at hb ⊢
  exact ⟨hb.trans_le small, fun y hy ↦ (fits y hy).trans_eq hb.symm⟩

section TerminalFourthSource
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
  (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (row : Fin 3 → ℝ≥0)
  (cost : NativeGridSeedCosts) (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (r m : ℕ) (o : «ι» → E n) (b : Pos) (box : Finset (Fin n → ℤ))
local notation "invₚ" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (row i)).1)
local notation "kerₚ" => (fun i : Fin 3 ↦ (terminalMaterialRowBooks (inverse i) (kernel i) (row i)).2)
local notation "rawₚ" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (invₚ i))
local notation "bufₚ" => (fun i : Fin 3 ↦ (rawₚ i).buffered)
local notation "locₚ" => site.withMaterialPhases phase wave
local notation "winₚ" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "parₚ" => pricedGridParameters (κ := κ) (q := q) j β u site.atlas winₚ r m rawₚ cost
local notation "depₚ" => nativeGridFeedbackDepth n r
local notation "tarₚ" => cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "rateₚ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
  j β u r m depₚ bufₚ tarₚ (nativeGridCountRate «ι» n) parₚ
local notation "cutₚ" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
variable (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
local notation "stageₚ" => (fun (i : Fin 3) (V Z : MixedPhysicalWeight κ n M) ↦
  MixedStageInput (Cut := cutₚ) (q := q) j β u locₚ (bufₚ i) (rateₚ i)
    (quarticFeedbackBase m depₚ i) depₚ U V Z i cover)
local notation "receiptₚ" => MaterialGridReturn j β u site phase wave r m rawₚ cost box U cover
local notation "geometryₚ" => CommonGridTerminalMeanGeometry (q := q) j β u invₚ kerₚ cost
  site phase wave r m o b box U cover

/-- Assemble the source expected by the finite-law solve on its returned mesh.
The first and final sources use the terminal geometry of this purchase. The
middle source supplies its surviving words, with the cubic mean computed by the solve. -/
def CommonGridFourthSourceStages.of_prepaid_terminal_geometry
    (stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box)
    (purchase : ∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) locₚ o b box j β u (invₚ i) (kerₚ i)
      (quarticFeedbackSourceOrder m depₚ i) (site.amplitude^(parₚ).detLoss) (cost.det i) stencil)
    (firstGeometry : geometryₚ U U 0 (row 0))
    (secondWords : ∀ s : stageₚ 0 U U, receiptₚ s → SelectedMaterialGridWords (q := q)
      j β u site phase wave r m rawₚ cost o b box U cover (s.output j β u) U 1)
    (finalGeometry : ∀ (s : stageₚ 0 U U) (t : stageₚ 1 (s.output j β u) U), receiptₚ s → receiptₚ t →
      (t.output j β u).weight.mean = 0 →
      let T := mixedFourthZeroTensor locₚ U (s.output j β u) (t.output j β u)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let v : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (∀ a z, z ∈ (locₚ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((locₚ).chart a).target ∧
        ForcingJet (quarticFeedbackSourceOrder m depₚ 2) v O {z} (A₀⁻¹ • chartTensorField ((locₚ).chart a) T.val) 1) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (geometryₚ (s.output j β u) (t.output j β u) 2 (row 2))) :
    CommonGridFourthSourceStages (q := q) j β u invₚ kerₚ cost site phase wave r m o b box U cover := by
  let material (V Z : MixedPhysicalWeight κ n M) (i : Fin 3) (G : geometryₚ V Z i (row i)) :
      CommonGridMaterialData (q := q) j β u invₚ kerₚ cost site phase wave r m o b box U cover V Z i :=
    (CommonGridMaterialData.of_terminal_mean_geometry (q := q) j β u invₚ kerₚ cost
      site phase wave r m o b box U cover V Z i G.exponent G.determinant G.band G.detBudget G.mean
      G.block G.book (row i) G.phasePrice (le_max_right (inverse i).shapeJet (row i))
      (le_max_right (kernel i).rowSlope (row i)) G.src G.letter G.offset G.phaseCap G.jetCap G.hessianCap
      G.domain G.frame G.strength G.centerKernel G.nominal G.measured stencil (purchase i)).1
  exact ⟨material U U 0 firstGeometry, secondWords, fun s t hs ht zero priced regular ↦
    (finalGeometry s t hs ht zero priced regular).map (material (s.output j β u) (t.output j β u) 2)⟩

end TerminalFourthSource

#print axioms CommonGridFourthSourceStages.of_prepaid_terminal_geometry

end TerminalRowPurchase

section Mask
variable [DecidableEq κ] (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : Pos) (i : «ι») (m : Fin n → ℤ)
local notation "e" => L.chart i
local notation "K" => physicalGridSourceBody L.atlas L.center L.scale o b i m
local notation "π" => physicalGridMask L.atlas L.center L.scale o b i m
local notation "cut" => (π ∘ ((e).symm : X → M))

/-- The unextended cutoff pulled back to its actual native chart has
the early price throughout the entire solving domain. At points
outside the physical grid body its complete jet is zero. -/
theorem normalMean_physical_mask_jets (J : ℕ) (v : Pos) (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
    (O : Set X) (op : IsOpen O) (inside : O ⊆ (e).target) :
    ForcingJet J v O O cut (carrierObservationCutoffPrice L.atlas J) := by
  have reg : ContDiffOn ℝ ∞ cut O := by
    intro y hy
    exact (((physicalGridMask_smooth L.atlas L.center L.scale o b i m).contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) _ _)
        (inside hy))).contDiffAt).contDiffWithinAt
  refine ⟨reg,reg.of_le (by simp),(carrierObservationCutoffPrice L.atlas J).2,?_⟩
  intro t ht z hz
  by_cases hit : z ∈ K
  · exact (carrierObservationCutoffPrice_spec L J o b small i m v fit O op inside z hz hit 0).1.budget.2.2 t ht z (by simp)
  · have ext := physicalGridMaskExtension_all_jets L o b i m
    rw [← ext.1 z (inside hz) t,(ext.2 z hit).2 t,norm_zero,mul_zero]
    exact (carrierObservationCutoffPrice L.atlas J).2

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable («D» : NormalMeanChart S k L.G (L.chart i) L.slope) (w : E n → StrongDual ℝ S)
  (hw : ContDiffOn ℝ ∞ w «D».domain)
  (hc : ContDiffOn ℝ ∞ (physicalGridMask L.atlas L.center L.scale o b i m ∘ ((L.chart i).symm : E n → M)) «D».domain)
  (off : ∀ z ∈ «D».domain, z ∉ «D».support →
    (physicalGridMask L.atlas L.center L.scale o b i m ∘ ((L.chart i).symm : E n → M)) z = 0)
local notation "N" => «D».withPrimaryDifference w cut hw hc off

/-- Restrict the support carrier of a genuine localized mean while
keeping its row, forcing, metric, strengthened frame and position. -/
def physicalGridNormalMean : NormalMeanChart S k L.G e L.slope :=
  { N with
    support := «D».support ∩ K
    compact := «D».compact.inter_right
      (physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale).1.isClosed
    buffered := fun _ h ↦ «D».buffered h.1
    vanishes := by
      intro y hy out
      by_cases present : y ∈ «D».support
      · have absent : y ∉ K := fun h ↦ out ⟨present,h⟩
        have zero := (physicalGridMask_native_germ_off L o b i m («D».inside hy) absent).eq_of_nhds
        change -(cut y • w y) = 0
        rw [zero,zero_smul,neg_zero]
      · exact (N).vanishes y hy present }

local notation "N₀" => physicalGridNormalMean L o b i m «D» w hw hc off

/-- A single observable zero extension works for both support
descriptions. This sharpens the actual witness delivered by the
normal mean solver, including for an empty grid body. -/
theorem placedNormalMean_grid_support (V : QuarticMeanField n M)
    (supp : tsupport V.field ⊆ (e).symm '' «D».support)
    (germ : ∀ z ∈ «D».domain, V.field ∘ ((e).symm : X → M) =ᶠ[𝓝 z] (N).position) :
    tsupport V.field ⊆ (e).symm '' (N₀).support ∧
      (e).symm '' (N₀).support ⊆ tsupport π ∧
      ∀ z ∈ «D».domain, V.field ∘ ((e).symm : X → M) =ᶠ[𝓝 z] (N₀).position := by
  have inner : (e).symm '' (N₀).support ⊆ tsupport π := by
    rw [← physicalGridSourceBody_inverse_image L o b i m]
    exact image_mono Set.inter_subset_right
  have into : (N₀).support ⊆ (e).target := (N₀).buffered.trans «D».inside
  have closed := ((N₀).compact.image_of_continuousOn ((e).symm.continuousOn.mono into)).isClosed
  refine ⟨closure_minimal ?_ closed,inner,germ⟩
  intro x hx
  obtain ⟨y,hy,eq⟩ := supp (subset_tsupport V.field hx)
  refine ⟨y,⟨hy,?_⟩,eq⟩
  by_contra absent
  have outside : y ∉ (N₀).support := fun h ↦ absent h.2
  have dead := (N₀).position_zero («D».buffered hy) outside
  have same := (germ y («D».buffered hy)).eq_of_nhds
  apply hx
  rw [← eq]
  exact same.trans dead

end Mask

section SourceGeometry
variable [DecidableEq κ] (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : Pos)
  (i : «ι») (m : Fin n → ℤ)
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "e" => L.chart i
local notation "K" => physicalGridSourceBody L.atlas L.center L.scale o b i m
local notation "Fc" => L.G ∘ ((e).symm : X → M)

/-- Build the physical mean chart with the supplied stress metric field.
The grid constructor inserts the material difference on its compact support. -/
def physicalSourceRowNormalMeanChartWithMetric (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry j L.slope Fc frame strength Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (H : X → S ≃L[ℝ] StrongDual ℝ S)
    (smoothH : ContDiffOn ℝ ∞ (fun z ↦ (H z).toContinuousLinearMap) Ω)
    (positiveH : ∀ z ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H z s s) :
    NormalMeanChart S k L.G e L.slope where
  domain := Ω
  openDomain := openDomain
  inside := inside
  support := K
  compact := (physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale).1
  buffered := buffered
  stress := j
  metric := H
  row := physicalMaterialShapeRow j L.slope Fc frame strength
  frame := fun z ↦ (frame z).comp (strength z)
  forcing := fun _ ↦ 0
  metricSmooth := smoothH
  rowSmooth := geom.rowSmooth
  frameSmooth := geom.frameSmooth.clm_comp geom.strengthSmooth
  forcingSmooth := contDiffOn_const
  positive := positiveH
  onto := geom.onto
  vanishes := fun _ _ _ ↦ rfl
  normal := geom.normal
  shape := geom.reading

/-- An atlas menu uses the original chart targets and compact cutoff supports. -/
abbrev AtlasSourceMetricMenu (A : BufferedScalarAtlas «ι» n M) (T : Type*) [NormedAddCommGroup T] [NormedSpace ℝ T] :=
  {menu : CompactSourceMetricMenu «ι» T n // menu.domain = (fun h ↦ (A.chart h).target) ∧
    menu.samples = (fun h ↦ tsupport (A.cutoff h))}

/-- Use the same atlas menu for the physical cutoff and its native chart. -/
def physicalSourceRowMenuMeanChart (menu : AtlasSourceMetricMenu L.atlas S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry j L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let affinePoint := fun y : X ↦ L.center i + (L.scale:ℝ) • y
    {chart : NormalMeanChart S k L.G e L.slope //
      chart.metric = (fun y ↦ menu.1.metric i (affinePoint y)) ∧
      MapsTo affinePoint chart.domain (menu.1.domain i) ∧
      MapsTo affinePoint chart.support (menu.1.samples i)} := by
  intro affinePoint
  have inDomain : MapsTo affinePoint Ω (menu.1.domain i) := by
    rw [menu.2.1]
    exact fun _ hy ↦ inside hy
  have inSamples : MapsTo affinePoint K (menu.1.samples i) := by
    rw [menu.2.2]
    intro y hy
    have seen := (physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale).2.1 hy
    change y ∈ tsupport (nativeOuterCutoff (L.atlas.cutoff i) (L.center i) L.scale) at seen
    rw [nativeOuterCutoff_tsupport] at seen
    exact seen
  let chosen := fun y : X ↦ menu.1.metric i (affinePoint y)
  have smoothAffine : ContDiff ℝ ∞ affinePoint := contDiff_const.add (contDiff_id.const_smul (L.scale : ℝ))
  have smoothH : ContDiffOn ℝ ∞ (fun y ↦ (chosen y).toContinuousLinearMap) Ω :=
    (menu.1.smooth i).comp smoothAffine.contDiffOn inDomain
  have positiveH (y : X) (hy : y ∈ Ω) (a : S) (ha : a ≠ 0) : 0 < chosen y a a :=
    menu.1.positive i (affinePoint y) (inDomain hy) a ha
  exact ⟨physicalSourceRowNormalMeanChartWithMetric L o b i m j Ω openDomain inside
    buffered frame strength geom chosen smoothH positiveH, rfl, inDomain, inSamples⟩

/-- The prescribed stress metric is read in the original chart before
rescaling. The physical cell maps into that chart's original compact cutoff. -/
def physicalSourceRowPrescribedMeanChart
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X) (anchor : «ι» → M)
    (parent : ∀ h, (L.atlas.chart h).source ⊆ (chartAt X (anchor h)).source)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry (material i) L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let menu := BufferedScalarAtlas.prescribedStressMetricMenu L.atlas g material anchor parent
    let affinePoint := fun y : X ↦ L.center i + (L.scale:ℝ) • y
    {chart : NormalMeanChart S k L.G e L.slope //
      chart.metric = (fun y ↦ menu.1.metric i (affinePoint y)) ∧
      MapsTo affinePoint chart.domain (menu.1.domain i) ∧
      MapsTo affinePoint chart.support (menu.1.samples i)} := by
  intro menu affinePoint
  exact physicalSourceRowMenuMeanChart L o b i m ⟨menu.1,menu.2.1,menu.2.2.1⟩
    (material i) Ω openDomain inside buffered frame strength geom

section PrescribedReading

open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance meanReadRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance meanReadSquareNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance meanReadFiberNorm (x : M) :
    NormedAddCommGroup ((stressBundleCore 𝓘(ℝ,E n) M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (E n)))

private local instance meanReadFiberSpace (x : M) :
    NormedSpace ℝ ((stressBundleCore 𝓘(ℝ,E n) M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (E n)))

private theorem meanSquare_product_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ₗ[ℝ] W) (u v : V) :
    symmetricSquareLinearMap f (symmetricSquareProduct V u v) =
      symmetricSquareProduct W (f u) (f v) := by
  unfold symmetricSquareLinearMap
  erw [symmetricBilinearDescend_product] <;> rfl

private theorem meanSquare_map_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (t : V ≃ₗ[ℝ] W) :
    Function.Injective (symmetricSquareLinearMap t.toLinearMap) := by
  have comp : (symmetricSquareLinearMap t.symm.toLinearMap).comp
      (symmetricSquareLinearMap t.toLinearMap) = LinearMap.id := by
    apply (symmetricSquareRelations V).linearMap_qext
    apply TensorProduct.ext'
    intro u v
    change symmetricSquareLinearMap t.symm.toLinearMap
      (symmetricSquareLinearMap t.toLinearMap (symmetricSquareProduct V u v)) = symmetricSquareProduct V u v
    rw [meanSquare_product_map,meanSquare_product_map]
    exact congrArg₂ (fun a b ↦ symmetricSquareProduct V a b)
      (t.symm_apply_apply u) (t.symm_apply_apply v)
  have left : Function.LeftInverse (symmetricSquareLinearMap t.symm.toLinearMap)
      (symmetricSquareLinearMap t.toLinearMap) := fun z ↦ DFunLike.congr_fun comp z
  exact left.injective

private theorem meanSquare_induction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : SymmetricSquare V → Prop)
    (pure : ∀ u v, P (symmetricSquareProduct V u v)) (add : ∀ a b, P a → P b → P (a+b)) :
    ∀ q, P q := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    induction z using TensorProduct.inductionOn with
    | tmul u v => exact pure u v
    | add a b ha hb => exact add _ _ ha hb

/-- Read the original stress metric in the differential of each supplied chart.
The supporting sets and the material coordinates belong to this same atlas. -/
def BufferedScalarAtlas.actualChartStressMetricMenu (A : BufferedScalarAtlas «ι» n M)
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X) :
    {models : CompactSourceMetricMenu «ι» S n //
      models.domain = (fun i ↦ (A.chart i).target) ∧
      models.samples = (fun i ↦ tsupport (A.cutoff i)) ∧
      ∀ i y, y ∈ (A.chart i).target → ∀ u v : S,
        let x := (A.chart i).symm y
        let lift := (stressFiberEquiv IM M x).symm.toLinearMap.comp
          (symmetricSquareLinearMap (backwardChartFrame (A.chart i) y).toLinearMap)
        models.metric i y u v = stressMetricForm g x (lift (material i u)) (lift (material i v))} := by
  classical
  let lift (i : «ι») (y : X) := (stressFiberEquiv IM M ((A.chart i).symm y)).symm.toLinearMap.comp
    (symmetricSquareLinearMap (backwardChartFrame (A.chart i) y).toLinearMap)
  let B (i : «ι») (y : X) := (stressMetricForm g ((A.chart i).symm y)).comp (lift i y) (lift i y)
  let F (i : «ι») (y : X) := (B i y).comp (material i).toLinearMap (material i).toLinearMap
  have pos (i : «ι») (y : X) (hy : y ∈ (A.chart i).target) (u : S) (hu : u ≠ 0) :
      0 < F i y u u := by
    let t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.trans
      ((maximalChart_mdifferentiable (A.smoothChart i)).symm.mfderiv hy)
    have hinj : Function.Injective (lift i y) :=
      (stressFiberEquiv IM M ((A.chart i).symm y)).symm.injective.comp
        (meanSquare_map_injective t.toLinearEquiv)
    change 0 < stressMetricForm g ((A.chart i).symm y) (lift i y (material i u)) (lift i y (material i u))
    apply stressMetricForm_pos g
    intro h
    apply hu
    apply (material i).injective
    apply hinj
    simpa only [map_zero] using h
  have nd (i : «ι») (y : X) (hy : y ∈ (A.chart i).target) : (F i y).Nondegenerate := by
    constructor <;> intro u vanish <;> by_contra hu
    all_goals exact (ne_of_gt (pos i y hy u hu)) (vanish u)
  let met (i : «ι») (y : X) : S ≃L[ℝ] StrongDual ℝ S :=
    if hy : y ∈ (A.chart i).target then
      (((F i y).toDual (nd i y hy)).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
    else (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  have read (i : «ι») (y : X) (hy : y ∈ (A.chart i).target) (u v : S) :
      met i y u v = B i y (material i u) (material i v) := by
    simp only [met,dif_pos hy] <;> rfl
  have smooth (i : «ι») : ContDiffOn ℝ ∞ (fun y ↦ (met i y).toContinuousLinearMap) (A.chart i).target := by
    let b := maximalTensorCoordinates (A.chart i) g.inner
    have hb : ContDiffOn ℝ ∞ b (A.chart i).target :=
      maximalTensorCoordinates_contDiffOn (A.smoothChart i) g.contMDiff
    have pair (u v : X) : ContDiffOn ℝ ∞ (fun y ↦ b y u v) (A.chart i).target :=
      (hb.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have pure (u v s t : X) : ContDiffOn ℝ ∞
        (fun y ↦ B i y (symmetricSquareProduct X u v) (symmetricSquareProduct X s t)) (A.chart i).target := by
      have hs : ContDiffOn ℝ ∞ (fun y ↦ (1/2:ℝ) * (b y u s * b y v t + b y u t * b y v s))
          (A.chart i).target := contDiffOn_const.mul (((pair u s).mul (pair v t)).add ((pair u t).mul (pair v s)))
      apply hs.congr
      intro y _
      let T := (backwardChartFrame (A.chart i) y).toLinearMap
      change stressMetricForm g ((A.chart i).symm y) ((stressFiberEquiv IM M _).symm
        (symmetricSquareLinearMap T (symmetricSquareProduct X u v))) ((stressFiberEquiv IM M _).symm
        (symmetricSquareLinearMap T (symmetricSquareProduct X s t))) = _
      rw [meanSquare_product_map,meanSquare_product_map,stressMetricForm_product] <;> rfl
    have rows : ∀ q r : SymmetricSquare X,
        ContDiffOn ℝ ∞ (fun y ↦ B i y q r) (A.chart i).target := by
      refine meanSquare_induction (fun q ↦ ∀ r, ContDiffOn ℝ ∞ (fun y ↦ B i y q r) (A.chart i).target) ?_ ?_
      · intro u v
        refine meanSquare_induction (fun r ↦ ContDiffOn ℝ ∞
          (fun y ↦ B i y (symmetricSquareProduct X u v) r) (A.chart i).target) (pure u v) ?_
        intro p q hp hq
        simpa only [map_add] using hp.add hq
      · intro p q hp hq r
        simpa only [map_add,LinearMap.add_apply] using (hp r).add (hq r)
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact (rows (material i u) (material i v)).congr (fun y hy ↦ read i y hy u v)
  refine ⟨⟨fun i ↦ (A.chart i).target,fun i ↦ tsupport (A.cutoff i),
    fun i ↦ (A.chart i).open_target,A.compactCutoff,A.supportCutoff,met,smooth,?_⟩,rfl,rfl,?_⟩
  · intro i y hy u hu
    rw [read i y hy u u]
    exact pos i y hy u hu
  · exact read

/-- Use the same installed chart for the material metric, its sampled domain
and the terminal row. The stress is read through the original inverse-chart differential. -/
def physicalSourceRowActualMeanChart
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry (material i) L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let menu := BufferedScalarAtlas.actualChartStressMetricMenu L.atlas g material
    let affine := fun y : X ↦ L.center i + (L.scale:ℝ) • y
    {chart : NormalMeanChart S k L.G e L.slope //
      chart.metric = (fun y ↦ menu.1.metric i (affine y)) ∧
      MapsTo affine chart.domain (menu.1.domain i) ∧ MapsTo affine chart.support (menu.1.samples i) ∧
      (∀ y ∈ (e).target, ∀ u v : S,
        let x := (L.atlas.chart i).symm (affine y)
        let lift := (stressFiberEquiv IM M x).symm.toLinearMap.comp
          (symmetricSquareLinearMap (backwardChartFrame (L.atlas.chart i) (affine y)).toLinearMap)
        chart.metric y u v = stressMetricForm g x (lift (material i u)) (lift (material i v))) ∧
      ∀ y : X, metricKernelProjection (chart.metric y) (chart.row y) =
        metricKernelProjection (menu.1.metric i (affine y))
          (physicalMaterialShapeRow (material i) L.slope Fc frame strength y)} := by
  intro menu affine
  let family := physicalSourceRowMenuMeanChart L o b i m ⟨menu.1,menu.2.1,menu.2.2.1⟩
    (material i) Ω openDomain inside buffered frame strength geom
  exact ⟨family.1,family.2.1,family.2.2.1,family.2.2.2,
    (fun y hy u v ↦ menu.2.2.2 i (affine y) hy u v),fun _ ↦ rfl⟩

/-- The native chart's metric reads the prescribed stress form in its
original tangent frame. The kernel term in the strain uses this metric
against the physical row of the same strengthened frame. -/
theorem physicalSourceRowPrescribedMeanChart_read
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X) (anchor : «ι» → M)
    (parent : ∀ h, (L.atlas.chart h).source ⊆ (chartAt X (anchor h)).source)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry (material i) L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let chart := physicalSourceRowPrescribedMeanChart L o b i m g material anchor parent
      Ω openDomain inside buffered frame strength geom
    let menu := BufferedScalarAtlas.prescribedStressMetricMenu L.atlas g material anchor parent
    let affinePoint := fun y : X ↦ L.center i + (L.scale:ℝ) • y
    (∀ y ∈ (e).target, ∀ u v : S,
      let x := (e).symm y
      let tr := trivializationAt (SymmetricSquare X) (stressBundleCore IM M).Fiber (anchor i)
      chart.1.metric y u v = stressMetricForm g x
        (tr.symmL ℝ x (material i u)) (tr.symmL ℝ x (material i v))) ∧
    ∀ y : X, metricKernelProjection (chart.1.metric y) (chart.1.row y) =
      metricKernelProjection (menu.1.metric i (affinePoint y))
        (physicalMaterialShapeRow (material i) L.slope Fc frame strength y) := by
  intro chart menu affinePoint
  constructor
  · intro y hy u v
    exact (congrArg (fun H : X → S ≃L[ℝ] StrongDual ℝ S ↦ H y u v) chart.2.1).trans
      (menu.2.2.2 i (affinePoint y) hy u v)
  · intro y
    rfl


open Classical in
/-- The finite preferred atlas and its prescribed stress menu are fixed
before any native center or scale. Every entry uses the same material
stress coordinates and the original tangent chart at its recorded anchor. -/
theorem Smoothing.exists_bufferedScalarAtlas_with_prescribedStressMetricMenu
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ (I : Finset M) (A : BufferedScalarAtlas I n M) (anchor : I → M)
      (chartEq : ∀ i, A.chart i = chartAt X (anchor i)),
      let parent : ∀ i, (A.chart i).source ⊆ (chartAt X (anchor i)).source :=
        fun i ↦ by simpa only [chartEq i] using
          (Subset.rfl : (chartAt X (anchor i)).source ⊆ (chartAt X (anchor i)).source)
      ∃ models : CompactSourceMetricMenu I S n,
        models = (BufferedScalarAtlas.prescribedStressMetricMenu A g (fun _ ↦ j) anchor parent).1 ∧
        models.domain = (fun i ↦ (A.chart i).target) ∧
        models.samples = (fun i ↦ tsupport (A.cutoff i)) ∧
        ∀ i y, y ∈ (A.chart i).target → ∀ u v : S,
          let x := (A.chart i).symm y
          let tr := trivializationAt (SymmetricSquare X) (stressBundleCore IM M).Fiber (anchor i)
          models.metric i y u v = stressMetricForm g x (tr.symmL ℝ x (j u)) (tr.symmL ℝ x (j v)) := by
  classical
  obtain ⟨I,A,anchor,chartEq⟩ := Smoothing.exists_bufferedScalarAtlas_with_parents (n := n) (M := M)
  refine ⟨I,A,anchor,chartEq,?_⟩
  intro parent
  let menu := BufferedScalarAtlas.prescribedStressMetricMenu A g (fun _ ↦ j) anchor parent
  exact ⟨menu.1,rfl,menu.2⟩

/-- The primary-table difference annihilates the menu metric's kernel term
on the solving domain and vanishes outside it. -/
theorem physicalSourceRowMenu_material_read {Θ : Type*} [MeasurableSpace Θ]
    (menu : AtlasSourceMetricMenu L.atlas S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry j L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let «D» := (physicalSourceRowMenuMeanChart L o b i m menu j
      Ω openDomain inside buffered frame strength geom).1
    ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Θ) (primary : MaterialPrimaryTable A)
      (T : SymmetricTensorSection (I := IM) (M := M)) (scalar : ℝ) (grade : ℕ),
      let w := «D».materialMeanDifference A primary T scalar grade
      let cut := physicalGridMask L.atlas L.center L.scale o b i m ∘ ((L.chart i).symm : X → M)
      (fun (u t y : X) ↦
        let ξ := j.symm (symmetricSquareProduct X u t);
        -(cut y * (w y ξ - w y (metricKernelProjection
          (menu.1.metric i (L.center i + (L.scale : ℝ) • y))
          (physicalMaterialShapeRow j L.slope Fc frame strength y) ξ)))) =
      fun (u t y : X) ↦ -(cut y * w y (j.symm (symmetricSquareProduct X u t))) := by
  intro «D» A primary T scalar grade w cut
  have zero (y : X) (ξ : S) : w y (metricKernelProjection
      (menu.1.metric i (L.center i + (L.scale : ℝ) • y))
      (physicalMaterialShapeRow j L.slope Fc frame strength y) ξ) = 0 := by
    change w y (metricKernelProjection («D».metric y) («D».row y) ξ) = 0
    by_cases hy : y ∈ «D».domain
    · exact «D».materialMeanDifference_kills_kernel A primary T scalar grade y hy _
        (metricKernelProjection_mem («D».metric y) («D».positive y hy) («D».row y) («D».onto y hy) ξ)
    · simp [w, CriticalEmbedding.Endpoint.NormalMeanChart.materialMeanDifference, hy]
  funext u t y
  simp only [zero, sub_zero]

/-- The actual primary-table difference reads its full signed stress on the
prescribed chart. Both readings are functions on the entire native chart. -/
theorem physicalSourceRowPrescribed_material_read {Θ : Type*} [MeasurableSpace Θ]
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X) (anchor : «ι» → M)
    (parent : ∀ h, (L.atlas.chart h).source ⊆ (chartAt X (anchor h)).source)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry (material i) L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let «D» := (physicalSourceRowPrescribedMeanChart L o b i m g material anchor parent
      Ω openDomain inside buffered frame strength geom).1
    let menu := (BufferedScalarAtlas.prescribedStressMetricMenu L.atlas g material anchor parent).1
    ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Θ) (primary : MaterialPrimaryTable A)
      (T : SymmetricTensorSection (I := IM) (M := M)) (scalar : ℝ) (grade : ℕ),
      let w := «D».materialMeanDifference A primary T scalar grade
      let cut := physicalGridMask L.atlas L.center L.scale o b i m ∘ ((L.chart i).symm : X → M)
      (fun (u t y : X) ↦
        let ξ := (material i).symm (symmetricSquareProduct X u t);
        -(cut y * (w y ξ - w y (metricKernelProjection
          (menu.metric i (L.center i + (L.scale : ℝ) • y))
          (physicalMaterialShapeRow (material i) L.slope Fc frame strength y) ξ)))) =
      fun (u t y : X) ↦ -(cut y * w y ((material i).symm (symmetricSquareProduct X u t))) := by
  let solution := BufferedScalarAtlas.prescribedStressMetricMenu L.atlas g material anchor parent
  exact physicalSourceRowMenu_material_read (Θ := Θ) L o b i m
    ⟨solution.1,solution.2.1,solution.2.2.1⟩ (material i) Ω openDomain inside buffered frame strength geom

/-- The primary-table difference on the actual inverse-chart metric reads
the full signed material stress at every native point. -/
theorem physicalSourceRowActual_material_read {Θ : Type*} [MeasurableSpace Θ]
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (material : «ι» → S ≃ₗ[ℝ] SymmetricSquare X)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry (material i) L.slope Fc frame strength
      Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    let «D» := (physicalSourceRowActualMeanChart L o b i m g material
      Ω openDomain inside buffered frame strength geom).1
    let menu := (BufferedScalarAtlas.actualChartStressMetricMenu L.atlas g material).1
    ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Θ) (primary : MaterialPrimaryTable A)
      (T : SymmetricTensorSection (I := IM) (M := M)) (scalar : ℝ) (grade : ℕ),
      let w := «D».materialMeanDifference A primary T scalar grade
      let cut := physicalGridMask L.atlas L.center L.scale o b i m ∘ ((L.chart i).symm : X → M)
      (fun (u t y : X) ↦
        let ξ := (material i).symm (symmetricSquareProduct X u t);
        -(cut y * (w y ξ - w y (metricKernelProjection
          (menu.metric i (L.center i + (L.scale : ℝ) • y))
          (physicalMaterialShapeRow (material i) L.slope Fc frame strength y) ξ)))) =
      fun (u t y : X) ↦ -(cut y * w y ((material i).symm (symmetricSquareProduct X u t))) := by
  let solution := BufferedScalarAtlas.actualChartStressMetricMenu L.atlas g material
  exact physicalSourceRowMenu_material_read (Θ := Θ) L o b i m
    ⟨solution.1,solution.2.1,solution.2.2.1⟩ (material i) Ω openDomain inside buffered frame strength geom


end PrescribedReading

/-- Use the constant Riesz metric for the physical mean chart. -/
def physicalSourceRowNormalMeanChart (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (Ω : Set X) (openDomain : IsOpen Ω) (inside : Ω ⊆ (e).target) (buffered : K ⊆ Ω)
    (frame : X → E k →L[ℝ] Y) (strength : X → E k →L[ℝ] E k)
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry j L.slope Fc frame strength Ω K ell Δ N cG G₀ R₀ R_B F₀ E₀) :
    NormalMeanChart S k L.G e L.slope :=
  physicalSourceRowNormalMeanChartWithMetric L o b i m j Ω openDomain inside buffered frame strength geom
    (fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) contDiffOn_const
    (fun _ _ s hs ↦ real_inner_self_pos.mpr hs)

end SourceGeometry

section Scalar

/-- Monotonicity in the two numeric source prices at fixed grade.
Both are nonnegative, including when the original rank is zero. -/
theorem normalMean_inverseMajorant_mono {a b M T : ℝ} (a0 : 0 ≤ a) (m0 : 0 ≤ M)
    (ab : a ≤ b) (mt : M ≤ T) (j : ℕ) : slowInverseMajorant a M j ≤ slowInverseMajorant b T j := by
  induction j with
  | zero => simpa only [slowInverseMajorant] using add_le_add (le_refl (1:ℝ)) ab
  | succ j ih =>
    have na := slowInverseMajorant_nonneg a0 m0 j
    have nb := na.trans ih
    simp only [slowInverseMajorant]
    exact add_le_add ih (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ na ih 2) (by positivity)) mt m0
      (mul_nonneg (by positivity) (sq_nonneg _)))

/-- The half-Gram inverse charges the forcing exactly linearly. Its
source row price and inverse reserve can be enlarged beforehand. -/
theorem normalMean_half_price {a b M T : ℝ} (a0 : 0 < a) (ab : a ≤ b)
    (m0 : 0 ≤ M) (mt : M ≤ T) (j : ℕ) :
    halfCoefficientJetBudget j b M 1 ≤ halfCoefficientJetBudget j a T 1 := by
  have inv : (b^2)⁻¹ ≤ (a^2)⁻¹ := inv_anti₀ (sq_pos_of_pos a0) (pow_le_pow_left₀ a0.le ab 2)
  have inversePrice := normalMean_inverseMajorant_mono (inv_nonneg.mpr (sq_nonneg b))
    (show 0 ≤ (2:ℝ)^j*M^2 by positivity) inv
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m0 mt 2) (by positivity)) j
  have ht := m0.trans mt
  have pos := slowInverseMajorant_nonneg (inv_nonneg.mpr (sq_nonneg b))
    (show 0 ≤ (2:ℝ)^j*M^2 by positivity) j
  unfold halfCoefficientJetBudget
  simp only [mul_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left mt (by positivity))
    inversePrice pos (mul_nonneg (by positivity) ht)) (by positivity)

/-- Position multiplier for one unit of original forcing. Both the
two-slot entry norm and the row price are kept in their original
operator norms. -/
def normalMeanGeometryPrice (n J : ℕ) (lower rows frame : ℝ) : ℝ :=
  (2:ℝ)^(J+1)*(2^(J+1)*frame)*halfCoefficientJetBudget (J+1) lower (‖bilinearEntries n‖*rows) 1*
    ‖bilinearEntries n‖

theorem normalMeanGeometryPrice_nonneg {J : ℕ} {lower rows frame : ℝ} (r0 : 0 ≤ rows) (f0 : 0 ≤ frame) :
    0 ≤ normalMeanGeometryPrice n J lower rows frame := by
  unfold normalMeanGeometryPrice
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) f0))
    (halfCoefficientJetBudget_nonneg _ _ _ _ (mul_nonneg (norm_nonneg _) r0) zero_le_one)) (norm_nonneg _)

theorem normalMeanGeometryPrice_mono {J : ℕ} {a b R T f g : ℝ}
    (a0 : 0 < a) (ab : a ≤ b) (r0 : 0 ≤ R) (rt : R ≤ T) (f0 : 0 ≤ f) (fg : f ≤ g) :
    normalMeanGeometryPrice n J b R f ≤ normalMeanGeometryPrice n J a T g := by
  have m0 := mul_nonneg (norm_nonneg (bilinearEntries n)) r0
  have mt := mul_le_mul_of_nonneg_left rt (norm_nonneg (bilinearEntries n))
  have half := normalMean_half_price a0 ab m0 mt (J+1)
  have first := halfCoefficientJetBudget_nonneg (J+1) b _ 1 m0 zero_le_one
  unfold normalMeanGeometryPrice
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fg (by positivity)) (by positivity))
    half first (mul_nonneg (by positivity) (mul_nonneg (by positivity) (f0.trans fg)))) (norm_nonneg _)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable («D» : NormalMeanChart S k F e σ) {J : ℕ} {v : Pos}

/-- Factor the actual NB09 price. In particular a vanishing uncut
difference is charged zero even if the coordinate inverse is large. -/
theorem normalMean_positionPrice_eq (cost : RealizedNormalMean.SourcePrices «D» J v) :
    cost.positionPrice «D» = normalMeanGeometryPrice n J cost.lower (∑ i,cost.row i) cost.frame*cost.forcing := by
  unfold RealizedNormalMean.SourcePrices.positionPrice normalMeanGeometryPrice halfCoefficientJetBudget
  ring

theorem normalMean_positionPrice_le (cost : RealizedNormalMean.SourcePrices «D» J v) {a R g : ℝ}
    (a0 : 0 < a) (ab : a ≤ cost.lower) (rows : ∑ i,cost.row i ≤ R) (frame : cost.frame ≤ g) :
    cost.positionPrice «D» ≤ normalMeanGeometryPrice n J a R g*cost.forcing := by
  rw [normalMean_positionPrice_eq]
  exact mul_le_mul_of_nonneg_right (normalMeanGeometryPrice_mono a0 ab
    (Finset.sum_nonneg (fun i _ ↦ (cost.rowJets i).1)) rows cost.frameJets.2.1 frame) cost.forcingJets.1

end Scalar

section Material
variable [DecidableEq κ] (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : Pos) (i : «ι») (m : Fin n → ℤ)
local notation "e" => L.chart i
local notation "K" => physicalGridSourceBody L.atlas L.center L.scale o b i m
local notation "π" => physicalGridMask L.atlas L.center L.scale o b i m
local notation "cut" => (π ∘ ((e).symm : X → M))
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable («D» : NormalMeanChart S k L.G (L.chart i) L.slope)
local notation "Fc" => (L.G ∘ ((e).symm : X → M))
local notation "cols" => (fun (i : Fin k) (x : X) ↦ «D».frame x (EuclideanSpace.single i 1))

/-- The material difference is differentiated only where the original
physical mask is supported. The full signed forcing remains smooth
and has the given weighted price on the entire original open domain. -/
theorem physicalGridNormalMean_forcing (J : ℕ) (v : Pos) (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
    (w : X → StrongDual ℝ S) (hw : ContDiffOn ℝ ∞ w «D».domain) {B : ℝ}
    (source : WeightedJetBound J v («D».domain ∩ K) w B)
    (off : ∀ y ∈ «D».domain, y ∉ «D».support → cut y = 0) :
    let mask := normalMean_physical_mask_jets L o b i m J v small fit «D».domain «D».openDomain «D».inside
    let raw := physicalGridNormalMean L o b i m «D» w hw mask.smooth off
    WeightedJetBound J v «D».domain (RealizedNormalMean.signedForm raw)
      ((2:ℝ)^J*(carrierObservationCutoffPrice L.atlas J:ℝ)*(‖normalMeanStressReader «D».stress‖*B)) := by
  intro mask raw
  let reader := normalMeanStressReader «D».stress
  have id : RealizedNormalMean.signedForm raw = fun y ↦ cut y • reader (w y) := by
    funext y
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro t
    exact RealizedNormalMean.signedForm_primaryDifference «D» w cut hw mask.smooth off y a t
  let Z := «D».domain ∩ K
  have wtable : ForcingJet J v «D».domain Z w B := ⟨hw,hw.of_le (by simp),source⟩
  have maskTable : ForcingJet J v «D».domain Z cut (carrierObservationCutoffPrice L.atlas J) :=
    ⟨mask.smooth,mask.budget.1,mask.budget.2.1,fun t ht y hy ↦ mask.budget.2.2 t ht y hy.1⟩
  have fee := ForcingJet.product «D».openDomain (show Z ⊆ «D».domain from Set.inter_subset_left) maskTable
    (ForcingJet.linear «D».openDomain (show Z ⊆ «D».domain from Set.inter_subset_left) reader wtable)
  rw [id]
  refine ⟨fee.budget.2.1,?_⟩
  intro t ht z hz
  by_cases hit : z ∈ K
  · exact fee.budget.2.2 t ht z ⟨hz,hit⟩
  · have zero : (fun y ↦ cut y • reader (w y)) =ᶠ[𝓝 z] (0 : X → ChartForm X) := by
      filter_upwards [physicalGridMask_native_germ_off L o b i m («D».inside hz) hit] with y hy
      change cut y = 0 at hy
      rw [hy,zero_smul,Pi.zero_apply]
    rw [(zero.iteratedFDeriv ℝ t).eq_of_nhds]
    exact ((ForcingJet.zero (n := n) (V := ChartForm X) (N := J) (ell := v) (U := «D».domain) (Z := «D».domain)).budget.2.2 t ht z hz).trans fee.budget.2.1

private theorem normalGridMean_shape_smooth (a : Fin k) :
    ContDiffOn ℝ ∞ (normalizedNormalShapeRow L.slope Fc (cols a)) «D».domain :=
  RealizedNormalMean.normalizedShapeRow_smooth «D» a

/-- Observe the original placed position of an arbitrary cut covector.
The mask, covector, kernel projection and geometry are charged on the
original chart support intersected with this grid cell. -/
theorem physicalGridNormalMean_rowPart_observed (J : ℕ) (v : Pos) (small : (b:ℝ) ≤ 1)
    (fit : (v:ℝ) ≤ b) (w : X → StrongDual ℝ S) (hw : ContDiffOn ℝ ∞ w «D».domain)
    (off : ∀ y ∈ «D».domain, y ∉ «D».support → cut y = 0)
    {upper lower frame A B : ℝ} (row : Fin k → ℝ) (positive : 0 < lower)
    (guard : ∀ z ∈ «D».support ∩ K, normalRowEntryMap L.slope Fc cols z ∈ FirstJetClass.firstJets upper lower)
    (rows : ∀ a, WeightedJetBound (J+1) v («D».support ∩ K) (normalizedNormalShapeRow L.slope Fc (cols a)) (row a))
    (columns : JetBudget (J+1) v «D».domain («D».support ∩ K) «D».frame frame)
    (source : WeightedJetBound (J+1) v («D».support ∩ K) w A)
    (projection : WeightedJetBound (J+1) v («D».support ∩ K)
      (fun z ↦ metricKernelProjection («D».metric z) («D».row z)) B)
    (P : QuarticMeanField n M) (support : tsupport P.field ⊆ (e).symm '' «D».support)
    (germ : let mask := normalMean_physical_mask_jets L o b i m (J+1) v small fit «D».domain «D».openDomain «D».inside
      ∀ z ∈ «D».domain, P.field ∘ ((e).symm : X → M) =ᶠ[𝓝 z] («D».withPrimaryDifference w cut hw mask.smooth off).position)
    (carry : tsupport (L.atlas.part i) ⊆ L.window i) (observer : «ι») (z : X) (hz : z ∈ L.obs observer)
    (t : ℕ) (ht : t ≤ J) :
    (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (P.field ∘ ((L.chart observer).symm : X → M)) z‖ ≤
      (normalMeanChartPrice L J:ℝ)*((normalMeanGeometryPrice n J lower (∑ a,row a) frame*
        ((2:ℝ)^(J+1)*(carrierObservationCutoffPrice L.atlas (J+1):ℝ))*‖normalMeanStressReader «D».stress‖)*
        (A+2^(J+1)*A*B)/(v:ℝ)) := by
  let Z := «D».support ∩ K
  have inside : Z ⊆ «D».domain := Set.inter_subset_left.trans «D».buffered
  let mask := normalMean_physical_mask_jets L o b i m (J+1) v small fit «D».domain «D».openDomain «D».inside
  let C := physicalGridNormalMean L o b i m «D» w hw mask.smooth off
  have placed := placedNormalMean_grid_support L o b i m «D» w hw mask.smooth off P support germ
  have maskJet : ForcingJet (J+1) v «D».domain Z cut (carrierObservationCutoffPrice L.atlas (J+1)) :=
    ⟨mask.smooth,mask.budget.1,mask.budget.2.1,fun j hj y hy ↦ mask.budget.2.2 j hj y (inside hy)⟩
  have difference : ForcingJet (J+1) v «D».domain Z w A := ⟨hw,hw.of_le (by simp),source⟩
  have forcing := ForcingJet.neg «D».openDomain inside (ForcingJet.product «D».openDomain inside maskJet difference)
  have native := RealizedNormalMean.placed_rowPart_native_velocity_on_samples C inside row positive
    guard rows columns forcing.budget.2 projection P placed.2.2
  have full := RealizedNormalMean.placed_native_velocity_of_support_subset C P (Z := Z)
    (Subset.rfl) placed.2.2 native
  have window : (e).symm '' C.support ⊆ L.window i :=
    placed.2.1.trans ((physicalGridMask_tsupport L.atlas L.center L.scale o b i m).trans carry)
  have observed := placedNormalMean_observed L i C P (fit.trans small) window placed.1 full observer z hz t ht
  exact observed.trans_eq (by
    let K₀ : ℝ := (2:ℝ)^(J+1)*(carrierObservationCutoffPrice L.atlas (J+1):ℝ)*A
    change (normalMeanChartPrice L J:ℝ) * ((2^(J+1)*(2^(J+1)*frame*1)*
      halfCoefficientJetBudget (J+1) lower (‖bilinearEntries n‖*∑ a,row a)
        (‖bilinearEntries n‖*(‖normalMeanStressReader «D».stress‖*(K₀+2^(J+1)*K₀*B))))/(v:ℝ)) = _
    unfold normalMeanGeometryPrice halfCoefficientJetBudget
    dsimp only [K₀]
    ring)

/-- The same compactly placed field has the undifferentiated cell price at
every physical point. Outside the actual grid body its value vanishes. -/
theorem physicalGridNormalMean_rowPart_value (J : ℕ) (v : Pos) (small : (b:ℝ) ≤ 1)
    (fit : (v:ℝ) ≤ b) (w : X → StrongDual ℝ S) (hw : ContDiffOn ℝ ∞ w «D».domain)
    (off : ∀ y ∈ «D».domain, y ∉ «D».support → cut y = 0)
    {upper lower frame A B : ℝ} (row : Fin k → ℝ) (positive : 0 < lower)
    (guard : ∀ z ∈ «D».support ∩ K, normalRowEntryMap L.slope Fc cols z ∈ FirstJetClass.firstJets upper lower)
    (rows : ∀ a, WeightedJetBound (J+1) v («D».support ∩ K) (normalizedNormalShapeRow L.slope Fc (cols a)) (row a))
    (columns : JetBudget (J+1) v «D».domain («D».support ∩ K) «D».frame frame)
    (source : WeightedJetBound (J+1) v («D».support ∩ K) w A)
    (projection : WeightedJetBound (J+1) v («D».support ∩ K)
      (fun z ↦ metricKernelProjection («D».metric z) («D».row z)) B)
    (P : QuarticMeanField n M) (support : tsupport P.field ⊆ (e).symm '' «D».support)
    (germ : let mask := normalMean_physical_mask_jets L o b i m (J+1) v small fit «D».domain «D».openDomain «D».inside
      ∀ z ∈ «D».domain, P.field ∘ ((e).symm : X → M) =ᶠ[𝓝 z] («D».withPrimaryDifference w cut hw mask.smooth off).position)
    (x : M) :
    ‖P.field x‖ ≤ normalMeanOccupiedPrice ((e).symm '' («D».support ∩ K)) x
      ((normalMeanChartPrice L J:ℝ)*(normalMeanGeometryPrice n J lower (∑ a,row a) frame*
        ((2:ℝ)^(J+1)*(carrierObservationCutoffPrice L.atlas (J+1):ℝ))*‖normalMeanStressReader «D».stress‖)*
        (A+2^(J+1)*A*B)) := by
  classical
  let Z := «D».support ∩ K
  have inside : Z ⊆ «D».domain := Set.inter_subset_left.trans «D».buffered
  let mask := normalMean_physical_mask_jets L o b i m (J+1) v small fit «D».domain «D».openDomain «D».inside
  let C := physicalGridNormalMean L o b i m «D» w hw mask.smooth off
  have placed := placedNormalMean_grid_support L o b i m «D» w hw mask.smooth off P support germ
  by_cases hit : x ∈ (e).symm '' («D».support ∩ K)
  · simp only [normalMeanOccupiedPrice,if_pos hit]
    obtain ⟨y,hy,rfl⟩ := hit
    have maskJet : ForcingJet (J+1) v «D».domain Z cut (carrierObservationCutoffPrice L.atlas (J+1)) :=
      ⟨mask.smooth,mask.budget.1,mask.budget.2.1,fun j hj z hz ↦ mask.budget.2.2 j hj z (inside hz)⟩
    have difference : ForcingJet (J+1) v «D».domain Z w A := ⟨hw,hw.of_le (by simp),source⟩
    have forcing := ForcingJet.neg «D».openDomain inside (ForcingJet.product «D».openDomain inside maskJet difference)
    have jets := RealizedNormalMean.placed_rowPart_native_jets_on_samples C inside row positive
      guard rows columns forcing.budget.2 projection P placed.2.2
    let cutFee : ℝ := (2:ℝ)^(J+1)*(carrierObservationCutoffPrice L.atlas (J+1):ℝ)
    let fee : ℝ := (normalMeanGeometryPrice n J lower (∑ a,row a) frame*cutFee*‖normalMeanStressReader «D».stress‖)*
      (A+2^(J+1)*A*B)
    have value : ‖P.field ((e).symm y)‖ ≤ fee := by
      have bound := jets.1.budget.2.2 0 (Nat.zero_le _) y hy
      simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.comp_apply] at bound
      refine bound.trans_eq ?_
      let K₀ : ℝ := cutFee*A
      change 2^(J+1)*(2^(J+1)*frame*1)*halfCoefficientJetBudget (J+1) lower
        (‖bilinearEntries n‖*∑ a,row a)
        (‖bilinearEntries n‖*(‖normalMeanStressReader «D».stress‖*(K₀+2^(J+1)*K₀*B))) = fee
      dsimp only [K₀,fee,cutFee]
      unfold normalMeanGeometryPrice halfCoefficientJetBudget
      ring
    calc
      _ ≤ fee := value
      _ ≤ (normalMeanChartPrice L J:ℝ)*fee := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (one_le_normalMeanChartPrice L J) ((norm_nonneg _).trans value)
      _ = _ := by dsimp only [fee,cutFee]; ring
  · have zero : P.field x = 0 := by
      by_contra nonzero
      exact hit (placed.1 (subset_tsupport P.field nonzero))
    simp only [normalMeanOccupiedPrice,if_neg hit,zero,norm_zero,le_rfl]

/-- The original quantities at a single cell and a single material
mean. Geometry and the uncut stress covector are priced separately.
The full derivative table of the cut product is produced below. -/
structure NormalGridMeanMaterial (J : ℕ) (v : Pos) where
  difference : X → StrongDual ℝ S
  smooth : ContDiffOn ℝ ∞ difference «D».domain
  supported : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0
  compatible : ∀ z ∈ «D».domain, ∀ s ∈ («D».row z).ker, difference z s = 0
  upper : ℝ
  lower : ℝ
  framePrice : ℝ
  differencePrice : ℝ
  rowPrice : Fin k → ℝ
  lower_pos : 0 < lower
  frame : JetBudget (J+1) v «D».domain «D».domain «D».frame framePrice
  shape : ∀ a, ContDiffOn ℝ ∞ (normalizedNormalShapeRow L.slope Fc (cols a)) «D».domain :=
    normalGridMean_shape_smooth (L := L) (i := i) («D» := «D»)
  classBound : ∀ z ∈ «D».domain, normalRowEntryMap L.slope Fc cols z ∈ FirstJetClass.firstJets upper lower
  rows : ∀ a, WeightedJetBound (J+1) v «D».domain (normalizedNormalShapeRow L.slope Fc (cols a)) (rowPrice a)
  differenceJets : WeightedJetBound (J+1) v («D».domain ∩ K) difference differencePrice

variable {J : ℕ} {v : Pos}
variable (M₀ : NormalGridMeanMaterial L o b i m «D» J v) (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
local notation "maskTable" => normalMean_physical_mask_jets L o b i m (J+1) v small fit «D».domain «D».openDomain «D».inside
local notation "chart₀" => physicalGridNormalMean L o b i m «D» M₀.difference M₀.smooth (maskTable).smooth M₀.supported
local notation "cutPrice" => carrierObservationCutoffPrice L.atlas (J+1)

/-- Exact NB09 input for the support-sharpened C chart. -/
def NormalGridMeanMaterial.sourcePrices : RealizedNormalMean.SourcePrices chart₀ J v where
  upper := M₀.upper
  lower := M₀.lower
  forcing := 2^(J+1)*(cutPrice:ℝ)*(‖normalMeanStressReader «D».stress‖*M₀.differencePrice)
  frame := M₀.framePrice
  row := M₀.rowPrice
  positive := M₀.lower_pos
  shape := normalGridMean_shape_smooth (L := L) (i := i) («D» := «D»)
  classBound := M₀.classBound
  rowJets := M₀.rows
  forcingJets := physicalGridNormalMean_forcing L o b i m «D» (J+1) v small fit M₀.difference M₀.smooth
    M₀.differenceJets M₀.supported
  frameJets := M₀.frame

theorem NormalGridMeanMaterial.annihilates :
    ∀ z ∈ (chart₀).domain, ∀ s ∈ ((chart₀).row z).ker, (chart₀).forcing z s = 0 := by
  intro z hz s hs
  change -(cut z*M₀.difference z s) = 0
  rw [M₀.compatible z hz s hs,mul_zero,neg_zero]

/-- Primitive bound on the pre-derivative price of this actual placed
summand. All constants other than differencePrice can be fixed for
the original class of material frames and observing charts. -/
theorem NormalGridMeanMaterial.position_bound (floor rows frame reader : ℝ)
    (hfloor : 0 < floor) (reserve : floor ≤ M₀.lower) (size : ∑ a,M₀.rowPrice a ≤ rows)
    (frameCap : M₀.framePrice ≤ frame) (readerCap : ‖normalMeanStressReader «D».stress‖ ≤ reader) :
    let H := M₀.sourcePrices L o b i m «D» small fit
    H.positionPrice chart₀ ≤
      (normalMeanGeometryPrice n J floor rows frame*((2:ℝ)^(J+1)*(cutPrice:ℝ))*reader)*M₀.differencePrice := by
  intro H
  have geo := normalMean_positionPrice_le chart₀ H hfloor reserve size frameCap
  have geo0 : 0 ≤ normalMeanGeometryPrice n J floor rows frame :=
    normalMeanGeometryPrice_nonneg ((Finset.sum_nonneg (fun a _ ↦ (M₀.rows a).1)).trans size) (M₀.frame.2.1.trans frameCap)
  have cap := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right readerCap M₀.differenceJets.1)
    (show 0 ≤ (2:ℝ)^(J+1)*(cutPrice:ℝ) by positivity)
  calc
    _ ≤ normalMeanGeometryPrice n J floor rows frame*H.forcing := geo
    _ ≤ normalMeanGeometryPrice n J floor rows frame*((2:ℝ)^(J+1)*(cutPrice:ℝ)*(reader*M₀.differencePrice)) :=
      mul_le_mul_of_nonneg_left cap geo0
    _ = _ := by ring

/-- Direct entry for the original material-primary difference of C's
physical cover. Its row-kernel compatibility follows from the same
source table. Its spatial derivatives are needed only on the
intersection of that solving domain with this physical mask. -/
def NormalGridMeanMaterial.of_continuousPrimary {Ω : Type*} [MeasurableSpace Ω]
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) (primary : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := IM) (M := M)) (scalar : ℝ) (grade : ℕ)
    (smooth : ContDiffOn ℝ ∞ («D».materialMeanDifference A primary T scalar grade) «D».domain)
    (supported : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0)
    (upper lower frame difference : ℝ) (row : Fin k → ℝ) (positive : 0 < lower)
    (columns : JetBudget (J+1) v «D».domain «D».domain «D».frame frame)
    (shape : ∀ a, ContDiffOn ℝ ∞ (normalizedNormalShapeRow L.slope Fc (cols a)) «D».domain :=
      normalGridMean_shape_smooth (L := L) (i := i) («D» := «D»))
    (bounds : ∀ z ∈ «D».domain, normalRowEntryMap L.slope Fc cols z ∈ FirstJetClass.firstJets upper lower)
    (rows : ∀ a, WeightedJetBound (J+1) v «D».domain (normalizedNormalShapeRow L.slope Fc (cols a)) (row a))
    (forcing : WeightedJetBound (J+1) v («D».domain ∩ K) («D».materialMeanDifference A primary T scalar grade) difference) :
    NormalGridMeanMaterial L o b i m «D» J v where
  difference := «D».materialMeanDifference A primary T scalar grade
  smooth := smooth
  supported := supported
  compatible := «D».materialMeanDifference_kills_kernel A primary T scalar grade
  upper := upper
  lower := lower
  framePrice := frame
  differencePrice := difference
  rowPrice := row
  lower_pos := positive
  frame := columns
  shape := normalGridMean_shape_smooth (L := L) (i := i) («D» := «D»)
  classBound := bounds
  rows := rows
  differenceJets := forcing

/-- The observed degree-zero material receipt supplies the original smooth covector
and its coarse jet price on this buffered physical cell. -/
theorem physicalGrid_zeroMean_material_source {Θ : Type*} [MeasurableSpace Θ]
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Θ) (primary : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := IM) (M := M)) (scalar : ℝ) (order : ℕ) (width : Pos)
    (unit : ℝ≥0) (buffered : K ⊆ «D».domain)
    (paid : ForcingJet order width «D».domain («D».domain ∩ L.obs i)
      («D».materialMeanDifference A primary T scalar 0) (unit : ℝ)) :
    ContDiffOn ℝ ∞ («D».materialMeanDifference A primary T scalar 0) «D».domain ∧
    WeightedJetBound order width K («D».materialMeanDifference A primary T scalar 0)
      ((unit : ℝ) * L.δ ^ (-1 : ℝ)) := by
  have hδ : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hδ₁ : L.δ ≤ 1 := Real.rpow_le_one L.positive.le L.small L.exponent_nonneg
  have gain : (1 : ℝ) ≤ L.δ ^ (-1 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num : (-1 : ℝ) ≤ 0)
  have fee : (unit : ℝ) ≤ (unit : ℝ) * L.δ ^ (-1 : ℝ) := by
    calc
      (unit : ℝ) = (unit : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left gain unit.property
  refine ⟨paid.smooth, unit.property.trans fee, ?_⟩
  intro d hd y hy
  have seen : y ∈ L.obs i :=
    (physicalGridSourceBody_spec L.atlas L.center L.scale o b i m L.smallScale).2.1 hy
  exact (paid.budget.2.2 d hd y ⟨buffered hy, seen⟩).trans fee

end Material

section Overlap
variable {I U : Type*} [Fintype U] [DecidableEq I]
variable {Z : Type*} [TopologicalSpace Z]

/-- Group the actual occupied summands by their assigned mask. This
works with empty fibers, repeated chart owners, and any number of
normal summands in one cell. -/
theorem normalMean_sum_by_cells (slot : U → I) (active : Finset I) (body : U → Set Z) (x : Z)
    (within : ∀ u, x ∈ body u → slot u ∈ active)
    (price difference : U → ℝ) (tariff cap : ℝ) (tariff0 : 0 ≤ tariff)
    (diff0 : ∀ u, 0 ≤ difference u) (localPrice : ∀ u, price u ≤ tariff*difference u)
    (fiber : ∀ c ∈ active, ∑ u ∈ Finset.univ.filter (fun a ↦ slot a = c),difference u ≤ cap) :
    ∑ u,normalMeanOccupiedPrice (body u) x (price u) ≤ (active.card:ℝ)*(tariff*cap) := by
  classical
  calc
    _ ≤ ∑ u,∑ c ∈ active,if slot u = c then tariff*difference u else 0 := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hit : x ∈ body u
      · simpa [normalMeanOccupiedPrice,hit,within u hit] using localPrice u
      · simp only [normalMeanOccupiedPrice,if_neg hit]
        exact Finset.sum_nonneg (fun c _ ↦ by split_ifs <;> first | exact mul_nonneg tariff0 (diff0 u) | exact le_rfl)
    _ = ∑ c ∈ active,tariff*(∑ u ∈ Finset.univ.filter (fun a ↦ slot a = c),difference u) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ ↦ by rw [Finset.mul_sum,Finset.sum_filter])
    _ ≤ ∑ _ ∈ active,tariff*cap :=
      Finset.sum_le_sum (fun c hc ↦ mul_le_mul_of_nonneg_left (fiber c hc) tariff0)
    _ = (active.card:ℝ)*(tariff*cap) := by simp only [Finset.sum_const,nsmul_eq_mul]

/-- Pay a cell from its own original multiplicity and a primitive
uncut bound on its member covectors. The overall number of grid
points does not enter. -/
theorem normalMean_source_fiber_bound (slot : U → I) (c : I) (difference : U → ℝ) (single : ℝ)
    (nonneg : 0 ≤ single) (B : ℕ) (many : (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ B)
    (cap : ∀ u, slot u = c → difference u ≤ single) :
    ∑ u ∈ Finset.univ.filter (fun a ↦ slot a = c),difference u ≤ (B:ℝ)*single := by
  classical
  calc
    _ ≤ ∑ _ ∈ Finset.univ.filter (fun a ↦ slot a = c),single :=
      Finset.sum_le_sum (fun u hu ↦ cap u (Finset.mem_filter.mp hu).2)
    _ = ((Finset.univ.filter (fun a ↦ slot a = c)).card:ℝ)*single := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast many) nonneg

end Overlap

open scoped Classical in
/-- An enumeration of every occupied grid cell gives total mass one even after
the owner-chart and placement-domain guards. Reading one tensor in these cells
recovers its observer component with both arguments transported by the chart Jacobian. -/
theorem physicalGrid_effective_mask_read [DecidableEq κ] {count : ℕ}
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ i z, z ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box)
    (slot : Fin count ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty →
        ∃ a, slot a = c)
    (Ω : Fin count → Set X)
    (buffered : ∀ a, physicalGridSourceBody L.atlas L.center L.scale o b (slot a).val.1
      (slot a).val.2 ⊆ Ω a) :
    let own := fun a : Fin count ↦ (slot a).val.1
    let mask := fun a : Fin count ↦ physicalGridMask L.atlas L.center L.scale o b (own a) (slot a).val.2
    let mass := fun (a : Fin count) (p : M) ↦
      if p ∈ (L.chart (own a)).source ∧ (L.chart (own a)) p ∈ Ω a then mask a p else 0
    (∀ a p, mass a p = mask a p) ∧ (∀ p, ∑ a, mass a p = 1) ∧
    ∀ (i : «ι») (T : TensorSection (I := IM) (M := M)) (u t : X),
      let x := ((L.chart i).symm : X → M)
      let R := fun a : Fin count ↦ ((L.chart (own a)) : M → X) ∘ x
      EqOn (fun y ↦ ∑ a, mass a (x y) * quarticPacketComponent (L.chart (own a))
          (fderiv ℝ (R a) y u) (fderiv ℝ (R a) y t) T (R a y))
        (quarticPacketComponent (L.chart i) u t T) (L.chart i).target := by
  classical
  intro own mask mass
  have maskEq (a : Fin count) (p : M) : mass a p = mask a p := by
    by_cases zero : mask a p = 0
    · simp [mass,zero]
    · have hp : p ∈ tsupport (mask a) := subset_tsupport (mask a) zero
      exact if_pos ⟨(physicalGridMask_window L.atlas L.center L.scale o b (own a) (slot a).val.2 hp).1,
        buffered a ⟨p,hp,rfl⟩⟩
  let cuts := (Finset.univ : Finset «ι») ×ˢ box
  let chosen : Finset ↥cuts := (Finset.univ : Finset (Fin count)).map slot
  let partition := physicalGridPartition L.atlas L.center L.scale o b box enough
  have part (c : ↥cuts) : ⇑(partition c) =
      physicalGridMask L.atlas L.center L.scale o b c.val.1 c.val.2 :=
    (physicalGridPartition_spec L.atlas L.center L.scale o b box enough).1 c
  have massOne (p : M) : ∑ a, mass a p = 1 := by
    have omitted (c : ↥cuts) (hc : c ∉ chosen) : partition c p = 0 := by
      by_contra nonzero
      have live : physicalGridMask L.atlas L.center L.scale o b c.val.1 c.val.2 p ≠ 0 := by
        rw [← part c]
        exact nonzero
      obtain ⟨a,ha⟩ := covered c ⟨L.chart c.val.1 p,p,subset_tsupport _ live,rfl⟩
      exact hc (Finset.mem_map.mpr ⟨a,Finset.mem_univ a,ha⟩)
    calc
      _ = ∑ a, partition (slot a) p := Finset.sum_congr rfl
        (fun a _ ↦ (maskEq a p).trans (congrFun (part (slot a)) p).symm)
      _ = ∑ c ∈ chosen, partition c p :=
        (Finset.sum_map (Finset.univ : Finset (Fin count)) slot (fun c : ↥cuts ↦ partition c p)).symm
      _ = ∑ c : ↥cuts, partition c p :=
        Finset.sum_subset (Finset.subset_univ chosen) (fun c _ hc ↦ omitted c hc)
      _ = 1 := by simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one (Set.mem_univ p)
  refine ⟨maskEq,massOne,?_⟩
  intro i T u t x R y hy
  have maximal (j : «ι») : L.chart j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart j) (L.center j) L.scale
  calc
    _ = ∑ a, mass a (x y) * quarticPacketComponent (L.chart i) u t T y := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases hit : x y ∈ (L.chart (own a)).source ∧ (L.chart (own a)) (x y) ∈ Ω a
      · exact congrArg (fun h : ℝ ↦ mass a (x y) * h)
          (quarticPacketComponent_chart_transition (L.chart (own a)) (L.chart i)
            (maximal (own a)) (maximal i) T y u t hy hit.1).symm
      · simp only [show mass a (x y) = 0 from if_neg hit,zero_mul]
    _ = _ := by rw [← Finset.sum_mul,massOne,one_mul]

section NativeSum
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [DecidableEq κ]
variable {count J : ℕ} {v : Pos} (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : Pos) (box : Finset (Fin n → ℤ))
variable (enough : ∀ i z, z ∈ tsupport (L.atlas.part i) → gridCardinalStencil (nativeChart (L.chart i) (o i) b z) ⊆ box)
local notation "π" => physicalGridPartition L.atlas L.center L.scale o b box enough
variable (slot : Fin count → (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (rank : Fin count → ℕ)
local notation "own" => (fun a : Fin count ↦ (slot a).val.1)
local notation "idx" => (fun a : Fin count ↦ (slot a).val.2)
variable («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope)
  (H : ∀ a, NormalGridMeanMaterial L o b (slot a).val.1 (slot a).val.2 («D» a) J v)
  (small : (b:ℝ) ≤ 1) (fit : (v:ℝ) ≤ b)
local notation "mask" => (fun a : Fin count ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
  («D» a).domain («D» a).openDomain («D» a).inside)
local notation "Ns" => (fun a : Fin count ↦ physicalGridNormalMean L o b (own a) (idx a) («D» a) (H a).difference
  (H a).smooth (mask a).smooth (H a).supported)
local notation "cost" => (fun a : Fin count ↦ (H a).sourcePrices L o b (own a) (idx a) («D» a) small fit)
local notation "phys" => (fun a : Fin count ↦ (L.chart (own a)).symm '' (Ns a).support)
local notation "cutC" => (carrierObservationCutoffPrice L.atlas (J+1):ℝ)

/-- The whole-cell price before differentiating the placed fields.
The only sum on the right is the cost of the uncut material differences
within one actual occupied cell; fixed atlas overlap and geometry
supply every remaining multiplier. -/
theorem physicalGridNormalMean_local_prices (a₀ R f read T : ℝ) (ha : 0 < a₀) (hR : 0 ≤ R)
    (hf : 0 ≤ f) (hr : 0 ≤ read) (hT : 0 ≤ T)
    (reserve : ∀ a, a₀ ≤ (H a).lower) (rows : ∀ a, ∑ l,(H a).rowPrice l ≤ R)
    (frames : ∀ a, (H a).framePrice ≤ f) (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ read)
    (x : M) (B : ℝ) (hB : 0 ≤ B)
    (fiber : ∀ c ∈ (π).fintsupport x, ∑ a ∈ Finset.univ.filter (fun a ↦ slot a = c),(H a).differencePrice ≤ B) :
    ∑ a,normalMeanOccupiedPrice (phys a) x (T*(cost a).positionPrice (Ns a)) ≤
      ((Fintype.card «ι»*2^n:ℕ):ℝ)*(T*(normalMeanGeometryPrice n J a₀ R f*((2:ℝ)^(J+1)*cutC)*read)*B) := by
  classical
  let tariff := T*(normalMeanGeometryPrice n J a₀ R f*((2:ℝ)^(J+1)*cutC)*read)
  have pos : 0 ≤ tariff := mul_nonneg hT (mul_nonneg
    (mul_nonneg (normalMeanGeometryPrice_nonneg hR hf) (by positivity)) hr)
  have carried a (hx : x ∈ phys a) : slot a ∈ (π).fintsupport x := by
    apply ((π).mem_fintsupport_iff x _).mpr
    have sub : (L.chart (own a)).symm '' (Ns a).support ⊆ tsupport
        (physicalGridMask L.atlas L.center L.scale o b (own a) (idx a)) := by
      rw [← physicalGridSourceBody_inverse_image L o b (own a) (idx a)]
      exact image_mono Set.inter_subset_right
    exact sub hx
  have each a : T*(cost a).positionPrice (Ns a) ≤ tariff*(H a).differencePrice := by
    have paid := (H a).position_bound L o b (own a) (idx a) («D» a) small fit
      a₀ R f read ha (reserve a) (rows a) (frames a) (stress a)
    exact (mul_le_mul_of_nonneg_left paid hT).trans_eq (by dsimp only [tariff]; ring)
  have sum := normalMean_sum_by_cells slot ((π).fintsupport x) phys x carried
    (fun a ↦ T*(cost a).positionPrice (Ns a)) (fun a ↦ (H a).differencePrice) tariff B pos
    (fun a ↦ (H a).differenceJets.1) each fiber
  have card := (physicalGridPartition_spec L.atlas L.center L.scale o b box enough).2.2.1 x
  exact sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (mul_nonneg pos hB))

end NativeSum

/-- Source inputs chosen for one earlier mean grade. The unit price
is for one original uncut material covector at its coarse radius.
The count is the fixed multiplicity inside one physical cell. -/
structure PhysicalNormalMeanPrices where
  reserve : Pos
  rows : ℝ≥0
  frame : ℝ≥0
  stress : ℝ≥0
  unit : ℝ≥0
  loss : ℝ≥0
  components : ℕ

def PhysicalNormalMeanPrices.rate (P : PhysicalNormalMeanPrices) (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (J : ℕ) : ForcingSeedRate :=
  let geometry : ℝ≥0 := ⟨normalMeanGeometryPrice n J P.reserve P.rows P.frame,normalMeanGeometryPrice_nonneg P.rows.2 P.frame.2⟩
  let chart := returnedVelocityChartPrice (A.returnedVelocityTransition windows.window windows.closed windows.inside J) J
  let cut := carrierObservationCutoffPrice A (J+1)
  ⟨((Fintype.card «ι»*2^n:ℕ):ℝ≥0)*(chart*(geometry*((2:ℝ≥0)^(J+1)*cut)*P.stress))*(P.components*P.unit),P.loss⟩

/-- Install both source rates first. The subsequent mesh, amplitude
cap and feedback parameters can then be selected from this same book. -/
def NativeGridSeedCosts.withGridNormalMeans (K : NativeGridSeedCosts) (A : BufferedScalarAtlas «ι» n M)
    (windows : MixedPriceGeometry A) (r m : ℕ) (prices : Fin 2 → PhysicalNormalMeanPrices) : NativeGridSeedCosts :=
  let mean := fun l : Fin 2 ↦ (prices l).rate A windows
    (quarticFeedbackBase m (nativeGridFeedbackDepth n r) l.castSucc+2)
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
  {K with mean := mean
          meanMovement := fun i ↦ if i = 0 then
            max (K.meanMovement 0) (((grade+3:ℕ):ℝ≥0)*(mean 0).coefficient)
            else K.meanMovement i}

/-- The same early book reserves the position price needed by the first
normal mean. Later parameter choices read this already purchased amount. -/
theorem NativeGridSeedCosts.withGridNormalMeans_movement0 (K : NativeGridSeedCosts)
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (prices : Fin 2 → PhysicalNormalMeanPrices) :
    let book := K.withGridNormalMeans A windows r m prices
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    (((grade+3:ℕ):ℝ≥0)*(book.mean 0).coefficient) ≤ book.meanMovement 0 := by
  intro book grade
  exact le_max_right _ _

/-- Installing the mean rates preserves every previously bought movement allowance. -/
theorem NativeGridSeedCosts.withGridNormalMeans_movement_mono (K : NativeGridSeedCosts)
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m : ℕ) (prices : Fin 2 → PhysicalNormalMeanPrices) (i : Fin 3) :
    K.meanMovement i ≤ (K.withGridNormalMeans A windows r m prices).meanMovement i := by
  by_cases first : i = 0
  · subst i
    exact le_max_left _ _
  · simp only [withGridNormalMeans,if_neg first,le_refl]

section Consumer
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [DecidableEq κ]
variable {J₀ F : Type*} [Fintype J₀] [DecidableEq J₀] [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J₀ ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J₀ ℝ F)
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
  (raw : NativeGridSeedCosts) (prices : Fin 2 → PhysicalNormalMeanPrices)
local notation "win" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₀" => raw.withGridNormalMeans site.atlas win r m prices
local notation "P₀" => pricedGridParameters (κ := κ) (q := q) j β basis site.atlas win r m rates raw₀
local notation "τ" => ((P₀).β+(P₀).η)
local notation "L" => site.withMaterialPhases phase wave
local notation "v" => (⟨Real.sqrt (site.amplitude^(blockExponent r)), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
variable (o : «ι» → E n) (b : Pos) (box : Finset (Fin n → ℤ))
  (enough : ∀ i z, z ∈ tsupport (site.atlas.part i) → gridCardinalStencil (nativeChart (site.chart i) (o i) b z) ⊆ box)
variable (l : Fin 2) (count : ℕ) (means : Fin count → QuarticMeanField n M)
local notation "J" => (quarticFeedbackBase m (nativeGridFeedbackDepth n r) l.castSucc+2)

private theorem installedNormalMeanCoefficient :
    (((raw₀).mean l).coefficient : ℝ) =
      ((Fintype.card «ι» * 2^n : ℕ) : ℝ) *
        ((normalMeanChartPrice L J : ℝ) *
          (normalMeanGeometryPrice n J (prices l).reserve (prices l).rows (prices l).frame *
            ((2:ℝ)^(J+1) * (carrierObservationCutoffPrice site.atlas (J+1) : ℝ)) *
            ((prices l).stress : ℝ))) *
        (((prices l).components : ℝ) * ((prices l).unit : ℝ)) := by
  dsimp only [NativeGridSeedCosts.withGridNormalMeans, PhysicalNormalMeanPrices.rate, normalMeanChartPrice]
  simp only [NNReal.coe_mul, NNReal.coe_pow] <;> push_cast <;> rfl

variable (slot : Fin count → (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (rank : Fin count → ℕ)
local notation "own" => (fun a : Fin count ↦ (slot a).val.1)
local notation "idx" => (fun a : Fin count ↦ (slot a).val.2)
variable («D» : let material := site.withMaterialPhases phase wave
    ∀ a, NormalMeanChart S (rank a) material.G (material.chart (slot a).val.1) material.slope)
  (H : ∀ a, NormalGridMeanMaterial (site.withMaterialPhases phase wave) o b (slot a).val.1 (slot a).val.2
    («D» a) (quarticFeedbackBase m (nativeGridFeedbackDepth n r) l.castSucc+2)
    ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩)
  (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (site.amplitude^(blockExponent r)) ≤ b)
local notation "mask" => (fun a : Fin count ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
  («D» a).domain («D» a).openDomain («D» a).inside)
local notation "old" => (fun a : Fin count ↦ («D» a).withPrimaryDifference (H a).difference
  ((physicalGridMask site.atlas site.center site.scale o b (own a) (idx a)) ∘ (((L).chart (own a)).symm : X → M))
  (H a).smooth (mask a).smooth (H a).supported)
local notation "Cs" => (fun a : Fin count ↦ physicalGridNormalMean L o b (own a) (idx a) («D» a) (H a).difference
  (H a).smooth (mask a).smooth (H a).supported)
local notation "unit" => (prices l).unit
local notation "expo" => ((1-3*((l.val+1:ℕ):ℝ))/2)

/-- The first normal mean is an actual term in the stage-one velocity and
Gram inventory of the parameters used by the physical grid. -/
theorem pricedGridParameters_mean0_loss (A : BufferedScalarAtlas «ι» n M)
    (windows : MixedPriceGeometry A) (book : NativeGridSeedCosts) :
    let params := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates book
    ((book.mean 0).loss : ℝ) * (params.β + params.η) ≤ 1/160 := by
  intro params
  let cost := book.physicalAtlasPrices A windows.window windows.closed windows.inside r m
  let buffered := fun i : Fin 3 ↦ (rates i).buffered
  let cuts := nativeGridCountRate «ι» n
  let d := nativeGridFeedbackDepth n r
  let seeds := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d buffered cost cuts
  let gram := quarticGramSeedRate (quarticFeedbackSourceOrder m d 1)
    (seeds.2 0) (seeds.2 1) (seeds.2 2) 1
  have meanVel : (cost.mean 0).loss ≤ (seeds.2 1).loss := le_max_left _ _
  have velGram : (seeds.2 1).loss ≤ gram.loss := by
    change _ ≤ max (0 + (seeds.2 0).loss + (seeds.2 1).loss)
      (0 + (seeds.2 1).loss + (seeds.2 0).loss)
    exact (le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ 0 + (seeds.2 0).loss from bot_le)).trans (le_max_left _ _)
  have stage : seeds.1 1 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m d 1) 1
      (cost.mask 1) (seeds.2 0) (seeds.2 1) (seeds.2 2) 1 :=
    prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d buffered cost cuts 1
  have gramFold : gram.loss ≤ (seeds.1 1).loss := by
    rw [stage]
    change gram.loss ≤ (0 + (cost.mask 1).loss) + max gram.loss gram.loss
    rw [max_self]
    exact le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ 0 + (cost.mask 1).loss from bot_le)
  have included : ((cost.mean 0).loss : ℝ) ≤ 3 * (cost.primaryCount.loss : ℝ) + ((seeds.1 1).loss : ℝ) := by
    have folded : ((cost.mean 0).loss : ℝ) ≤ ((seeds.1 1).loss : ℝ) := meanVel.trans (velGram.trans gramFold)
    linarith only [folded, cost.primaryCount.loss.property]
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m buffered cost cuts
  have fee := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ (1 : Fin 3))
  change (3 * (cost.primaryCount.loss : ℝ) + ((seeds.1 1).loss : ℝ)) * (params.β + params.η) ≤ 1/160 at fee
  exact (mul_le_mul_of_nonneg_right included (add_nonneg params.beta_pos.le params.eta_pos.le)).trans fee

/-- Pay the actual first-slot position sum from the same book that chose
the sampling exponents, including every observed order and the source loss. -/
theorem physicalGridNormalMean_position_movement
    (position : ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
      (((raw₀).mean 0).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ)*(L).δ^(-1:ℝ)) :
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    ∀ x : M, (Real.sqrt site.amplitude)^2 * (((grade+3:ℕ):ℝ) * ∑ a, ‖(means a).field x‖) ≤
      ((raw₀).meanMovement 0 : ℝ) * (site.amplitude^(1-1/40:ℝ) * (L).δ^(-1:ℝ)) := by
  intro grade x
  let C : ℝ≥0 := ((grade+3:ℕ):ℝ≥0) * ((raw₀).mean 0).coefficient
  let height := site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ)
  have cap : (C : ℝ) ≤ ((raw₀).meanMovement 0 : ℝ) :=
    raw.withGridNormalMeans_movement0 site.atlas win r m prices
  have loss := pricedGridParameters_mean0_loss (κ := κ) (q := q) (j := j) (β := β) (basis := basis)
    (r := r) (m := m) (rates := rates) site.atlas win raw₀
  have heightPaid : site.amplitude * height ≤ site.amplitude^(1-1/40:ℝ) := by
    calc
      site.amplitude * height = site.amplitude^(1 + -(((raw₀).mean 0).loss:ℝ)*τ) := by
        rw [Real.rpow_add site.positive, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [loss])
  have height0 : 0 ≤ height := Real.rpow_nonneg site.positive.le _
  have δ0 : 0 ≤ (L).δ^(-1:ℝ) := Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _
  rw [Real.sq_sqrt site.positive.le]
  calc
    _ ≤ site.amplitude * (((grade+3:ℕ):ℝ) * ((((raw₀).mean 0).coefficient:ℝ)*height*(L).δ^(-1:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (position x) (Nat.cast_nonneg _)) site.positive.le
    _ = (C : ℝ) * ((site.amplitude * height) * (L).δ^(-1:ℝ)) := by
      simp only [C,NNReal.coe_mul,NNReal.coe_natCast]
      ring
    _ ≤ _ := mul_le_mul cap (mul_le_mul_of_nonneg_right heightPaid δ0)
      (mul_nonneg (mul_nonneg site.positive.le height0) δ0) ((raw₀).meanMovement 0).property

/-- Discharge the actual stage's normal source from the uncut material
differences of its existing global summands. The original large
support and original position germ suffice. The output uses their
true mask support, with the preinstalled raw fee and the same means. -/
def SpatialNormalMeanSources.of_physicalGrid
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (supports : ∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' («D» a).support)
    (germs : ∀ a z, z ∈ («D» a).domain → (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 z] (old a).position)
    (floors : ∀ a, ((prices l).reserve:ℝ) ≤ (H a).lower)
    (rows : ∀ a, ∑ t,(H a).rowPrice t ≤ (prices l).rows)
    (frames : ∀ a, (H a).framePrice ≤ (prices l).frame)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components)
    (primitive : ∀ a, (H a).differencePrice ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) :
    SpatialNormalMeanSources (q := q) j β basis site phase wave r m rates raw₀ l.castSucc count means l := by
  classical
  have placed a := placedNormalMean_grid_support L o b (own a) (idx a) («D» a) (H a).difference (H a).smooth
    (mask a).smooth (H a).supported (means a) (supports a) (germs a)
  refine { owner := own
           rank := rank
           chart := Cs
           body := fun a ↦ (placed a).2.1.trans ((physicalGridMask_tsupport site.atlas site.center site.scale
             o b (own a) (idx a)).trans (carry (own a)))
           support := fun a ↦ (placed a).1
           kernel := fun a ↦ (H a).annihilates L o b (own a) (idx a) («D» a) small fit
           germ := fun a ↦ (placed a).2.2
           source := fun a ↦ (H a).sourcePrices L o b (own a) (idx a) («D» a) small fit
           price := ?_ }
  intro observer z _
  let B := (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo
  have B0 : 0 ≤ B := mul_nonneg (mul_nonneg (unit).2 (Real.rpow_nonneg site.positive.le _))
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  have fiber c : ∑ a ∈ Finset.univ.filter (fun a ↦ slot a = c),(H a).differencePrice ≤
      ((prices l).components:ℝ)*B :=
    normalMean_source_fiber_bound slot c (fun a ↦ (H a).differencePrice) B B0 _ (many c) (fun a _ ↦ primitive a)
  have priced := physicalGridNormalMean_local_prices L o b box enough slot rank «D» H small fit
    (prices l).reserve (prices l).rows (prices l).frame (prices l).stress (normalMeanChartPrice L J)
    (prices l).reserve.property (prices l).rows.2 (prices l).frame.2 (prices l).stress.2 (normalMeanChartPrice L J).2
    floors rows frames stress (((L).chart observer).symm z) _ (mul_nonneg (Nat.cast_nonneg _) B0) (fun c _ ↦ fiber c)
  apply priced.trans_eq
  have loss_read : ((raw₀).mean l).loss = (prices l).loss := rfl
  rw [installedNormalMeanCoefficient site phase wave r m raw prices l, loss_read]
  dsimp only [B, MixedPhysicalSite.withMaterialPhases]
  ring

local notation "cellSet" => (fun a : Fin count ↦ physicalGridSourceBody site.atlas site.center site.scale o b (own a) (idx a))
local notation "sampleSet" => (fun a : Fin count ↦ («D» a).support ∩ cellSet a)
local notation "ownerCut" => (fun a : Fin count ↦ physicalGridMask site.atlas site.center site.scale o b (own a) (idx a) ∘
  (((L).chart (own a)).symm : X → M))
local notation "gridFc" => (fun a : Fin count ↦ (L).G ∘ (((L).chart (own a)).symm : X → M))
local notation "gridCols" => (fun (a : Fin count) (t : Fin (rank a)) (z : X) ↦ («D» a).frame z (EuclideanSpace.single t 1))

include enough in
/-- Assemble the observed velocities on the existing material means. The old
book's unit allowance pays the original covector and its actual projected
kernel term in each component. Only the occupied cells enter the sum. -/
theorem materialGridMeanJets_of_physicalGrid_rowPart
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) («D» a).domain)
    (off : ∀ a z, z ∈ («D» a).domain → z ∉ («D» a).support → ownerCut a z = 0)
    (supports : ∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' («D» a).support)
    (germs : ∀ a z, z ∈ («D» a).domain → (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 z]
      ((«D» a).withPrimaryDifference (w a) (ownerCut a) (hw a) (mask a).smooth (off a)).position)
    (upper A B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (guards : ∀ a z, z ∈ sampleSet a → normalRowEntryMap (L).slope (gridFc a) (gridCols a) z ∈
      FirstJetClass.firstJets (upper a) (prices l).reserve)
    (rows : ∀ a t, WeightedJetBound (J+1) v (sampleSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (gridCols a t)) (row a t))
    (columns : ∀ a, JetBudget (J+1) v («D» a).domain (sampleSet a) («D» a).frame (prices l).frame)
    (source : ∀ a, WeightedJetBound (J+1) v (sampleSet a) (w a) (A a))
    (projection : ∀ a, WeightedJetBound (J+1) v (sampleSet a)
      (fun z ↦ metricKernelProjection ((«D» a).metric z) ((«D» a).row z)) (B a))
    (rowCap : ∀ a, ∑ t,row a t ≤ (prices l).rows)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) :
    MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means := by
  classical
  intro l' hslot
  have same : l' = l := Fin.ext (congrArg (fun x : Fin 3 ↦ x.val) hslot)
  subst l'
  intro observer z hz
  let x := ((L).chart observer).symm z
  let body := fun a : Fin count ↦ ((L).chart (own a)).symm '' sampleSet a
  let partition := physicalGridPartition site.atlas site.center site.scale o b box enough
  let debit := fun a ↦ A a+2^(J+1)*A a*B a
  let T : ℝ := normalMeanChartPrice L J
  let geo := normalMeanGeometryPrice n J (prices l).reserve (prices l).rows (prices l).frame
  let cutFee := (2:ℝ)^(J+1)*(carrierObservationCutoffPrice site.atlas (J+1):ℝ)
  let tariff := T*(geo*cutFee*(prices l).stress)
  let p := fun a ↦ normalMeanOccupiedPrice (body a) x (tariff*debit a)
  let single := (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo
  have geo0 : 0 ≤ geo := normalMeanGeometryPrice_nonneg (prices l).rows.2 (prices l).frame.2
  have cut0 : 0 ≤ cutFee := mul_nonneg (by positivity) (carrierObservationCutoffPrice site.atlas (J+1)).2
  have tariff0 : 0 ≤ tariff := mul_nonneg (normalMeanChartPrice L J).2
    (mul_nonneg (mul_nonneg geo0 cut0) (prices l).stress.2)
  have debit0 (a) : 0 ≤ debit a := add_nonneg (source a).1 (mul_nonneg
    (mul_nonneg (by positivity) (source a).1) (projection a).1)
  have single0 : 0 ≤ single := mul_nonneg (mul_nonneg (unit).2 (Real.rpow_nonneg site.positive.le _))
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  have carried (a) (hit : x ∈ body a) : slot a ∈ partition.fintsupport x := by
    apply (partition.mem_fintsupport_iff x _).mpr
    have subset : body a ⊆ tsupport (physicalGridMask site.atlas site.center site.scale o b (own a) (idx a)) := by
      exact (image_mono (Set.inter_subset_right : sampleSet a ⊆ cellSet a)).trans
        (physicalGridSourceBody_inverse_image L o b (own a) (idx a)).le

    exact subset hit
  have fiber c : ∑ a ∈ Finset.univ.filter (fun a ↦ slot a = c),debit a ≤ ((prices l).components:ℝ)*single :=
    normalMean_source_fiber_bound slot c debit single single0 _ (many c) (fun a _ ↦ primitive a)
  have sum := normalMean_sum_by_cells slot (partition.fintsupport x) body x carried
    (fun a ↦ tariff*debit a) debit tariff (((prices l).components:ℝ)*single) tariff0 debit0
    (fun _ ↦ le_rfl) (fun c _ ↦ fiber c)
  have card := (physicalGridPartition_spec site.atlas site.center site.scale o b box enough).2.2.1 x
  have occupied : ∑ a,p a ≤ ((Fintype.card «ι»*2^n:ℕ):ℝ)*(tariff*(((prices l).components:ℝ)*single)) :=
    sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card)
      (mul_nonneg tariff0 (mul_nonneg (Nat.cast_nonneg _) single0)))
  have prepaid : ∑ a,p a ≤ (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
    apply occupied.trans_eq
    have loss_read : ((raw₀).mean l).loss = (prices l).loss := rfl
    rw [installedNormalMeanCoefficient site phase wave r m raw prices l, loss_read]
    dsimp only [tariff,T,geo,cutFee,single]
    ring

  have p0 (a) : 0 ≤ p a := by
    by_cases hit : x ∈ body a
    · simpa only [p,normalMeanOccupiedPrice,if_pos hit] using mul_nonneg tariff0 (debit0 a)
    · simp only [p,normalMeanOccupiedPrice,if_neg hit,le_rfl]
  have hd : 0 < (L).δ := Real.rpow_pos_of_pos site.positive _
  have wider : Real.sqrt (L).δ ≤ (v:ℝ) := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    change blockExponent r ≤ site.exponent
    rw [width]
    linarith only [(P₀).beta_pos]
  refine ⟨fun a ↦ p a/(v:ℝ),normalMean_source_prices_pay _ (l.val+1) site.positive hd (v).property
    wider p p0 prepaid,?_⟩
  intro a t ht
  by_cases hit : x ∈ body a
  · have observed := physicalGridNormalMean_rowPart_observed L o b (own a) (idx a) («D» a) J v small fit
      (w a) (hw a) (off a) (row a) (prices l).reserve.property (guards a) (rows a) (columns a)
      (source a) (projection a) (means a) (supports a) (germs a) (carry (own a)) observer z hz t ht
    have geoCap : normalMeanGeometryPrice n J (prices l).reserve (∑ t,row a t) (prices l).frame ≤ geo :=
      normalMeanGeometryPrice_mono (prices l).reserve.property le_rfl
        (Finset.sum_nonneg (fun t _ ↦ (rows a t).1)) (rowCap a) (prices l).frame.2 le_rfl
    have rateCap := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right geoCap cut0) (stress a) (norm_nonneg (normalMeanStressReader («D» a).stress)) (mul_nonneg geo0 cut0))
      (normalMeanChartPrice L J).2
    refine observed.trans ?_
    change _ ≤ p a / (v:ℝ)
    rw [show p a = tariff*debit a by simp only [p,normalMeanOccupiedPrice,if_pos hit]]
    calc
      _ = (T*(normalMeanGeometryPrice n J (prices l).reserve (∑ t,row a t) (prices l).frame*
          cutFee*‖normalMeanStressReader («D» a).stress‖))*debit a/(v:ℝ) := by
        dsimp only [T,cutFee,debit,MixedPhysicalSite.withMaterialPhases]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rateCap (debit0 a)) (v).property.le
  · have placed := placedNormalMean_grid_support L o b (own a) (idx a) («D» a) (w a) (hw a)
      (mask a).smooth (off a) (means a) (supports a) (germs a)
    have outside : x ∉ tsupport (means a).field := fun h ↦ hit (placed.1 h)
    rw [placedNormalMean_zero_off L (means a) observer z hz outside t,norm_zero,mul_zero]
    simp only [p,normalMeanOccupiedPrice,if_neg hit,zero_div,le_rfl]

include enough in
/-- The values of the same placed fields obey the purchased mean price at
every physical point. The sum counts the occupied cells and the source
multiplicity of each cell. -/
theorem physicalGridNormalMean_rowPart_value_sum
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) («D» a).domain)
    (off : ∀ a z, z ∈ («D» a).domain → z ∉ («D» a).support → ownerCut a z = 0)
    (supports : ∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' («D» a).support)
    (germs : ∀ a z, z ∈ («D» a).domain → (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 z]
      ((«D» a).withPrimaryDifference (w a) (ownerCut a) (hw a) (mask a).smooth (off a)).position)
    (upper A B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (guards : ∀ a z, z ∈ sampleSet a → normalRowEntryMap (L).slope (gridFc a) (gridCols a) z ∈
      FirstJetClass.firstJets (upper a) (prices l).reserve)
    (rows : ∀ a t, WeightedJetBound (J+1) v (sampleSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (gridCols a t)) (row a t))
    (columns : ∀ a, JetBudget (J+1) v («D» a).domain (sampleSet a) («D» a).frame (prices l).frame)
    (source : ∀ a, WeightedJetBound (J+1) v (sampleSet a) (w a) (A a))
    (projection : ∀ a, WeightedJetBound (J+1) v (sampleSet a)
      (fun z ↦ metricKernelProjection ((«D» a).metric z) ((«D» a).row z)) (B a))
    (rowCap : ∀ a, ∑ t,row a t ≤ (prices l).rows)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) :
    ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
      (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  classical
  intro x
  let body := fun a : Fin count ↦ ((L).chart (own a)).symm '' sampleSet a
  let partition := physicalGridPartition site.atlas site.center site.scale o b box enough
  let debit := fun a ↦ A a+2^(J+1)*A a*B a
  let T : ℝ := normalMeanChartPrice L J
  let geo := normalMeanGeometryPrice n J (prices l).reserve (prices l).rows (prices l).frame
  let cutFee := (2:ℝ)^(J+1)*(carrierObservationCutoffPrice site.atlas (J+1):ℝ)
  let tariff := T*(geo*cutFee*(prices l).stress)
  let single := (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo
  have geo0 : 0 ≤ geo := normalMeanGeometryPrice_nonneg (prices l).rows.2 (prices l).frame.2
  have cut0 : 0 ≤ cutFee := mul_nonneg (by positivity) (carrierObservationCutoffPrice site.atlas (J+1)).2
  have tariff0 : 0 ≤ tariff := mul_nonneg (normalMeanChartPrice L J).2
    (mul_nonneg (mul_nonneg geo0 cut0) (prices l).stress.2)
  have debit0 (a) : 0 ≤ debit a := add_nonneg (source a).1 (mul_nonneg
    (mul_nonneg (by positivity) (source a).1) (projection a).1)
  have single0 : 0 ≤ single := mul_nonneg (mul_nonneg (unit).2 (Real.rpow_nonneg site.positive.le _))
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  have carried (a) (hit : x ∈ body a) : slot a ∈ partition.fintsupport x := by
    apply (partition.mem_fintsupport_iff x _).mpr
    have subset : body a ⊆ tsupport (physicalGridMask site.atlas site.center site.scale o b (own a) (idx a)) := by
      exact (image_mono (Set.inter_subset_right : sampleSet a ⊆ cellSet a)).trans
        (physicalGridSourceBody_inverse_image L o b (own a) (idx a)).le

    exact subset hit
  have fiber c : ∑ a ∈ Finset.univ.filter (fun a ↦ slot a = c),debit a ≤ ((prices l).components:ℝ)*single :=
    normalMean_source_fiber_bound slot c debit single single0 _ (many c) (fun a _ ↦ primitive a)
  let localFee := fun a ↦ T*(normalMeanGeometryPrice n J (prices l).reserve (∑ t,row a t)
    (prices l).frame*cutFee*‖normalMeanStressReader («D» a).stress‖)*debit a
  have each (a : Fin count) : localFee a ≤ tariff*debit a := by
    have geoCap : normalMeanGeometryPrice n J (prices l).reserve (∑ t,row a t) (prices l).frame ≤ geo :=
      normalMeanGeometryPrice_mono (prices l).reserve.property le_rfl
        (Finset.sum_nonneg (fun t _ ↦ (rows a t).1)) (rowCap a) (prices l).frame.2 le_rfl
    have rateCap := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right geoCap cut0) (stress a) (norm_nonneg (normalMeanStressReader («D» a).stress)) (mul_nonneg geo0 cut0))
      (normalMeanChartPrice L J).2
    exact mul_le_mul_of_nonneg_right rateCap (debit0 a)
  have localValues (a : Fin count) : ‖(means a).field x‖ ≤ normalMeanOccupiedPrice (body a) x (localFee a) :=
    physicalGridNormalMean_rowPart_value L o b (own a) (idx a) («D» a) J v small fit
      (w a) (hw a) (off a) (row a) (prices l).reserve.property (guards a) (rows a) (columns a)
      (source a) (projection a) (means a) (supports a) (germs a) x
  have sum := normalMean_sum_by_cells slot (partition.fintsupport x) body x carried
    localFee debit tariff (((prices l).components:ℝ)*single) tariff0 debit0 each (fun c _ ↦ fiber c)
  have card := (physicalGridPartition_spec site.atlas site.center site.scale o b box enough).2.2.1 x
  calc
    _ ≤ ∑ a,normalMeanOccupiedPrice (body a) x (localFee a) := Finset.sum_le_sum (fun a _ ↦ localValues a)
    _ ≤ ((partition.fintsupport x).card:ℝ)*(tariff*(((prices l).components:ℝ)*single)) := sum
    _ ≤ ((Fintype.card «ι»*2^n:ℕ):ℝ)*(tariff*(((prices l).components:ℝ)*single)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card)
        (mul_nonneg tariff0 (mul_nonneg (Nat.cast_nonneg _) single0))
    _ = _ := by
      have loss_read : ((raw₀).mean l).loss = (prices l).loss := rfl
      rw [installedNormalMeanCoefficient site phase wave r m raw prices l, loss_read]
      dsimp only [tariff,T,geo,cutFee,single]
      ring

include enough in
/-- Place the grid means of the given covectors and pay their velocities.
The same fields realize the original chart positions and the strain of
the covectors after subtracting their values on the metric row kernels. -/
theorem exists_placed_physicalGrid_rowPart_meanJets
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) («D» a).domain)
    (off : ∀ a z, z ∈ («D» a).domain → z ∉ («D» a).support → ownerCut a z = 0)
    (upper A B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (guards : ∀ a z, z ∈ sampleSet a → normalRowEntryMap (L).slope (gridFc a) (gridCols a) z ∈
      FirstJetClass.firstJets (upper a) (prices l).reserve)
    (rows : ∀ a t, WeightedJetBound (J+1) v (sampleSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (gridCols a t)) (row a t))
    (columns : ∀ a, JetBudget (J+1) v («D» a).domain (sampleSet a) («D» a).frame (prices l).frame)
    (source : ∀ a, WeightedJetBound (J+1) v (sampleSet a) (w a) (A a))
    (projection : ∀ a, WeightedJetBound (J+1) v (sampleSet a)
      (fun z ↦ metricKernelProjection ((«D» a).metric z) ((«D» a).row z)) (B a))
    (rowCap : ∀ a, ∑ t,row a t ≤ (prices l).rows)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) :
    let C := fun a : Fin count ↦ physicalGridNormalMean L o b (own a) (idx a) («D» a)
      (w a) (hw a) (mask a).smooth (off a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := («D» a).stress.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection ((«D» a).metric y) ((«D» a).row y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' sampleSet a ∧
        (∀ y ∈ («D» a).domain, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) («D» a).domain (read a) ∧
        ∀ y ∈ («D» a).domain, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means := by
  classical
  intro C read
  have atlas (a : Fin count) : (L).chart (own a) ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas ((L).atlas.smoothChart (own a)) ((L).center (own a)) (L).scale
  choose means supports germs using fun a : Fin count ↦ (C a).exists_placed (atlas a)
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ (L).G :=
    contMDiff_const_rescale (L).reference (L).smooth ((L).scale:ℝ)⁻¹
  refine ⟨means,?_,?_⟩
  · intro a
    let R := RealizedNormalMean.rowPartChart (C a)
    have reading : NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) («D» a).domain
        (fun u t y ↦ R.forcing y (R.stress.symm (symmetricSquareProduct X u t))) :=
      NormalMeanReading.active R Subset.rfl (fun y hy ↦ ((germs a y hy).eq_of_nhds).trans
        (RealizedNormalMean.rowPartChart_position (C a) y hy).symm)
        (fun y _ q hq ↦ RealizedNormalMean.rowPartChart_annihilates (C a) (z := y) q hq)
    have rowEq : (fun u t y ↦ R.forcing y (R.stress.symm (symmetricSquareProduct X u t))) = read a := by
      funext u t y
      let ξ := («D» a).stress.symm (symmetricSquareProduct X u t)
      let proj := metricKernelProjection ((«D» a).metric y) ((«D» a).row y)
      change -(ownerCut a y*w a y ξ) - -(ownerCut a y*w a y (proj ξ)) =
        -(ownerCut a y*(w a y ξ-w a y (proj ξ)))
      ring
    rw [rowEq] at reading
    exact ⟨supports a,germs a,reading,reading.eq_strain smooth (atlas a) (L).slope_ne («D» a).openDomain⟩
  · exact materialGridMeanJets_of_physicalGrid_rowPart (q := q) (j := j) (β := β) (basis := basis)
      (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (rates := rates) (raw := raw)
      (prices := prices) (o := o) (b := b) (box := box) (enough := enough) (l := l) (count := count)
      (means := means) (slot := slot) (rank := rank) («D» := «D») (small := small) (fit := fit) width carry w hw off
      (fun a ↦ (supports a).trans (image_mono Set.inter_subset_left)) germs
      upper A B row guards rows columns source projection rowCap stress many primitive

include enough in
/-- The same placed grid means realize their local row readings, their
purchased velocity jets and the global sum of their position norms. -/
theorem exists_placed_physicalGrid_rowPart_meanJets_with_position
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) («D» a).domain)
    (off : ∀ a z, z ∈ («D» a).domain → z ∉ («D» a).support → ownerCut a z = 0)
    (upper A B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (guards : ∀ a z, z ∈ sampleSet a → normalRowEntryMap (L).slope (gridFc a) (gridCols a) z ∈
      FirstJetClass.firstJets (upper a) (prices l).reserve)
    (rows : ∀ a t, WeightedJetBound (J+1) v (sampleSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (gridCols a t)) (row a t))
    (columns : ∀ a, JetBudget (J+1) v («D» a).domain (sampleSet a) («D» a).frame (prices l).frame)
    (source : ∀ a, WeightedJetBound (J+1) v (sampleSet a) (w a) (A a))
    (projection : ∀ a, WeightedJetBound (J+1) v (sampleSet a)
      (fun z ↦ metricKernelProjection ((«D» a).metric z) ((«D» a).row z)) (B a))
    (rowCap : ∀ a, ∑ t,row a t ≤ (prices l).rows)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) :
    let C := fun a : Fin count ↦ physicalGridNormalMean L o b (own a) (idx a) («D» a)
      (w a) (hw a) (mask a).smooth (off a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := («D» a).stress.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection ((«D» a).metric y) ((«D» a).row y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' sampleSet a ∧
        (∀ y ∈ («D» a).domain, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) («D» a).domain (read a) ∧
        ∀ y ∈ («D» a).domain, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  classical
  intro C read
  obtain ⟨means,placed,velocity⟩ := exists_placed_physicalGrid_rowPart_meanJets (q := q)
    (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    («D» := «D») (small := small) (fit := fit) width carry w hw off upper A B row
    guards rows columns source projection rowCap stress many primitive
  refine ⟨means,placed,velocity,?_⟩
  exact physicalGridNormalMean_rowPart_value_sum (q := q) (j := j) (β := β) (basis := basis)
    (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (rates := rates) (raw := raw)
    (prices := prices) (o := o) (b := b) (box := box) (enough := enough) (l := l) (count := count)
    (means := means) (slot := slot) (rank := rank) («D» := «D») (small := small) (fit := fit)
    carry w hw off (fun a ↦ (placed a).1.trans (image_mono Set.inter_subset_left))
    (fun a ↦ (placed a).2.1) upper A B row guards rows columns source projection rowCap stress many primitive

include enough in
/-- Build and place the means from the actual physical geometry at the
coarse width. The frame price is the product of the two original operator
prices; no preconstructed mean chart or placed position is required. -/
theorem exists_placed_physicalSourceRow_meanJets
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ R_B : Fin count → ℝ) (R₀ F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ a) (R_B a) (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀ a:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*
      (physicalRieszProjectionPrice (k := rank a) j (J+1) (R₀ a) (R_B a):ℝ) ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) :
    let charts := fun a ↦ physicalSourceRowNormalMeanChart L o b (own a) (idx a) j (Ω a)
      (openDomain a) (inside a) (buffered a) (frame a) (strength a) (geometry a)
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means := by
  classical
  intro charts cuts outside C read
  let B := fun a ↦ (physicalRieszProjectionPrice (k := rank a) j (J+1) (R₀ a) (R_B a):ℝ)
  have projection (a) : WeightedJetBound (J+1) v (cellSet a)
      (fun z ↦ metricKernelProjection (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) z)) (B a) :=
    physicalRieszProjectionPrice_spec (k := rank a) j (J+1) (R₀ a) (R_B a) v (Ω a) (cellSet a)
      (L).slope (Δ a) (cG a) (G₀ a) (F₀ a) (E₀ a) (gridFc a) (frame a) (strength a)
      (openDomain a) (buffered a) (smallDelta a) (geometry a)
  let row := fun (a : Fin count) (_ : Fin (rank a)) ↦ max (rowZero a:ℝ) ((R₀ a:ℝ)*Δ a)
  let upper := fun a ↦ ‖bilinearEntries n‖*∑ _ : Fin (rank a),(rowZero a:ℝ)
  have shapes (a) : PhysicalShapeRowSource (L).slope (prices l).reserve (gridFc a)
      (frame a) (strength a) (Ω a) :=
    ⟨(prices l).reserve.property,fun z hz ↦ (geometry a).smooth.contDiffAt ((openDomain a).mem_nhds hz),floor a⟩
  have guards (a) (z) (hz : z ∈ cellSet a) : normalRowEntryMap (L).slope (gridFc a)
      (physicalShapeColumns (frame a) (strength a)) z ∈ FirstJetClass.firstJets (upper a) (prices l).reserve :=
    (shapes a).entryClass_of_row_values (buffered a hz) (fun _ ↦ (rowZero a:ℝ)) (fun t ↦ values a t z hz)
  have rows (a) (t : Fin (rank a)) : WeightedJetBound (J+1) v (cellSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t)) (row a t) :=
    (geometry a).shapeRow_jets (ell := v) (fun _ ↦ (rowZero a:ℝ)) (fun _ ↦ (rowZero a).2) (values a) t
  have rowCap' (a) : ∑ t,row a t ≤ (prices l).rows := by
    simpa only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using rowCap a
  have columns (a) : JetBudget (J+1) v (charts a).domain
      ((charts a).support ∩ cellSet a) (charts a).frame (prices l).frame := by
    have paid := (geometry a).strengthenedFrame_jets (ell := v) (openDomain a) (buffered a) (F₀ a).2 (E₀ a).2
    refine ⟨paid.2.1,(prices l).frame.2,?_⟩
    intro d hd z hz
    exact (paid.2.2.2 d hd z hz.1).trans (frameCap a)
  obtain ⟨means,placed,paid⟩ := exists_placed_physicalGrid_rowPart_meanJets
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    («D» := charts) (small := small) (fit := fit) width carry w hw outside upper A B row
    (fun a z hz ↦ guards a z hz.1)
    (fun a t ↦ ⟨(rows a t).1,fun d hd z hz ↦ (rows a t).2 d hd z hz.1⟩) columns
    (fun a ↦ ⟨(source a).1,fun d hd z hz ↦ (source a).2 d hd z hz.1⟩)
    (fun a ↦ ⟨(projection a).1,fun d hd z hz ↦ (projection a).2 d hd z hz.1⟩)
    rowCap' (fun _ ↦ stress) many primitive
  refine ⟨means,?_,paid⟩
  intro a
  exact ⟨((placed a).1).trans (image_mono Set.inter_subset_left),
    (placed a).2.1,(placed a).2.2.1,(placed a).2.2.2⟩

include enough in
/-- Place and pay the grid means from the lower synthesis bound on each sampled cell. -/
theorem exists_placed_menuSourceRow_meanJets_with_position_on_samples
    (sourceMenu : AtlasSourceMetricMenu site.atlas S)
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ R_B : Fin count → ℝ) (R₀ F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ a) (R_B a) (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ cellSet a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀ a:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components) :
    let menu := sourceMenu.1
    let B := fun a : Fin count ↦ (physicalMetricMenuProjectionPrice (k := rank a) j (J+1) (R₀ a) (R_B a)
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
    (∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) →
    let family := fun a : Fin count ↦ physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  classical
  intro menu B primitive family charts cuts outside C read
  have scale : (v:ℝ)*((L).scale:ℝ) ≤ 1 := mul_le_one₀ (fit.trans small) (L).scale.property.le (L).smallScale
  have metric_eq (a : Fin count) : (charts a).metric =
      fun z ↦ menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • z) :=
    (family a).2.1
  have projection (a : Fin count) : WeightedJetBound (J+1) v (cellSet a)
      (fun z ↦ metricKernelProjection ((charts a).metric z)
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) z)) (B a) :=
    physicalMetricMenuProjectionPrice_spec (k := rank a) j (J+1) (R₀ a) (R_B a)
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive
      (own a) ((L).center (own a)) (L).scale v (Ω a) (cellSet a) (charts a).metric
      (L).slope (Δ a) (cG a) (G₀ a) (F₀ a) (E₀ a) (gridFc a) (frame a) (strength a)
      scale (openDomain a) (buffered a) (family a).2.2.1 (family a).2.2.2
      (fun z _ ↦ congrArg (fun H : X → S ≃L[ℝ] StrongDual ℝ S ↦ (H z).toContinuousLinearMap) (metric_eq a))
      (smallDelta a) (geometry a)
  let row := fun (a : Fin count) (_ : Fin (rank a)) ↦ max (rowZero a:ℝ) ((R₀ a:ℝ)*Δ a)
  let upper := fun a ↦ ‖bilinearEntries n‖*∑ _ : Fin (rank a),(rowZero a:ℝ)
  have guards (a) (z) (hz : z ∈ cellSet a) : normalRowEntryMap (L).slope (gridFc a)
      (physicalShapeColumns (frame a) (strength a)) z ∈ FirstJetClass.firstJets (upper a) (prices l).reserve :=
    physicalSourceRow_entryClass (physicalShapeColumns (frame a) (strength a)) z
      (fun _ ↦ (rowZero a:ℝ)) (fun t ↦ values a t z hz) (floor a z hz)
  have rows (a) (t : Fin (rank a)) : WeightedJetBound (J+1) v (cellSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t)) (row a t) :=
    (geometry a).shapeRow_jets (ell := v) (fun _ ↦ (rowZero a:ℝ)) (fun _ ↦ (rowZero a).2) (values a) t
  have rowCap' (a) : ∑ t,row a t ≤ (prices l).rows := by
    simpa only [row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using rowCap a
  have columns (a) : JetBudget (J+1) v (charts a).domain
      ((charts a).support ∩ cellSet a) (charts a).frame (prices l).frame := by
    have paid := (geometry a).strengthenedFrame_jets (ell := v) (openDomain a) (buffered a) (F₀ a).2 (E₀ a).2
    refine ⟨paid.2.1,(prices l).frame.2,?_⟩
    intro d hd z hz
    exact (paid.2.2.2 d hd z hz.1).trans (frameCap a)
  obtain ⟨means,placed,paid,position⟩ := exists_placed_physicalGrid_rowPart_meanJets_with_position
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    («D» := charts) (small := small) (fit := fit) width carry w hw outside upper A B row
    (fun a z hz ↦ guards a z hz.1)
    (fun a t ↦ ⟨(rows a t).1,fun d hd z hz ↦ (rows a t).2 d hd z hz.1⟩) columns
    (fun a ↦ ⟨(source a).1,fun d hd z hz ↦ (source a).2 d hd z hz.1⟩)
    (fun a ↦ ⟨(projection a).1,fun d hd z hz ↦ (projection a).2 d hd z hz.1⟩)
    rowCap' (fun _ ↦ stress) many primitive
  refine ⟨means,?_,paid,position⟩
  intro a
  refine ⟨((placed a).1).trans (image_mono Set.inter_subset_left),(placed a).2.1,?_⟩
  have domain_read : (charts a).domain = Ω a := rfl
  have stress_read : (charts a).stress = j := rfl
  have row_read : (charts a).row = physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) := rfl
  simpa only [read,metric_eq a,domain_read,stress_read,row_read] using (placed a).2.2

include enough in
/-- Place and pay the grid means for one atlas menu. Each projection
uses the original chart metric at the affine image of the physical point. -/
theorem exists_placed_menuSourceRow_meanJets_with_position
    (sourceMenu : AtlasSourceMetricMenu site.atlas S)
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ R_B : Fin count → ℝ) (R₀ F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ a) (R_B a) (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀ a:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components) :
    let menu := sourceMenu.1
    let B := fun a : Fin count ↦ (physicalMetricMenuProjectionPrice (k := rank a) j (J+1) (R₀ a) (R_B a)
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
    (∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) →
    let family := fun a : Fin count ↦ physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  exact exists_placed_menuSourceRow_meanJets_with_position_on_samples
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    (small := small) (fit := fit) sourceMenu width carry Ω openDomain inside buffered frame strength
    Δ cG G₀ R_B R₀ F₀ E₀ geometry smallDelta frameCap w hw rowZero values
    (fun a z hz ↦ floor a z (buffered a hz)) A source rowCap stress many

include enough in
/-- Place and pay the grid means of the prescribed metric. Each projection
uses the original chart metric at the affine image of the physical point. -/
theorem exists_placed_prescribedSourceRow_meanJets_with_position
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (anchor : «ι» → M) (parent : ∀ h, ((L).atlas.chart h).source ⊆ (chartAt X (anchor h)).source)
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ R_B : Fin count → ℝ) (R₀ F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ a) (R_B a) (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀ a:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components) :
    let menu := (BufferedScalarAtlas.prescribedStressMetricMenu (L).atlas g (fun _ : «ι» ↦ j) anchor parent).1
    let B := fun a : Fin count ↦ (physicalMetricMenuProjectionPrice (k := rank a) j (J+1) (R₀ a) (R_B a)
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
    (∀ a, A a+2^(J+1)*A a*B a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) →
    let family := fun a : Fin count ↦ physicalSourceRowPrescribedMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) anchor parent (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  let solution := BufferedScalarAtlas.prescribedStressMetricMenu (L).atlas g (fun _ : «ι» ↦ j) anchor parent
  exact exists_placed_menuSourceRow_meanJets_with_position
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    (small := small) (fit := fit) ⟨solution.1,solution.2.1,solution.2.2.1⟩ width carry Ω openDomain inside buffered frame strength
    Δ cG G₀ R_B R₀ F₀ E₀ geometry smallDelta frameCap w hw rowZero values floor A source rowCap stress many

include enough in
/-- A common menu price pays for all occupied ranks using the row lower bound on each sampled cell. -/
theorem exists_placed_menuSourceRow_meanJets_with_uniform_price_on_samples
    (sourceMenu : AtlasSourceMetricMenu site.atlas S)
    (R₀ : ℝ≥0) (R_B : ℝ)
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) R₀ R_B (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ cellSet a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components) :
    let menu := sourceMenu.1
    let B := (uniformPhysicalMetricMenuProjectionPrice j (J+1) R₀ R_B
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
    (∀ a, (cellSet a).Nonempty → A a+2^(J+1)*A a*B ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) →
    let family := fun a : Fin count ↦ physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  classical
  intro menu B primitive
  let charge := fun a : Fin count ↦ if (cellSet a).Nonempty then A a else 0
  have source' (a : Fin count) : WeightedJetBound (J+1) v (cellSet a) (w a) (charge a) := by
    by_cases hit : (cellSet a).Nonempty
    · simpa only [charge,if_pos hit] using source a
    · refine ⟨by simp [charge,hit],?_⟩
      intro d hd z hz
      exact (hit ⟨z,hz⟩).elim
  let localPrice := fun a : Fin count ↦ (physicalMetricMenuProjectionPrice (k := rank a) j (J+1) R₀ R_B
    menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
  have bill (a : Fin count) : charge a+2^(J+1)*charge a*localPrice a ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo := by
    by_cases hit : (cellSet a).Nonempty
    · obtain ⟨z,hz⟩ := hit
      have dim := (geometry a).rank_le_finrank (buffered a hz)
      have cap : localPrice a ≤ B := by
        exact_mod_cast physicalMetricMenuProjectionPrice_le_uniform (k := rank a) j (J+1) R₀ R_B
          menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive dim
      simp only [charge,if_pos (show (cellSet a).Nonempty from ⟨z,hz⟩)]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (mul_nonneg (by positivity) (source a).1))).trans
        (primitive a ⟨z,hz⟩)
    · simp only [charge,if_neg hit,mul_zero,zero_mul,add_zero]
      exact mul_nonneg (mul_nonneg (unit).2 (Real.rpow_nonneg site.positive.le _))
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
  exact exists_placed_menuSourceRow_meanJets_with_position_on_samples
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    (small := small) (fit := fit) sourceMenu width carry Ω openDomain inside buffered frame strength
    Δ cG G₀ (fun _ ↦ R_B) (fun _ ↦ R₀) F₀ E₀ geometry smallDelta frameCap w hw rowZero values
    floor charge source' rowCap stress many bill

include enough in
/-- With common terminal row and right-inverse bounds, one menu price
covers the ranks of all occupied cells. Empty cells have zero sampled charge. -/
theorem exists_placed_menuSourceRow_meanJets_with_uniform_price
    (sourceMenu : AtlasSourceMetricMenu site.atlas S)
    (R₀ : ℝ≥0) (R_B : ℝ)
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) R₀ R_B (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components) :
    let menu := sourceMenu.1
    let B := (uniformPhysicalMetricMenuProjectionPrice j (J+1) R₀ R_B
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
    (∀ a, (cellSet a).Nonempty → A a+2^(J+1)*A a*B ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) →
    let family := fun a : Fin count ↦ physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  exact exists_placed_menuSourceRow_meanJets_with_uniform_price_on_samples
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    (small := small) (fit := fit) sourceMenu R₀ R_B width carry Ω openDomain inside buffered frame strength
    Δ cG G₀ F₀ E₀ geometry smallDelta frameCap w hw rowZero values
    (fun a z hz ↦ floor a z (buffered a hz)) A source rowCap stress many

include enough in
/-- With common terminal row and right-inverse bounds, one menu price
covers the ranks of all occupied cells. Empty cells have zero sampled charge. -/
theorem exists_placed_prescribedSourceRow_meanJets_with_uniform_price
    (g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (anchor : «ι» → M) (parent : ∀ h, ((L).atlas.chart h).source ⊆ (chartAt X (anchor h)).source)
    (R₀ : ℝ≥0) (R_B : ℝ)
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target)
    (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (F₀ E₀ : Fin count → ℝ≥0)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) R₀ R_B (F₀ a) (E₀ a))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (frameCap : ∀ a, (2:ℝ)^(J+1)*(F₀ a:ℝ)*(E₀ a:ℝ) ≤ (prices l).frame)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (rowZero : Fin count → ℝ≥0)
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ rowZero a)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), (prices l).reserve*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (A : Fin count → ℝ)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (A a))
    (rowCap : ∀ a, (rank a:ℝ)*max (rowZero a:ℝ) ((R₀:ℝ)*Δ a) ≤ (prices l).rows)
    (stress : ‖normalMeanStressReader j‖ ≤ (prices l).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices l).components) :
    let menu := (BufferedScalarAtlas.prescribedStressMetricMenu (L).atlas g (fun _ : «ι» ↦ j) anchor parent).1
    let B := (uniformPhysicalMetricMenuProjectionPrice j (J+1) R₀ R_B
      menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
    (∀ a, (cellSet a).Nonempty → A a+2^(J+1)*A a*B ≤
      (unit:ℝ)*site.amplitude^(-((prices l).loss:ℝ)*τ)*(L).δ^expo) →
    let family := fun a : Fin count ↦ physicalSourceRowPrescribedMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) anchor parent (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((raw₀).mean l).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean l).loss:ℝ)*τ)*(L).δ^expo := by
  let solution := BufferedScalarAtlas.prescribedStressMetricMenu (L).atlas g (fun _ : «ι» ↦ j) anchor parent
  exact exists_placed_menuSourceRow_meanJets_with_uniform_price
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank)
    (small := small) (fit := fit) ⟨solution.1,solution.2.1,solution.2.2.1⟩ R₀ R_B width carry Ω openDomain inside buffered frame strength
    Δ cG G₀ F₀ E₀ geometry smallDelta frameCap w hw rowZero values floor A source rowCap stress many

/-- Price the two normal mean grades before selecting a state or a grid.
The uncut material source pays both its value and its metric-kernel projection. -/
def PhysicalNormalMeanPrices.of_menuSourceRows
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (order blockGrade : ℕ)
    (menu : CompactSourceMetricMenu «ι» S n)
    (α : Fin 2 → Pos) (zeroPrice rowsPrice framePrice strengthPrice sourceUnit sourceLoss : Fin 2 → ℝ≥0)
    (multiplicity : Fin 2 → ℕ) (band : Fin 2) : PhysicalNormalMeanPrices :=
  let N := quarticFeedbackBase blockGrade (nativeGridFeedbackDepth n order) band.castSucc+2+1
  let lower : Pos := ⟨(α band:ℝ)/4,div_pos (α band).property (by norm_num)⟩
  let projection := uniformPhysicalMetricMenuProjectionPrice tensor N (rowsPrice band)
    (physicalShapeRieszPrice tensor/(lower:ℝ)) menu.domain menu.samples menu.openDomain menu.compact
    menu.inside menu.metric menu.smooth menu.positive
  { reserve := lower
    rows := ⟨(Module.finrank ℝ S:ℝ)*max (zeroPrice band:ℝ) (rowsPrice band:ℝ),
      mul_nonneg (Nat.cast_nonneg _) ((zeroPrice band).2.trans (le_max_left ..))⟩
    frame := ⟨(2:ℝ)^N*(framePrice band:ℝ)*(strengthPrice band:ℝ),by positivity⟩
    stress := ‖normalMeanStressReader tensor‖₊
    «unit» := ⟨(sourceUnit band:ℝ)*(1+(2:ℝ)^N*(projection:ℝ)),by positivity⟩
    loss := sourceLoss band
    components := multiplicity band }

/-- The preferred-frame instance of the two-grade menu purchase. -/
def PhysicalNormalMeanPrices.of_prescribedSourceRows
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (order blockGrade : ℕ) (atlas : BufferedScalarAtlas «ι» n M)
    (metric : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (origin : «ι» → M) (parent : ∀ h, (atlas.chart h).source ⊆ (chartAt X (origin h)).source)
    (α : Fin 2 → Pos) (zeroPrice rowsPrice framePrice strengthPrice sourceUnit sourceLoss : Fin 2 → ℝ≥0)
    (multiplicity : Fin 2 → ℕ) (band : Fin 2) : PhysicalNormalMeanPrices :=
  PhysicalNormalMeanPrices.of_menuSourceRows tensor order blockGrade
    (BufferedScalarAtlas.prescribedStressMetricMenu atlas metric (fun _ : «ι» ↦ tensor) origin parent).1
    α zeroPrice rowsPrice framePrice strengthPrice sourceUnit sourceLoss multiplicity band

/-- The actual-chart instance of the two-grade menu purchase. -/
def PhysicalNormalMeanPrices.of_actualSourceRows
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (order blockGrade : ℕ) (atlas : BufferedScalarAtlas «ι» n M)
    (metric : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _))
    (α : Fin 2 → Pos) (zeroPrice rowsPrice framePrice strengthPrice sourceUnit sourceLoss : Fin 2 → ℝ≥0)
    (multiplicity : Fin 2 → ℕ) (band : Fin 2) : PhysicalNormalMeanPrices :=
  PhysicalNormalMeanPrices.of_menuSourceRows tensor order blockGrade
    (BufferedScalarAtlas.actualChartStressMetricMenu atlas metric (fun _ : «ι» ↦ tensor)).1
    α zeroPrice rowsPrice framePrice strengthPrice sourceUnit sourceLoss multiplicity band

section MenuTerminalMeanPrices
variable (sourceMenu : AtlasSourceMetricMenu site.atlas S)
  (α : Fin 2 → Pos) (Czero R₀ F₀ E₀ sourceUnit sourceLoss : Fin 2 → ℝ≥0) (components : Fin 2 → ℕ)
local notation "terminalPrices" => PhysicalNormalMeanPrices.of_menuSourceRows j r m sourceMenu.1
  α Czero R₀ F₀ E₀ sourceUnit sourceLoss components
local notation "purchasedCosts" => raw.withGridNormalMeans site.atlas win r m terminalPrices
local notation "purchasedParameters" => pricedGridParameters (κ := κ) (q := q) j β basis site.atlas win r m rates purchasedCosts
local notation "purchasedLossScale" => ((purchasedParameters).β+(purchasedParameters).η)
local notation "terminalFloor" => ((α l:ℝ)/4)
local notation "terminalInverse" => (physicalShapeRieszPrice j/terminalFloor)
local notation "materialCharge" => ((sourceUnit l:ℝ)*site.amplitude^(-(sourceLoss l:ℝ)*purchasedLossScale)*(L).δ^expo)

include enough in
/-- The purchased material book gives one family of means from a row lower bound on each sampled cell. -/
theorem exists_placed_prepaid_menuSourceRow_meanJets_on_samples
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ l) terminalInverse (F₀ l) (E₀ l))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero l)
    (floor : ∀ a z, z ∈ cellSet a → ∀ t : E (rank a), terminalFloor*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) materialCharge)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components l) :
    let menu := sourceMenu.1
    let family := fun a : Fin count ↦ physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((purchasedCosts).mean l).coefficient:ℝ)*site.amplitude^(-(((purchasedCosts).mean l).loss:ℝ)*purchasedLossScale)*(L).δ^expo := by
  classical
  intro menu
  let cellΔ := fun a : Fin count ↦ if (cellSet a).Nonempty then Δ a else 0
  let cellZero := fun a : Fin count ↦ if (cellSet a).Nonempty then Czero l else 0
  have geom (a : Fin count) : PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (cellΔ a) (J+1) (cG a) (G₀ a) (R₀ l) terminalInverse (F₀ l) (E₀ l) := by
    by_cases live : (cellSet a).Nonempty
    · simpa only [cellΔ,if_pos live] using geometry a
    · exact {geometry a with rows := fun d h₁ hd z hz ↦ (live ⟨z,hz⟩).elim}
  have capΔ (a : Fin count) : cellΔ a ≤ 1 := by
    by_cases live : (cellSet a).Nonempty
    · simpa only [cellΔ,if_pos live] using smallDelta a
    · simp [cellΔ,live]
  have zeroValue (a : Fin count) (t : Fin (rank a)) (z : X) (hz : z ∈ cellSet a) :
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤
        cellZero a := by
    simpa only [cellZero,if_pos (show (cellSet a).Nonempty from ⟨z,hz⟩)] using values a t z hz
  have capRows (a : Fin count) : (rank a:ℝ)*max (cellZero a:ℝ) ((R₀ l:ℝ)*cellΔ a) ≤
      ((terminalPrices l).rows:ℝ) := by
    change (rank a:ℝ)*max (cellZero a:ℝ) ((R₀ l:ℝ)*cellΔ a) ≤
      (Module.finrank ℝ S:ℝ)*max (Czero l:ℝ) (R₀ l:ℝ)
    by_cases live : (cellSet a).Nonempty
    · obtain ⟨z,hz⟩ := live
      have rankBound : (rank a:ℝ) ≤ (Module.finrank ℝ S:ℝ) := by
        exact_mod_cast (geometry a).rank_le_finrank (buffered a hz)
      have rowBound : (R₀ l:ℝ)*Δ a ≤ R₀ l :=
        (mul_le_mul_of_nonneg_left (smallDelta a) (R₀ l).2).trans_eq (mul_one _)
      simp only [cellZero,cellΔ,if_pos (show (cellSet a).Nonempty from ⟨z,hz⟩)]
      exact mul_le_mul rankBound (max_le_max_left _ rowBound)
        ((Czero l).2.trans (le_max_left ..)) (Nat.cast_nonneg _)
    · simp only [cellZero,cellΔ,if_neg live,NNReal.coe_zero,mul_zero,max_self]
      exact mul_nonneg (Nat.cast_nonneg _) ((Czero l).2.trans (le_max_left ..))
  let B := (uniformPhysicalMetricMenuProjectionPrice j (J+1) (R₀ l) terminalInverse
    menu.domain menu.samples menu.openDomain menu.compact menu.inside menu.metric menu.smooth menu.positive : ℝ)
  have primitive (a : Fin count) (_ : (cellSet a).Nonempty) : materialCharge+2^(J+1)*materialCharge*B ≤
      ((terminalPrices l).unit:ℝ)*site.amplitude^(-(sourceLoss l:ℝ)*purchasedLossScale)*(L).δ^expo := by
    change materialCharge+2^(J+1)*materialCharge*B ≤
      ((sourceUnit l:ℝ)*(1+2^(J+1)*B))*site.amplitude^(-(sourceLoss l:ℝ)*purchasedLossScale)*(L).δ^expo
    exact le_of_eq (by ring)
  exact exists_placed_menuSourceRow_meanJets_with_uniform_price_on_samples
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := terminalPrices)
    (o := o) (b := b) (box := box) (enough := enough) (l := l) (count := count) (slot := slot)
    (rank := rank) (small := small) (fit := fit) sourceMenu (R₀ l) terminalInverse width carry
    Ω openDomain inside buffered frame strength cellΔ cG G₀ (fun _ ↦ F₀ l) (fun _ ↦ E₀ l)
    geom capΔ (fun _ ↦ le_rfl) w hw cellZero zeroValue floor (fun _ ↦ materialCharge) source
    capRows le_rfl many primitive

include enough in
/-- Apply the terminal bounds and the full material covector table to the
purchased book. A single choice gives the stress readings and both field estimates. -/
theorem exists_placed_prepaid_menuSourceRow_meanJets
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ l) terminalInverse (F₀ l) (E₀ l))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero l)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), terminalFloor*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) materialCharge)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components l) :
    let menu := sourceMenu.1
    let family := fun a : Fin count ↦ physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((purchasedCosts).mean l).coefficient:ℝ)*site.amplitude^(-(((purchasedCosts).mean l).loss:ℝ)*purchasedLossScale)*(L).δ^expo := by
  exact exists_placed_prepaid_menuSourceRow_meanJets_on_samples
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := sourceMenu) (α := α) (Czero := Czero) (R₀ := R₀)
    (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ geometry smallDelta w hw values
    (fun a z hz ↦ floor a z (buffered a hz)) source many

end MenuTerminalMeanPrices

section TerminalMeanPrices
variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
  (anchor : «ι» → M) (parent : ∀ h, (site.atlas.chart h).source ⊆ (chartAt (E n) (anchor h)).source)
  (α : Fin 2 → Pos) (Czero R₀ F₀ E₀ sourceUnit sourceLoss : Fin 2 → ℝ≥0) (components : Fin 2 → ℕ)
local notation "terminalPrices" => PhysicalNormalMeanPrices.of_prescribedSourceRows j r m site.atlas g anchor parent
  α Czero R₀ F₀ E₀ sourceUnit sourceLoss components
local notation "purchasedCosts" => raw.withGridNormalMeans site.atlas win r m terminalPrices
local notation "purchasedParameters" => pricedGridParameters (κ := κ) (q := q) j β basis site.atlas win r m rates purchasedCosts
local notation "purchasedLossScale" => ((purchasedParameters).β+(purchasedParameters).η)
local notation "terminalFloor" => ((α l:ℝ)/4)
local notation "terminalInverse" => (physicalShapeRieszPrice j/terminalFloor)
local notation "materialCharge" => ((sourceUnit l:ℝ)*site.amplitude^(-(sourceLoss l:ℝ)*purchasedLossScale)*(L).δ^expo)

include enough in
/-- Apply the terminal bounds and the full material covector table to the
purchased book. A single choice gives the stress readings and both field estimates. -/
theorem exists_placed_prepaid_prescribedSourceRow_meanJets
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ l) terminalInverse (F₀ l) (E₀ l))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero l)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), terminalFloor*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) materialCharge)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components l) :
    let menu := (BufferedScalarAtlas.prescribedStressMetricMenu (L).atlas g (fun _ : «ι» ↦ j) anchor parent).1
    let family := fun a : Fin count ↦ physicalSourceRowPrescribedMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) anchor parent (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((purchasedCosts).mean l).coefficient:ℝ)*site.amplitude^(-(((purchasedCosts).mean l).loss:ℝ)*purchasedLossScale)*(L).δ^expo := by
  let solution := BufferedScalarAtlas.prescribedStressMetricMenu site.atlas g (fun _ : «ι» ↦ j) anchor parent
  exact exists_placed_prepaid_menuSourceRow_meanJets
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := ⟨solution.1,solution.2.1,solution.2.2.1⟩) (α := α) (Czero := Czero) (R₀ := R₀)
    (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ geometry smallDelta w hw values floor source many

end TerminalMeanPrices

section ActualTerminalMeanPrices
variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
  (α : Fin 2 → Pos) (Czero R₀ F₀ E₀ sourceUnit sourceLoss : Fin 2 → ℝ≥0) (components : Fin 2 → ℕ)
local notation "terminalPrices" => PhysicalNormalMeanPrices.of_actualSourceRows j r m site.atlas g
  α Czero R₀ F₀ E₀ sourceUnit sourceLoss components
local notation "purchasedCosts" => raw.withGridNormalMeans site.atlas win r m terminalPrices
local notation "purchasedParameters" => pricedGridParameters (κ := κ) (q := q) j β basis site.atlas win r m rates purchasedCosts
local notation "purchasedLossScale" => ((purchasedParameters).β+(purchasedParameters).η)
local notation "terminalFloor" => ((α l:ℝ)/4)
local notation "terminalInverse" => (physicalShapeRieszPrice j/terminalFloor)
local notation "materialCharge" => ((sourceUnit l:ℝ)*site.amplitude^(-(sourceLoss l:ℝ)*purchasedLossScale)*(L).δ^expo)

include enough in
/-- Place the means on the original atlas with the actual inverse-chart stress metric.
The same mean fields carry their strain readings and both prepaid estimates. -/
theorem exists_placed_prepaid_actualSourceRow_meanJets
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] Y)
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ)
    (geometry : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
      (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ l) terminalInverse (F₀ l) (E₀ l))
    (smallDelta : ∀ a, Δ a ≤ 1)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a))
    (values : ∀ a t z, z ∈ cellSet a →
      ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero l)
    (floor : ∀ a z, z ∈ Ω a → ∀ t : E (rank a), terminalFloor*‖t‖ ≤
      ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (source : ∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) materialCharge)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components l) :
    let menu := (BufferedScalarAtlas.actualChartStressMetricMenu (L).atlas g (fun _ : «ι» ↦ j)).1
    let family := fun a : Fin count ↦ physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (geometry a)
    let charts := fun a : Fin count ↦ (family a).1
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (hw a) (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection
        (menu.metric (own a) ((L).center (own a)+((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a) ∧
        ∀ y ∈ Ω a, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := IM) (L).slope (L).G (means a).field) y = read a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts l.castSucc means ∧
      ∀ x : M, (∑ a, ‖(means a).field x‖) ≤
        (((purchasedCosts).mean l).coefficient:ℝ)*site.amplitude^(-(((purchasedCosts).mean l).loss:ℝ)*purchasedLossScale)*(L).δ^expo := by
  let solution := BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g (fun _ : «ι» ↦ j)
  exact exists_placed_prepaid_menuSourceRow_meanJets
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (l := l) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := ⟨solution.1,solution.2.1,solution.2.2.1⟩) (α := α) (Czero := Czero) (R₀ := R₀)
    (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ geometry smallDelta w hw values floor source many

end ActualTerminalMeanPrices


end Consumer

section FiniteLawCubicSource
variable {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
variable {Θ Param I₀ : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param] [Fintype I₀]
variable (A : GrowingPrimaryMenu I₀ Param n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν : ℝ) (hν : 0 ≤ ν)
local notation "ρ₀" => (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : Pos)
variable (source : Θ → «ι») (center : Θ → E n) (spatial : Θ → {s : ℝ // 0 < s}) (parameter : Θ → Param)
  (target : ∀ t, primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center t) (spatial t) ⊆ (site.chart (source t)).target)
  (window : ∀ t, (site.chart (source t)).symm '' primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center t) (spatial t) ⊆ site.window (source t))
local notation "origin₀" => (fun t ↦ A.material site (source t) (parameter t) (center t) (spatial t) ρ₀ (target t) (window t))
variable {radius : ℝ} (cells : MeanSamplingCells Θ radius) (law : Measure Θ) [IsFiniteMeasure law]
  (pick : Fin cells.count → Θ) (intensity : Θ → ℝ) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
local notation "L₀" => site.withMaterialPhases phase wave
local notation "wave₀" => (fun i : Fin cells.count ↦ ((spatial (pick i)):ℝ)^2)
local notation "G₀" => ((FixedGaussianMaterial.family origin₀).reweight intensity)
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
variable (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
  (count : ForcingSeedRate) (atom freq : ℝ≥0)
local notation "d₀" => nativeGridFeedbackDepth n r
local notation "ord₀" => quarticFeedbackOrder m d₀
local notation "win₀" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₀" => cost.withSpatialGaussian site.atlas win₀ r m count atom (A.positionPrice (ord₀+1)) freq
local notation "rates₀" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buf₀" => (fun i : Fin 3 ↦ (rates₀ i).buffered)
local notation "Q₀" => (raw₀).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "P₀" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas win₀ r m rates₀ raw₀
local notation "c₀" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m d₀ buf₀ Q₀ (nativeGridCountRate «ι» n) P₀
local notation "book₀" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u m d₀ buf₀ Q₀ (nativeGridCountRate «ι» n)
local notation "f₀" => commonMaterialMeshFraction j β u inverse kernel raw₀ site.atlas
local notation "limit₀" => commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel raw₀ site.atlas win₀ r m
variable {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → E (criticalDim n)} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}

include hν in
/-- On one sampled finite law the cubic step requires only its selected words.
The same history has zero cubic mean and supplies the normalized fourth source,
together with the quartic packet prices of the original primary. -/
theorem PhysicalIterationStandard.exists_spatial_quartic_of_finite_law_with_zero_cubic_mean_and_locations
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells law pick G₀ wave₀ L₀ m d₀ K₀ E₀)
    (cover : MixedPrimaryCover L₀ (primary.components cells law pick G₀ wave₀).selected)
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₀) (width : site.exponent = blockExponent r+2*(P₀).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (owner : ∀ i, cover.source i = source (pick i)) (bodies : ∀ i, cover.body i = (origin₀ (pick i)).body)
    (letters : ∀ i, phase (.inl i.val) = (origin₀ (pick i)).extension.phase)
    (waves : ∀ i, wave (.inl i.val) = wave₀ i)
    (x : Fin cells.count → ℝ) (radii : ∀ i, ((spatial (pick i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (bands : ∀ i, x i = blockExponent r ∨ x i = blockExponent r+2*(P₀).β)
    (membership : ∀ i, parameter (pick i) ∈ A.parameters)
    (many : cover.countRate ≤ count.coefficient) (loss : (cover.loss:ℝ) ≤ (count.loss:ℝ)*((P₀).β+(P₀).η))
    (mass : ∀ i, cells.weight law i*intensity (pick i) ≤ (atom:ℝ)^2)
    (frequency : ∀ i, ‖(A.mark (parameter (pick i))).frequency‖ ≤ freq)
    (block : TransferBlock) :
    let U := (primary.components cells law pick G₀ wave₀).selected
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₀ m d₀ buf₀ c₀ count.coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (P₀).detLoss f₀ ∧ (b:ℝ) ≤ 1 ∧
       (∀ y, y = blockExponent r ∨ y = blockExponent r+2*(P₀).β → Real.sqrt (site.amplitude^y) ≤ b) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L₀ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m d₀ i) (site.amplitude^(P₀).detLoss) ((raw₀).det i) stencil) ∧
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel raw₀ site phase wave r m o b box U cover →
        ∃ H : SpatialQuarticHistory (q := q) j β u site phase wave r m inverse raw₀ box U cover,
          let pack := H.family j β u site phase wave r m inverse raw₀ box U cover
          SelectedGridWordLocations site o b box H.second.cut H.second.words ∧
          SelectedGridWordLocations site o b box H.third.cut H.third.words ∧
          SelectedGridWordLocations site o b box H.fourth.cut H.fourth.words ∧
          pack.field 0 = (cells.weightField law pick G₀ wave₀).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (L₀).obs a → Nonempty (QuarticPacketPrices pack (L₀).demand (L₀).reference
            ((L₀).chart a) z block m (Real.sqrt site.amplitude) (L₀).σ site.amplitude (L₀).δ)) := by
  intro U total budget
  obtain ⟨b,equal,small,fit,chooseBox⟩ := std.exists_common_material_grid j β u inverse kernel raw₀ L₀ m same exp cap
  refine ⟨b,equal,small,fit,?_⟩
  intro o
  obtain ⟨box,stencil,purchase⟩ := chooseBox o
  refine ⟨box,stencil,(physicalGridPartition_spec site.atlas site.center site.scale o b box stencil).2.2.1,purchase,?_⟩
  intro «D»
  have first (i : Fin 3) (y : ℝ) (hy : y = blockExponent r ∨ y = blockExponent r+2*(P₀).β)
      (a : «ι») (z : X) (hz : z ∈ (L₀).obs a) :
      let v : Pos := ⟨Real.sqrt (site.amplitude^y), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (L₀).observedVelocityWindow U a (quarticFeedbackSourceOrder m d₀ i) v ((book₀).2 0) ((P₀).β+(P₀).η) 0 z :=
    A.window_of_cover site ν hν source center spatial parameter target window cells law pick intensity phase wave primary
      cover owner bodies letters waves ord₀ _ (quarticFeedbackSourceOrder_le m d₀ i)
      (blockExponent r) (P₀).β (P₀).η (blockExponent_pos r).le (P₀).beta_pos.le (P₀).eta_pos.le x radii bands y hy
      membership count atom freq _ many loss mass frequency (returnedVelocityAtlasBudget_covers L₀ m d₀ i) a z hz
  have limits := commonMaterialGridCap_spec (κ := Key) (q := q) j β u inverse kernel raw₀ site.atlas win₀ r m
  have build (V Z : Weight) (i : Fin 3)
      (M₀ : CommonGridMaterialData (q := q) j β u inverse kernel raw₀ site phase wave r m o b box U cover V Z i) :=
    CommonGridMaterialData.install j β u inverse kernel raw₀ site phase wave r m o b box U cover V Z i M₀ stencil (purchase i)
  have smallCap := cap.trans limits.2.2.2
  have fourth := commonMaterialGridCap_fourth_price (κ := Key) (q := q)
    j β u inverse kernel raw₀ site.atlas win₀ r m site.positive cap
  obtain ⟨s,hs,t,ht,cubicZero,v,hv,gs,gt,gv⟩ :=
    exists_selected_history_with_zero_cubic_mean_and_geometry j β u site phase wave r m rates₀ raw₀
      o b box stencil U cover small fit width smallCap many loss carried first
      (build _ _ _ «D».first) rfl «D».secondWords (fun s t hs ht zero ↦ by
        have priced := MaterialGridReturn.normalized_fourth_tensor_of_modes
          j β u site phase wave r m rates₀ raw₀ box U cover s t hs ht.1
          width smallCap many loss rfl (first 2)
        have regular := MaterialGridReturn.normalized_fourth_tensor_regular_of_modes
          j β u site phase wave r m rates₀ raw₀ box U cover s t hs ht.1
          width smallCap many loss rfl (first 2)
        refine («D».third s t hs ht zero (fun a z hz ↦ ?_) regular).map (build _ _ _)
        obtain ⟨O,opened,hit,targetO,jet⟩ := priced a z hz
        exact ⟨O,opened,hit,targetO,jet.increase fourth⟩)
  let H : SpatialQuarticHistory (q := q) j β u site phase wave r m inverse raw₀ box U cover := ⟨s,hs,t,ht,v,hv⟩
  obtain ⟨W,chosen,price⟩ := QuarticComponentSolve.exists_weight (primary.components cells law pick G₀ wave₀).componentSolve
  have samePrimary : W = U.weight := chosen
  subst W
  exact ⟨H,gs,gt,gv,rfl,cubicZero,quarticPackets_of_prepaid_grid_history j β u site phase wave r m rates₀ raw₀ box U cover
    s t v block K₀ E₀ price many budget⟩

include hν in
/-- Retain the finite-law packet and prices of the located history. -/
theorem PhysicalIterationStandard.exists_spatial_quartic_of_finite_law_with_zero_cubic_mean
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells law pick G₀ wave₀ L₀ m d₀ K₀ E₀)
    (cover : MixedPrimaryCover L₀ (primary.components cells law pick G₀ wave₀).selected)
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₀) (width : site.exponent = blockExponent r+2*(P₀).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (owner : ∀ i, cover.source i = source (pick i)) (bodies : ∀ i, cover.body i = (origin₀ (pick i)).body)
    (letters : ∀ i, phase (.inl i.val) = (origin₀ (pick i)).extension.phase)
    (waves : ∀ i, wave (.inl i.val) = wave₀ i)
    (x : Fin cells.count → ℝ) (radii : ∀ i, ((spatial (pick i)):ℝ) = Real.sqrt (site.amplitude^(x i)))
    (bands : ∀ i, x i = blockExponent r ∨ x i = blockExponent r+2*(P₀).β)
    (membership : ∀ i, parameter (pick i) ∈ A.parameters)
    (many : cover.countRate ≤ count.coefficient) (loss : (cover.loss:ℝ) ≤ (count.loss:ℝ)*((P₀).β+(P₀).η))
    (mass : ∀ i, cells.weight law i*intensity (pick i) ≤ (atom:ℝ)^2)
    (frequency : ∀ i, ‖(A.mark (parameter (pick i))).frequency‖ ≤ freq)
    (block : TransferBlock) :
    let U := (primary.components cells law pick G₀ wave₀).selected
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₀ m d₀ buf₀ c₀ count.coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (P₀).detLoss f₀ ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L₀ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m d₀ i) (site.amplitude^(P₀).detLoss) ((raw₀).det i) stencil) ∧
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel raw₀ site phase wave r m o b box U cover →
        ∃ H : SpatialQuarticHistory (q := q) j β u site phase wave r m inverse raw₀ box U cover,
          let pack := H.family j β u site phase wave r m inverse raw₀ box U cover
          pack.field 0 = (cells.weightField law pick G₀ wave₀).field ∧ pack.mean 2 = 0 ∧
          ∀ a z, z ∈ (L₀).obs a → Nonempty (QuarticPacketPrices pack (L₀).demand (L₀).reference
            ((L₀).chart a) z block m (Real.sqrt site.amplitude) (L₀).σ site.amplitude (L₀).δ)) := by

  intro U total budget
  obtain ⟨b,hb,_,_,all⟩ := PhysicalIterationStandard.exists_spatial_quartic_of_finite_law_with_zero_cubic_mean_and_locations
    (q := q) (A := A) (site := site) (ν := ν) (hν := hν) (source := source) (center := center)
    (spatial := spatial) (parameter := parameter) (target := target) (window := window)
    (cells := cells) (law := law) (pick := pick) (intensity := intensity) (phase := phase) (wave := wave)
    (j := j) (β := β) (u := u) (r := r) (m := m) (inverse := inverse) (kernel := kernel) (cost := cost)
    (count := count) (atom := atom) (freq := freq) primary cover std same exp cap width carried
    owner bodies letters waves x radii bands membership many loss mass frequency block budget
  refine ⟨b,hb,?_⟩
  intro o
  obtain ⟨box,stencil,card,purchase,solve⟩ := all o
  refine ⟨box,stencil,card,purchase,?_⟩
  intro sources
  obtain ⟨H,_,_,_,field,zero,prices⟩ := solve sources
  exact ⟨H,field,zero,prices⟩

end FiniteLawCubicSource

#print axioms PhysicalIterationStandard.exists_spatial_quartic_of_finite_law_with_zero_cubic_mean_and_locations
#print axioms PhysicalIterationStandard.exists_spatial_quartic_of_finite_law_with_zero_cubic_mean

section LatticeCubicSource
variable {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Key" => (ℕ ⊕ ℕ)
variable {C Tag Θ V₁ I₁ Param : Type*} {N : ℕ} [Fintype C] [Fintype Tag] [Fintype I₁]
  [MeasurableSpace Θ] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
  {μ : C → Measure Θ} {φ : C → Θ → V₁}
variable (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
local notation "index₁" => spatialPrimaryIndex C N
local notation "K₁" => Fintype.card (C × Fin N)

variable (A : GrowingPrimaryMenu I₁ Param n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν δ : ℝ)
local notation "ρ₁" => (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : Pos)
local notation "space₁" => (fun _ : C ↦ site.amplitude^((n:ℝ)*δ))
local notation "χ₁" => (fun y : X ↦ A.cutoff (site.amplitude^ν • y))
variable (source : C → «ι») (center : C → E n) (radius : C → {s : ℝ // 0 < s}) (param : C → Θ → Param)
local notation "body₁" => (fun c : C ↦ primaryCutoffBody χ₁ (center c) (radius c))
variable (target : ∀ c, primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y))
    (center c) (radius c) ⊆ (site.chart (source c)).target)
  (window : ∀ c, (site.chart (source c)).symm '' primaryCutoffBody
    (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c) ⊆ site.window (source c))
local notation "D₁" => (fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) ρ₁ (target c) (window c))
variable (intensity : C → Θ → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ) (oldWave : (ℕ ⊕ ℕ) → ℝ)
local notation "G₁" => (fun c : C ↦ (FixedGaussianMaterial.family (D₁ c)).reweight (intensity c))
local notation "cells₁" => fixedLabelCells K₁
local notation "law₁" => spatialPrimaryLaw R space₁
local notation "rawField₁" => spatialPrimaryRaw R G₁
local notation "width₁" => (fun (c : C) (_ : Fin N) ↦ (radius c:ℝ)^2)
local notation "chosenWave₁" => (fun i : Fin K₁ ↦ width₁ (index₁ i).1 (index₁ i).2)
local notation "node₁" => (fun i : Fin K₁ ↦ (R (index₁ i).1).node (index₁ i).2)
local notation "letters₁" => spatialPrimaryRegister (fun i : Fin K₁ ↦ (D₁ (index₁ i).1 (node₁ i)).extension.phase) other
local notation "waves₁" => spatialPrimaryRegister chosenWave₁ oldWave
local notation "L₁" => site.withMaterialPhases letters₁ waves₁
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F)
  (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts) (cost : NativeGridSeedCosts)
  (haloPrice overlapLoss atom freq : ℝ≥0)
local notation "d₁" => nativeGridFeedbackDepth n r
local notation "count₁" => primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss
local notation "win₁" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₁" => cost.withSpatialGaussian site.atlas win₁ r m count₁ atom (A.positionPrice (quarticFeedbackOrder m d₁+1)) freq
local notation "rates₁" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "buf₁" => (fun i : Fin 3 ↦ (rates₁ i).buffered)
local notation "Q₁" => (raw₁).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "P₁" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁
local notation "c₁" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m d₁ buf₁ Q₁ (nativeGridCountRate «ι» n) P₁
local notation "τ₁" => (⟨(P₁).β+(P₁).η,add_nonneg (P₁).beta_pos.le (P₁).eta_pos.le⟩ : ℝ≥0)
local notation "f₁" => commonMaterialMeshFraction j β u inverse kernel raw₁ site.atlas
local notation "limit₁" => commonMaterialGridCap (κ := Key) (q := q) j β u inverse kernel raw₁ site.atlas win₁ r m
variable {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → E (criticalDim n)} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}

/-- The lattice atoms and their angular nodes supply the primary field on the common
grid. Its cubic step uses the selected words, and the same history retains the vanishing
cubic mean, all three purchases and the quartic prices. -/
theorem PhysicalIterationStandard.exists_spatial_lattice_quartic_with_zero_cubic_mean_and_locations
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells₁ law₁ id rawField₁ chosenWave₁ L₁ m d₁ K₀ E₀)
    (tag : C → Tag) (owner : Tag → «ι») (owners : ∀ c, source c = owner (tag c))
    (gridOrigin : Tag → X) (mesh : Tag → Pos) (latticeIndex : C → Fin n → ℤ)
    (unique : Injective fun c ↦ (tag c,latticeIndex c))
    (halo : ∀ c, ∀ y ∈ body₁ c, ∀ i,
      |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) i| ≤
        (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*(τ₁:ℝ))))
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₁) (width : site.exponent = blockExponent r+2*(P₁).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ)
    (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (block : TransferBlock) :
    let U := (primary.components cells₁ law₁ id rawField₁ chosenWave₁).selected
    let cover := spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
      intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary
      tag owner owners gridOrigin mesh latticeIndex unique halo
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf₁ c₁ (count₁).coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (P₁).detLoss f₁ ∧ (b:ℝ) ≤ 1 ∧
       (∀ y, y = blockExponent r ∨ y = blockExponent r+2*(P₁).β → Real.sqrt (site.amplitude^y) ≤ b) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L₁ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m d₁ i) (site.amplitude^(P₁).detLoss) ((raw₁).det i) stencil) ∧
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel raw₁ site letters₁ waves₁ r m o b box U cover →
        ∃ H : SpatialQuarticHistory (q := q) j β u site letters₁ waves₁ r m inverse raw₁ box U cover,
          let pack := H.family j β u site letters₁ waves₁ r m inverse raw₁ box U cover
          SelectedGridWordLocations site o b box H.second.cut H.second.words ∧
          SelectedGridWordLocations site o b box H.third.cut H.third.words ∧
          SelectedGridWordLocations site o b box H.fourth.cut H.fourth.words ∧
          pack.field 0 = ∑ c,Real.sqrt (space₁ c) • ((R c).weightField (G₁ c) (width₁ c)).field ∧
          pack.mean 2 = 0 ∧ ∀ a z, z ∈ (L₁).obs a → Nonempty (QuarticPacketPrices pack (L₁).demand (L₁).reference
            ((L₁).chart a) z block m (Real.sqrt site.amplitude) (L₁).σ site.amplitude (L₁).δ)) := by
  intro U cover total budget
  let s := fun i : Fin K₁ ↦ source (index₁ i).1
  let ctr := fun i : Fin K₁ ↦ center (index₁ i).1
  let rad := fun i : Fin K₁ ↦ radius (index₁ i).1
  let par := fun i : Fin K₁ ↦ param (index₁ i).1 (node₁ i)
  let strength := fun i : Fin K₁ ↦ intensity (index₁ i).1 (node₁ i)
  have many : cover.countRate ≤ (count₁).coefficient := le_rfl
  have loss : (cover.loss:ℝ) ≤ ((count₁).loss:ℝ)*((P₁).β+(P₁).η) := le_rfl
  obtain ⟨b,hb,small,fit,all⟩ := PhysicalIterationStandard.exists_spatial_quartic_of_finite_law_with_zero_cubic_mean_and_locations
    (q := q) (A := A) (site := site) (ν := ν) (hν := hν) (source := s) (center := ctr)
    (spatial := rad) (parameter := par) (target := fun i ↦ target (index₁ i).1)
    (window := fun i ↦ window (index₁ i).1) (cells := cells₁) (law := law₁) (pick := id)
    (intensity := strength) (phase := letters₁) (wave := waves₁) (j := j) (β := β) (u := u)
    (r := r) (m := m) (inverse := inverse) (kernel := kernel) (cost := cost)
    (count := count₁) (atom := atom) (freq := freq) primary cover
    std same exp cap width carried (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun i ↦ spatialPrimaryRegister_hit _ _ i) (fun i ↦ spatialPrimaryRegister_hit _ _ i)
    (fun i ↦ x (index₁ i).1) (fun i ↦ radii _) (fun i ↦ bands _) (fun i ↦ members _ _)
    many loss (spatialPrimary_atom_intensity R site.positive site.small hδ intensity atom intensities)
    (fun i ↦ directions _ _) block budget
  refine ⟨b,hb,small,fit,?_⟩
  intro o
  obtain ⟨box,stencil,card,purchase,solve⟩ := all o
  refine ⟨box,stencil,card,purchase,?_⟩
  intro primitive
  obtain ⟨H,gs,gt,gv,field,cubicZero,prices⟩ := solve primitive
  refine ⟨H,gs,gt,gv,field.trans ?_,cubicZero,prices⟩
  exact spatialPrimaryWeight_field R space₁ (fun _ ↦ Real.rpow_nonneg site.positive.le _) G₁ width₁

/-- Project the located lattice history to its packet and finite-law field. -/
theorem PhysicalIterationStandard.exists_spatial_lattice_quartic_with_zero_cubic_mean
    {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts cells₁ law₁ id rawField₁ chosenWave₁ L₁ m d₁ K₀ E₀)
    (tag : C → Tag) (owner : Tag → «ι») (owners : ∀ c, source c = owner (tag c))
    (gridOrigin : Tag → X) (mesh : Tag → Pos) (latticeIndex : C → Fin n → ℤ)
    (unique : Injective fun c ↦ (tag c,latticeIndex c))
    (halo : ∀ c, ∀ y ∈ body₁ c, ∀ i,
      |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) i| ≤
        (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*(τ₁:ℝ))))
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale B metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (cap : site.amplitude ≤ limit₁) (width : site.exponent = blockExponent r+2*(P₁).β)
    (carried : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ)
    (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (block : TransferBlock) :
    let U := (primary.components cells₁ law₁ id rawField₁ chosenWave₁).selected
    let cover := spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
      intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary
      tag owner owners gridOrigin mesh latticeIndex unique halo
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf₁ c₁ (count₁).coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (B r).ε (P₁).detLoss f₁ ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ i : Fin 3, PhysicalGridSelectedPurchase (q := q) L₁ o b box j β u (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m d₁ i) (site.amplitude^(P₁).detLoss) ((raw₁).det i) stencil) ∧
      (CommonGridFourthSourceStages (q := q) j β u inverse kernel raw₁ site letters₁ waves₁ r m o b box U cover →
        ∃ H : SpatialQuarticHistory (q := q) j β u site letters₁ waves₁ r m inverse raw₁ box U cover,
          let pack := H.family j β u site letters₁ waves₁ r m inverse raw₁ box U cover
          pack.field 0 = ∑ c,Real.sqrt (space₁ c) • ((R c).weightField (G₁ c) (width₁ c)).field ∧
          pack.mean 2 = 0 ∧ ∀ a z, z ∈ (L₁).obs a → Nonempty (QuarticPacketPrices pack (L₁).demand (L₁).reference
            ((L₁).chart a) z block m (Real.sqrt site.amplitude) (L₁).σ site.amplitude (L₁).δ)) := by

  intro U cover total budget
  obtain ⟨b,hb,_,_,all⟩ := PhysicalIterationStandard.exists_spatial_lattice_quartic_with_zero_cubic_mean_and_locations
    (q := q) (R := R) (A := A) (site := site) (ν := ν) (δ := δ) (source := source) (center := center)
    (radius := radius) (param := param) (target := target) (window := window) (intensity := intensity)
    (other := other) (oldWave := oldWave) (j := j) (β := β) (u := u) (r := r) (m := m)
    (inverse := inverse) (kernel := kernel) (cost := cost) (haloPrice := haloPrice) (overlapLoss := overlapLoss)
    (atom := atom) (freq := freq) primary tag owner owners gridOrigin mesh latticeIndex unique halo
    std same exp cap width carried hν hδ x radii bands members intensities directions block budget
  refine ⟨b,hb,?_⟩
  intro o
  obtain ⟨box,stencil,card,purchase,solve⟩ := all o
  refine ⟨box,stencil,card,purchase,?_⟩
  intro sources
  obtain ⟨H,_,_,_,field,zero,prices⟩ := solve sources
  exact ⟨H,field,zero,prices⟩

end LatticeCubicSource

#print axioms PhysicalIterationStandard.exists_spatial_lattice_quartic_with_zero_cubic_mean_and_locations
#print axioms PhysicalIterationStandard.exists_spatial_lattice_quartic_with_zero_cubic_mean


#print axioms PhysicalIterationStandard.common_material_mesh_bounds
#print axioms physicalMixedSite_sourceComparison
#print axioms exists_terminal_sourceRowGeometry_at_mean_scale
#print axioms exists_physicalMixedSite_terminal_sourceRowGeometry
#print axioms exists_physicalMixedSite_terminal_sourceRowGeometry_of_history
#print axioms placedNormalMean_grid_support
#print axioms NormalGridMeanMaterial.sourcePrices
#print axioms NativeGridSeedCosts.withGridNormalMeans_movement0
#print axioms NativeGridSeedCosts.withGridNormalMeans_movement_mono
#print axioms pricedGridParameters_mean0_loss
#print axioms physicalGridNormalMean_position_movement
#print axioms PhysicalNormalMeanPrices.of_prescribedSourceRows
#print axioms exists_placed_prepaid_prescribedSourceRow_meanJets
#print axioms physicalGridNormalMean_rowPart_observed
#print axioms physicalGridNormalMean_local_prices
#print axioms SpatialNormalMeanSources.of_physicalGrid
#print axioms materialGridMeanJets_of_physicalGrid_rowPart
#print axioms exists_placed_physicalGrid_rowPart_meanJets
#print axioms Smoothing.exists_bufferedScalarAtlas_with_parents
#print axioms physicalSourceRowNormalMeanChartWithMetric
#print axioms physicalSourceRowPrescribedMeanChart
#print axioms BufferedScalarAtlas.actualChartStressMetricMenu
#print axioms physicalSourceRowActualMeanChart
#print axioms physicalSourceRowPrescribedMeanChart_read
#print axioms physicalSourceRowPrescribed_material_read
#print axioms physicalSourceRowMenu_material_read
#print axioms physicalSourceRowActual_material_read
#print axioms physicalGrid_zeroMean_material_source
#print axioms exists_placed_prescribedSourceRow_meanJets_with_position
#print axioms exists_placed_prescribedSourceRow_meanJets_with_uniform_price
#print axioms Smoothing.exists_bufferedScalarAtlas_with_prescribedStressMetricMenu
#print axioms physicalSourceRowNormalMeanChart
#print axioms exists_placed_physicalSourceRow_meanJets
#print axioms physicalGridNormalMean_rowPart_value
#print axioms physicalGridNormalMean_rowPart_value_sum
#print axioms exists_placed_physicalGrid_rowPart_meanJets_with_position
#print axioms AtlasSourceMetricMenu
#print axioms physicalSourceRowMenuMeanChart
#print axioms exists_placed_menuSourceRow_meanJets_with_position_on_samples
#print axioms exists_placed_menuSourceRow_meanJets_with_position
#print axioms exists_placed_menuSourceRow_meanJets_with_uniform_price
#print axioms exists_placed_menuSourceRow_meanJets_with_uniform_price_on_samples
#print axioms PhysicalNormalMeanPrices.of_menuSourceRows
#print axioms PhysicalNormalMeanPrices.of_actualSourceRows
#print axioms exists_placed_prepaid_menuSourceRow_meanJets
#print axioms exists_placed_prepaid_menuSourceRow_meanJets_on_samples
#print axioms exists_placed_prepaid_actualSourceRow_meanJets
#print axioms exists_uniformLastWave_mixedSite_sourceRowGeometry_with_values
#print axioms PhysicalSourceRowGeometry.at_selected_width
#print axioms physicalGrid_effective_mask_read
#print axioms MaterialGridCarrierSource.of_terminal_mean_geometry
#print axioms terminalMaterialRowBooks
#print axioms MaterialGridCarrierSource.of_prepaid_terminal_mean_geometry
#print axioms PhysicalIterationStandard.exists_common_material_grid_of_terminal_rows
#print axioms physicalSourceRow_entryClass
end CriticalEmbedding.Convergence
end
