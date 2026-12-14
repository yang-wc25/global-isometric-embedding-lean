import CriticalEmbedding.Feedback.MeasuredRadialFailure
import CriticalEmbedding.Feedback.SamePointTaylorSign

/-!
# Signed Taylor values at the actual radial obstruction

The radial witness and the Taylor witness use the same adjusted failure.
The incoming source observation belongs to the same elected block family.
The added amplitude gate is fixed before the first state and every tail.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance signedRadialFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance signedRadialFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

private abbrev signedRadialMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev signedRadialMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev signedRadialMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] signedRadialMapNorm signedRadialMapSeminorm signedRadialMapSpace

private abbrev signedRadialMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev signedRadialMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := signedRadialMapNorm A B
  infer_instance

attribute [local instance 2300] signedRadialMapOpNorm signedRadialMapTopology

private abbrev signedRadialLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2450] signedRadialLinearSeminorm

private abbrev signedRadialSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] signedRadialSecondSeminorm


def MeasuredSignedRadialExecution (ag : BufferedScalarAtlas idx n M)
    (guard : ℝ) (hg : 0 < guard) (order : ℕ → ℕ) (ε : ℕ → Pos)
    (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag)
    (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096)
    (g : Reference.Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) : Prop :=
    let paid := nativeFirstGridBudget ag blocks request common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    ∀ c : idx → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
    let σ := (s:ℝ)*μ
    ∀ (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ)),
    let packet := ExecutedPacketFamily ag c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily ag c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      (∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap ag blocks clipped guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
      sys.raw 0 start first ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
      sys.Reached weights start 1 first ∧
      ((¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      let trace := prescribedFirstEdge packet start first
      let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦
        sys.Reached trace start r p ∧ sys.standard r p ∧
        p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low ag c s‖ < guard
      ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
        (finiteExitSystem ag c s hs blocks.block g Fstar σ β
          (finiteExitCap ag blocks tail guard hg) guard).Reached packet start r p ∧
        p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
        ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x))) ∧
      ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
      ∃ adjusted : ℕ → ℝ, (∀ r, 0 < adjusted r ∧ adjusted r ≤ tail r) ∧
      (∀ r, r ≤ 1 → adjusted r = tail r) ∧
      let clipped := fun r ↦ min (min (adjusted r) (common r)) h
      let cap := finiteExitCap ag blocks clipped guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
      sys.raw 0 start first ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
      sys.Reached weights start 1 first ∧
      ((¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      let trace := prescribedFirstEdge packet start first
      let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦ sys.Reached trace start r p ∧ sys.standard r p ∧
        p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low ag c s‖ < guard
      ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
        (finiteExitSystem ag c s hs blocks.block g Fstar σ β
          (finiteExitCap ag blocks adjusted guard hg) guard).Reached packet start r p ∧
        p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
        ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar σ i (β i) x) ∧
        (let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
        let b := p.width*p.amplitude^(blocks.block r).ε

        let offer := fun early late : ℝ ↦
          Real.sqrt (p.amplitude^(blockExponent r)) ≤ d ∧ d ≤ b ∧ b ≤ 1 ∧
          let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth
            μ hμ hμ₁ r (β r) (nonneg r) (fine r) p windows.phase windows.wavelength
          ∀ i : idx, ∀ ell : Pos, (ell:ℝ) ≤ b →
            let current := (site.scale:ℝ)⁻¹ •
              (site.reference ∘ ((site.chart i).symm : CriticalEmbedding.E n → M))
            let Hessian := site.slope⁻¹ • ShapeResponse.rawHessian current
            ForcingJet (order r) ell (site.chart i).target (site.obs i) Hessian
              (early+2+1+max 0 late) ∧
            ∀ j, j+1 ≤ order r →
              ForcingJet j ell (site.chart i).target (site.obs i)
                (fderiv ℝ Hessian) (early+2+1) ∧
              ∀ (center : CriticalEmbedding.E n) (body : Set (CriticalEmbedding.E n))
                (radius : ℝ), (ell:ℝ) ≤ radius →
                (∀ y ∈ body, segment ℝ center y ⊆ site.obs i) →
                (∀ y ∈ body, ‖y-center‖ ≤ radius) →
                ForcingJet (j+1) ell (site.chart i).target body
                  (Hessian - fun _ ↦ Hessian center) ((early+2+1)*radius)
        offer (μ⁻¹/2) 1 ∧
        ∀ early late : ℝ, 0 ≤ early →
        (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ max 1 (order 1),
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition
            (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤
              early+1+(if k = 0 then late else 1)) →
        offer early late) ∧
        let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth
          μ hμ hμ₁ r (β r) (nonneg r) (fine r) p windows.phase windows.wavelength
        let Fn := installedPosition Fstar p.position σ
        let value := (demandValueAllowance ag r (ε r):ℝ)*p.amplitude^(9/8:ℝ)
        ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
          SamePointTaylorSign g Fn σ p.amplitude site.demand (site.chart i) z v
            (value*‖v‖^2))

/-- Add the signed reading to the actual obstruction returned with
its radial offer. The first edge, adjusted schedule and failed state
are taken once from the given execution. -/
theorem MeasuredRadialExecution.with_sign
    (ag : BufferedScalarAtlas idx n M) (guard : ℝ) (hg : 0 < guard)
    (order : ℕ → ℕ) (ε : ℕ → Pos)
    (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (source : ∀ r, CorrectionSourceObservation ag (blocks.block r) (blocks.block (r+1)).grade)
    (slot : ∀ r, (ε r:ℝ) ≤ (fee r 1:ℝ))
    (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096)
    (small : ∀ r, request r ≤ (demandValueEntry ag r (ε r):ℝ))
    (g : Reference.Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar)
    (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (run : MeasuredRadialExecution ag guard hg order K fee blocks request common β req pos
      nonneg fine g Fstar smooth s μ hμ hμ₁) :
    MeasuredSignedRadialExecution ag guard hg order ε K fee blocks request common β req pos
      nonneg fine g Fstar smooth s μ hμ hμ₁ := by
  unfold MeasuredSignedRadialExecution
  intro paid h spec start c
  obtain ⟨hs,take⟩ := run c
  refine ⟨hs,?_⟩
  intro σ windows packet weights
  obtain ⟨first,W,separate,joined,move,unchanged,read⟩ := take windows
  refine ⟨first,W,separate,joined,move,unchanged,?_⟩
  intro tail bounds firstSlot secondSlot
  obtain ⟨adjusted,limits,retained,actual⟩ := read tail bounds firstSlot secondSlot
  refine ⟨adjusted,limits,retained,?_⟩
  intro clipped cap sys
  obtain ⟨raw,passed,reached,obstruction⟩ := actual
  refine ⟨raw,passed,reached,?_⟩
  intro hard trace eligible
  obtain ⟨r,p,strict,real,packetRun,tailRun,sought,commonAt,amplitude,blocked,before,radial⟩ :=
    obstruction hard
  have observe (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i) :=
    source r c s hs i z hz
  have signed := PhysicalIterationStandard.same_point_sign_of_packet_failure
    (ag:=ag) (blocks:=blocks) (budget:=clipped) (hg:=hg)
    K fee prices observe smooth hμ hμ₁ real.2.1 real.2.2.2.1
    (β r) (nonneg r) (fine r) windows (ε r) (sought.trans (small r)) (slot r) blocked
  exact ⟨r,p,strict,real,packetRun,tailRun,sought,commonAt,amplitude,blocked,before,radial,signed⟩

/-- Purchase the extra entrance before the tail and before the failed
state. Its original first two slots are retained by the same radial
construction. The source observation is that of the elected blocks. -/
theorem measured_signed_radial_packet_failure
    (ag : BufferedScalarAtlas idx n M) (guard : ℝ) (hg : 0 < guard) :
    ∃ initial : ℝ, 0 < initial ∧
    ∀ order : ℕ → ℕ, ∃ firstCap : ℝ, 0 < firstCap ∧
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag),
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
      (∀ r, CorrectionSourceObservation ag (blocks.block r) (blocks.block (r+1)).grade) →
    ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      common 0 ≤ initial → common 1 ≤ firstCap →
    ∀ (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096),
    ∀ (ε : ℕ → Pos), (∀ r, (ε r:ℝ) ≤ (fee r 1:ℝ)) →
    let gated := fun r ↦ min (request r) (demandValueEntry ag r (ε r):ℝ)
    let valid := fun r ↦ lt_min (req r) (demandValueEntry ag r (ε r)).property
    ∀ (g : Reference.Draft.Metric n M),
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar),
    ∀ (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
    MeasuredGridExecution g ag blocks K fee guard hg gated common β valid pos Fstar s μ →
    ∀ (G : ℕ), max 1 (order 1) + 1 ≤ G →
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1/2) →
    MeasuredSignedRadialExecution ag guard hg order ε K fee blocks gated common β valid pos
      nonneg fine g Fstar smooth s μ hμ hμ₁ := by
  obtain ⟨initial,positive,choose⟩ := measured_radial_packet_failure ag guard hg
  refine ⟨initial,positive,?_⟩
  intro order
  obtain ⟨firstCap,firstPositive,use⟩ := choose order
  refine ⟨firstCap,firstPositive,?_⟩
  intro K fee blocks prices source request common β req pos firstSlot secondSlot
    nonneg fine ε slot gated valid g Fstar smooth s μ hμ hμ₁ executed G high rows
  have run := use K fee blocks prices gated common β valid pos firstSlot secondSlot
    nonneg fine g Fstar smooth s μ hμ hμ₁ executed G high rows
  exact MeasuredRadialExecution.with_sign ag guard hg order ε K fee blocks prices source slot
    gated common β valid pos nonneg fine (fun _ ↦ min_le_right _ _)
    g Fstar smooth s μ hμ hμ₁ run

@[reducible] private local instance (priority := 2500) signedExecutionRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Choose the blocks and their observation tables together, using
the actual measured first-step construction. The initial and radial
caps are fixed before these blocks, the reference, and the failed state.
No separate observation or execution witness remains as an input. -/
theorem exists_measured_signed_radial_execution
    (g : Reference.Draft.Metric n M)
    (ag : BufferedScalarAtlas idx n M) (cut : ∀ i z, |ag.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
    ∀ {a : ℕ} (project : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E a)
      {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖*price)*reserve < cb ∧
      2*((‖project‖*price)*reserve) < db ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∃ initial : ℝ, 0 < initial ∧
    ∀ order : ℕ → ℕ, ∃ firstCap : ℝ, 0 < firstCap ∧
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (orders : ℕ → ℕ),
    ∃ blocks : PhysicalTransferBlocks ag,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation ag (blocks.block r)
        (max (orders r) (blocks.block (r+1)).grade)) ∧
    ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      request 0 ≤ measuredExitCap ag blocks 0 →
      common 0 ≤ initial → common 1 ≤ firstCap →
    ∀ (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096),
    ∀ (G : ℕ), (blocks.block 1).grade ≤ G → max 1 (order 1) + 1 ≤ G →
    ∀ (ε : ℕ → Pos), (∀ r, (ε r:ℝ) ≤ (fee r 1:ℝ)) →
    let gated := fun r ↦ min (request r) (demandValueEntry ag r (ε r):ℝ)
    let valid := fun r ↦ lt_min (req r) (demandValueEntry ag r (ε r)).property
    let paid := nativeFirstGridBudget ag blocks gated common guard hg
    let h := installedQuarticAmplitude ag blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance ag blocks gated common valid pos guard hg
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar),
    ∀ (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
    let σ := (s:ℝ)*μ
    (∀ c : idx → CriticalEmbedding.E n, ∃ _hs : (s:ℝ) ≤ 1,
      ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ h) →
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i,
      ‖chartHistoryTensor g σ Fstar (ag.nativeCharts c s i) z‖ ≤
        (firstDemandPrice ag (blocks.block 1).grade (ε 0) ⟨h,spec.1⟩:ℝ)*h) →
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i,
      ∀ j, 1 ≤ j → j ≤ G,
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1/2) →
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    Reference.Draft.heightMargins (project ∘ Fstar)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    MeasuredSignedRadialExecution ag guard hg order ε K fee blocks gated common β valid pos
      nonneg fine g Fstar smooth s μ hμ hμ₁ := by
  classical
  obtain ⟨price,positive,buy⟩ := exists_measured_grid_execution g ag cut
  refine ⟨price,positive,?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve,live,chord,gap,select⟩ := buy project hcb hdb
  refine ⟨reserve,live,chord,gap,?_⟩
  intro guard hg inside
  obtain ⟨initial,initialPositive,firstGate⟩ := measured_signed_radial_packet_failure ag guard hg
  refine ⟨initial,initialPositive,?_⟩
  intro order
  obtain ⟨firstCap,firstPositive,finish⟩ := firstGate order
  refine ⟨firstCap,firstPositive,?_⟩
  intro K fee orders
  obtain ⟨blocks,prices,source,run⟩ := select guard hg inside K fee orders
  refine ⟨blocks,prices,source,?_⟩
  intro request common β req pos entrance firstSlot secondSlot nonneg fine G high orderHigh
    ε slot gated valid paid h spec Fstar smooth s μ hμ hμ₁ σ rows zeroth curvature
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro height
  have lower (r : ℕ) : CorrectionSourceObservation ag (blocks.block r) (blocks.block (r+1)).grade :=
    fun c s hs i z hz ↦ (source r c s hs i z hz).lower_grade (le_max_right _ _)
  have early : gated 0 ≤ measuredExitCap ag blocks 0 := (min_le_left _ _).trans entrance
  have executed := run gated common β valid pos early nonneg fine G high (ε 0) (slot 0)
    Fstar smooth s μ hμ hμ₁ rows zeroth height
  exact finish K fee blocks prices lower request common β req pos firstSlot secondSlot
    nonneg fine ε slot g Fstar smooth s μ hμ hμ₁ executed G orderHigh curvature

#print axioms MeasuredRadialExecution.with_sign
#print axioms measured_signed_radial_packet_failure
#print axioms exists_measured_signed_radial_execution

end CriticalEmbedding.Endpoint
end
