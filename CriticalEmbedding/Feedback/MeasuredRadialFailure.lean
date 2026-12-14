import CriticalEmbedding.Feedback.MeasuredGridExecution
import CriticalEmbedding.Feedback.RecordedMaterialJets
import CriticalEmbedding.Feedback.MaterialHessianJets
import CriticalEmbedding.Feedback.MovingProjectionJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

/-!
# Curvature at the first unsolved positive packet

The curvature allowances are selected before the failed position.
One packet and successor work for every admissible tail.
The clipped schedule retains the old first two entries and the same
physical map. For the very reference read by the unsolved packet, the
forcing jets reach every preassigned finite order on the full
smoothing buffer. Along observed segments the variation of the divided
Hessian has a first-order price independent of its late value.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance radialPacketFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance radialPacketFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

private abbrev radialPacketMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev radialPacketMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev radialPacketMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] radialPacketMapNorm radialPacketMapSeminorm radialPacketMapSpace

private abbrev radialPacketMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev radialPacketMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := radialPacketMapNorm A B
  infer_instance

attribute [local instance 2300] radialPacketMapOpNorm radialPacketMapTopology

private abbrev radialPacketLinearSeminorm (d q : ℕ) :
    SeminormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E q)

attribute [local instance 2450] radialPacketLinearSeminorm

private abbrev radialPacketSecondSeminorm (d q : ℕ) :
    SeminormedAddCommGroup
      (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂:=RingHom.id ℝ)
    (E:=CriticalEmbedding.E d) (F:=CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E q)

attribute [local instance 2450] radialPacketSecondSeminorm


/-- A direct fallback from the unscaled table, paid once the original
slope has been selected. This does not give a slope-independent price.
The main theorem can also use sharper normalized table prices. -/
theorem divided_curvature_from_installed_rows
    (ag : BufferedScalarAtlas idx n M) (Fstar : M → CriticalEmbedding.E (criticalDim n))
    (c : idx → CriticalEmbedding.E n) (s : Pos) (μ : ℝ) (hμ : 0 < μ)
    (J G : ℕ) (high : max 1 J + 1 ≤ G)
    (rows : ∀ i : idx, ∀ z ∈ ag.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1/2) :
    ∀ i : idx, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ max 1 J,
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤
          μ⁻¹/2+1+(if k = 0 then (1:ℝ) else 1) := by
  intro i z hz k hk
  have positive := inv_pos.mpr hμ
  have under := rows i z hz (k+1) (by omega) (by omega)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos positive,ite_self]
  refine (mul_le_mul_of_nonneg_left under positive.le).trans ?_
  rw [mul_one_div]
  exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right zero_le_one)

/-- One edge and one first obstruction, with the actual normalized
bound supplied by the original positive rows. Every improvement on
the normalized table is read at that very obstruction. -/
def MeasuredRadialExecution (ag : BufferedScalarAtlas idx n M)
    (guard : ℝ) (hg : 0 < guard) (order : ℕ → ℕ)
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
        let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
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
        offer early late)

/-- Read the actual recorded family at the first positive obstruction.
The first edge is taken from the supplied execution, without a second
packet selection. Neither tail nor obstruction affects the purchased
curvature caps. -/
theorem measured_radial_packet_failure
    (ag : BufferedScalarAtlas idx n M) (guard : ℝ) (hg : 0 < guard) :
    ∃ initial : ℝ, 0 < initial ∧
    ∀ order : ℕ → ℕ, ∃ firstCap : ℝ, 0 < firstCap ∧
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks ag),
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      common 0 ≤ initial → common 1 ≤ firstCap →
    ∀ (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096),
    ∀ (g : Reference.Draft.Metric n M),
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar),
    ∀ (s : Pos) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1),
    MeasuredGridExecution g ag blocks K fee guard hg request common β req pos Fstar s μ →
    ∀ (G : ℕ), max 1 (order 1) + 1 ≤ G →
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ ag.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤ 1/2) →
    MeasuredRadialExecution ag guard hg order K fee blocks request common β req pos nonneg fine
      g Fstar smooth s μ hμ hμ₁ := by
  obtain ⟨initial,hinit,selectFirst⟩ := exists_recorded_material_jets ag guard hg 1 zero_lt_one
  refine ⟨initial,hinit,?_⟩
  intro order
  obtain ⟨firstCap,hfirst,priceRows⟩ := selectFirst (order 1)
  refine ⟨firstCap,hfirst,?_⟩
  intro K fee blocks prices request common β req pos earlySlot nextSlot nonneg fine
    g Fstar smooth s μ hμ hμ₁ executed G high rows
  unfold MeasuredRadialExecution
  intro paid h spec start c
  obtain ⟨hs,realize⟩ := executed c
  refine ⟨hs,?_⟩
  intro σ windows packet weights
  obtain ⟨first,W,separate,joined,move,run⟩ := realize windows
  refine ⟨first,W,separate,joined,move,run,?_⟩
  intro tail bounds firstSlot secondSlot
  have liveTail (j : ℕ) := (bounds j).1
  have firstBound : tail 1 ≤ firstCap :=
    (bounds 1).2.trans (((nativeFirstGridBudget_bounds ag blocks request common req pos
      guard hg 1).2.2).trans nextSlot)
  obtain ⟨adjusted,limits,retained,read⟩ :=
    priceRows Fstar smooth μ hμ order rfl tail liveTail firstBound
  refine ⟨adjusted,limits,retained,?_⟩
  intro clipped cap sys
  have paidAdjusted (j : ℕ) : 0 < adjusted j ∧ adjusted j ≤ paid j :=
    ⟨(limits j).1,(limits j).2.trans (bounds j).2⟩
  have zero : h ≤ adjusted 0 := firstSlot.trans (retained 0 (by omega)).ge
  have one : h ≤ adjusted 1 := secondSlot.trans (retained 1 le_rfl).ge
  obtain ⟨raw,tests,registered,obstruction⟩ := run adjusted paidAdjusted zero one
  refine ⟨raw,tests,registered,?_⟩
  intro hard trace eligible
  obtain ⟨r,p,stage,real,reached,original,sought,commonAt,small,blocked,before⟩ :=
    obstruction hard
  refine ⟨r,p,stage,real,reached,original,sought,commonAt,small,blocked,before,?_⟩
  intro d b offer
  suffices sharper : ∀ early late : ℝ, 0 ≤ early →
    (∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ max 1 (order 1),
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition
        (Fstar ∘ ((ag.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) z‖ ≤
          early+1+(if k = 0 then late else 1)) → offer early late by
    have direct := divided_curvature_from_installed_rows ag Fstar c s μ hμ (order 1) G high (rows c)
    exact ⟨sharper (μ⁻¹/2) 1 (half_pos (inv_pos.mpr hμ)).le direct,sharper⟩
  intro early late positive curvature
  have entry : p.amplitude ≤ adjusted r := by
    have under : p.amplitude ≤ clipped r := real.2.2.2.1.trans
      ((finiteExitCap_le_uniform ag blocks clipped guard hg r).trans (min_le_left _ _))
    exact under.trans ((min_le_left _ _).trans (min_le_left _ _))
  have beginning : h ≤ initial := spec.2.2.2.2.1.trans earlySlot
  have result := read blocks _ _ prices c s hs early late positive curvature g β adjusted fine
    h spec.1 spec.2.1 beginning packet r p stage original entry
  refine ⟨material_flight_covers p.positive p.small.le (blockExponent_pos r) le_rfl,
    result.1,result.2.1,?_⟩
  intro site i ell fit current Hessian
  have material := site.material_hessian_jets i (order r) b result.2.1 early late 1 positive
    zero_le_one (result.2.2 i) ell fit
  refine ⟨material.1,?_⟩
  intro j hj
  have inside : site.obs i ⊆ (site.chart i).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i) (site.center i) site.scale
  exact ⟨material.2 j hj,ForcingJet.centered_on_segments
    (site.chart i).open_target inside material.1.smooth (material.2 j hj)⟩

#print axioms divided_curvature_from_installed_rows
#print axioms measured_radial_packet_failure
end CriticalEmbedding.Endpoint
end
