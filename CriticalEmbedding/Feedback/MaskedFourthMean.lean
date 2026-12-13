import CriticalEmbedding.Feedback.RadialReconstruction

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {pos : 0 < n} {«D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds χ : RetainedSite n («D».beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
  {code : Fin ((«D».beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) f}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {g₀ : Reference.Draft.Metric n M} {h₇ : 7 ≤ n}
  {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)} {s : ℝ} {dist : M → M → ℝ}
  {cb db : ℝ} {lim : M → ReferenceAmbient n}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {core : RetainedSite n («D».beforePulse+1) → Set M}
  {copies : ClosedCopyPrograms «D».name core d ds}
  {L : Type*} [Fintype L]

open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- Read the registered stage at its incoming amplitude.  The packets are
indexed by the same sheet and spatial lattice points as the two-band tests.
The two jets concern the frozen Gaussian positions at the chosen band. -/
theorem registered_frozen_primary_return
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {q : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r δ₁ tol physicalFee γ scalar : ℝ} {hδ : 0 < δ₁} {small : δ₁ ≤ r}
    {book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=q) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r}
    {bank : book.Anchors δ₁ hδ small}
    {geometry : MixedPriceGeometry atlas} {chosen : PhysicalTransferBlocks atlas}
    (quote : bank.WeakMaterialQuote tol physicalFee γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade))
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,CriticalEmbedding.E n) (chart i))
    (cover : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    {degrees : ℕ → ℕ} {coord : ℝ} {angular : ℕ → ℝ}
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (slots : ℕ)
    {charges : RegisteredRadialCharges} {costs : NativeGridSeedCosts}
    {slow joint eps : ℝ}
    {centers : L → CriticalEmbedding.E n} {e : Installation.FiniteInstallationFamily.Scale}
    (widthSmall : (e:ℝ) ≤ 1) {Fout : M → CriticalEmbedding.E (criticalDim n)}
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    {slope : ℝ} (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave : L → (ℕ ⊕ ℕ) → ℝ)
    (own : M → L) :
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let grade := (chosen.block (stage+1)).grade
    let depth := nativeGridFeedbackDepth n stage
    let p := depth-520
    let J := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage grade)
      depth (0:Fin 2).castSucc+3
    let fee := quote.radialStageSourceFees geometry stage J slow joint
    let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout smooth
      slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
    let h := state.amplitude
    let t := (1+32:ℝ)*h^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
    ∀ (inventory : bank.RadialAngularInventory degrees observer coord angular)
      (receipt : h ≤ (charges.cap atlas geometry par slow joint eps : ℝ) ∧
          RegisteredFlightGain par h ∧
          OriginalChargedRowReturnAt par (commonMaterialDeterminantPrice costs.determinant) h ∧
          quote.RadialPrimaryBudget geometry par p (observer stage) J (degrees stage)
            slow joint (angular stage) coord eps h)
      (R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
          B' q (fun i x => (fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k => (volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) (r*h^par.β) xm)
      (E₀ : ReachedGaussianPartition R)
      (bumps : E₀.PhysicalBumps R (t/128))
      (admits : ∀ order x, (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
        ∀ i a, E₀.admitsBand R order par x h i a)
      (counted : ∀ xm : M, (R xm).packet.count ≤ ∑ o : L, Fintype.card (bank.Label o true))
      (trace : ∀ xm : M, OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true)
      (hw : 0 < t/128),
    let w : {s:ℝ // 0<s} := ⟨t/128,hw⟩
    ∀ (rooms : ∀ xm : M, (R xm).ground.cut = physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*h^par.β) quote.«λ»
            (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ ≤ bank.productMassFee ∧
            ∀ a, ((R xm).packet.density a:ℝ) ≤ bank.productMassFee) ∧
          ∀ Z ⊆ (R xm).packet.window, (R xm).packet.JointCoefficientPrice J w Z
            (radialMaterialJointFee n J r quote.gaussianValue joint))
      (targets : ∀ order : ℕ, let target := E₀.sharedTargets R order scalar
        let G := E₀.gaussian R order
        (∀ k ≤ J, ∀ i : ↥E₀.labels, let O := (E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z => (w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀ a, WeightedJetBound (J-k) w O (fun z => (w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀ j ≤ J, ∀ x : ℝ, (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀ b ∈ Icc (0:ℝ) (Real.sqrt (h^x)), ∀ (i : ↥E₀.labels) a (z : (E₀.equation R i).domain),
          (1/2:ℝ) ≤ ∑ k : Fin (j+1), b^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2)
      (order : ℕ) (x : ℝ) (band : x=blockExponent stage ∨ x=blockExponent stage+2*par.β),
    let b := Real.sqrt (h^x)
    let step : {s:ℝ // 0<s} := ⟨b*h^par.β,
      mul_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x))
        (Real.rpow_pos_of_pos state.positive _)⟩
    ∀ (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
      (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j+1)
      (packets : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step),
        RadialFixedMomentPacket (arity v.1) (degrees stage) slots),
    let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let prim := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p scalar par band i b step
    let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (layout i) (packets ⟨i,index i l⟩)
    (let cells := Σ a : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin slots
     ∀ ℓ : Fin (Fintype.card cells),
       let a := (Fintype.equivFin cells).symm ℓ
       let i := a.1.1
       let key := index i a.1.2
       let packet := packets ⟨i,key⟩
       let P := (R i.val).packet
       let node : radialMomentBody (arity i) := packet.rule.node a.2.2
       let θ := radialMomentCommonRead P.sheet P.arity (arity i) (layout i) node
       let c := physicalLatticeSite (step:ℝ) key.2.val
       E₀.chargedGridPhaseData R order step b atoms ℓ =
         (own i.val,c,(((E₀.gaussian R order i).menu key.1).mark θ (b,c)).frequency) ∧
       (atoms i a.1.2).weight a.2.2 =
         (radialMomentHaar (arity i)).real univ * packet.rule.weight a.2.2) ∧
    ∀ o : L, let ob := site.chart o
      let physical := fun z => ∑ i : ↥E₀.labels,
        chartTensorField ob (E₀.integratedRoomTensor R order p scalar par band i b).val z
      let sampled := fun z => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let leading := chartTensorField ob site.demand.val - chartTensorField ob
        (linearStrain (I:=𝓘(ℝ,CriticalEmbedding.E n)) site.σ site.reference (E₀.triangleMean R order p scalar b).field)
      ∀ z ∈ site.obs o, ∀ k ≤ observer stage, ∀ u v : CriticalEmbedding.E n,
        Nonempty (QuarticComponentJet (fun y => (physical y-sampled y) u v) z k (h^x)
          ((2*eps*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y => (leading y-physical y) u v) z k (h^x)
          ((eps*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  intro observer grade depth p J fee site h t inventory receipt R E₀ bumps admits counted trace
    hw w rooms targets order x band b step arity layout packets index prim atoms
  constructor
  · intro cells ℓ a i key packet P node θ₀ c
    exact ⟨rfl,rfl⟩
  obtain ⟨_,_,row,budget⟩ := receipt
  have scale : (w:ℝ) = (1+32:ℝ)*h^(blockExponent stage/2-blockExponent stage/640)/128 :=
    row.registered_width.1
  have one : (w:ℝ) ≤ 1 := row.registered_width.2.2.1
  have within : b ≤ (w:ℝ) := (row.registered_width.2.2.2 x band).1
  have spatial : quote.radialSpatialSourcePrice geometry par p (observer stage) J slow joint *
      (b/(w:ℝ))^(p+1) ≤ eps*h^(9/8:ℝ) := by
    rw [scale]
    exact (budget.2 x band).1
  have shape : observer stage+p+5 ≤ J := (registered_radial_order_bounds n stage grade).1
  have fits : p ≤ J := (Nat.le_add_left p (observer stage)).trans
    ((Nat.le_add_right _ 5).trans shape)
  obtain ⟨read,floor⟩ := targets order
  exact inventory.primary_return_on_registered_atoms (q:=q) (canonicalBook:=book) (bank:=bank)
    (own:=own) (site:=site) (R:=R) par state.positive E₀ order p J slots shape scalar
    quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) bank.productMassFee
    quote.numbers.2.2.2.2.2.2.2.2.1 eps fee counted
    (fun xm => (trace xm).to_unregistered (anchors:=bank) (q:=q))
    (fun xm => ⟨(rooms xm).1,(rooms xm).2.1,(rooms xm).2.2.1⟩)
    w bumps widthSmall one (fun k hk i => (read k hk i).2) x band (admits order x band)
    (floor p fits x band b ⟨Real.sqrt_nonneg _,le_rfl⟩)
    within step rfl arity layout (fun i l => packets ⟨i,index i l⟩) budget.1
    (radialMaterialJointFee n J r quote.gaussianValue joint)
    (fun i => (rooms i.val).2.2.2) bank.productMassFee_one state.small.le scale charted cover spatial

#print axioms registered_frozen_primary_return

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- A charged radial mesh supplies the locality inequalities at each selected
cell. The carrier need only be built for a live cell whose solving ball lies
in the observed chart. The middle stage uses this statement without mean data. -/
theorem selected_words_of_charged_radial_mesh
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (cost : NativeGridSeedCosts) (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) :
    let L := site.withMaterialPhases phase wave
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let rates := fun t : Fin 3 => MaterialGridKernelCosts.rates basis (inverse t)
    let P := pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis site.atlas geometry r m rates cost
    let spectral := commonMaterialSpectralFraction (fun t => (kernel t).spectralFraction j dual basis (inverse t))
    let b : {t : ℝ // 0 < t} := ⟨Real.sqrt (site.amplitude^blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    OriginalChargedRadialMeshAt site.atlas geometry P spectral
      (commonMaterialDeterminantPrice cost.determinant) site.amplitude site.positive →
    ∀ (o : «ι» → CriticalEmbedding.E n) (box : Finset (Fin n → ℤ)),
    (∀ a z, z ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box) →
    let cells := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let body := fun c : ↥cells => physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2
    let center := fun c : ↥cells => nativeGridCenter (o c.val.1) b c.val.2
    let palette := fun c : ↥cells => fourierCellPrimaryPalette L U cover c.val.1
      (nativeGridPaletteWindow L o b c.val.1 c.val.2)
    let labels := fun c : ↥cells => selectedReturnWordSet (palette c) (i.val+2)
      (body c) (L.forcing U V Z i c.val.1)
    ∀ x Δ : ↥cells → ((ℕ ⊕ ℕ) →₀ ℤ) → ℝ,
    (∀ c (l : ↥(labels c)), x c l = blockExponent r ∨ x c l = blockExponent r + 2*P.β) →
    (∀ c (l : ↥(labels c)), Δ c l ≤ 1 ∧ site.amplitude^P.detLoss ≤ (cost.det i:ℝ)*Δ c l) →
    (∀ c (l : ↥(labels c)), (body c).Nonempty →
      Metric.closedBall (center c) (materialGridRadius n b) ⊆ L.obs c.val.1 →
      Nonempty (MaterialGridCarrierSource (q:=q) L j dual basis (inverse i) (kernel i)
        (quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) i) c.val.1 l
        (center c) (materialGridRadius n b) (x c l) (Δ c l))) →
    SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m rates cost o b box U cover V Z i := by
  intro L geometry rates P spectral b paid o box stencil cells body center palette labels x Δ kinds floors carrier
  obtain ⟨_,_,_,collar,_,size⟩ := paid
  refine selectedGridInputs_of_material (q:=q) j dual basis site phase wave r m rates cost
    o b box stencil U cover V Z i (inverse i) (kernel i) rfl x Δ collar ?_ kinds
    (fun c l => (floors c l).2) ?_
  · intro c l
    have positive : 0 < Δ c l := pos_of_mul_pos_right
      ((Real.rpow_pos_of_pos site.positive _).trans_le (floors c l).2) (cost.det i).2
    have threshold : site.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*Δ c l :=
      (floors c l).2.trans (mul_le_mul_of_nonneg_right (le_commonMaterialDeterminantPrice cost.determinant i) positive.le)
    exact ⟨positive,(floors c l).1,((size _ threshold).2).trans (mul_le_mul_of_nonneg_right
      (commonMaterialSpectralFraction_le (fun t => (kernel t).spectralFraction j dual basis (inverse t)) i) positive.le)⟩
  · intro c l seen
    have live : (body c).Nonempty := by
      obtain ⟨_,_,_,z,hz,_⟩ := Convergence.selectedReturnWordSet_spec l.property
      exact ⟨z,hz⟩
    exact (carrier c l live seen).some

#print axioms selected_words_of_charged_radial_mesh

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- At the actual two returns, combine the selected words with a placement
approximating the fourth tensor in the same observed charts. -/
theorem selected_fourth_forcing_of_tensor_sampling
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) {count : ℕ} (means : Fin count → QuarticMeanField n M) :
    let L := site.withMaterialPhases phase wave
    let rates := fun t : Fin 3 => MaterialGridKernelCosts.rates basis (inverse t)
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 2
    SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m rates cost o b box U cover V Z 2 →
    (∀ a z, z ∈ L.obs a →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : E n → M))
        z grade L.δ ≤ (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*L.δ^(-9/2:ℝ)) →
    (∀ a z, z ∈ L.obs a → ∃ (O : Set (E n)) (read : Fin count → E n → E n → E n → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ l, NormalMeanReading L.G (L.chart a) L.slope (means l) O (read l)) →
    (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧
      ForcingJet grade ⟨L.δ,Real.rpow_pos_of_pos site.positive _⟩ O {z}
        (chartTensorField (L.chart a) (mixedFourthZeroTensor L U V Z).val -
          chartTensorField (L.chart a) (linearStrain (I:=𝓘(ℝ,E n)) L.slope L.G
            (finiteNormalMean Finset.univ means).field))
        ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))) →
    Nonempty (SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m rates
      cost o b box U cover V Z 2) := by
  intro L rates grade words movement reading sampled
  let normal : CommonGridFourthNormalMeans cost site phase wave r m U V Z :=
    { count := count, means := means, movement := movement, reading := reading, strainError := by
        intro a z hz k hk v w
        obtain ⟨O,opened,hit,tensor⟩ := sampled a z hz
        have component := ForcingJet.bilinear_component opened (singleton_subset_iff.mpr hit) tensor v w
        refine ⟨⟨O,opened,hit,?_,?_⟩⟩
        · exact (component.smooth z hit).of_le (by simp)
        · rw [iteratedFDerivWithin_of_isOpen k opened hit]
          exact component.budget.2.2 k hk z (mem_singleton _) }
  exact ⟨⟨words,normal.materialMean (q:=q) j dual basis inverse cost site phase wave r m U V Z⟩⟩

#print axioms selected_fourth_forcing_of_tensor_sampling

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

/-- The covector left on the real row kernel, evaluated on the two
transported tangent slots of a physical observer. -/
def normalKernelRead {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M X}
    {σ : ℝ} (N : NormalMeanChart S h F e σ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (ob : OpenPartialHomeomorph M X) (z u v : X) : ℝ :=
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let J := fderiv ℝ back z
  let q := N.stress.symm (symmetricSquareProduct X (J u) (J v))
  N.readGlobalMeanTensor T (back z) (N.kernelPart (back z) q)

/-- The actual normal field at one registered row. The mask is evaluated
on the manifold, including points outside its chart. -/
def normalTensorPosition {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M X}
    {σ : ℝ} (N : NormalMeanChart S h F e σ) (T : SymmetricTensorSection (I:=IM) (M:=M))
    (mask : M → ℝ) (x : M) : CriticalEmbedding.E (criticalDim n) :=
  N.frame (e x) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
    ((-1/2 : ℝ) • metricRowCoefficient (N.metric (e x)) (N.row (e x))
      (mask x • N.readGlobalMeanTensor T (e x))))

private theorem place_normal_tensor_on_partition {cnt : ℕ}
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (smooth : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target)
    (own : Fin cnt → L) (N : ∀ i, NormalMeanChart S h site.G (site.chart (own i)) site.slope)
    (mask : Fin cnt → M → ℝ) (total : ∀ x, ∑ i, mask i x = 1)
    (src : ∀ i, tsupport (mask i) ⊆ (site.chart (own i)).source)
    (cut : Fin cnt → X → ℝ) (reg : ∀ i, ContDiff ℝ ∞ (cut i))
    (support : ∀ i, tsupport (cut i) = (N i).support)
    (mapped : ∀ i, (N i).support = (site.chart (own i)) '' tsupport (mask i))
    (same : ∀ i, EqOn (cut i) (mask i ∘ ((site.chart (own i)).symm : X → M))
      (site.chart (own i)).target) :
    ∃ means : Fin cnt → QuarticMeanField n M,
      (∀ i, tsupport (means i).field ⊆ tsupport (mask i)) ∧
      (∀ i, (means i).field = normalTensorPosition (N i) T (mask i)) ∧
      (∀ a z, z ∈ (site.chart a).target → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i)) ∧
      ∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
        quarticPacketComponent (site.chart a) u v T.val z -
        quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
        ∑ i, mask i ((site.chart a).symm z) * normalKernelRead (N i) T (site.chart a) z u v := by
  classical
  have maximal (a : L) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have smoothG : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : CriticalEmbedding.E (criticalDim n) ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have native (i : Fin cnt) : ContDiffOn ℝ ∞ ((N i).readGlobalMeanTensor T) (N i).domain := by
    rw [(N i).readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead (N i).stress).contDiff.comp_contDiffOn
      ((smooth _ (maximal (own i))).mono (N i).inside)
  let actual (i : Fin cnt) : NormalMeanChart S h site.G (site.chart (own i)) site.slope :=
    { N i with
      forcing := fun y ↦ cut i y • (N i).readGlobalMeanTensor T y
      forcingSmooth := (reg i).contDiffOn.smul (native i)
      vanishes := by
        intro y _ outside
        have away : y ∉ tsupport (cut i) := by rw [support i]; exact outside
        rw [image_eq_zero_of_notMem_tsupport away, zero_smul] }
  choose means bounded germs using fun i : Fin cnt ↦ (actual i).exists_placed (maximal (own i))
  have supports (i : Fin cnt) : tsupport (means i).field ⊆ tsupport (mask i) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := bounded i hx
    change y ∈ (N i).support at hy
    rw [mapped i] at hy
    obtain ⟨p,hp,rfl⟩ := hy
    rw [(site.chart (own i)).left_inv (src i hp)]
    exact hp
  refine ⟨means,supports,?_,?_,?_⟩
  · intro i
    funext x
    let e := site.chart (own i)
    by_cases hit : x ∈ tsupport (mask i)
    · have inside : e x ∈ (N i).domain :=
        (N i).buffered (by rw [mapped i]; exact ⟨x,hit,rfl⟩)
      have maskAt : cut i (e x) = mask i x :=
        (same i (e.map_source (src i hit))).trans (congrArg (mask i) (e.left_inv (src i hit)))
      have value : (means i).field (e.symm (e x)) = (actual i).position (e x) :=
        (germs i (e x) inside).eq_of_nhds
      rw [e.left_inv (src i hit)] at value
      rw [value]
      change (N i).frame (e x) ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2 : ℝ) • metricRowCoefficient ((N i).metric (e x)) ((N i).row (e x))
          (cut i (e x) • (N i).readGlobalMeanTensor T (e x)))) = _
      rw [maskAt]
      all_goals rfl
    · have outside : x ∉ tsupport (means i).field := fun hx ↦ hit (supports i hx)
      rw [image_eq_zero_of_notMem_tsupport outside]
      simp [normalTensorPosition,image_eq_zero_of_notMem_tsupport hit,metricRowCoefficient]
  · intro a z hz
    let projected := fun i ↦ RealizedNormalMean.rowPartChart (actual i)
    have placed (i : Fin cnt) (y : X) (hy : y ∈ (actual i).domain) :
        (means i).field ∘ ((site.chart (own i)).symm : X → M) =ᶠ[𝓝 y] (projected i).position :=
      (germs i y hy).trans (by
        filter_upwards [(actual i).openDomain.mem_nhds hy] with x hx
        exact (RealizedNormalMean.rowPartChart_position (actual i) x hx).symm)
    obtain ⟨O,read,opened,mem,_,readings⟩ := exists_observer_normal_readings_of_placed
      (smoothG.of_le (by simp)) (fun i ↦ site.chart (own i)) (fun i ↦ maximal (own i))
      (fun _ ↦ h) projected means bounded placed
      (fun i y _ q hq ↦ RealizedNormalMean.rowPartChart_annihilates (actual i) (z:=y) q hq)
      (site.chart a) (maximal a) z hz
    exact ⟨O,read,opened,mem,readings⟩
  · intro a z hz u v
    let ob := site.chart a
    let x := ob.symm z
    let strain := fun i ↦ linearStrain (I:=IM) site.slope site.G (means i).field
    have piece (i : Fin cnt) :
        quarticPacketComponent ob u v (strain i) z =
        mask i x * (quarticPacketComponent ob u v T.val z - normalKernelRead (N i) T ob z u v) := by
      by_cases hit : x ∈ tsupport (mask i)
      · let e := site.chart (own i)
        let back := (e : M → X) ∘ (ob.symm : X → M)
        let J := fderiv ℝ back z
        let q := (N i).stress.symm (symmetricSquareProduct X (J u) (J v))
        have inside : e x ∈ (N i).domain :=
          (N i).buffered (by rw [mapped i]; exact ⟨x,hit,rfl⟩)
        have maskAt : cut i (e x) = mask i x :=
          (same i (e.map_source (src i hit))).trans (congrArg (mask i) (e.left_inv (src i hit)))
        have target : (N i).readGlobalMeanTensor T (e x) q = quarticPacketComponent ob u v T.val z :=
          ((N i).readGlobalMeanTensor_slot T (e x) (J u) (J v)).trans
            (quarticPacketComponent_chart_transition e ob (maximal (own i)) (maximal a) T.val z u v hz (src i hit)).symm
        have eq := (actual i).strain (P:=means i) (maximal (own i)) smoothG site.slope_ne
          inside (germs i (e x) inside) (J u) (J v)
        refine (quarticPacketComponent_chart_transition e ob (maximal (own i)) (maximal a)
          (strain i) z u v hz (src i hit)).trans (eq.trans ?_)
        change cut i (e x) * (N i).readGlobalMeanTensor T (e x) q -
          cut i (e x) * normalKernelRead (N i) T ob z u v = _
        rw [maskAt,target,mul_sub]
      · have off : x ∉ tsupport (means i).field := fun hx ↦ hit (supports i hx)
        have curve := quarticMetricPath_off_support site.G (means i).field x off
          (inverseChartTangent ob z u) (inverseChartTangent ob z v)
        rw [deriv_actual_metric_path site.G (means i).field smoothG (means i).smooth] at curve
        change site.slope⁻¹ * metricCrossTerm (I:=IM) site.G (means i).field x
          (inverseChartTangent ob z u) (inverseChartTangent ob z v) = _
        rw [curve,mul_zero,image_eq_zero_of_notMem_tsupport hit,zero_mul]
    have sumAt : quarticPacketComponent ob u v
        (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
        ∑ i, quarticPacketComponent ob u v (strain i) z :=
      (finite_normal_mean_strain Finset.univ means site.G site.slope).2 x
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
    change quarticPacketComponent ob u v T.val z - quarticPacketComponent ob u v
      (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
      ∑ i, mask i x * normalKernelRead (N i) T ob z u v
    rw [sumAt]
    simp_rw [piece]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total x, one_mul, sub_sub_cancel]

open GlobalEmbedding.Upgrade NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers
  Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical

/-- Use the partition and divided equations from the registered rooms.
The omitted term is exactly the weighted row-kernel reading. -/
theorem ReachedGaussianPartition.sample_normalized_fourth_with_positions
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage : ℕ) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    let A₀ := (site.amplitude^(blockExponent stage))^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
    let cnt := Fintype.card ↥E₀.labels
    let name : Fin cnt ≃ ↥E₀.labels := (Fintype.equivFin ↥E₀.labels).symm
    let own := fun i : Fin cnt ↦ owner (name i).val
    let mask := fun i : Fin cnt ↦ (E₀.part (name i) : M → ℝ)
    let cut := fun i : Fin cnt ↦ materialChartPart (site.chart (own i)) (E₀.part (name i))
    let N := fun i : Fin cnt ↦ (R (name i).val).dividedEquation (cut i)
      (E₀.charts (name i)).1 (E₀.charts (name i)).2.1 (E₀.charts (name i)).2.2.1
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    ∃ means : Fin cnt → QuarticMeanField n M,
      (∀ i, tsupport (means i).field ⊆ tsupport (mask i)) ∧
      (∀ i, (means i).field = normalTensorPosition (N i) T (mask i)) ∧
      (∀ a z, z ∈ (site.chart a).target → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i)) ∧
      ∀ a z, z ∈ (site.chart a).target → ∀ u v : X,
        quarticPacketComponent (site.chart a) u v T.val z -
        quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) z =
        ∑ i, mask i ((site.chart a).symm z) * normalKernelRead (N i) T (site.chart a) z u v := by
  intro T A₀ cnt name own mask cut N normalized
  have positive : 0 < A₀ := mul_pos
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos site.positive _) _)
    (Real.rpow_pos_of_pos site.positive _)
  have smooth (ob : OpenPartialHomeomorph M X) (ho : ob ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target := by
    have reg : ContDiffOn ℝ ∞ (A₀ • (A₀⁻¹ • chartTensorField ob T.val)) ob.target :=
      (normalized ob ho).const_smul A₀
    rwa [smul_smul,mul_inv_cancel₀ positive.ne',one_smul] at reg
  have total (x : M) : ∑ i, mask i x = 1 :=
    (name.sum_comp (fun i : ↥E₀.labels ↦ E₀.part i x)).trans (E₀.sum x)
  have src (i : Fin cnt) : tsupport (mask i) ⊆ (site.chart (own i)).source :=
    (E₀.subordinate (name i)).trans inter_subset_left
  exact place_normal_tensor_on_partition site T smooth own N mask total src cut
    (fun i ↦ (E₀.charts (name i)).1) (fun _ ↦ rfl)
    (fun i ↦ materialChartPart_tsupport (site.chart (own i)) (E₀.part (name i)) (src i))
    (fun i ↦ (E₀.charts (name i)).2.2.2.1)

/-- The two remaining prices concern explicit functions on the purchased
partition. Neither bound quantifies over a separately selected family. -/
theorem ReachedGaussianPartition.fourth_mean_of_registered_kernel
    [DecidableEq L] {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    let A₀ := (site.amplitude^(blockExponent stage))^(-3:ℝ)*site.amplitude^(-(blockExponent stage/32))
    let cnt := Fintype.card ↥E₀.labels
    let name : Fin cnt ≃ ↥E₀.labels := (Fintype.equivFin ↥E₀.labels).symm
    let own := fun i : Fin cnt ↦ owner (name i).val
    let mask := fun i : Fin cnt ↦ (E₀.part (name i) : M → ℝ)
    let cut := fun i : Fin cnt ↦ materialChartPart (site.chart (own i)) (E₀.part (name i))
    let N := fun i : Fin cnt ↦ (R (name i).val).dividedEquation (cut i)
      (E₀.charts (name i)).1 (E₀.charts (name i)).2.1 (E₀.charts (name i)).2.2.1
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let field := ∑ i, normalTensorPosition (N i) T (mask i)
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
    (∀ a z, z ∈ site.obs a →
      meanObservationPrice (field ∘ ((site.chart a).symm : X → M)) z grade site.δ ≤
        (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)) →
    (∀ a z, z ∈ site.obs a → ∀ k ≤ grade, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y ↦ ∑ i, mask i ((site.chart a).symm y) *
          normalKernelRead (N i) T (site.chart a) y u v) z k site.δ
        (((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖)))) →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m U V Z) := by
  intro T A₀ cnt name own mask cut N grade field normalized move error
  obtain ⟨means,_,positions,readings,equality⟩ :=
    E₀.sample_normalized_fourth_with_positions R phase wave stage U V Z normalized
  have same : (finiteNormalMean Finset.univ means).field = field :=
    Finset.sum_congr rfl (fun i _ ↦ positions i)
  have target (a : L) {z : X} (hz : z ∈ site.obs a) : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  refine ⟨⟨cnt,means,?_,fun a z hz ↦ readings a z (target a hz),?_⟩⟩
  · intro a z hz
    rw [same]
    exact move a z hz
  · intro a z hz k hk u v
    obtain ⟨jet⟩ := error a z hz k hk u v
    let O := jet.window ∩ (site.chart a).target
    have opened : IsOpen O := jet.isOpen.inter (site.chart a).open_target
    have mem : z ∈ O := ⟨jet.mem,target a hz⟩
    have eq : EqOn (fun y ↦ chartBilinCoefficient (site.chart a) T.val u v y -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G
          (finiteNormalMean Finset.univ means).field) y)
        (fun y ↦ ∑ i, mask i ((site.chart a).symm y) *
          normalKernelRead (N i) T (site.chart a) y u v) O :=
      fun y hy ↦ equality a y hy.2 u v
    refine ⟨⟨O,opened,mem,?_,?_⟩⟩
    · exact (jet.reg.mono (show O ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
        (fun _ hy ↦ eq hy) mem
    · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem]
      exact jet.restrict_bound opened mem

#print axioms ReachedGaussianPartition.fourth_mean_of_registered_kernel

#print axioms normalKernelRead
#print axioms ReachedGaussianPartition.sample_normalized_fourth_with_positions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
open Installation.PolarGap

private theorem normal_mean_reading_value {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} {P : QuarticMeanField n M}
    {O : Set X} {read : X → X → X → ℝ}
    (reading : NormalMeanReading F e σ P O read) {y : X} (hy : y ∈ O) :
    P.field (e.symm y) ∈ firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y) := by
  cases reading with
  | active «D» inside same _ =>
    have value : P.field (e.symm y) = «D».position y := same hy
    rw [value]
    exact «D».normal y (inside hy) ((InnerProductSpace.toDual ℝ _).symm («D».coefficient y))
  | inactive outside =>
    rw [image_eq_zero_of_notMem_tsupport (outside y hy)]
    exact Submodule.zero_mem _

/-- At a full normal frame the residual of every genuine finite placement
agrees with the target on the row kernel. This bounds each kernel reading
by the norm of the actual residual, independently of the placement. -/
theorem normal_mean_residual_on_kernel {cnt : ℕ} {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} (N : NormalMeanChart S h F e σ)
    (T : SymmetricTensorSection (I:=IM) (M:=M))
    (means : Fin cnt → QuarticMeanField n M)
    (chart : e ∈ maximalAtlas IM ∞ M) (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    {z : X} (hz : z ∈ N.domain)
    (imm : Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) z))
    (dim : Module.finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
      Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h))
    (reads : ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading F e σ (means i) O (read i)) :
    let err := chartTensorField e T.val z -
      chartTensorField e (linearStrain (I:=IM) σ F (finiteNormalMean Finset.univ means).field) z
    ∀ q ∈ (N.row z).ker, integerFeedbackStressRead N.stress err q = N.readGlobalMeanTensor T z q ∧
      ‖N.readGlobalMeanTensor T z q‖ ≤ ‖integerFeedbackStressRead N.stress‖ * ‖err‖ * ‖q‖ := by
  intro err q hq
  obtain ⟨O,read,opened,here,seen⟩ := reads
  have normal : ∀ᶠ y in 𝓝 z, (finiteNormalMean Finset.univ means).field (e.symm y) ∈
      firstJetNormal (fderiv ℝ (F ∘ (e.symm : X → M)) y) := by
    filter_upwards [opened.mem_nhds here] with y hy
    change (∑ i, (means i).field) (e.symm y) ∈ _
    rw [Finset.sum_apply]
    exact Submodule.sum_mem _ (fun i _ ↦ normal_mean_reading_value (seen i) hy)
  have kill := N.normal_strain_kills_row_kernel (finiteNormalMean Finset.univ means)
    chart smooth hz imm dim normal q hq
  have eq : integerFeedbackStressRead N.stress err q = N.readGlobalMeanTensor T z q := by
    dsimp only [err]
    rw [map_sub,ContinuousLinearMap.sub_apply,kill,sub_zero]
    exact (congrArg (fun f : X → StrongDual ℝ S ↦ f z q)
      (N.readGlobalMeanTensor_eq_fixedStressRead T)).symm
  refine ⟨eq,?_⟩
  rw [← eq]
  exact ((integerFeedbackStressRead N.stress err).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right ((integerFeedbackStressRead N.stress).le_opNorm err) (norm_nonneg _))

/-- It suffices to kill the row kernel on the nonzero set of the actual mask.
Terms outside that set cancel by the scalar weight. -/
theorem masked_normalKernelRead_zero {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M X} {σ : ℝ} (N : NormalMeanChart S h F e σ)
    (T : SymmetricTensorSection (I:=IM) (M:=M)) (mask : M → ℝ)
    (active : ∀ x, mask x ≠ 0 → e x ∈ N.domain ∧
      ∀ q ∈ (N.row (e x)).ker, N.readGlobalMeanTensor T (e x) q = 0)
    (ob : OpenPartialHomeomorph M X) (z u v : X) :
    mask (ob.symm z) * normalKernelRead N T ob z u v = 0 := by
  by_cases hit : mask (ob.symm z) = 0
  · rw [hit,zero_mul]
  obtain ⟨inside,kill⟩ := active _ hit
  refine mul_eq_zero.mpr (Or.inr ?_)
  exact kill _ (N.kernelPart_mem inside _)

/-- A necessary price on each original row kernel, independent of which
finite family was used to meet the fourth mean budget. -/
theorem registered_fourth_kernel_threshold [DecidableEq L]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (receipt : CommonGridFourthNormalMeans cost site phase wave stage m U V Z)
    (a : L) (z : X) (atObs : z ∈ site.obs a)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (hz : z ∈ N.domain) (imm : Injective (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z))
    (dim : Module.finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
      Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h)) :
    let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
    ∀ q ∈ (N.row z).ker, ‖N.readGlobalMeanTensor T z q‖ ≤ ‖integerFeedbackStressRead N.stress‖ *
      ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*‖q‖ := by
  intro T q hq
  let price := (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ)
  let err := chartTensorField (site.chart a) T.val z -
    chartTensorField (site.chart a) (linearStrain (I:=IM) site.slope site.G
      (finiteNormalMean Finset.univ receipt.means).field) z
  have positive : 0 ≤ price :=
    mul_nonneg (cost.meanError 2).property (Real.rpow_nonneg site.positive.le _)
  have paid : ‖err‖ ≤ price := by
    apply ContinuousLinearMap.opNorm_le_bound _ positive
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg positive (norm_nonneg _))
    intro v
    obtain ⟨jet⟩ := receipt.strainError a z atObs 0 (Nat.zero_le _) u v
    have point := jet.restrict_bound jet.isOpen jet.mem
    rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero] at point
    exact point.trans_eq (mul_assoc price ‖u‖ ‖v‖).symm
  have smoothG : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : CriticalEmbedding.E (criticalDim n) ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have maximal := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  exact (normal_mean_residual_on_kernel N T receipt.means maximal smoothG hz imm dim
    (receipt.reading a z atObs) q hq).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left paid (norm_nonneg _)) (norm_nonneg _))

#print axioms registered_fourth_kernel_threshold

/-- A finite stress combination reads the two ordered primary/cubic Gram
terms and the quadratic self term of the actual selected modes. -/
theorem registered_fourth_stress_gram {I : Type*} [Fintype I]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : L) (z : X) (hz : z ∈ (site.chart a).target)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (weight : I → ℝ) (u v : I → X) :
    let installed := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor installed U V Z
    let q := ∑ i, weight i • N.stress.symm (symmetricSquareProduct X (u i) (v i))
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let gram := fun P Q i ↦ formalTrigMean
      (physicalGramCoefficients (k P) (k Q) (site.chart a) z (u i) (v i))
    N.readGlobalMeanTensor T z q =
      -(∑ i, weight i * (gram U Z i + gram Z U i + gram V V i)) := by
  intro installed T q k gram
  have slot (i : I) : N.readGlobalMeanTensor T z (N.stress.symm (symmetricSquareProduct X (u i) (v i))) =
      -(gram U Z i + gram Z U i + gram V V i) := by
    exact (N.readGlobalMeanTensor_slot T z (u i) (v i)).trans
      (mixed_fourth_zero_tensor_mean site phase wave U V Z a z (u i) (v i) hz)
  dsimp only [q]
  rw [map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,slot,mul_neg]

#print axioms registered_fourth_stress_gram

open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
  GlobalEmbedding.Paper.SymmetricSquareNorms

/-- Exact finite test on the purchased shape row. The same n-by-n table
of ordered Gram values determines the target covector and its projection
through the row. No enumeration of the row kernel is needed. -/
theorem registered_fourth_row_test
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : L) (z : X)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope) (hz : z ∈ N.domain) :
    let installed := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor installed U V Z
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let b := nativeSlotBasis n
    let gram := fun P Q (i : Fin n × Fin n) ↦ formalTrigMean
      (physicalGramCoefficients (k P) (k Q) (site.chart a) z (b i.1) (b i.2))
    let g := fun i ↦ -(gram U Z i + gram Z U i + gram V V i)
    let read := N.ofNativeSlots g
    let coeff := metricRowCoefficient (N.metric z) (N.row z) read
    N.readGlobalMeanTensor T z = read ∧
      ((∀ q ∈ (N.row z).ker, N.readGlobalMeanTensor T z q = 0) ↔
        ∀ i : Fin n × Fin n, coeff (N.row z
          (N.stress.symm (symmetricSquareProduct X (b i.1) (b i.2)))) = g i) := by
  intro installed T k b gram g read coeff
  have slots : N.nativeSlotMap (N.readGlobalMeanTensor T z) = g := by
    funext i
    exact (N.readGlobalMeanTensor_slot T z (b i.1) (b i.2)).trans
      (mixed_fourth_zero_tensor_mean site phase wave U V Z a z (b i.1) (b i.2) (N.inside hz))
  have same : N.readGlobalMeanTensor T z = read := by
    change _ = N.ofNativeSlots g
    rw [← slots, N.ofNativeSlots_read]
  refine ⟨same, ?_⟩
  have fixed : N.nativeSlotMap read = g := by rw [← same, slots]
  rw [same]
  constructor
  · intro ann i
    have eq : coeff.comp (N.row z) = read :=
      metricRowCoefficient_comp (N.metric z) (N.positive z hz) (N.row z) (N.onto z hz) read ann
    exact congrFun ((congrArg N.nativeSlotMap eq).trans fixed) i
  · intro test q hq
    have eq : coeff.comp (N.row z) = read := by
      apply N.nativeSlotMap_injective
      rw [fixed]
      exact funext test
    have zero : N.row z q = 0 := hq
    rw [← eq, ContinuousLinearMap.comp_apply, zero, map_zero]

#print axioms registered_fourth_row_test
/-- The stress reader already symmetrizes the two ordered tangent slots.
The entire fourth covector uses twice the single ordered primary/cubic
zero mode and once the quadratic self mode. -/
theorem registered_fourth_stress_projection
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (a : L) (z : X)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (hz : z ∈ (site.chart a).target) :
    let installed := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor installed U V Z
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let read := fun P Q ↦ integerFeedbackStressRead N.stress
      (integerGramBinary (k P) (k Q) (site.chart a) z 0).1
    N.readGlobalMeanTensor T z = -((2 : ℝ) • read U Z + read V V) := by
  intro installed T k read
  let gram := fun P Q u v ↦ formalTrigMean
    (physicalGramCoefficients (k P) (k Q) (site.chart a) z u v)
  have flip (P Q) (u v : X) : gram P Q u v = gram Q P v u :=
    physicalGram_zero_transpose (k P) (k Q) (site.chart a) z u v
  have slot (P Q) (u v : X) :
      read P Q (N.stress.symm (symmetricSquareProduct X u v)) =
        (gram P Q u v + gram Q P u v)/2 := by
    dsimp only [read]
    rw [integerFeedbackStressRead_product,
      (integerGramBinary_apply (k P) (k Q) (site.chart a) z u v 0).1,
      (integerGramBinary_apply (k P) (k Q) (site.chart a) z v u 0).1]
    exact congrArg (fun t : ℝ ↦ (gram P Q u v + t)/2) (flip P Q v u)
  apply N.nativeSlotMap_injective
  funext i
  let u := nativeSlotBasis n i.1
  let v := nativeSlotBasis n i.2
  let s := N.stress.symm (symmetricSquareProduct X u v)
  change N.readGlobalMeanTensor T z s = (-((2:ℝ) • read U Z + read V V)) s
  have full : N.readGlobalMeanTensor T z s =
      -(gram U Z u v + gram Z U u v + gram V V u v) :=
    (N.readGlobalMeanTensor_slot T z u v).trans
      (mixed_fourth_zero_tensor_mean site phase wave U V Z a z u v hz)
  rw [full]
  change _ = -((2 : ℝ) • read U Z s + read V V s)
  rw [smul_eq_mul]
  dsimp only [s]
  rw [slot U Z u v,slot V V u v]
  ring

#print axioms registered_fourth_stress_projection

/-- A necessary fourth-order bound directly on the two original projected
Gram blocks. The same inequality holds at each observed shape row, before
any choice of a normal placement is used in the test. -/
theorem registered_fourth_projected_threshold [DecidableEq L]
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M)
    (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
    (stage m : ℕ) (cost : NativeGridSeedCosts) (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (receipt : CommonGridFourthNormalMeans cost site phase wave stage m U V Z)
    (a : L) (z : X) (atObs : z ∈ site.obs a)
    (N : NormalMeanChart S h site.G (site.chart a) site.slope)
    (hz : z ∈ N.domain) (imm : Injective (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z))
    (dim : Module.finrank ℝ (CriticalEmbedding.E (criticalDim n)) =
      Module.finrank ℝ X + Module.finrank ℝ (CriticalEmbedding.E h)) :
    let installed := site.withMaterialPhases phase wave
    let k := fun P : MixedPhysicalWeight (ℕ ⊕ ℕ) n M ↦
      P.carriers (installed.phase a) (installed.wavelength a)
    let read := fun P Q ↦ integerFeedbackStressRead N.stress
      (integerGramBinary (k P) (k Q) (site.chart a) z 0).1
    ‖((2 : ℝ) • read U Z + read V V).comp (N.row z).ker.subtypeL‖ ≤
      ‖integerFeedbackStressRead N.stress‖ * ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ)) := by
  intro installed k read
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _)
    (mul_nonneg (cost.meanError 2).property (Real.rpow_nonneg site.positive.le _)))
  intro q
  have bound := registered_fourth_kernel_threshold site phase wave stage m cost U V Z
    receipt a z atObs N hz imm dim q.val q.property
  rw [registered_fourth_stress_projection site phase wave U V Z a z N (N.inside hz)] at bound
  change ‖-(((2 : ℝ) • read U Z + read V V) q.val)‖ ≤ _ at bound
  rw [norm_neg] at bound
  exact bound

#print axioms registered_fourth_projected_threshold

/-- Exact price of a projected error in the normalization of the fourth
mode jet. Both the target and the normalization use the same amplitude. -/
theorem registered_fourth_normalized_threshold {amp : ℝ} (positive : 0 < amp)
    (e cost error : ℝ) :
    let A₀ := (amp^e)^(-3:ℝ)*amp^(-(e/32))
    (error ≤ cost*amp^(1/8:ℝ) ↔
      A₀⁻¹*error ≤ cost*amp^(1/8+3*e+e/32)) := by
  intro A₀
  have pos : 0 < A₀ := mul_pos
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos positive _) _)
    (Real.rpow_pos_of_pos positive _)
  have exponent : A₀ = amp^(-(3*e+e/32)) := by
    dsimp only [A₀]
    rw [← Real.rpow_mul positive.le,← Real.rpow_add positive]
    congr 1
    ring
  rw [inv_mul_le_iff₀ pos,exponent,
    mul_left_comm (amp^(-(3*e+e/32))) cost,
    ← Real.rpow_add positive,show -(3*e+e/32)+(1/8+3*e+e/32) = (1/8:ℝ) by ring]

#print axioms registered_fourth_normalized_threshold

#print axioms normal_mean_residual_on_kernel
#print axioms masked_normalKernelRead_zero

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
