import CriticalEmbedding.Feedback.RadialPaidObstruction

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
attribute [local instance 2500] registeredRootRiemannianENorm

/-- Intersect the elected state budgets with the feedback budgets of the
same installation. The zeroth entry, reference table and both bands are
retained, along with the measured order for the smoothed reference. -/
theorem OriginalRadialPrimaryInstallationFor.registered_stage_receipts_with_source
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ held τ : ℝ, ∃ t : Fin («D».beforePulse+1) → ℝ,
    ∃ A price η : ℝ, ∃ u : M → ReferenceAmbient n,
    let rat := fun k : Fin «D».beforePulse => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last «D».beforePulse)
    let rt₀ := totalRatio τ t
    let debit := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (debit.family (n:=n) A) A price η u,
    let slope := A*rt₀
    ∃ slopePos : 0 < slope, ∃ slopeOne : slope ≤ 1,
    ∃ (widths : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (pulse e : Installation.FiniteInstallationFamily.Scale),
    ∃ widthSmall : (e:ℝ) ≤ 1,
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s
      pl.immersive pl.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let trajectory := realize (n:=n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
      widths (fun k => A*rat k) pulse (A*rp₀)
    ∃ doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
    let Fout := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=chosen) (analytic:=initial) (hα:=weightInitialAllowance_pos req hmc)
      (guard:=room) (hg:=positive) ∧
    ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
    (∀ (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)),
     EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope) ∧
    (∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K) ∧
    OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (chosen.block 1).grade (chosen.block 0).ε h₀ ∧
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    (let spec := installedQuarticAmplitude_spec atlas chosen initial
        (weightInitialAllowance_pos req hmc) room positive
     let start := PhysicalIterationState.first (n:=n) (M:=M) h₀ spec.1 spec.2.1
     PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) 0 start ∧
       h₀ ≤ finiteExitCap atlas chosen caps room positive 0 ∧
       CurrentPhysicalEllipticity g Fout ∧ start.low atlas centers e = 0 ∧
       ‖start.low atlas centers e‖ < room) ∧
    (∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k) ∧
    (∀ k : ℕ, let entry := if k = 0 then h₀ else finiteExitCap atlas chosen caps room positive k
    0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀(stage:ℕ) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) stage state →
      state.amplitude≤h₀ →
      state.amplitude≤finiteExitCap atlas chosen caps room positive stage →
      ‖state.low atlas centers e‖≤room →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        installedHeight.1 slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact OriginalRadialPrimaryInstallationAt.registered_stage_receipts_with_source_at
    (keepPivot:=false) installed

#print axioms OriginalRadialPrimaryInstallationFor.registered_stage_receipts_with_source

/-- If a prescribed embedding were missing, every sufficiently small
admissible room would contain a specific unsuccessful state. It comes with
the actual cap, both frequency bands, the paid sampling inventory and all
the local Gaussian estimates on that very state. -/
theorem OriginalRadialPrimaryInstallationFor.registered_paid_obstruction_with_immersion
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r)
    (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (cbPos : 0 < cb) (dbPos : 0 < db)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (loss : ℕ → ℝ) (gapLoss : ∀ k, loss k < 7/8) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*slope) (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      (∀ W mass : ℝ, 0 ≤ W → W * ceiling k ≤ 1 → mass ≤ W*h^(-loss k) →
        mass*h^(7/8:ℝ) ≤ ceiling k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at
    (keepPivot:=false) installed cutoff cbPos dbPos hdist absent loss gapLoss

#print axioms OriginalRadialPrimaryInstallationFor.registered_paid_obstruction_with_immersion

/-- One registered book supplies the quadratic windows, the degree and
angular prices and the actual initial and successor caps. The charged returns and
budgets use the same two fees. The selected terminal map, entry, height,
registered windows and density estimates survive this projection. The finite
installation and the metric start share its original terminal map. At the
actual successor budget the first state keeps its zero low part and exit cap. -/
theorem OriginalRadialPrimaryInstallationFor.registered_stage_receipts
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ held τ : ℝ, ∃ t : Fin («D».beforePulse+1) → ℝ,
    ∃ A price η : ℝ, ∃ u : M → ReferenceAmbient n,
    let rat := fun k : Fin «D».beforePulse => prefixRatio t k.castSucc
    let rp₀ := prefixRatio t (Fin.last «D».beforePulse)
    let rt₀ := totalRatio τ t
    let debit := electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
      (fun _ _ => 1) rat rp₀ rt₀ held
    ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f (debit.family (n:=n) A) A price η u,
    let slope := A*rt₀
    ∃ slopePos : 0 < slope, ∃ slopeOne : slope ≤ 1,
    ∃ (widths : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
      (pulse e : Installation.FiniteInstallationFamily.Scale),
    ∃ widthSmall : (e:ℝ) ≤ 1,
    let data₀ := innerPulseRecipe «D» raw z m ρ θ ds χ ε held weight
    let cols₀ := actualGraphColumns data₀ f u (inventoryHeight «D» height) s
      pl.immersive pl.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
    let trajectory := realize (n:=n) data₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
      widths (fun k => A*rat k) pulse (A*rp₀)
    ∃ doors : ∀ k ≤ «D».beforePulse, ProjectionDoor (n:=n) (trajectory k).F (trajectory (k+1)).F,
    let Fout := originalMeasuredTerminalMap (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
    OriginalInstalledCorrectionAt (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (blocks:=chosen) (analytic:=initial) (hα:=weightInitialAllowance_pos req hmc)
      (guard:=room) (hg:=positive) ∧
    ∃ installedHeight : OriginalInstalledHeight (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies),
    (∀ (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)),
     EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope) ∧
    (∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K) ∧
    OriginalInstalledFirstTable (atlas:=atlas) (hh:=hh) (place:=pl) (seed:=seed) (q:=p) (spray:=live)
      (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
      (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (chosen.block 1).grade (chosen.block 0).ε h₀ ∧
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    (let spec := installedQuarticAmplitude_spec atlas chosen initial
        (weightInitialAllowance_pos req hmc) room positive
     let start := PhysicalIterationState.first (n:=n) (M:=M) h₀ spec.1 spec.2.1
     PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) 0 start ∧
       h₀ ≤ finiteExitCap atlas chosen caps room positive 0 ∧
       CurrentPhysicalEllipticity g Fout ∧ start.low atlas centers e = 0 ∧
       ‖start.low atlas centers e‖ < room) ∧
    (∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k) ∧
    (∀ k : ℕ, let entry := if k = 0 then h₀ else finiteExitCap atlas chosen caps room positive k
    0 < entry ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀(stage:ℕ) (state:PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard atlas centers e widthSmall chosen.block g Fout ((e:ℝ)*slope) stage state →
      state.amplitude≤h₀ →
      state.amplitude≤finiteExitCap atlas chosen caps room positive stage →
      ‖state.low atlas centers e‖≤room →
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        installedHeight.1 slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed.registered_stage_receipts_with_source
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K tolerance hK ht costs charges upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,rawPlan⟩ := respond request req
  obtain ⟨pl,slopePos,slopeOne,widths,pulse,e,widthSmall,doors,correction,installedHeight,
    embedded,finite,firstTable,rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ :=
      rawPlan
  refine ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,?_⟩
  intro rat rp₀ rt₀ debit
  refine ⟨pl,?_⟩
  intro slope
  refine ⟨slopePos,slopeOne,widths,pulse,e,widthSmall,?_⟩
  intro data₀ cols₀ trajectory
  refine ⟨doors,?_⟩
  intro Fout
  refine ⟨correction,installedHeight,embedded,finite,firstTable,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,firstState,exits,paid,states⟩ :=
    atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,firstState,exits,paid,?_⟩
  intro stage state std initialPaid exit low
  exact (states stage state std initialPaid exit low).2

#print axioms OriginalRadialPrimaryInstallationFor.registered_stage_receipts

/-- If a prescribed embedding were missing, every sufficiently small
admissible room would contain a specific unsuccessful state. It comes with
the actual cap, both frequency bands, the paid sampling inventory and all
the local Gaussian estimates on that very state. -/
theorem OriginalRadialPrimaryInstallationFor.registered_paid_obstruction
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationFor true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r)
    (cutoff : ∀ i y, |atlas.cutoff i y| ≤ 1)
    (cbPos : 0 < cb) (dbPos : 0 < db)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨g.toRiemannianMetric⟩
     dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPrices true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : L, Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K tolerance : ℝ, 0 ≤ K → 0 < tolerance →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance g atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : L → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*slope) (fun k => (parAt k).β) h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      ∀ (phase:L→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:L→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) g Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
          B' p (fun i x=>(fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          g (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:L,Fintype.card (bank.Label o true)) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed.registered_paid_obstruction_with_immersion cutoff cbPos dbPos hdist absent
      (fun _ => 0) (fun _ => by norm_num)
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive within comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K tolerance hK ht costs charges upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ := respond request req
  refine ⟨hp,h1,first,upper,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,receipt⟩ := atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  refine ⟨receipt.1,?_⟩
  intro phase wave
  obtain ⟨R,_,partition⟩ := receipt.2.2.2 phase wave
  exact ⟨R,partition⟩

#print axioms OriginalRadialPrimaryInstallationFor.registered_paid_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
