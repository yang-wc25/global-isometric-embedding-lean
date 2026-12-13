import CriticalEmbedding.Feedback.FundedNormalHistory
import CriticalEmbedding.Feedback.RadialGroundRows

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

/-- This inverse price uses the row and inverse prices already known
before the failed state, and is shared by all cells and all lower orders. -/
abbrev registeredMaterialInversePrice (n m : ℕ) (B I : ℝ) : ℝ :=
  (registered_integral_metric_and_reader (CriticalEmbedding.E (criticalDim n-n))
    (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
    (m+513) B I).choose

/-- At the original window, keep the full row and reader receipt when
requested. At false this reduces to the old window equality. -/
abbrev RegisteredMaterialWindow
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    (retainRows : Bool)
    (N : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ)
    (Z : Set (CriticalEmbedding.E n)) (y : CriticalEmbedding.E n) (t w : ℝ)
    (m : ℕ) (B I : ℝ) : Prop :=
  match retainRows with
  | false => Z = Metric.ball y t
  | true => Z = Metric.ball y t ∧
      let K := registeredMaterialInversePrice n m B I
      0 < K ∧
      (∀ z ∈ Z, FullMeanReaderJetPrice (registeredStressCoordinateMetric n) (m+513) K (N.row z)) ∧
      ∀ j ≤ m, PurchasedNormalRowBounds N (registeredStressCoordinateMetric n) j Z w (B+1) K

/-- The same cell has the high row, its derivative and the frame. One
application of the metric and reader estimate suffices for every order. -/
theorem registered_material_window_paid
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    (retainRows : Bool)
    (N : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ)
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    {J : ℕ} (m : ℕ) (ht : 0 < t) (window : Z = Metric.ball y t)
    (rows : PurchasedNormalRowBounds N (registeredStressCoordinateMetric n) J Z t B I)
    (full : ∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 1 → (v : ℝ) ≤ 2*t → ∀ T ⊆ Z,
      WeightedJetBound (max 1 m) v T N.row (B+1) ∧
      WeightedJetBound (max 1 m) v T (fderiv ℝ N.row) (B+1) ∧
      WeightedJetBound (max 1 m) v T N.frame 2) :
    RegisteredMaterialWindow retainRows N Z y t (min t (1/2)) m B I := by
  cases retainRows with
  | false => exact window
  | true =>
    have buy := (registered_integral_metric_and_reader (CriticalEmbedding.E (criticalDim n-n))
      (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      (m+513) B I).choose_spec
    have first := (rows.2 ⟨2*t,by positivity⟩ le_rfl Z Subset.rfl).1
    have atPoint (z : CriticalEmbedding.E n) (hz : z ∈ Z) :=
      buy.2 (N.row z) (by
        simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using first.2 0 (Nat.zero_le _) z hz)
        (J+513) (rows.1 z hz)
    refine ⟨window,?_⟩
    intro K
    refine ⟨buy.1,fun z hz => (atPoint z hz).2,?_⟩
    intro j enough
    constructor
    · intro z hz
      obtain ⟨onto,sectionR,price,all⟩ := (atPoint z hz).1
      exact ⟨onto,sectionR,price,fun k hk => all k (hk.trans (Nat.add_le_add_right enough 513))⟩
    · intro v fits T inside
      have one : (v:ℝ) ≤ 1 := by linarith only [fits,min_le_right t (1/2:ℝ)]
      have twice : (v:ℝ) ≤ 2*t := by linarith only [fits,min_le_left t (1/2:ℝ)]
      obtain ⟨row,jet,frame⟩ := full v one twice T inside
      have le : j ≤ max 1 m := enough.trans (le_max_right _ _)
      exact ⟨⟨row.1,fun l hl => row.2 l (hl.trans le)⟩,
        ⟨jet.1,fun l hl => jet.2 l (hl.trans le)⟩,
        ⟨frame.1,fun l hl => frame.2 l (hl.trans le)⟩⟩

#print axioms registered_material_window_paid

/-- This extra cap is independent of the selected packet, angular order
and flight loss. Hence the original width can be retained after election. -/
theorem registered_material_width_cap (stage : ℕ) :
    ∃ c > (0:ℝ), ∀ h > (0:ℝ), h ≤ c → ∀ β : ℝ,
      min ((1+32:ℝ)*h^(blockExponent stage/2-β-(blockExponent stage/640-β))) (1/2) =
        (1+32:ℝ)*h^(blockExponent stage/2-β-(blockExponent stage/640-β)) := by
  let gain := blockExponent stage/2-blockExponent stage/640
  have pos : 0 < gain := by
    dsimp only [gain]
    linarith only [blockExponent_pos stage]
  refine ⟨((1:ℝ)/66)^gain⁻¹,Real.rpow_pos_of_pos (by norm_num) _,?_⟩
  intro h hp small β
  have paid := Real.rpow_le_rpow hp.le small pos.le
  rw [Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 1/66) pos.ne'] at paid
  apply min_eq_left
  rw [show blockExponent stage/2-β-(blockExponent stage/640-β) = gain by
    dsimp only [gain]
    ring]
  linarith only [paid]

#print axioms registered_material_width_cap

set_option maxHeartbeats 50000000 in
/-- The integral and original material thresholds are paid on the very same installation. -/
abbrev RegisteredJointStageReceipts (retainRows : Bool)
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationWithJointShell true true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r (fun book => book.originalOuterShell)) : Prop :=
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames «D») (atlas:=atlas)
      (g:=g) (spray:=live) (q:=p) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧ book.originalOuterShell ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) g atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ material : ℕ → ℕ,
    let demand := fun k => max 1 (material k)
    let wanted := fun k => demand k+514
    ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ aux : ℕ → TransferBlock,
    ∃ collar : PrefixChartCollars atlas «D».beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    RegisteredSourceFields retainRows (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧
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
    ∃ integralPrice : ℕ → ℝ, integralPrice 0=initialFee ∧ ∀ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) → ceiling 0 = tolerance →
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
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout
        slope weightL α room stage (max (chosen.block (stage+1)).grade (wanted stage)) state ∧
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
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          RegisteredMaterialWindow retainRows (R xm).normal (R xm).packet.window (R xm).center
            t (min t (1/2)) (material stage) (rowCost stage) (inverseCost stage) ∧
          (∀ hw:0<t/128,∀ Z⊆(R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) ⟨t/128,hw⟩ Z (integralPrice stage)) ∧
          ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ (R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : L, Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage) ∧
            A.packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
            WeightedJetBound (material stage) w A.active (A.packet.templateRaw f)
              (highSlow stage (rowCost stage) (inverseCost stage))) ∧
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
            ((G i).labels z a).1 ((G i).labels z a).2

set_option maxHeartbeats 50000000 in
theorem OriginalRadialPrimaryInstallationWithJointShell.registered_stage_material_receipts_row_orders (retainRows : Bool)
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (unit : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (installed : OriginalRadialPrimaryInstallationWithJointShell true true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r (fun book => book.originalOuterShell)) :
    RegisteredJointStageReceipts (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) («D»:=«D») (live:=live) retainRows installed := by
  classical
  unfold RegisteredJointStageReceipts
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,shell,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,shell,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro material demand wanted
  let shapeOrder := wanted 0
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,law,depthPaid,readerPaid,
    early,hEarly,entries⟩ := select room positive within comparison velocity
  obtain ⟨aux,firstCap,sourceObs,firstPos,purchase⟩ :=
    exists_registered_integral_purchase_with_atlas atlas unit chosen prices room positive wanted
  have prepaid:=OriginalTerminalTemplates.Anchors.sampledBookPricesAt.gaussian
    (holdPivot:=true) (quadratic:=true) cash
  let firstRow:=max 1 (tol+quote.Kfast+quote.η)
  have rowNN:0≤firstRow:=zero_le_one.trans (le_max_left _ _)
  have invNN:0≤quote.K:=quote.numbers.2.2.2.2.1.le
  obtain ⟨initialFee,gate,gatePos,_,openGate⟩:=bank.integral_initial_exit_price_and_rows
    (g:=g) (rooms:=rooms) (fun _ _ k=>nativeSamplingUnitBall_compact k) prepaid
    (chosen.block 0).grade (demand 0) (le_max_left _ _) weightL α early room firstRow quote.K
    1 1 quote.gaussianValue hα hEarly.le positive.le rowNN invNN zero_lt_one zero_lt_one

  obtain ⟨_,_,_,_,_,full⟩ := OriginalTerminalTemplates.Anchors.WeakMaterialQuote.AngularStageLaw.prices
    (anchors:=bank) (sampleAll:=true) law prepaid
  choose whole wholePos each using fun k:ℕ=>full (material k)
  choose reader readerPos readerPaidAt using fun (k:ℕ) (B I:ℝ)=>
    registered_integral_reader (CriticalEmbedding.E (criticalDim n-n)) (registeredStressCoordinateMetric n)
      (registeredStressCoordinateMetric_positive n) (material k) (B+1) I
  let highSlow (k:ℕ) (B I:ℝ):=registeredIntegralRawFee (material k) bank.stemBudget (B+1)
    (reader k B I) (whole k) ‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖
  have highOne (k:ℕ) (B I:ℝ):1≤highSlow k B I:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,
    RegisteredSourceFields.mk retainRows law sourceObs,initialFee,highSlow,highOne,?_⟩
  intro parAt required
  obtain ⟨degrees,gap⟩ := registered_degree_schedule parAt required
  obtain ⟨slots,reserve,speeds,layout,coord,angular,inventory,ask⟩ := entries parAt degrees
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨refined,back⟩ : ∃ refined : RegisteredRadialCharges,
      ∀ (k : ℕ) (slow joint eps h : ℝ), 0 < h →
        h ≤ (refined.cap atlas geometry (parAt k) slow joint eps : ℝ) →
        h ≤ (charges.cap atlas geometry (parAt k) slow joint eps : ℝ) ∧ RegisteredFlightGain (parAt k) h := by
    exact (charges.with_flight_gain parAt).imp fun _ parts => parts.2.2 atlas geometry
  have order := registered_charge_at (ask K tolerance hK ht costs) refined
  obtain ⟨taylor,hT,belowT,mesh,grid,ratio,budget,Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,
    mc,hmc,mcGeo,mcPDE,metric,respond⟩ := order (min upperBound (min firstCap gate)) (lt_min hUpper (lt_min firstPos gatePos))
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨⟨numeric,firstRows,firstBudget⟩,minHeld,heldOne,chooseHeld⟩ := respond request req
  have firstSmall : h₀ ≤ taylor :=
    numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have spec := installedQuarticAmplitude_spec atlas chosen initial
    (weightInitialAllowance_pos req hmc) room positive
  refine ⟨numeric.1,spec.2.1,numeric.2.1,firstSmall.trans (belowT.trans ((min_le_right _ _).trans (min_le_left _ _))),?_⟩
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,
    bill,hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩ := chooseHeld minHeld le_rfl
  obtain ⟨μGate,hGate,initialBuy⟩:=openGate H hH.le
  obtain ⟨τ,hτ,tauCap,t,htime,maxA,hA,byAmp,fee,hfee,pick⟩ :=
    chooseRatio 1 zero_lt_one μGate hGate
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩ := pick (maxA/2) ⟨half_pos hA,half_lt_self hA⟩
  obtain ⟨seeds,last,hlast,narrow⟩ := windows
  obtain ⟨base,_,baseOne,_,horizontal,widths,pulse,e,_,pulseBase,ePulse,_,_,measured,run⟩ := narrow 1 zero_lt_one
  obtain ⟨doors,correction,installedHeight,firstTable,savedCap,_,starts,_,_,curvature,
    rowCost,inverseCost,rowZero,inverseZero,density⟩ := run
  obtain ⟨slow,joint,feesAtZero,schedule⟩ := density
  refine ⟨minHeld,τ,t,maxA/2,fee,η,u,?_⟩
  intro rat rp₀ rt₀ debit
  refine ⟨pl,?_⟩
  intro slope
  have ratioOne:rt₀≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(htime j).1.le) (fun j _=>(htime j).2))).trans hτ.2
  have μpaid:slope≤μGate:=
    (mul_le_of_le_one_right (half_pos hA).le ratioOne).trans ((half_lt_self hA).le.trans byAmp)
  obtain ⟨laterFee,laterCap,laterPos,laterBuy⟩:=bank.integral_positive_exit_prices_and_rows
    (g:=g) (rooms:=rooms) (fun _ _ k=>nativeSamplingUnitBall_compact k) prepaid
    demand (fun k=>le_max_left _ _) rowCost inverseCost weightL α slope quote.gaussianValue hα
  let integralPrice:=fun k:ℕ=>if k=0 then initialFee else laterFee k
  refine ⟨μpos,μone,widths,pulse,e,ePulse.trans (pulseBase.trans baseOne),?_⟩
  intro data₀ cols₀ trajectory
  refine ⟨doors,?_⟩
  intro Fout
  have finite : ∃ I : FiniteInstallationTo g (fun x => s • height x)
      (criticalHeightReadout n h₇) Fout (cb/2) (db/4), I.K = «D».beforePulse+2 ∧ 2 ≤ I.K := by
    obtain ⟨I,len,_,_⟩ := installedHeight.2.1
    have projected : criticalHeightReadout n h₇ ∘
        (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) = (fun x => s • height x) :=
      funext (criticalHeightReadout_graph h₇ u height s)
    rw [← projected]
    exact ⟨I,len,(show 2 ≤ «D».beforePulse+2 by omega).trans_eq len.symm⟩
  obtain ⟨I,lengthI,many⟩ := finite
  have embedded (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      dist = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal)) : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => s • height x) cb db Fout e slope := by
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨margin,closed⟩ := installedHeight.2.2 hdist
    exact ⟨installedHeight.1,closed,margin,⟨I,many⟩,correction⟩
  refine ⟨correction,installedHeight,embedded,⟨I,lengthI,many⟩,firstTable,
    rowCost,inverseCost,rowZero,inverseZero,
    slow,joint,feesAtZero,integralPrice,rfl,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨widthSmall,old,oldBounds,oldZero,_,successor,reference,states⟩ := atCenters centers
  obtain ⟨_,feedback⟩ := measured.2
  obtain ⟨_,baseRead⟩ := feedback.2 centers
  have paidBoth : initial 0 ≤ min firstCap gate :=
    (min_le_right _ _).trans (mcPDE.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (belowT.trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have paidCap:=paidBoth.trans (min_le_left _ _)
  have paidGate:=paidBoth.trans (min_le_right _ _)
  let full := max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
  let G := max (full+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
  have covers : max (chosen.block 1).grade (wanted 0) ≤ G := by
    exact max_le ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((show wanted 0 ≤ full from le_max_left _ _).trans
        ((Nat.le_succ _).trans (le_max_left _ _)))
  obtain ⟨extra,extraBounds,extraZero,_,_,read⟩ :=
    purchase (initial:=initial) paidCap g Fout centers e widthSmall slope weightL α μpos μone
      installedHeight.1 G covers (feedback.1 centers) baseRead
  let bound:=fun k:ℕ=>if k=0 then initial 0 else laterCap k
  have boundPos (k:ℕ):0<bound k:=by
    by_cases z:k=0
    · simpa only [bound,if_pos z] using weightInitialAllowance_pos req hmc 0
    · simpa only [bound,if_neg z] using laterPos k
  let caps:=fun k=>min (old k) (min (extra k) (bound k))
  have left (k:ℕ):caps k≤old k:=min_le_left _ _
  have right (k:ℕ):caps k≤extra k:=(min_le_right _ _).trans (min_le_left _ _)
  have late (k:ℕ) (hk:k≠0):caps k≤laterCap k:=by
    have h:caps k≤bound k:=(min_le_right _ _).trans (min_le_right _ _)
    simpa only [bound,if_neg hk] using h
  have capBounds (k : ℕ) : 0 < caps k ∧ caps k ≤ initial k :=
    ⟨lt_min (oldBounds k).1 (lt_min (extraBounds k).1 (boundPos k)),(left k).trans (oldBounds k).2⟩
  have atZero : caps 0 = initial 0 := by simp only [caps,bound,if_pos rfl,oldZero,extraZero,min_self]
  have same := installedQuarticAmplitude_initial_congr atlas chosen caps initial room positive atZero
  have oldExit := finiteExitCap_mono atlas chosen caps old room positive left
  have extraExit := finiteExitCap_mono atlas chosen caps extra room positive right
  have table : EndpointReferenceTable atlas chosen centers e Fout caps room positive := by
    intro stage amp w pos paid wp wone i k hk high y hy
    exact reference stage amp w pos (paid.trans (oldExit (stage+1))) wp wone i k hk high y hy
  obtain ⟨_,_,entered,elliptic,lowZero,lowSmall⟩ := correction centers
  have startPaid : h₀ ≤ finiteExitCap atlas chosen caps room positive 0 := by
    rw [finiteExitCap_congr_at atlas chosen caps initial room positive 0 atZero]
    exact entered.2.2.2.1
  have exits : ∀ k, finiteExitCap atlas chosen caps room positive k ≤ initial k :=
    fun k => (finiteExitCap_le_uniform atlas chosen caps room positive k).trans
      ((min_le_left _ _).trans (capBounds k).2)
  refine ⟨caps,capBounds,atZero,same,fun k hk => (left k).trans (successor k hk).1,
    table,⟨entered.1,startPaid,elliptic,lowZero,lowSmall⟩,exits,?_,?_⟩
  · intro k entry
    by_cases hk : k = 0
    · subst k
      have eq : entry = h₀ := if_pos rfl
      refine ⟨numeric.1.trans_eq eq.symm,?_⟩
      intro h hp hle
      have smallH : h ≤ h₀ := hle.trans_eq eq
      have paid := registered_row_at (firstRows h hp smallH)
      rw [feesAtZero.1,feesAtZero.2,zero]
      have actual := back 0 quote.initialSlowFee quote.initialJointFee tolerance h hp paid.1
      exact ⟨actual.1,actual.2,paid.2,firstBudget (gap 0).2.2 h hp smallH⟩
    · have eq : entry = finiteExitCap atlas chosen caps room positive k := if_neg hk
      have pos := (finiteExitCap_spec atlas chosen (fun _ => 0) ⟨1,zero_lt_one⟩ le_rfl
        caps (fun j => (capBounds j).1) room positive k).1
      refine ⟨pos.trans_eq eq.symm,?_⟩
      intro h hp hle
      have spend := (successor k hk).2 h hp ((hle.trans_eq eq).trans (oldExit k))
      have paid := registered_row_at spend.1
      have actual := back k (slow k) (joint k) (ceiling k) h hp paid.1
      exact ⟨actual.1,actual.2,paid.2,spend.2 (gap k).2.2⟩
  · intro stage state std initialPaid exit low
    obtain ⟨high,integral⟩ := read stage state std initialPaid (exit.trans (extraExit stage)) low
    refine ⟨?_,integral,?_⟩
    · exact (grade stage) ▸ high
    intro phase wave par J fee site t₁ own
    obtain ⟨R,E₀,eq,bumps,bands,counts,trace,rest⟩ :=
      states stage state std initialPaid (exit.trans (oldExit stage)) low phase wave
    have fullCharge (xm:M):∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t₁ → ∀ Z ⊆ (R xm).packet.window,
        (R xm).packet.JointCoefficientPrice (demand stage) v Z (integralPrice stage) ∧
        WeightedJetBound (demand stage) v Z (R xm).normal.row (rowCost stage+1) ∧
        WeightedJetBound (demand stage) v Z (fderiv ℝ (R xm).normal.row) (rowCost stage+1) ∧
        WeightedJetBound (demand stage) v Z (R xm).normal.frame 2:=by
      obtain ⟨prior,rows,window,inner,affine,buy⟩:=trace xm
      intro v oneV fits Z inside
      have enough:demand stage+514≤max (chosen.block (stage+1)).grade (wanted stage):=le_max_right _ _
      by_cases start : stage=0
      · subst stage
        rw [rowZero,inverseZero] at rows
        rw [rowZero]
        exact initialBuy chosen initial room positive (weightInitialAllowance_pos req hmc) paidGate
          aux _ rfl enough centers e widthSmall slope μpos μpaid Fout installedHeight.1 state room
          integral low std (prices.prices 0).2.1 initialPaid (slot xm) (inRooms xm) (R xm).center inner
          (fun z hz k hk=>curvature (own xm) (centers (own xm)) z hz k
            (hk.trans ((show demand 0+513≤shapeOrder by dsimp only [shapeOrder,wanted]; omega).trans
              (le_max_left _ _))))
          (R xm).normal affine (parAt 0) (blockExponent 0/640-(parAt 0).β) true
          (physical_fixed_flight_loss (parAt 0)).2.1 (R xm).packet J window rows buy v oneV fits Z inside
      · rw [show integralPrice stage=laterFee stage from if_neg start]
        exact laterBuy stage start chosen caps room positive (late stage start) aux _ enough
          centers e widthSmall Fout installedHeight.1 state room integral std (prices.prices stage).2.1 exit
          (slot xm) (inRooms xm) (R xm).center inner (R xm).normal affine par
          (blockExponent stage/640-par.β) true (physical_fixed_flight_loss par).2.1
          (R xm).packet J window rows buy v oneV fits Z inside
    refine ⟨R,E₀,eq,bumps,bands,counts,?_,?_⟩
    · intro xm
      obtain ⟨prior,rows,window,inner,affine,buy⟩:=trace xm
      have reprice:∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t₁ → ∀ Z ⊆ (R xm).packet.window,
          (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage):=by
        intro v oneV fits Z inside
        have purchased:=(fullCharge xm v oneV fits Z inside).1
        intro j count coeff agrees l
        have jets:=purchased j count coeff agrees l
        exact ⟨jets.1,fun k hk=>jets.2 k (hk.trans (le_max_right _ _))⟩
      have ht : 0 < t₁ := by
        have paidWidth : 0 < t₁/128 := rest.choose
        linarith only [paidWidth]
      have highWindow := registered_material_window_paid retainRows (R xm).normal
        (material stage) ht window rows
        (fun v oneV fits Z inside => (fullCharge xm v oneV fits Z inside).2)
      refine ⟨prior,rows,highWindow,?_,reprice⟩
      intro hw Z inside
      have power:state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))≤1 :=
        Real.rpow_le_one state.positive.le state.small.le (by linarith only [blockExponent_pos stage])
      have smallWidth:t₁/128≤1:=by
        change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128≤1
        linarith only [power]
      exact reprice ⟨t₁/128,hw⟩ smallWidth (by change t₁/128≤2*t₁; linarith only [hw]) Z inside

    obtain ⟨hw,oneSlow,⟨vMean,uMean,receipts⟩,rest⟩:=rest
    refine ⟨hw,?_⟩
    intro w
    refine ⟨oneSlow,⟨vMean,uMean,?_⟩,rest⟩
    intro xm A
    obtain ⟨rad,nearby,obs,c,f,counted,bounded,margin,old,mean,raw⟩:=receipts xm
    refine ⟨rad,nearby,obs,c,f,counted,bounded,margin,old,mean,?_⟩
    have power:state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))≤1 :=
      Real.rpow_le_one state.positive.le state.small.le (by linarith only [blockExponent_pos stage])
    have smallWidth:(w:ℝ)≤1:=by
      change (1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))/128≤1
      linarith only [power]
    obtain ⟨rows,jets,frames⟩:=(fullCharge xm w smallWidth
      (by change t₁/128≤2*t₁; linarith only [hw]) A.active A.subset).2
    have enough:material stage≤demand stage:=le_max_right _ _
    have angle:r*state.amplitude^par.β∈Ioc (0:ℝ) r :=
      ⟨mul_pos (hδ.trans_le small) (Real.rpow_pos_of_pos state.positive _),
        mul_le_of_le_one_right (hδ.le.trans small) (Real.rpow_le_one state.positive.le state.small.le par.beta_pos.le)⟩
    refine raw rfl (registeredStressCoordinateMetric_positive n) (material stage) (rowCost stage+1)
      (reader stage (rowCost stage) (inverseCost stage)) (whole stage) (readerPos _ _ _).le
      (wholePos stage).le (each stage _ angle)
      ⟨rows.1,fun l hl=>rows.2 l (hl.trans enough)⟩
      ⟨jets.1,fun l hl=>jets.2 l (hl.trans enough)⟩
      ⟨frames.1,fun l hl=>frames.2 l (hl.trans enough)⟩ ?_
    intro z hz
    refine readerPaidAt stage (rowCost stage) (inverseCost stage) _ ?_ (J+513)
      ((trace xm).2.1.1 z (A.subset hz))
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using rows.2 0 (Nat.zero_le _) z hz

#print axioms OriginalRadialPrimaryInstallationWithJointShell.registered_stage_material_receipts_row_orders

set_option maxHeartbeats 50000000 in
theorem OriginalRadialPrimaryInstallationWithJointShell.registered_stage_material_receipts
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (unit : ∀ i w, |atlas.cutoff i w| ≤ 1)
    (installed : OriginalRadialPrimaryInstallationWithJointShell true true (tol:=tol)
      (j₀:=registeredMaterialTensor n) (basis₀:=basis₀) (chart:=chart)
      (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
      (laws:=fun _ _ k => (volume : Measure (NativeMarkSource 96 k)))
      (bodies:=fun _ _ k => nativeSamplingUnitBall k)
      (hh:=hh) (seed:=seed) (spray:=live) (q:=p)
      (g:=g) (g₀:=g₀) (h₇:=h₇) (height:=height) (s:=s) (dist:=dist)
      (cb:=cb) (db:=db) (lim:=lim) (χ:=χ) (weight:=weight) (weak:=weak) (fields:=fields)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies)
      (atlas:=atlas) (names:=inventoryMeasuredRowNames «D») r (fun book => book.originalOuterShell)) :
    RegisteredJointStageReceipts (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) («D»:=«D») (live:=live) false installed :=
  OriginalRadialPrimaryInstallationWithJointShell.registered_stage_material_receipts_row_orders
    (hh:=hh) (seed:=seed) (rawSmooth:=rawSmooth) (core:=core)
      (copies:=copies) («D»:=«D») (live:=live) false unit installed

#print axioms OriginalRadialPrimaryInstallationWithJointShell.registered_stage_material_receipts

/-- If a prescribed embedding were missing, every sufficiently small
admissible room would contain a specific unsuccessful state. It comes with
the actual cap, both frequency bands, the paid sampling inventory and all
the local Gaussian estimates on that very state. -/
theorem OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using (route : RegisteredExitRule n)
    {keepPivot : Bool}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationAt keepPivot true (tol:=tol)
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
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true keepPivot ∧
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
        ((e:ℝ)*slope) (fun k => (route k (parAt k) : ℝ)) h₀ room (finiteExitCap atlas chosen caps room positive),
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
  classical
  obtain ⟨_,_,guardBound,guardPos,_,_,run⟩ :=
    exists_registered_obstruction_using route g h₇ atlas cutoff cbPos dbPos absent
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := installed.registered_stage_receipts_with_source_at
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,min radius guardBound,hL,hα,lt_min hr guardPos,
    (min_le_left _ _).trans one,(min_le_left _ _).trans below,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro parAt required
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K tolerance hK ht costs charges upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K tolerance hK ht costs (charges.reserve_mass loss) upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,rawPlan⟩ := respond request req
  obtain ⟨pl,slopePos,slopeOne,widths,pulse,e,widthSmall,doors,correction,installedHeight,
    embedded,_,_,rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ :=
      rawPlan
  have start := embedded hdist
  refine ⟨hp,h1,first,upper,_,e,widthSmall,A * totalRatio τ t,slopePos,slopeOne,start.1,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  intro ceiling ceilingPos zero
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,_,_,paid,states⟩ := atCenters centers
  obtain ⟨failed⟩ := run comparison velocity chosen prices room positive
    (within.trans (min_le_right _ _)) initial (weightInitialAllowance_pos req hmc) parAt
    (fun x => s • height x) _ e (A * totalRatio τ t) slopePos slopeOne start centers widthSmall caps
    (fun k => (capBounds k).1) atZero reference
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  have narrow := states stage state failed.standard failed.initial failed.exit failed.low.le
  have consumed := failed.payment paid
  obtain ⟨original,weighted⟩ := charges.read_reserved_mass loss atlas geometry (parAt k)
    (slow k) (joint k) (ceiling k) h (ceilingPos k) state.positive (gapLoss k) consumed.1
  refine ⟨⟨original,consumed.2⟩,weighted,narrow.1,?_⟩
  intro phase wave par J fee site t₀ own
  obtain ⟨R,partition⟩ := narrow.2 phase wave
  refine ⟨R,?_,partition⟩
  intro xm z hz
  exact registered_sheet_immersion narrow.1 geometry widthSmall start.1 slopePos slopeOne
    par phase wave (own xm) z ((R xm).normal.inside hz)

#print axioms OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using

theorem OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at
    {keepPivot : Bool}
    {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {atlas : BufferedScalarAtlas L n M} {chart : L → M}
    {hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height}
    {rawSmooth : ∀ i, ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i)}
    {B' : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {live : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1:ℝ)) B'}
    {p : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {r tol : ℝ}
    (installed : OriginalRadialPrimaryInstallationAt keepPivot true (tol:=tol)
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
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true keepPivot ∧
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
  exact OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using (registeredOriginalExit n) (keepPivot:=keepPivot) installed cutoff cbPos dbPos hdist absent loss gapLoss
#print axioms OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at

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
