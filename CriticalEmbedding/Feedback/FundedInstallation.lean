import CriticalEmbedding.Feedback.EndpointAssembly

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
section FundedGrid
set_option backward.isDefEq.respectTransparency false

section FundedEntry
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

/-- A unit determinant and zero centre error give an upper bound on
the chosen kernel radius, even for a noncanonical choice. -/
private theorem funded_spectral_le (C : MaterialGridKernelCosts) (R : MixedInverseRates)
    {t : ℝ} (ht : 0 < t) (paid : t⁻¹ ≤ (C.hessian:ℝ)) :
    (C.spectralFraction j dual basis R : ℝ) ≤ t := by
  let w := C.spectralFraction j dual basis R
  have h := C.spectralFraction_spec j dual basis R (Δ:=1) (r:=(w:ℝ)) (err:=0)
    zero_lt_one le_rfl w.2.le (by rw [mul_one]) (by rw [mul_one]; exact w.2.le)
  have unit : 0 + 4*((C.hessian:ℝ)+1)*(w:ℝ) ≤ 1 := h.2.1
  have upper : t⁻¹ ≤ 4*((C.hessian:ℝ)+1) := by
    linarith only [paid, C.hessian.property]
  have hmul := (mul_le_mul_of_nonneg_right upper w.2.le).trans
    (show 4*((C.hessian:ℝ)+1)*(w:ℝ) ≤ 1 by simpa only [zero_add] using unit)
  exact ((inv_mul_le_iff₀ ht).mp hmul).trans_eq (mul_one _)

def SpatialGridPriceBook.fundedFraction (plan : SpatialGridPriceBook) (r : ℕ) :
    {v : ℝ // 0 < v} :=
  let common := commonMaterialSpectralFraction
    (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
  let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
  let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),
    lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
  materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared
    (commonMaterialDeterminantPrice (plan.seed r).determinant)

def SpatialGridPriceBook.fundedCap (plan : SpatialGridPriceBook) (r : ℕ) : ℝ :=
  pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geometry r
    (Convergence.Checks.outputGrade (blockExponent (r+1)))
    (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
    (SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r)

local notation "capAt" => SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar

theorem SpatialGridPriceBook.fundedCap_pos (plan : SpatialGridPriceBook) (r : ℕ) :
    0 < capAt plan r :=
  (pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geometry r
    (Convergence.Checks.outputGrade (blockExponent (r+1)))
    (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
    (SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r)).1

private theorem funded_entry_le (r : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : {v : ℝ // 0 < v}) (small : (w:ℝ) ≤ t ^ physicalFeedbackGain r)
    (entry : a ≤ physicalFeedbackEntryCap r (w:ℝ)⁻¹ 1) : a ≤ t := by
  have pay := ((physicalFeedbackEntryCap_spec (r:=r) (inv_pos.mpr w.property)
    (le_refl (1:ℝ))).2.2 a ha entry).2
  have pow : a ^ physicalFeedbackGain r ≤ (w:ℝ) :=
    ((inv_mul_le_iff₀ w.property).mp pay).trans_eq (mul_one _)
  by_contra! lt
  exact (not_lt_of_ge (pow.trans small)) (Real.rpow_lt_rpow ht.le lt (physicalFeedbackGain_pos r))

/-- Reserve any positive stage thresholds before installation. Only the
Hessian allowance changes. The block prices, sampling parameters,
executed weights and history types stay definitionally unchanged.
The chosen spectral radii need not be monotone. -/
theorem SpatialGridPriceBook.exists_funded_kernel (plan : SpatialGridPriceBook)
    (limit : ℕ → ℝ) (pos : ∀ r, 0 < limit r) :
    ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
      (∀ r i, (kernel r i).angles = (plan.kernel r i).angles ∧
        (kernel r i).rowSlope = (plan.kernel r i).rowSlope ∧
        (plan.kernel r i).hessian ≤ (kernel r i).hessian) ∧
      ∀ r, capAt {plan with kernel := kernel} r ≤ min (capAt plan r) (limit r) := by
  let target := fun r ↦ min (capAt plan r) (limit r)
  have hp (r : ℕ) : 0 < target r := lt_min
    (SpatialGridPriceBook.fundedCap_pos (q:=q) j dual basis ag geometry collar plan r) (pos r)
  let den := fun r ↦ (Real.sqrt (n:ℝ)+1) *
    (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)
  have hd (r : ℕ) : 0 < den r :=
    mul_pos (by positivity) (commonMaterialDeterminantPrice (plan.seed r).determinant).property
  let bound := fun r ↦ target r ^ physicalFeedbackGain r * den r
  have hb (r : ℕ) : 0 < bound r := mul_pos (Real.rpow_pos_of_pos (hp r) _) (hd r)
  let kernel := fun r i ↦ { plan.kernel r i with
    hessian := max (plan.kernel r i).hessian ((bound r)⁻¹).toNNReal }
  refine ⟨kernel,fun _ _ ↦ ⟨rfl,rfl,le_max_left _ _⟩,?_⟩
  intro r
  let nextPlan := {plan with kernel := kernel}
  let frac := SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar nextPlan r
  let spec := fun i ↦ (kernel r i).spectralFraction j dual basis (plan.inverse r i)
  let common := commonMaterialSpectralFraction spec
  have increased : ((bound r)⁻¹).toNNReal ≤ (kernel r 0).hessian := le_max_right _ _
  have paid : (bound r)⁻¹ ≤ ((kernel r 0).hessian:ℝ) :=
    (Real.le_coe_toNNReal _).trans increased
  have price : (spec 0:ℝ) ≤ bound r :=
    funded_spectral_le j dual basis (kernel r 0) (plan.inverse r 0) (hb r) paid
  have small : (frac:ℝ) ≤ target r ^ physicalFeedbackGain r := by
    have grid : (frac:ℝ) ≤ min (min 1 (common:ℝ)) ((collar.radius:ℝ)/2) / den r :=
      (min_le_right _ _).trans (min_le_right _ _)
    apply grid.trans
    apply (div_le_iff₀ (hd r)).mpr
    exact (min_le_left _ _).trans ((min_le_right _ _).trans
      ((commonMaterialSpectralFraction_le spec 0).trans price))
  exact funded_entry_le r
    (SpatialGridPriceBook.fundedCap_pos (q:=q) j dual basis ag geometry collar nextPlan r)
    (hp r) frac small (min_le_left _ _)

#print axioms SpatialGridPriceBook.exists_funded_kernel

/-- Only the entry at r is prescribed. Other stages still supply the
actual executed prefix, so they cannot be erased from the failure. -/
def SpatialGridPriceBook.AgreesAt (plan quote : SpatialGridPriceBook) (r : ℕ) : Prop :=
  plan.primaryK r = quote.primaryK r ∧ plan.primaryFee r = quote.primaryFee r ∧
  plan.inverse r = quote.inverse r ∧ plan.kernel r = quote.kernel r ∧ plan.seed r = quote.seed r

/-- All five entries at k come from the same offer. -/
private def funded_book (offers : ℕ → SpatialGridPriceBook) : SpatialGridPriceBook :=
  ⟨fun k ↦ (offers k).primaryK k, fun k ↦ (offers k).primaryFee k,
    fun k ↦ (offers k).inverse k, fun k ↦ (offers k).kernel k, fun k ↦ (offers k).seed k⟩

/-- Initial value for the empty prefix. No entry is used as an estimate. -/
private def funded_start : SpatialGridPriceBook :=
  let rate := ForcingSeedRate.fixed 1
  let unit : {t : ℝ // 0 < t} := ⟨1,zero_lt_one⟩
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ ↦ ⟨1,1,1,1,1,1,1,unit,1⟩,
    fun _ _ ↦ ⟨1,1,1⟩, fun _ ↦ ⟨fun _ ↦ rate,rate,rate,fun _ ↦ rate,
      fun _ ↦ 1,fun _ ↦ unit,fun _ ↦ 1,fun _ ↦ 1⟩⟩

/-- The prefix is fixed before the quote. The remaining tail may still
depend on the quote, and is included in the complete executing book. -/
def SpatialGridPriceBook.BlockedPrefix (bad : SpatialGridPriceBook → ℕ → Prop) : Prop :=
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, ∀ offer : SpatialGridPriceBook,
    ∃ plan : SpatialGridPriceBook, (∀ k < r, plan.AgreesAt past k) ∧
      plan.AgreesAt offer r ∧ bad plan r

theorem funded_blocked_prefix (bad : SpatialGridPriceBook → ℕ → Prop)
    (every : ∀ plan : SpatialGridPriceBook, ∃ r, bad plan r) :
    SpatialGridPriceBook.BlockedPrefix bad := by
  classical
  by_contra no
  have step (r : ℕ) (past : SpatialGridPriceBook) :
      ∃ offer : SpatialGridPriceBook, ¬ ∃ plan : SpatialGridPriceBook,
        (∀ k < r, plan.AgreesAt past k) ∧ plan.AgreesAt offer r ∧ bad plan r :=
    not_forall.mp (fun ok ↦ no ⟨r,past,ok⟩)
  choose nextOffer reject using step
  let advance (i : ℕ) (past : SpatialGridPriceBook) :=
    funded_book (fun k ↦ if k < i then past else nextOffer i past)
  let chain : ℕ → SpatialGridPriceBook := Nat.rec (motive:=fun _ ↦ SpatialGridPriceBook) funded_start advance
  let plan := funded_book (fun i ↦ nextOffer i (chain i))
  have before (i : ℕ) : ∀ k < i, plan.AgreesAt (chain i) k := by
    induction i with
    | zero => exact fun k h ↦ (Nat.not_lt_zero k h).elim
    | succ i ih =>
      intro k hk
      change plan.AgreesAt (advance i (chain i)) k
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | eq
      · simpa only [advance,funded_book,SpatialGridPriceBook.AgreesAt,if_pos lt] using ih k lt
      · subst k
        simp [plan,advance,funded_book,SpatialGridPriceBook.AgreesAt]
  obtain ⟨r,witness⟩ := every plan
  exact reject r (chain r) ⟨plan,before r,⟨rfl,rfl,rfl,rfl,rfl⟩,witness⟩

/-- A fixed schedule admitting failures for every threshold vector
has one stage that fails at arbitrarily small positive thresholds. -/
theorem funded_recurs (bad : ℕ → ℝ → Prop)
    (every : ∀ limit : ℕ → ℝ, (∀ r, 0 < limit r) → ∃ r, bad r (limit r)) :
    ∃ r, ∀ t : ℝ, 0 < t → bad r t := by
  classical
  by_contra no
  have avoidStage (r : ℕ) : ∃ t : ℝ, 0 < t ∧ ¬ bad r t := by
    have miss : ¬ ∀ t : ℝ, 0 < t → bad r t := fun ok ↦ no ⟨r,ok⟩
    obtain ⟨t,ht⟩ := not_forall.mp miss
    have pos : 0 < t := by
      by_contra hn
      exact ht (fun h ↦ (hn h).elim)
    exact ⟨t,pos,fun h ↦ ht (fun _ ↦ h)⟩
  choose limit pos reject using avoidStage
  obtain ⟨r,hr⟩ := every limit pos
  exact reject r hr

variable (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n)
  (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)

/-- The optional receipt concerns this exact reached state. A repeated
step at grade zero remains possible. -/
abbrev FundedStartBound (later : Bool) (plan : SpatialGridPriceBook) (r : ℕ)
    (h : ℝ) (hp : 0 < h) (small : h < 1) (p : PhysicalIterationState (n:=n) (M:=M)) : Prop :=
  match later with
  | false => p.amplitude ≤ h
  | true => p.amplitude ≤ h ∧
      (1 ≤ ((plan.seed r).meanError 0:ℝ) → r = 0 → p ≠ PhysicalIterationState.first h hp small)

abbrev SpatialGridPriceBook.FailedWithState (later : Bool)
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ)
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop) : Prop :=
  let grade := fun k : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (k+1))
  let rates := fun k (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse k i)
  let sampling := fun k ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry k
    (grade k) (rates k) (plan.seed k)
  let book := fun k ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry k
    (grade k) (plan.inverse k) (plan.seed k)
  let K : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryK k) (fun i ↦ (book k i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryFee k) (fun i ↦ (book k i).2.toNNReal)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  ObservedQuarticBlockPrices blocks (fun k ↦ quarticBlockComparisonPrice (grade k) (K k) (fee k))
    (fun k ↦ quarticBlockVelocityPrice (K k)) ∧
  ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
    2 ≤ I.K ∧ roomRows Fstar s μ guard rowBound ∧
    let c := origin blocks h Fstar s μ
    ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ),
      (∀ k, 0 < budget k ∧ finiteExitCap ag blocks budget guard hg k ≤ capAt plan k) ∧
      EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
        g Fstar μ L α h budget guard hg ∧
      let β := fun k ↦ (sampling k).β
      let σ := (s:ℝ)*μ
      let limitAt := finiteExitCap ag blocks budget guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
      let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
      ∃ p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p ∧
        sys.standard r p ∧ FundedStartBound later plan r h hp hsmall p ∧ p.amplitude ≤ limitAt r ∧
        limitAt r ≤ t ∧ ‖p.low ag c s‖ < guard ∧
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p ∧
        QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p ∧
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ fundedReferencePrice ag L guard)
          (fun _ _ ↦ fundedReferencePrice ag L guard) r p ∧
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p ∧
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
        let m := (blocks.block (r+1)).grade
        ¬ ∃ (phase : Key → M → ℝ) (wave : Key → ℝ) (box : Finset (Fin n → ℤ))
          (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (plan.primaryK r) (plan.primaryFee r))
          (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
            cover.countRate ≤ (plan.seed r).primaryCount.coefficient ∧
            Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m (plan.inverse r) (plan.seed r)
              box primary.selected cover)

/-- Fix the origin rule before the budget is returned, but allow it to
read the very map and scales of the installation. -/
def SpatialGridPriceBook.FailedWithRows
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ)
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop) : Prop :=
  SpatialGridPriceBook.FailedWithState (q:=q) j dual basis ag geometry collar
    g h7 heightMap chord gap L α guard hg rowBound false origin plan blocks r t roomRows

def SpatialGridPriceBook.FailedWithLaterRows
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ)
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop) : Prop :=
  SpatialGridPriceBook.FailedWithState (q:=q) j dual basis ag geometry collar
    g h7 heightMap chord gap L α guard hg rowBound true origin plan blocks r t roomRows

def SpatialGridPriceBook.FailedOn
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ) : Prop :=
  SpatialGridPriceBook.FailedWithRows (q:=q) j dual basis ag geometry collar
    g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t
    (Endpoint.FundedUpdatedRoomRows ag j q)

def SpatialGridPriceBook.FailedAt
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (r : ℕ) (t : ℝ) : Prop :=
  ∃ blocks : PhysicalTransferBlocks ag,
    SpatialGridPriceBook.FailedOn (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t

local notation "failureOn" => SpatialGridPriceBook.FailedOn (q:=q) j dual basis ag geometry collar
  g h7 heightMap chord gap L α guard hg rowBound
local notation "failureAt" => SpatialGridPriceBook.FailedAt (q:=q) j dual basis ag geometry collar
  g h7 heightMap chord gap L α guard hg rowBound

/-- Unless one book funds every reached history, one fixed stage defeats
every preassigned five-entry quotation at arbitrarily small thresholds.
The other entries may depend on the quotation, and remain in the record.
The price of the reference rows is fixed by the atlas, L and the guard. -/
theorem SpatialGridPriceBook.blocked_prefix_of_no_funding
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (nonePaid : ¬ ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag geometry collar
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    SpatialGridPriceBook.BlockedPrefix (fun plan r ↦ ∀ t : ℝ, 0 < t → failureAt origin plan r t) := by
  classical
  apply funded_blocked_prefix
  intro plan
  apply funded_recurs (failureAt origin plan)
  intro limit pos
  obtain ⟨kernel,_,below⟩ := SpatialGridPriceBook.exists_funded_kernel
    (q:=q) j dual basis ag geometry collar plan limit pos
  by_contra noFailure
  apply nonePaid
  refine ⟨{plan with kernel := kernel},?_⟩
  unfold Endpoint.FundedSpatialGridHistories
  intro grade rates sampling book K fee fraction cap depth windows
  intro blocks ticket h hp hsmall Fstar smooth s μ hμ hμ₁ I length rows
  let c := origin blocks h Fstar s μ
  refine ⟨c,?_⟩
  intro hs budget rowPrice bounded reader β σ limitAt sys record
  intro r p reached std small _ low correction pass incoming hess
  by_contra missing
  apply noFailure
  have start : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=ag) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=guard) (hρ:=hg)
    (h:=h) (hp:=hp) (hsmall:=hsmall) (analytic:=budget) (β:=β)
    (record:=record) (r:=r) (p:=p) reached
  have cut (k : ℕ) : limitAt k ≤ min (capAt plan k) (limit k) :=
    (bounded k).2.trans (below k)
  have uniform := funded_reference_price_uniform (blocks:=blocks) (budget:=budget) (depth:=depth)
    hs smooth hμ hμ₁ hg small low.le correction incoming hess
  refine ⟨r,?_⟩
  refine ⟨blocks,?_⟩
  unfold SpatialGridPriceBook.FailedOn SpatialGridPriceBook.FailedWithRows
  exact ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,
    fun k ↦ ⟨(bounded k).1,(cut k).trans (min_le_left _ _)⟩,reader,
    p,reached,std,start,small,(cut r).trans (min_le_right _ _),low,correction,pass,uniform,hess,missing⟩

#print axioms SpatialGridPriceBook.blocked_prefix_of_no_funding

theorem SpatialGridPriceBook.fixed_stage_of_no_funding
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (nonePaid : ¬ ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag geometry collar
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    ∃ r, ∀ quote : SpatialGridPriceBook, ∀ t : ℝ, 0 < t →
      ∃ plan : SpatialGridPriceBook, plan.AgreesAt quote r ∧ failureAt origin plan r t := by
  obtain ⟨r,past,blocked⟩ := SpatialGridPriceBook.blocked_prefix_of_no_funding
    (q:=q) j dual basis ag geometry collar g h7 heightMap chord gap L α guard hg rowBound origin nonePaid
  refine ⟨r,?_⟩
  intro offer t ht
  obtain ⟨plan,_,agree,persist⟩ := blocked offer
  exact ⟨plan,agree,persist t ht⟩

#print axioms SpatialGridPriceBook.fixed_stage_of_no_funding

/-- Specialize the actual installation to the smaller of the grid cap and
a second, preassigned allowance. The original blocks and the paid sampling
parameters remain unchanged. -/
theorem SpatialGridPriceBook.recurs_of_installed
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook)
    (failed : Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag geometry g h7 heightMap
      chord gap L α guard hg rowBound plan) :
    ∃ blocks : PhysicalTransferBlocks ag,
      (∀ r, CorrectionSourceObservation ag (blocks.block r)
        (allQuarticOrders blocks (nativeGridFeedbackDepth n) r)) ∧
      ∃ r, ∀ t : ℝ, 0 < t → failureOn origin plan blocks r t := by
  obtain ⟨blocks,ticket,observed,mc,mcPos,_,install⟩ := failed
  refine ⟨blocks,observed,?_⟩
  apply funded_recurs (failureOn origin plan blocks)
  intro limit pos
  let request := fun r ↦ min (capAt plan r) (limit r)
  have positive (r : ℕ) : 0 < request r := lt_min
    (SpatialGridPriceBook.fundedCap_pos (q:=q) j dual basis ag geometry collar plan r) (pos r)
  let initial := weightInitialAllowance request mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  obtain ⟨_,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := install request positive
  let c := origin blocks h Fstar s μ
  obtain ⟨hs,budget,rowPrice,under,_,_,_,_,_,reader,_,bounded,r,p,reached,std,start,small,_,low,
    correction,pass,incoming,hess,_,missing⟩ := atCenter c
  have uniform := funded_reference_price_uniform (blocks:=blocks) (budget:=budget)
    (depth:=nativeGridFeedbackDepth n) hs smooth hμ hμ₁ hg small low.le correction incoming hess
  refine ⟨r,?_⟩
  unfold SpatialGridPriceBook.FailedOn SpatialGridPriceBook.FailedWithRows
  exact ⟨ticket,h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,
    fun k ↦ ⟨(under k).1,(bounded k).trans (min_le_left _ _)⟩,reader,p,reached,std,start,small,
    (bounded r).trans (min_le_right _ _),low,correction,pass,uniform,hess,missing⟩

theorem SpatialGridPriceBook.exists_failed_at_of_installed
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook)
    (failed : Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag geometry g h7 heightMap
      chord gap L α guard hg rowBound plan)
    (limit : ℕ → ℝ) (pos : ∀ r, 0 < limit r) :
    ∃ r, failureAt origin plan r (limit r) := by
  obtain ⟨blocks,_,r,repeatAt⟩ := SpatialGridPriceBook.recurs_of_installed
    (q:=q) j dual basis ag geometry collar g h7 heightMap chord gap L α guard hg rowBound
    origin plan failed
  exact ⟨r,blocks,repeatAt (limit r) (pos r)⟩

/-- Fix the prefix before the quote. On the actual metric installation
the full book and transfer blocks can both precede the threshold. -/
theorem SpatialGridPriceBook.blocked_prefix_of_installed
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (failed : ∀ plan : SpatialGridPriceBook,
      Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag geometry g h7 heightMap
        chord gap L α guard hg rowBound plan) :
    SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ t : ℝ, 0 < t → failureOn origin plan blocks r t) := by
  apply funded_blocked_prefix
  intro plan
  obtain ⟨blocks,observed,r,persist⟩ := SpatialGridPriceBook.recurs_of_installed
    (q:=q) j dual basis ag geometry collar g h7 heightMap chord gap L α guard hg rowBound
    origin plan (failed plan)
  exact ⟨r,blocks,observed,persist⟩

theorem SpatialGridPriceBook.fixed_stage_of_installed
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (failed : ∀ plan : SpatialGridPriceBook,
      Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag geometry g h7 heightMap
        chord gap L α guard hg rowBound plan) :
    ∃ r, ∀ quote : SpatialGridPriceBook, ∀ t : ℝ, 0 < t →
      ∃ plan : SpatialGridPriceBook, plan.AgreesAt quote r ∧ failureAt origin plan r t := by
  obtain ⟨r,past,blocked⟩ := SpatialGridPriceBook.blocked_prefix_of_installed
    (q:=q) j dual basis ag geometry collar g h7 heightMap chord gap L α guard hg rowBound origin failed
  refine ⟨r,?_⟩
  intro offer t ht
  obtain ⟨plan,_,agree,blocks,_,persist⟩ := blocked offer
  exact ⟨plan,agree,blocks,persist t ht⟩

#print axioms SpatialGridPriceBook.recurs_of_installed
#print axioms SpatialGridPriceBook.exists_failed_at_of_installed
#print axioms SpatialGridPriceBook.blocked_prefix_of_installed
#print axioms SpatialGridPriceBook.fixed_stage_of_installed

end FundedEntry

set_option maxHeartbeats 3000000 in
/-- A failed selector has an atlas with all schedules available but
no universally funded price book. This keeps the quantification over
all origin rules available for subsequent local obstructions. -/
theorem _root_.CriticalEmbedding.Endpoint.unfunded_atlas_of_no_spatial_selection
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (g : Reference.Draft.Metric n M) (missing : ¬ Endpoint.FundedSpatialPriceSelection dual basis g) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (chord gap : ℝ)
      (bounds : Reference.Draft.heightMargins height distance chord gap)
      (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
    letI := finite
    letI := decideIdx
    ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
      (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
        (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ (collar : MaterialPhaseCollar ag geometry.window)
        (b : Module.Basis (Fin n) ℝ X) (qFrame : ℕ) (rowBound : ℝ),
      0 ≤ rowBound ∧ qFrame+n = criticalDim n ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      (∀ plan : SpatialGridPriceBook,
        Endpoint.NativeSpatialGridInstallationWithRows (q:=qFrame) j dual basis ag geometry collar g
          h7 height chord gap L α guard hg rowBound plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed) ∧
      ¬ ∃ plan : SpatialGridPriceBook,
        Endpoint.FundedSpatialGridHistories (q:=qFrame) j dual basis ag geometry collar g
          h7 height chord gap L α guard hg rowBound plan := by
  classical
  intro bundle distance
  by_contra no
  apply missing
  unfold Endpoint.FundedSpatialPriceSelection
  intro _ _ h7 height chord gap bounds idx finite decideIdx ag cut L α guard hg hL hα within
  intro geometry collar b qFrame rowBound nn dim j installed
  by_contra nonePaid
  apply no
  exact ⟨h7,height,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,
    collar,b,qFrame,rowBound,nn,dim,installed,nonePaid⟩

#print axioms CriticalEmbedding.Endpoint.unfunded_atlas_of_no_spatial_selection


set_option maxHeartbeats 3000000 in
/-- Failure of the selector already occurs at a single atlas and collar.
For each prescribed origin rule there is a single stage, fixed before
its five prices, with failures at arbitrarily small cutoffs. -/
theorem _root_.CriticalEmbedding.Endpoint.fixed_stage_of_no_spatial_selection
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (g : Reference.Draft.Metric n M) (missing : ¬ Endpoint.FundedSpatialPriceSelection dual basis g) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (chord gap : ℝ)
      (bounds : Reference.Draft.heightMargins height distance chord gap)
      (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
    letI := finite
    letI := decideIdx
    ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1)
      (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
      guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
        (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ (collar : MaterialPhaseCollar ag geometry.window)
        (b : Module.Basis (Fin n) ℝ X) (qFrame : ℕ) (rowBound : ℝ),
      0 ≤ rowBound ∧ qFrame+n = criticalDim n ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      (∀ plan : SpatialGridPriceBook,
        Endpoint.NativeSpatialGridInstallationWithRows (q:=qFrame) j dual basis ag geometry collar g
          h7 height chord gap L α guard hg rowBound plan.primaryK plan.primaryFee plan.inverse plan.kernel plan.seed) ∧
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        ∃ r, ∀ quote : SpatialGridPriceBook, ∀ t : ℝ, 0 < t →
        ∃ plan : SpatialGridPriceBook, plan.AgreesAt quote r ∧
          SpatialGridPriceBook.FailedAt (q:=qFrame) j dual basis ag geometry collar
            g h7 height chord gap L α guard hg rowBound origin plan r t := by
  classical
  intro bundle distance
  obtain ⟨h7,height,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,
    collar,b,qFrame,rowBound,nn,dim,installed,nonePaid⟩ :=
      Endpoint.unfunded_atlas_of_no_spatial_selection dual basis g missing
  letI := finite
  letI := decideIdx
  let geometry := spatialObservedPriceGeometry ag
  let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
  refine ⟨h7,height,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,
    collar,b,qFrame,rowBound,nn,dim,installed,?_⟩
  intro origin
  exact SpatialGridPriceBook.fixed_stage_of_no_funding (q:=qFrame) j dual basis ag geometry collar
    g h7 height chord gap L α guard hg rowBound origin nonePaid

#print axioms CriticalEmbedding.Endpoint.fixed_stage_of_no_spatial_selection

end FundedGrid

/-- Buy the primary velocity and comparison slots from the fixed growing
menu, its physical overlap count and the single-node reconstruction price.
The other three slots, their schedule and their caps use the same seed table. -/
theorem _root_.CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation
    {S F J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    {Index Param : Type*} [Fintype Index] [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M)
    (requestedJ : ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∀ (menu : ℕ → GrowingPrimaryMenu Index Param n) (tags nodes : ℕ → ℕ)
        (halo overlap atom freq nodeError : ℕ → ℝ≥0) (inverse : ℕ → Fin 3 → MixedInverseRates)
        (kernel : ℕ → Fin 3 → MaterialGridKernelCosts) (initial : ℕ → NativeGridSeedCosts),
        let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
        let order := fun r ↦ quarticFeedbackOrder (grade r) (nativeGridFeedbackDepth n r)
        let gains := fun r ↦ spatialPrimaryTotalPrice n (tags r) (nodes r) (halo r) (atom r)
        let count := fun r ↦ primaryGridCountRate n (tags r * nodes r) (halo r) (overlap r)
        let raw := fun r ↦ (initial r).withSpatialGaussian ag geometry r (grade r) (count r) (atom r)
          ((menu r).positionPrice (order r+1)) (freq r)
        let movement := fun r ↦ (gains r * (packetTransitionPrice
          (ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (order r)) (order r) *
          spatialPrimaryNativePrice (order r) (freq r) ((menu r).positionPrice (order r+1)))).toNNReal
        let errorFee := fun r ↦ (gains r * (gaussianProjectionFactor ag geometry.window geometry.closed
          geometry.inside (grade r) * nodeError r)).toNNReal
        Endpoint.NativeSpatialGridInstallation (q:=q) j dual basis ag geometry collar g h7
          (fun x ↦ scale • height x) chord gap L α guard hg movement errorFee inverse kernel raw := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,collar,buy⟩ :=
    Endpoint.absoluteEndpoint_spatial_grid_installation (q:=q) j dual basis dimension g requestedJ
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  refine ⟨collar,?_⟩
  intro menu tags nodes halo overlap atom freq nodeError inverse kernel initial grade order gains count raw movement errorFee
  exact buy movement errorFee inverse kernel raw

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_material_installation

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_grid_installation

#print axioms CriticalEmbedding.Endpoint.absoluteEndpoint_spatial_component_prices
#print axioms CriticalEmbedding.Endpoint.UniformFeedbackPhysicalSeries.exists_prescribed_metric

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
