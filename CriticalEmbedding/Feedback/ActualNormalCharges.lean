import CriticalEmbedding.Feedback.ElectedMeanSources
import CriticalEmbedding.Feedback.FineAngularElection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass

section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredActualWindow

variable {L : Type*} [Fintype L]
local notation "WindowSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "WindowWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

/-- The finite bill at this observer, with the same loss as the original
rate. This expression records the measured fee, independently of whether
the preselected coefficient was large enough. -/
def registeredWindowExactRate (base : ForcingSeedRate) (h τ amount : ℝ) : ForcingSeedRate :=
  ⟨(amount*h^((base.loss:ℝ)*τ)).toNNReal,base.loss⟩

theorem registered_window_exact_rate (base : ForcingSeedRate) (h δ τ amount : ℝ)
    (hp : 0 < h) (nn : 0 ≤ amount) :
    (registeredWindowExactRate base h τ amount).value h δ τ 0 = amount := by
  simp only [registeredWindowExactRate,ForcingSeedRate.value,Nat.cast_zero,mul_zero,
    zero_div,Real.rpow_zero,mul_one]
  rw [Real.coe_toNNReal _ (mul_nonneg nn (Real.rpow_nonneg hp.le _)),neg_mul,
    mul_assoc,← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero,mul_one]

/-- Every original masked-grid reading at beta retains the full
dimension-dependent count margin in the single beta-plus-eta purchase. -/
theorem registered_window_actual_count (C sheets slots : ℕ) :
    let live := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*slots) 2 2
    let all := primaryGridCountRate n (registeredCoarseCount n C M L sheets*slots) 2 2
    (2:ℝ≥0)^n*live.coefficient ≤ all.coefficient := by
  intro live all
  have cap : (2:ℕ)^n*(physicalMaterialOverlap (n:=n) M L*sheets) ≤ registeredCoarseCount n C M L sheets :=
    (registeredReturnCount_bounds n M L sheets).1.trans (Nat.le_add_right _ _)
  have tags : (2:ℕ)^n*(physicalMaterialOverlap (n:=n) M L*sheets*slots) ≤
      registeredCoarseCount n C M L sheets*slots := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ cap
  dsimp only [live,all,primaryGridCountRate]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tags) (zero_le _)

theorem registered_window_actual_rate {h δ β η : ℝ} {old rate : ForcingSeedRate}
    (hp : 0 < h) (small : h ≤ 1) (bp : 0 ≤ β) (ep : 0 ≤ η)
    (factor : (2:ℝ≥0)^n*old.coefficient ≤ rate.coefficient) (loss : old.loss ≤ rate.loss) :
    (2:ℝ)^n*old.value h δ β 0 ≤ rate.value h δ (β+η) 0 := by
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  rw [← mul_assoc]
  have cap : (2:ℝ)^n*(old.coefficient:ℝ) ≤ (rate.coefficient:ℝ) := by exact_mod_cast factor
  refine mul_le_mul cap (Real.rpow_le_rpow_of_exponent_ge hp small ?_)
    (Real.rpow_nonneg hp.le _) rate.coefficient.property
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul (show (old.loss:ℝ) ≤ rate.loss from loss)
    (le_add_of_nonneg_right ep) bp rate.loss.property)

/-- Read the actual oscillatory fees before the calibrated enlargement.
Remove the old neutral slot completely. The new mean is billed once. -/
theorem registered_actual_window_receipt (site : WindowSite) (U : WindowWeight)
    (P : QuarticMeanField n M) (zero : U.weight.mean = 0)
    {old rate : ForcingSeedRate} {β η : ℝ} {N : ℕ} {o : L} {z : X} {w : Pos}
    (bp : 0 ≤ β) (ep : 0 ≤ η)
    (factor : (2:ℝ≥0)^n*old.coefficient ≤ rate.coefficient) (loss : old.loss ≤ rate.loss)
    (observed : site.observedVelocityWindow U o N w old β 0 z) :
    let mean := registeredMeanWindowPrice site P N w o z
    let τ := β+η
    ∃ spent : ℝ, 0 ≤ spent ∧ (2:ℝ)^n*spent ≤ rate.value site.amplitude site.δ τ 0 ∧
      site.observedVelocityWindow (registeredWithMean U P) o N w
        (registeredWindowExactRate rate site.amplitude τ (mean+spent)) τ 0 z ∧
      ∀ target : ForcingSeedRate, mean+spent ≤ target.value site.amplitude site.δ τ 0 →
        site.observedVelocityWindow (registeredWithMean U P) o N w target τ 0 z := by
  intro mean τ
  obtain ⟨O,fee,op,mem,sub,table,bill⟩ := observed
  let raw := fun a : Fin U.weight.count => fee (some a)
  let spent := ∑ a, raw a
  have keep : old.Pays site.amplitude site.δ β 0 spent := by
    refine bill.down (Finset.sum_nonneg (fun i _ => (table (some i)).1.budget.2.1)) ?_
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (table none).1.budget.2.1
  let measured := registeredWindowExactRate old site.amplitude β spent
  have amount : measured.value site.amplitude site.δ β 0 = spent :=
    registered_window_exact_rate old _ _ _ _ site.positive keep.nonneg
  have original : site.observedVelocityWindow U o N w measured β 0 z := by
    refine ⟨O,Option.elim' 0 raw,op,mem,sub,?_,?_⟩
    · let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
      apply fullVelocityJetTable_of_zero_mean_modes tab (site.chart o)
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
        N w O {z} op (Set.singleton_subset_iff.mpr mem) sub zero raw
      exact fun a => table (some a)
    · rw [Fintype.sum_option]
      change measured.Pays site.amplitude site.δ β 0 (0 + spent)
      rw [zero_add]
      exact ⟨keep.nonneg,amount.ge⟩
  have restore (target : ForcingSeedRate) (cap : mean+spent ≤ target.value site.amplitude site.δ τ 0) :
      site.observedVelocityWindow (registeredWithMean U P) o N w target τ 0 z := by
    apply registered_with_mean_window site U P original
    rw [amount]
    exact cap
  refine ⟨spent,keep.nonneg,?_,restore _ ?_,restore⟩
  · exact (mul_le_mul_of_nonneg_left keep.bound (by positivity)).trans
      (registered_window_actual_rate site.positive site.small bp ep factor loss)
  · exact (registered_window_exact_rate rate _ _ _ _ site.positive
      (add_nonneg (registered_mean_window_nonneg site P N w o z) keep.nonneg)).ge

#print axioms registered_window_exact_rate
#print axioms registered_window_actual_count
#print axioms registered_window_actual_rate
#print axioms registered_actual_window_receipt

/-- Cost of the actual strain from the selected masked grid at one
order. This leaves the slope and the full native powers unchanged. -/
def registeredWindowStrainBill (site : WindowSite) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (k tags : ℕ) (x weight rate value K α : ℝ)
    (positive : 0 < rate) (radius : ℝ≥0) : ℝ :=
  let total := spatialPrimaryTotalPrice n tags 1 2 radius
  let fee := registeredStrainTariff k (max 1 weight)
    (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K site.slope
  let T := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
  total*(4*Real.sqrt 2*(T*|fee|))*site.amplitude^(x-2*par.β-spatialPrimaryLoss n par.β par.β)

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : WindowSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 45000000 in
/-- The actual opposite strain is synthesized at its purchased width
delta. Reading derivative j+1 at width b costs (b/delta)^j / delta.
There is no change to the original position or to the neutral field. -/
theorem ReachedGaussianPartition.registered_actual_window_normal
    (U : WindowWeight) (hn : 0 < n) (N : ℕ) (b w : Pos)
    (narrow : site.δ ≤ (b:ℝ)) (small : (b:ℝ) ≤ 1) (thin : (b:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w) (B K t C : ℝ) (fit : (b:ℝ) ≤ 2*t)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric (N+1) (R x).packet.window t B K)
    (inside : ∀ a, site.obs a ⊆ CenteredGaussianMenu.sourceInterior site a)
    (source : ∀ a z, z ∈ site.obs a → ∀ u v : X,
      ForcingJet (N+1) ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart a).target {z}
        (fun y => chartTensorField (site.chart a)
          (linearStrain (I:=IM) site.σ site.reference U.weight.field) y u v)
        (C*(‖u‖*‖v‖))) :
    let T := registeredPrimaryOpposite site U
    let cost := registeredFourthFieldPrice h (N+1) tensor site.atlas
      ⟨site.window,site.closed,site.inside⟩ B K C
    ∀ P : QuarticMeanField n M,
    P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i) T (E₀.part i) →
    ∀ a z, z ∈ site.obs a →
      (∀ m : ℕ, m+2 ≤ N →
        registeredPrimaryMeanPrice site (registeredWithMean U P) m a z ≤ cost/site.δ) ∧
      (∀ k ≤ N, registeredMeanWindowPrice site P k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ a z
        ≤ cost/site.δ) ∧
      registeredMeanWindowPrice site P N b a z ≤
        ((b:ℝ)/site.δ)^N * (cost/site.δ) := by
  intro T cost P placed a z hz
  let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let e := site.chart a
  have pos : 0 < site.δ := d.property
  have hit : z ∈ e.target := (interior_subset (inside a hz)).1
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  obtain ⟨Q,field,_,_,_,prices⟩ :=
    E₀.registered_normal_synthesis R T (registered_primary_opposite_smooth site U)
  have jet : WeightedJetBound (N+1) d {z} (chartTensorField e T.val) C := by
    refine registered_tensor_jet_of_components_pos_dim hn e T hit
      (registered_primary_opposite_smooth site U e he) ?_
    intro u v
    have neg := ForcingJet.neg e.open_target (singleton_subset_iff.mpr hit) (source a z hz u v)
    apply ForcingJet.congr e.open_target (singleton_subset_iff.mpr hit) neg
    intro y _
    exact neg_mul _ _
  have charges : ForcingJet (N+1) d e.target {z} (Q.field ∘ (e.symm : X → M)) cost :=
    prices a z (inside a hz) le_rfl (narrow.trans small) (narrow.trans thin) bumps
      (narrow.trans fit) rows jet
  refine ⟨?_,?_,?_⟩
  · intro m hm
    apply registered_primary_mean_price_of_jet site (registeredWithMean U P) m a z hit
      (d:=d) le_rfl (narrow.trans small)
    change ForcingJet (m+3) d e.target {z} (P.field ∘ (e.symm : X → M)) cost
    rw [show P.field = Q.field from placed.trans field.symm]
    refine ⟨charges.smooth,charges.smooth.of_le (by simp),charges.budget.2.1,?_⟩
    intro k hk
    exact charges.budget.2.2 k (by omega)
  · intro k hk
    apply (registered_mean_window_price_le site P k d a z _).mpr
    intro l hl
    rw [show P.field = Q.field from placed.trans field.symm,
      iteratedFDerivWithin_of_isOpen (l+1) e.open_target hit]
    apply (le_div_iff₀ pos).mpr
    have paid := charges.budget.2.2 (l+1) (by omega) z (mem_singleton _)
    rw [pow_succ] at paid
    rw [mul_right_comm]
    exact paid
  apply (registered_mean_window_price_le site P N b a z _).mpr
  intro j hj
  rw [show P.field = Q.field from placed.trans field.symm]
  have line := charges.budget.2.2 (j+1) (Nat.succ_le_succ hj) z (mem_singleton _)
  rw [← iteratedFDerivWithin_of_isOpen (j+1) e.open_target hit] at line
  have one : 1 ≤ (b:ℝ)/site.δ := (one_le_div pos).mpr narrow
  have inc := pow_le_pow_right₀ one hj
  calc
    _ = ((b:ℝ)/site.δ)^j * (((d:ℝ)^(j+1) *
          ‖iteratedFDerivWithin ℝ (j+1) (Q.field ∘ (e.symm : X → M)) e.target z‖) / site.δ) := by
      change (b:ℝ)^j * _ = ((b:ℝ)/site.δ)^j * ((site.δ^(j+1)*_) / site.δ)
      rw [div_pow,pow_succ]
      field_simp <;> ring
    _ ≤ _ := mul_le_mul inc (div_le_div_of_nonneg_right line pos.le)
      (div_nonneg (mul_nonneg (pow_nonneg d.property.le _) (norm_nonneg _)) pos.le)
      (by positivity)

#print axioms ReachedGaussianPartition.registered_actual_window_normal

end RegisteredActualWindow

section RegisteredActualWindowReadings

variable {L : Type*} [Fintype L]
local notation "WindowSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "WindowWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

/-- The sum of the occupied oscillatory fees is retained. The neutral
fee is the supremum of the actual mean derivatives at this observer. -/
def RegisteredActualWindowRead (site : WindowSite) (U : WindowWeight) (P : QuarticMeanField n M)
    (N : ℕ) (b : Pos) (rate : ForcingSeedRate) (τ cap : ℝ) : Prop :=
  ∀ o z, z ∈ site.obs o →
    let mean := registeredMeanWindowPrice site P N b o z
    mean ≤ cap ∧
    ∃ spent : ℝ, 0 ≤ spent ∧ (2:ℝ)^n*spent ≤ rate.value site.amplitude site.δ τ 0 ∧
      site.observedVelocityWindow (registeredWithMean U P) o N b
        (registeredWindowExactRate rate site.amplitude τ (mean+spent)) τ 0 z ∧
      ∀ target : ForcingSeedRate, mean+spent ≤ target.value site.amplitude site.δ τ 0 →
        site.observedVelocityWindow (registeredWithMean U P) o N b target τ 0 z

/-- The actual single-band balance for every lower order and smaller
observation radius. In particular the original rate suffices when the
mean consumes at most the complement of the reserved count fraction. -/
theorem RegisteredActualWindowRead.original
    {site : WindowSite} {U : WindowWeight} {P : QuarticMeanField n M}
    {N : ℕ} {b : Pos} {rate : ForcingSeedRate} {τ cap : ℝ}
    (read : RegisteredActualWindowRead site U P N b rate τ cap)
    (o : L) (z : X) (hz : z ∈ site.obs o)
    (paid : registeredMeanWindowPrice site P N b o z +
      rate.value site.amplitude site.δ τ 0/(2:ℝ)^n ≤ rate.value site.amplitude site.δ τ 0)
    {j : ℕ} {v : Pos} (grade : j ≤ N) (width : (v:ℝ) ≤ b) :
    site.observedVelocityWindow (registeredWithMean U P) o j v rate τ 0 z := by
  obtain ⟨_,spent,_,small,_,cover⟩ := read o z hz
  have bound : spent ≤ rate.value site.amplitude site.δ τ 0/(2:ℝ)^n :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr ((mul_comm _ _).trans_le small)
  exact registered_velocity_window_lower site _ (cover rate ((add_le_add le_rfl bound).trans paid))
    grade width

/-- A single finite price dominates every actual observation, retaining
the selected exponent and loss. It records the width surcharge and
the original single-band share separately. -/
theorem RegisteredActualWindowRead.uniform
    {site : WindowSite} {U : WindowWeight} {P : QuarticMeanField n M}
    {N : ℕ} {b : Pos} {rate : ForcingSeedRate} {τ cap : ℝ}
    (read : RegisteredActualWindowRead site U P N b rate τ cap) :
    let total := cap + rate.value site.amplitude site.δ τ 0/(2:ℝ)^n
    let target := registeredWindowExactRate rate site.amplitude τ total
    ∀ o z, z ∈ site.obs o → ∀ j ≤ N, ∀ v : Pos, (v:ℝ) ≤ b →
      site.observedVelocityWindow (registeredWithMean U P) o j v target τ 0 z := by
  intro total target o z hz j grade v width
  obtain ⟨high,spent,pos,small,_,cover⟩ := read o z hz
  have bound : spent ≤ rate.value site.amplitude site.δ τ 0/(2:ℝ)^n :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr ((mul_comm _ _).trans_le small)
  have low : 0 ≤ total := add_nonneg ((registered_mean_window_nonneg site P N b o z).trans high)
    (pos.trans bound)
  exact registered_velocity_window_lower site _ (cover target ((add_le_add high bound).trans_eq
    (registered_window_exact_rate rate _ _ _ _ site.positive low).symm)) grade width

/-- In positive dimension one quarter of the original allowance for
the new mean suffices for the unchanged single-band tariff. -/
theorem RegisteredActualWindowRead.quarter
    {site : WindowSite} {U : WindowWeight} {P : QuarticMeanField n M}
    {N : ℕ} {b : Pos} {rate : ForcingSeedRate} {τ cap : ℝ}
    (read : RegisteredActualWindowRead site U P N b rate τ cap)
    (hn : 0 < n) (o : L) (z : X) (hz : z ∈ site.obs o)
    (paid : registeredMeanWindowPrice site P N b o z ≤ rate.value site.amplitude site.δ τ 0/4)
    {j : ℕ} {v : Pos} (grade : j ≤ N) (width : (v:ℝ) ≤ b) :
    site.observedVelocityWindow (registeredWithMean U P) o j v rate τ 0 z := by
  obtain ⟨_,spent,pos,small,_,cover⟩ := read o z hz
  have factor : (2:ℝ) ≤ 2^n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n from hn)
  have twice := (mul_le_mul_of_nonneg_right factor pos).trans small
  exact registered_velocity_window_lower site _ (cover rate
    (by linarith only [twice,pos,paid])) grade width

#print axioms RegisteredActualWindowRead.quarter
#print axioms RegisteredActualWindowRead.original
#print axioms RegisteredActualWindowRead.uniform

end RegisteredActualWindowReadings

/-- Isolate the power of the width change on the actual fine band.
The lower bound applies to the exponent of the coarse estimate only.
It gives no lower bound on the derivatives of the synthesized field. -/
theorem registered_actual_window_exponent (m stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (a : ℝ) (hp : 0 < a) :
    let N := quarticFeedbackOrder m (nativeGridFeedbackDepth n stage)
    let x := blockExponent stage+2*par.β
    let loss := spatialPrimaryLoss n par.β par.β
    let exponent := (blockExponent stage/2+2*par.β)*(N:ℝ)+2*par.β+loss
    (Real.sqrt (a^blockExponent stage)/a^x)^N * (a^(x-2*par.β-loss)/a^x) =
      a^(-exponent) ∧ 1875 < exponent := by
  intro N x loss exponent
  constructor
  · have ratio : Real.sqrt (a^blockExponent stage)/a^x = a^(-(blockExponent stage/2+2*par.β)) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_sub hp]
      dsimp only [x]
      congr 1 <;> ring
    rw [ratio,← Real.rpow_mul_natCast hp.le,← Real.rpow_sub hp,← Real.rpow_add hp]
    dsimp only [exponent]
    congr 1 <;> ring
  · have high := (nativeGridFeedbackDepth_spec n stage).1
    unfold physicalFeedbackMargin at high
    have rank : 3*((nativeGridFeedbackDepth n stage+1:ℕ):ℝ) ≤ N := by
      exact_mod_cast (show 3*(nativeGridFeedbackDepth n stage+1) ≤ N by
        dsimp only [N,quarticFeedbackOrder]
        omega)
    have nn : 0 ≤ loss := by
      unfold loss spatialPrimaryLoss
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
        (div_nonneg par.beta_pos.le (by norm_num)) par.beta_pos.le)
    have size := mul_le_mul_of_nonneg_right rank (blockExponent_pos stage).le
    have gain := mul_nonneg par.beta_pos.le (Nat.cast_nonneg (α:=ℝ) N)
    dsimp only [exponent]
    linarith only [high,size,nn,gain,par.beta_pos]

#print axioms registered_actual_window_exponent

section RegisteredExactNormalCharges

variable {L : Type*} [Fintype L]
local notation "ExactSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "ExactWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "ExactLetter" => (ℕ ⊕ ℕ)
local notation "ExactTarget" => CriticalEmbedding.E (criticalDim n)

/-- The norm of the actual tensor jet. No zero-order position of the
neutral field enters this velocity square. -/
def registeredExactNormalGram (site : ExactSite) (P : QuarticMeanField n M)
    (k : ℕ) (o : L) (z : X) : ℝ :=
  registeredWindowCost k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ {z}
    (chartTensorField (site.chart o) (inducedMetric (I:=IM) P.field))

/-- Take the norm after summing the kernel in the common observer.
The minus sign agrees with the primary opposite convention. -/
def registeredExactNormalKernel (site : ExactSite) (U : ExactWeight)
    (P : QuarticMeanField n M) (k : ℕ) (o : L) (z : X) : ℝ :=
  registeredWindowCost k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ {z}
    (chartTensorField (site.chart o) (registeredPrimaryOpposite site (registeredWithMean U P)).val)

set_option maxHeartbeats 24000000 in
theorem registered_exact_normal_gram (site : ExactSite) (P : QuarticMeanField n M)
    (k : ℕ) (o : L) (z : X) (hz : z ∈ site.obs o) :
    let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let e := site.chart o
    let price := registeredExactNormalGram site P k o z
    let velocity := registeredMeanWindowPrice site P k d o z
    ForcingJet k d e.target {z} (chartTensorField e (inducedMetric (I:=IM) P.field)) price ∧
      price ≤ (2:ℝ)^k*velocity^2 := by
  intro d e price velocity
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
  obtain ⟨actual,best⟩ := registered_window_jet k d {z} e.target
    (chartTensorField e (inducedMetric (I:=IM) P.field)) isCompact_singleton e.open_target sub
    (chartTensorField_inducedMetric_contDiffOn e he P.field P.smooth)
  refine ⟨actual,best _ ?_⟩
  have sf : ContDiffOn ℝ ∞ (P.field ∘ (e.symm : X → M)) e.target :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have jet : ForcingJet k d e.target {z} (fderiv ℝ (P.field ∘ (e.symm : X → M))) velocity := by
    apply ForcingJet.derivative e.open_target sf (registered_mean_window_nonneg site P k d o z)
    intro l hl y hy
    rw [mem_singleton_iff.mp hy]
    have line := (registered_mean_window_price_le site P k d o z _).mp le_rfl l hl
    rw [iteratedFDerivWithin_of_isOpen (l+1) e.open_target hit] at line
    exact line
  rw [pow_two velocity,← mul_assoc]
  apply ForcingJet.congr e.open_target sub (ForcingJet.bilinear e.open_target sub
    (CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=ExactTarget))
    CriticalEmbedding.NewBatch09.norm_orderedGram_le_one jet jet)
  intro y hy
  rw [chartTensorField_inducedMetric_eqOn e he P.field P.smooth hy]
  ext u v <;> rfl

#print axioms registered_exact_normal_gram

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : ExactSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 38000000 in
/-- The exact common-observer kernel cost is no larger than the old
sum of transported owner costs. It is equivalent to the test on all
directions at every real price, with no sign convention on that price. -/
theorem ReachedGaussianPartition.registered_exact_normal_kernel
    (hn : 0 < n) (U : ExactWeight) (zero : U.weight.mean = 0) (P : QuarticMeanField n M)
    (placed : P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
      (registeredPrimaryOpposite site U) (E₀.part i))
    (m : ℕ) (o : L) (z : X) (hz : z ∈ site.obs o) :
    let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let e := site.chart o
    let price := registeredExactNormalKernel site U P m o z
    0 ≤ price ∧ price ≤ E₀.registeredPrimaryKernelPrice R U o m z ∧
    ∀ C : ℝ, price ≤ C ↔ ∀ u v : X, ForcingJet m d e.target {z}
      (E₀.registeredPrimaryKernel R U o u v) (C*(‖u‖*‖v‖)) := by
  intro d e price
  let W := registeredWithMean U P
  let T := registeredPrimaryOpposite site W
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
  obtain ⟨Q,field,_,_,identified,_⟩ := E₀.registered_primary_normal R U zero
  have same : P = Q := by
    have eq : P.field = Q.field := placed.trans field.symm
    cases P
    cases Q
    dsimp only at eq
    cases eq
    rfl
  have read (u v : X) (y : X) (hy : y ∈ e.target) :
      chartTensorField e T.val y u v = - E₀.registeredPrimaryKernel R U o u v y := by
    change chartTensorField e (registeredPrimaryOpposite site (registeredWithMean U P)).val y u v = _
    rw [same,← identified o u v hy]
    exact neg_mul _ _
  have regular := registered_primary_opposite_smooth site W e he
  obtain ⟨actual,best⟩ := registered_window_jet m d {z} e.target
    (chartTensorField e T.val) isCompact_singleton e.open_target sub regular
  have result (C : ℝ) : price ≤ C ↔ ∀ u v : X, ForcingJet m d e.target {z}
      (E₀.registeredPrimaryKernel R U o u v) (C*(‖u‖*‖v‖)) := by
    constructor
    · intro bound u v
      apply ForcingJet.congr e.open_target sub (ForcingJet.neg e.open_target sub
        (ForcingJet.bilinear_component e.open_target sub (actual.increase bound) u v))
      intro y hy
      change E₀.registeredPrimaryKernel R U o u v y = -chartTensorField e T.val y u v
      rw [read u v y hy,neg_neg]
    · intro components
      refine best C ⟨regular,regular.of_le (by simp),?_⟩
      apply registered_tensor_jet_of_components_pos_dim hn e T hit regular
      intro u v
      exact ForcingJet.congr e.open_target sub (ForcingJet.neg e.open_target sub (components u v))
        (fun y hy => read u v y hy)
  exact ⟨actual.budget.2.1,(result _).mpr
    (fun u v => E₀.registered_primary_kernel_finite R U o m z hit u v),result⟩

#print axioms ReachedGaussianPartition.registered_exact_normal_kernel

set_option maxHeartbeats 38000000 in
/-- Retain the original carrier and its installed phases. No absolute
value is taken on the kernel until after summation over owners. -/
theorem ReachedGaussianPartition.registered_exact_primary_iff
    (hn : 0 < n) (U : ExactWeight) (zero : U.weight.mean = 0) (P : QuarticMeanField n M)
    (placed : P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
      (registeredPrimaryOpposite site U) (E₀.part i))
    (phase : ExactLetter → M → ℝ) (wave : ExactLetter → ℝ) (m : ℕ) (K fee : ℝ) :
    let V := registeredWithMean U P
    let installed := site.withMaterialPhases phase wave
    (∃ p : PrimaryFeedbackComponents installed m K fee, p.selected = V ∧
      ∀ a, p.data.carrier a = (registeredPrimaryCarrierTable installed p.selected a).phase) ↔
    (∀ a z, z ∈ site.obs a →
      registeredPrimaryMeanPrice site V m a z +
        (∑ j, registeredPrimaryPositionPrice site U m a z j) ≤ K*site.amplitude^(-1/40:ℝ)) ∧
    (∀ a z, z ∈ site.obs a →
      registeredExactNormalKernel site U P m a z ≤ fee*site.amplitude^(13/8:ℝ)) := by
  intro V installed
  refine (E₀.registered_primary_normal_test R U zero P placed phase wave m K fee).trans ?_
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro jets a z hz
    exact ((E₀.registered_exact_normal_kernel R hn U zero P placed m a z hz).2.2 _).mpr
      (jets a z hz)
  intro bounds a z hz
  exact ((E₀.registered_exact_normal_kernel R hn U zero P placed m a z hz).2.2 _).mp
    (bounds a z hz)

#print axioms ReachedGaussianPartition.registered_exact_primary_iff

theorem RegisteredActualWindowRead.gram
    {U : ExactWeight} {P : QuarticMeanField n M} {N : ℕ} {b : Pos}
    {rate : ForcingSeedRate} {τ cap : ℝ}
    (read : RegisteredActualWindowRead site U P N b rate τ cap)
    (fine : site.δ ≤ (b:ℝ)) (o : L) (z : X) (hz : z ∈ site.obs o) (k : ℕ) (hk : k ≤ N) :
    registeredExactNormalGram site P k o z ≤ (2:ℝ)^k*cap^2 := by
  let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  have up := (registered_mean_window_price_mono site P (v:=d) (w:=b) o z hk fine).trans
    (read o z hz).1
  exact (registered_exact_normal_gram site P k o z hz).2.trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (registered_mean_window_nonneg site P k d o z) up 2)
      (by positivity))

#print axioms RegisteredActualWindowRead.gram

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : Module.Basis J ℝ (StrongDual ℝ X)} {basis : Module.Basis J ℝ F}
    {phase : ExactLetter → M → ℝ} {wave : ExactLetter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U : ExactWeight} {P : QuarticMeanField n M}

/-- The normalized charge for a fixed first comparison and the fixed
normal correction. The old error and the square are added at the same
order, point and observer before taking a supremum. -/
def registeredNormalFirstEntries (site : ExactSite) (P : QuarticMeanField n M)
    (N : ℕ) (error : L → X → ℕ → ℝ) : Set ℝ :=
  insert 0 {s | ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ N, s =
    ((Real.sqrt site.amplitude)^2 * (error a z k + registeredExactNormalGram site P k a z)) /
      site.amplitude^(2+1/8:ℝ)}

set_option maxHeartbeats 42000000 in
/-- Reuse the exact old list, movement and right comparison, adding
one tensor price to the left comparison. The two later weights remain
arbitrary. This definition does not use any movement or position fee
as an upper bound for the correction. -/
def registeredExactFirstComparison (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (V Z : ExactWeight)
    (old : MaterialGridMeanData (q:=q) tensor β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) U U U (0:Fin 2).castSucc)
    (allowance : ℝ≥0)
    (paid : ∀ s ∈ registeredNormalFirstEntries site P
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc) old.error,
      s ≤ (allowance:ℝ)) :
    MaterialGridMeanData (q:=q) tensor β basis site phase wave r m rates
      (registeredFirstMeanShare raw allowance) (registeredWithMean U P) V Z (0:Fin 2).castSucc := by
  let T := site.withMaterialPhases phase wave
  let W := registeredWithMean U P
  let cost := fun a z k => registeredExactNormalGram site P k a z
  let error := fun a z k => old.error a z k + cost a z k
  have δp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨old.count,old.summands,old.value,error,old.movement,?_,old.paidPosition,?_,?_⟩
  · intro a z hz k hk u v
    obtain ⟨O,read,f,c,d,op,mem,active,price,left,right⟩ := old.remaining a z hz k hk u v
    let e := site.chart a
    have hit : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
    have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
    have jet := (registered_exact_normal_gram site P k a z hz).1
    have changeJet := ForcingJet.neg e.open_target sub
      (ForcingJet.bilinear_component e.open_target sub jet u v)
    let delta := fun y => -(chartTensorField e (inducedMetric (I:=IM) P.field) y u v)
    have extra : Nonempty (QuarticComponentJet delta z k site.δ (cost a z k*(‖u‖*‖v‖))) := by
      refine ⟨⟨e.target,e.open_target,hit,(changeJet.smooth _ hit).of_le (by simp),?_⟩⟩
      rw [iteratedFDerivWithin_of_isOpen k e.open_target hit]
      exact changeJet.budget.2.2 k le_rfl z (mem_singleton z)
    refine ⟨O,read,f,c+cost a z k*(‖u‖*‖v‖),d,op,mem,active,?_,?_,right⟩
    · dsimp only [error]
      rw [add_mul,add_right_comm c]
      exact add_le_add price le_rfl
    · let before := fun y =>
        (mixedChartLift T U U U (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y
      have eq : (fun y =>
          (mixedChartLift T W V Z (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y) =
          before + delta := by
        funext y
        change (mixedChartLift T (registeredWithMean U P) V Z (0:Fin 2).castSucc).formalMean
          a (T.chart a) u v y - f y =
          ((mixedChartLift T U V Z (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y) +
            -(chartTensorField (T.chart a) (inducedMetric (I:=IM) P.field) y u v)
        rw [registered_first_mean_shift T U zero named P V Z a u v y]
        abel
      change Nonempty (QuarticComponentJet (fun y =>
        (mixedChartLift T W V Z (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y)
        z k site.δ (c+cost a z k*(‖u‖*‖v‖)))
      rw [eq]
      exact registered_two_components δp.le left extra le_rfl
  · intro a z hz k hk
    change (Real.sqrt site.amplitude)^2 * error a z k ≤
      ((registeredFirstMeanShare raw allowance).meanError 0:ℝ) * site.amplitude^(2+1/8:ℝ)
    rw [show ((registeredFirstMeanShare raw allowance).meanError 0:ℝ) = allowance by
      simp [registeredFirstMeanShare]]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos site.positive _)).mp
      (paid _ (Or.inr ⟨a,z,hz,k,hk,rfl⟩))
  · intro l hl a z hz
    obtain ⟨fees,pay,reg⟩ := old.jets l hl a z hz
    refine ⟨fees,?_,reg⟩
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := fun K => pricedGridParameters (κ:=ExactLetter) (q:=q) tensor β basis site.atlas win r m rates K
    have was : par (registeredFirstMeanShare raw 2) = par raw :=
      registered_first_share_parameters (q:=q) tensor β basis site r m rates raw 2
    have now : par (registeredFirstMeanShare raw allowance) = par raw :=
      registered_first_share_parameters (q:=q) tensor β basis site r m rates raw allowance
    change (raw.mean l).Pays site.amplitude site.δ
      ((par (registeredFirstMeanShare raw allowance)).β+(par (registeredFirstMeanShare raw allowance)).η)
      (l.val+1) (∑ i,fees i)
    rw [now,← was]
    exact pay

#print axioms registeredExactFirstComparison

set_option maxHeartbeats 52000000 in
/-- At the actual purchased orders the exact one-time bill is finite,
with no additional smallness or comparison hypothesis. It suffices at
its own price and at the original price whenever the latter covers it.
The least-price assertion refers to this particular comparison list. -/
theorem registered_narrow_exact_first
    {cap : ℝ}
    (read : ∀ a z, z ∈ site.obs a → ∀ k ≤ quarticFeedbackOrder m (nativeGridFeedbackDepth n r),
      registeredMeanWindowPrice site P k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ a z ≤ cap)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (V Z : ExactWeight)
    (old : MaterialGridMeanData (q:=q) tensor β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) U U U (0:Fin 2).castSucc) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    let entries := registeredNormalFirstEntries site P N old.error
    let W := registeredWithMean U P
    ∃ fee : ℝ≥0,
      (∀ C : ℝ≥0, fee ≤ C ↔ ∀ s ∈ entries, s ≤ (C:ℝ)) ∧
      (fee:ℝ) ≤ 2 + ((2:ℝ)^N*cap^2)/site.amplitude^(9/8:ℝ) ∧
      Nonempty (MaterialGridMeanData (q:=q) tensor β basis site phase wave r m rates
        (registeredFirstMeanShare raw fee) W V Z (0:Fin 2).castSucc) ∧
      (fee ≤ raw.meanError 0 →
        Nonempty (MaterialGridMeanData (q:=q) tensor β basis site phase wave r m rates raw
          W V Z (0:Fin 2).castSucc)) := by
  intro N entries W
  have hp := site.positive
  have enough : N ≤ quarticFeedbackOrder m (nativeGridFeedbackDepth n r) := by
    change quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 ≤ _
    rw [(quarticFeedbackBase_values m _).1,quarticFeedbackOrder]
    omega
  let top := (2:ℝ)^N*cap^2
  let meter := site.amplitude^(2+1/8:ℝ)
  have pm : 0 < meter := Real.rpow_pos_of_pos hp _
  have price (s : ℝ) (hs : s ∈ entries) :
      s ≤ 2 + top/site.amplitude^(9/8:ℝ) := by
    rcases hs with rfl | ⟨a,z,hz,k,hk,rfl⟩
    · dsimp only [top]
      positivity
    have oldFee := old.paidError a z hz k hk
    change (Real.sqrt site.amplitude)^2 * old.error a z k ≤
      ((registeredFirstMeanShare raw 2).meanError 0:ℝ)*meter at oldFee
    rw [show ((registeredFirstMeanShare raw 2).meanError 0:ℝ) = 2 by
      simp [registeredFirstMeanShare]] at oldFee
    have square : registeredExactNormalGram site P k a z ≤ top :=
      (registered_exact_normal_gram site P k a z hz).2.trans
        (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
          (pow_le_pow_left₀ (registered_mean_window_nonneg site P k _ a z) (read a z hz k
            (hk.trans enough)) 2) (sq_nonneg _) (by positivity))
    have unit : (Real.sqrt site.amplitude)^2 * top = top/site.amplitude^(9/8:ℝ)*meter := by
      have split : meter = site.amplitude^(9/8:ℝ)*site.amplitude := by
        dsimp only [meter]
        rw [show (2+1/8:ℝ) = 9/8+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
      rw [Real.sq_sqrt hp.le,split,← mul_assoc,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne',mul_comm]
    apply (div_le_iff₀ pm).mpr
    rw [mul_add,add_mul]
    exact add_le_add oldFee
      ((mul_le_mul_of_nonneg_left square (sq_nonneg _)).trans_eq unit)
  have bounded : BddAbove entries := ⟨2 + top/site.amplitude^(9/8:ℝ),price⟩
  have present : (0:ℝ) ∈ entries := Set.mem_insert _ _
  let fee : ℝ≥0 := ⟨sSup entries,le_csSup bounded present⟩
  have covers : ∀ C : ℝ≥0, fee ≤ C ↔ ∀ s ∈ entries, s ≤ (C:ℝ) := by
    intro C
    change sSup entries ≤ (C:ℝ) ↔ _
    exact ⟨fun up s hs => (le_csSup bounded hs).trans up,
      fun cap₀ => csSup_le ⟨0,present⟩ cap₀⟩
  refine ⟨fee,covers,csSup_le ⟨0,present⟩ price,
    ⟨registeredExactFirstComparison (q:=q) (raw:=raw) zero named P V Z old fee
      ((covers fee).mp le_rfl)⟩,?_⟩
  intro paid
  have same : registeredFirstMeanShare raw (raw.meanError 0) = raw := by
    have fn : (fun i : Fin 3 => if i = 0 then raw.meanError 0 else raw.meanError i) = raw.meanError := by
      funext i
      by_cases hi : i = 0 <;> simp [hi]
    unfold registeredFirstMeanShare
    rw [fn]
  have result := registeredExactFirstComparison (q:=q) (raw:=raw) zero named P V Z old
    (raw.meanError 0) ((covers _).mp paid)
  rw [same] at result
  exact ⟨result⟩

#print axioms registered_narrow_exact_first

end RegisteredExactNormalCharges

end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
