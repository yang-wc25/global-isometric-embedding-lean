import CriticalEmbedding.Feedback.ActualAdmission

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
universe uraw
variable {n q : ℕ} {M : Type uraw} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
section RegisteredActualAdmission
open Installation.PolarGap
open Installation.FirstJetClass

set_option maxHeartbeats 10000000 in
/-- All derivatives through J are bought before the installation. Each
lattice point uses exactly the rule with its original sheet and lattice
label. The optional signed multiplier is constant in the offset. -/
theorem OriginalTerminalTemplates.registered_actual_angular_with_prices [DecidableEq L]
    (u₀ v₀ : X) (degree J : ℕ) (weightL α fee rate value : ℝ) (ha : 0 < α)
    (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) :
    ∃ tariff : Fin (J+1) → ℝ, (∀ k, 0 < tariff k) ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, 1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) (order N : ℕ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → part.PhysicalBumps rooms v →
        let P₀ := (rooms i.val).packet
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        ∀ (arity : Fin P₀.count → ℕ) (cost coord : ℝ),
        ∀ selected : P₀.arity = fun j => arity j+1,
        (∀ k ≤ J, P₀.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
        ∀ x₀ : ℝ, (x₀ = blockExponent failed.stage ∨ x₀ = blockExponent failed.stage+2*P.β) →
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x₀),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        let K := closedBall (rooms i.val).center (part.width i.val)
        let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
        let center := fun l : ↥S₀ => physicalLatticeSite (step:ℝ) l.val
        let coords := Fintype.equivFin (part.chargedGridIndex rooms i step)
        let corr := fun c => part.registeredAngleGauge rooms i a d₀ τ u₀ v₀ c
        let bill := fun k : Fin (J+1) =>
          let b := degree+1+k.val
          (radialMomentHaar arity).real univ *
            (2*(k.val.factorial:ℝ)*((b.factorial:ℝ)*tariff k*(max 1 cost)^b*coord^b)*
              coord^(degree+1)/(degree.factorial:ℝ))
        let unit := (∑ k, |bill k|)*rad^(degree+1)
        ∀ (slots : ℕ) (rules : Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket arity degree slots) (gain : X → ℝ),
        let Q := fun l : ↥S₀ => part.radialSiteMomentAtoms rooms order i arity selected (rules (coords (a,l)))
        let actual := fun (l : ↥S₀) (y : X) => gain (center l) * (Q l).read (fun θ => corr (center l) θ y)
        let kernel := fun p : X × X => gain p.1 *
          (∫ θ, corr p.1 θ p.2 ∂(part.gaussian rooms order i).law₀)
        let eps := fun l => |gain (center l)| * unit
        (∀ l, (Q l).count = slots) ∧
        (∀ O : Set X, ∀ l, ForcingJet J d₀ O O (fun x =>
          actual l (siteOffset d₀ x (center l)) - kernel (center l,siteOffset d₀ x (center l))) (eps l)) ∧
        (∀ G : ℝ, 0 ≤ G → (∀ z ∈ K, |gain z| ≤ G) →
          |((step:ℝ)/(d₀:ℝ))^n| * (∑ l, eps l) ≤
            (2*(part.width i.val/(d₀:ℝ))+3*τ)^n * (G*unit) ∧
          ∀ R₁ : ℝ, part.width i.val ≤ R₁ →
            (∑ l, eps l) ≤ ((2*R₁+3)^n * G * (∑ k, |bill k|)) *
              site.amplitude^(-((blockExponent failed.stage/2+2*P.β)*(n:ℝ))) *
                (r*site.amplitude^P.β)^(degree+1)) := by
  classical
  obtain ⟨B₀,_,axes⟩ := OriginalTerminalTemplates.registered_angle_axis (cbk:=cbk) (parameter:=parameter)
  let amp := fun k : Fin (J+1) => materialNativeAmplitudePrice atlas geometry (degree+1+k.val+1)
  choose tariff tariffPos buy using fun k : Fin (J+1) =>
    registered_axis_moment_price (h:=qFrame) (tensor:=j₀) (metric:=met) (M:=M) (L:=L)
      u₀ v₀ degree k.val rate value B₀ weightL α r (amp k) rp ha
  refine ⟨tariff,tariffPos,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i a order N v width first bumps P₀ cut early joint arity cost coord selected
    paid one forward backward x₀ band d₀ τ step K S₀ center coords corr bill unit slots rules
    gain Q actual kernel eps
  let O := (part.equation rooms i).domain
  have target : O ⊆ (site.chart (owner i.val)).target :=
    fun z hz => (rooms i.val).normal.inside (P₀.inDomain ((rooms i.val).subset hz))
  obtain ⟨floor,_,hess⟩ := RegisteredFailedStage.registered_center_jets_with_prices (aux:=aux) failed smooth hμ hμ₁
    P geometry phase wave (prices.prices failed.stage).2.1 source 0 grade (owner i.val) O
    (part.equation rooms i).openDomain target (seen i.val)
  obtain ⟨q₀,qbound,axis⟩ := axes bank rooms part i (trace i.val) a N first v rate value fee early joint
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small P.beta_pos.le
  have below : rad ≤ r := mul_le_of_le_one_right (positive.le.trans small) tone
  have dx : 0 < x₀ := by
    rcases band with h | h <;> rw [h] <;> linarith only [P.beta_pos,blockExponent_pos failed.stage]
  have tiny : (d₀:ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small dx.le)).trans_eq Real.sqrt_one
  have within : (d₀:ℝ) ≤ v := by
    rw [width]
    change Real.sqrt (failed.state.amplitude^x₀) ≤
      (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))/128
    rw [show blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β) =
      blockExponent failed.stage/2-blockExponent failed.stage/640 by ring]
    exact (flight.2.2 x₀ band).2.1
  have mem (l : ↥S₀) : center l ∈ K :=
    (mem_physicalLatticeSites K (isCompact_closedBall _ _) step _).mp l.property
  have inside (l : ↥S₀) : center l ∈ O :=
    (part.buffer i.val).2.trans inter_subset_left (mem l)
  have right (l : ↥S₀) (θ₀ : P₀.commonBody) :
      let field := P₀.original a
      field.frequency (center l,field.offset (center l)+P₀.samplingRadius • θ₀.val a) q₀ ∈ Icc 1 (1+r) := by
    intro field
    obtain ⟨κ,range,same⟩ := axis θ₀
    exact (show field.frequency (center l,field.offset (center l)+P₀.samplingRadius • θ₀.val a) q₀ = κ
      from same _ (inside l)).symm ▸ (show κ ∈ Icc 1 (1+r) from
        ⟨range.1,range.2.trans (add_le_add le_rfl below)⟩)
  have size : P₀.samplingRadius = rad := (rooms i.val).sample_eq
  have radnn : 0 ≤ rad^(degree+1) := pow_nonneg (P₀.radius_pos.le.trans_eq size) _
  have un : 0 ≤ unit := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) radnn
  refine ⟨fun _ => rfl,?_,?_⟩

  · intro V l
    let g₀ := corr (center l)
    let err := fun y => (Q l).read (fun θ => g₀ θ y) -
      ∫ θ, g₀ θ y ∂(part.gaussian rooms order i).law₀
    have hr := part.registered_angle_derivatives rooms order i a d₀ τ u₀ v₀ (center l) (inside l)
      (paid 0 (Nat.zero_le _)) cut (Q l) q₀ (rad:=r) (right l)
    have raw : ForcingJet J d₀ univ univ (fun x => err (siteOffset d₀ x (center l))) unit := by
      apply actualOffsetPrice err hr.1 d₀ (center l) un
      intro k hk y
      let j : Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
      have shape := hess.budget.2.2 0 le_rfl (center l) (inside l)
      simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.smul_apply] at shape
      have receipt := buy j (site:=site) (owner:=owner) (hosts:=fun o => momentCore o)
        (r:=rad) rooms part order i a arity selected (center l) (inside l) cost coord
        d₀ v τ q₀ (paid k hk) (by simpa only [P₀,(rooms i.val).sample_eq] using early) one forward backward cut
        tiny within bumps ⟨tp.le,tone⟩ le_rfl (floor _ (inside l)) shape qbound (right l)
        slots (rules (coords (a,l)))
      have e : ‖iteratedFDeriv ℝ k err y‖ ≤ bill j * rad^(degree+1) * Real.exp (-(rate/2)*‖y‖^2) := by
        rw [show iteratedFDeriv ℝ k err y = _ from hr.2 k y]
        apply (receipt.2 y).trans_eq
        simp only [bill,P₀,(rooms i.val).sample_eq]
        ring
      refine e.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans ?_)
      rw [abs_mul,abs_of_nonneg radnn]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) radnn) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [rp]) (sq_nonneg _)))).trans
          (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => abs_nonneg (bill j)) (Finset.mem_univ j)) radnn)
    have full := ForcingJet.scale isOpen_univ (subset_univ univ) (gain (center l)) raw
    have eq : (fun x => actual l (siteOffset d₀ x (center l)) -
        kernel (center l,siteOffset d₀ x (center l))) =
        fun x => gain (center l) • err (siteOffset d₀ x (center l)) := by
      funext x
      dsimp only [actual,kernel,err,g₀]
      rw [smul_eq_mul,mul_sub]
    rw [eq]
    exact registered_trim_jet full (subset_univ V) (subset_univ V)
  · intro G gn bound
    have total : (∑ l, eps l) ≤ (S₀.card:ℝ)*(G*unit) := by
      calc
        _ ≤ ∑ _l : ↥S₀, G*unit :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (bound _ (mem l)) un
        _ = _ := by simp
    have nodes : (S₀.card:ℝ) ≤ (2*(part.width i.val/(step:ℝ))+3)^n :=
      registered_angle_grid_count _ _ (part.buffer i.val).1.le step
    have ratio : (step:ℝ)/(d₀:ℝ) = τ := mul_div_cancel_left₀ _ d₀.property.ne'
    constructor
    case right =>
      intro R₁ hR
      have count := nodes.trans (registered_site_count_power P site.positive site.small band
        _ R₁ (part.buffer i.val).1.le hR)
      exact (total.trans (mul_le_mul_of_nonneg_right count (mul_nonneg gn un))).trans_eq
        (by rw [show r*site.amplitude^P.β = rad from rfl]; dsimp only [unit]; ring)
    rw [ratio,abs_of_pos (pow_pos tp _)]
    apply (mul_le_mul_of_nonneg_left (total.trans (mul_le_mul_of_nonneg_right nodes
      (mul_nonneg gn un))) (pow_pos tp n).le).trans_eq
    have stepEq : (step:ℝ) = (d₀:ℝ)*τ := rfl
    rw [← mul_assoc,← mul_pow,stepEq]
    have clear : τ * (2*(part.width i.val/((d₀:ℝ)*τ))+3) =
        2*(part.width i.val/(d₀:ℝ))+3*τ := by
      field_simp [d₀.property.ne',tp.ne'] <;> ring
    rw [clear]

set_option maxHeartbeats 10000000 in
/-- All derivatives through J are bought before the installation. Each
lattice point uses exactly the rule with its original sheet and lattice
label. The optional signed multiplier is constant in the offset. -/
theorem OriginalTerminalTemplates.registered_actual_angular_at_order [DecidableEq L]
    (u₀ v₀ : X) (degree J : ℕ) (weightL α fee rate value : ℝ) (ha : 0 < α)
    (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) :
    ∃ tariff : Fin (J+1) → ℝ, (∀ k, 0 < tariff k) ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, 1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) (order N : ℕ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → part.PhysicalBumps rooms v →
        let P₀ := (rooms i.val).packet
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        ∀ (arity : Fin P₀.count → ℕ) (cost coord : ℝ),
        ∀ selected : P₀.arity = fun j => arity j+1,
        (∀ k ≤ J, P₀.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
        ∀ x₀ : ℝ, (x₀ = blockExponent failed.stage ∨ x₀ = blockExponent failed.stage+2*P.β) →
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x₀),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        let K := closedBall (rooms i.val).center (part.width i.val)
        let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
        let center := fun l : ↥S₀ => physicalLatticeSite (step:ℝ) l.val
        let coords := Fintype.equivFin (part.chargedGridIndex rooms i step)
        let corr := fun c => part.registeredAngleGauge rooms i a d₀ τ u₀ v₀ c
        let bill := fun k : Fin (J+1) =>
          let b := degree+1+k.val
          (radialMomentHaar arity).real univ *
            (2*(k.val.factorial:ℝ)*((b.factorial:ℝ)*tariff k*(max 1 cost)^b*coord^b)*
              coord^(degree+1)/(degree.factorial:ℝ))
        let unit := (∑ k, |bill k|)*rad^(degree+1)
        ∀ (slots : ℕ) (rules : Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket arity degree slots) (gain : X → ℝ),
        let Q := fun l : ↥S₀ => part.radialSiteMomentAtoms rooms order i arity selected (rules (coords (a,l)))
        let actual := fun (l : ↥S₀) (y : X) => gain (center l) * (Q l).read (fun θ => corr (center l) θ y)
        let kernel := fun p : X × X => gain p.1 *
          (∫ θ, corr p.1 θ p.2 ∂(part.gaussian rooms order i).law₀)
        let eps := fun l => |gain (center l)| * unit
        (∀ l, (Q l).count = slots) ∧
        (∀ O : Set X, ∀ l, ForcingJet J d₀ O O (fun x =>
          actual l (siteOffset d₀ x (center l)) - kernel (center l,siteOffset d₀ x (center l))) (eps l)) ∧
        (∀ G : ℝ, 0 ≤ G → (∀ z ∈ K, |gain z| ≤ G) →
          |((step:ℝ)/(d₀:ℝ))^n| * (∑ l, eps l) ≤
            (2*(part.width i.val/(d₀:ℝ))+3*τ)^n * (G*unit) ∧
          ∀ R₁ : ℝ, part.width i.val ≤ R₁ →
            (∑ l, eps l) ≤ ((2*R₁+3)^n * G * (∑ k, |bill k|)) *
              site.amplitude^(-((blockExponent failed.stage/2+2*P.β)*(n:ℝ))) *
                (r*site.amplitude^P.β)^(degree+1)) := by
  obtain ⟨tariff,hp,buy⟩ := OriginalTerminalTemplates.registered_actual_angular_with_prices
    (cbk:=cbk) (parameter:=parameter) u₀ v₀ degree J weightL α fee rate value ha rp geometry
  refine ⟨tariff,hp,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

set_option maxHeartbeats 10000000 in
/-- All derivatives through J are bought before the installation. Each
lattice point uses exactly the rule with its original sheet and lattice
label. The optional signed multiplier is constant in the offset. -/
theorem OriginalTerminalTemplates.registered_actual_angular [DecidableEq L]
    (u₀ v₀ : X) (degree J : ℕ) (weightL α fee rate value : ℝ) (ha : 0 < α)
    (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) :
    ∃ tariff : Fin (J+1) → ℝ, (∀ k, 0 < tariff k) ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade (nativeGridFeedbackDepth n failed.stage) →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (a : Fin (rooms i.val).packet.count) (order N : ℕ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → part.PhysicalBumps rooms v →
        let P₀ := (rooms i.val).packet
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        ∀ (arity : Fin P₀.count → ℕ) (cost coord : ℝ),
        ∀ selected : P₀.arity = fun j => arity j+1,
        (∀ k ≤ J, P₀.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
        ∀ x₀ : ℝ, (x₀ = blockExponent failed.stage ∨ x₀ = blockExponent failed.stage+2*P.β) →
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x₀),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        let K := closedBall (rooms i.val).center (part.width i.val)
        let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
        let center := fun l : ↥S₀ => physicalLatticeSite (step:ℝ) l.val
        let coords := Fintype.equivFin (part.chargedGridIndex rooms i step)
        let corr := fun c => part.registeredAngleGauge rooms i a d₀ τ u₀ v₀ c
        let bill := fun k : Fin (J+1) =>
          let b := degree+1+k.val
          (radialMomentHaar arity).real univ *
            (2*(k.val.factorial:ℝ)*((b.factorial:ℝ)*tariff k*(max 1 cost)^b*coord^b)*
              coord^(degree+1)/(degree.factorial:ℝ))
        let unit := (∑ k, |bill k|)*rad^(degree+1)
        ∀ (slots : ℕ) (rules : Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket arity degree slots) (gain : X → ℝ),
        let Q := fun l : ↥S₀ => part.radialSiteMomentAtoms rooms order i arity selected (rules (coords (a,l)))
        let actual := fun (l : ↥S₀) (y : X) => gain (center l) * (Q l).read (fun θ => corr (center l) θ y)
        let kernel := fun p : X × X => gain p.1 *
          (∫ θ, corr p.1 θ p.2 ∂(part.gaussian rooms order i).law₀)
        let eps := fun l => |gain (center l)| * unit
        (∀ l, (Q l).count = slots) ∧
        (∀ O : Set X, ∀ l, ForcingJet J d₀ O O (fun x =>
          actual l (siteOffset d₀ x (center l)) - kernel (center l,siteOffset d₀ x (center l))) (eps l)) ∧
        (∀ G : ℝ, 0 ≤ G → (∀ z ∈ K, |gain z| ≤ G) →
          |((step:ℝ)/(d₀:ℝ))^n| * (∑ l, eps l) ≤
            (2*(part.width i.val/(d₀:ℝ))+3*τ)^n * (G*unit) ∧
          ∀ R₁ : ℝ, part.width i.val ≤ R₁ →
            (∑ l, eps l) ≤ ((2*R₁+3)^n * G * (∑ k, |bill k|)) *
              site.amplitude^(-((blockExponent failed.stage/2+2*P.β)*(n:ℝ))) *
                (r*site.amplitude^P.β)^(degree+1)) := by
  obtain ⟨tariff,pos,buy⟩ := OriginalTerminalTemplates.registered_actual_angular_at_order
    (cbk:=cbk) (parameter:=parameter) u₀ v₀ degree J weightL α fee rate value ha rp geometry
  refine ⟨tariff,pos,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices grade flight source site t rad owner rooms part
  exact buy bank failed smooth hμ hμ₁ P phase wave prices grade flight source rooms part

#print axioms OriginalTerminalTemplates.registered_actual_angular


open GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

set_option maxHeartbeats 45000000 in
/-- The bound is chosen before the flight. It pays the full spatial
grid and all sheets, uniformly in the two observer slots. The same
weight read at a node is used for both rules. Their common Haar
integral cancels. The fixed rule may be any member of the selected grid. -/
theorem OriginalTerminalTemplates.registered_angular_gain_with_prices [DecidableEq L]
    (degree J count₀ : ℕ) (weightL α fee rate value cost coord : ℝ) (ha : 0 < α)
    (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (G : ℝ) (gn : 0 ≤ G) :
    ∃ limit : ℝ, 0 ≤ limit ∧
    (0 ≤ r → ∀ stage (P : PhysicalFeedbackParameters n stage), RegisteredAngularGridCap P J degree limit r) ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, 1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (order N : ℕ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → part.PhysicalBumps rooms v →
        let P₀ := (rooms i.val).packet
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        ∀ (arity : Fin P₀.count → ℕ),
        ∀ selected : P₀.arity = fun j => arity j+1,
        (∀ k ≤ J, P₀.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
        ∀ x₀ : ℝ, (x₀ = blockExponent failed.stage ∨ x₀ = blockExponent failed.stage+2*P.β) →
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x₀),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        let K := closedBall (rooms i.val).center (part.width i.val)
        let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
        let center := fun l : ↥S₀ => physicalLatticeSite (step:ℝ) l.val
        let coords := Fintype.equivFin (part.chargedGridIndex rooms i step)
        (P₀.count ≤ count₀) →
        (part.gaussian rooms order i).law₀.real univ ≤ M₀ →
        part.width i.val ≤ 16 →
        ∀ (slots : ℕ) (rules : Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket arity degree slots),
        ∃ eps : part.chargedGridIndex rooms i step → ℝ, (∀ l, 0 ≤ eps l) ∧
          (∑ l, eps l) ≤ limit * site.amplitude^(-((blockExponent failed.stage/2+2*P.β)*(n:ℝ))) *
            (r*site.amplitude^P.β)^(degree+1) ∧
          ∀ (mass : Fin P₀.count → X → ℝ), (∀ a l, |-((P₀.density a:ℝ)*mass a (center l))| ≤ G) →
          ∀ (a : Fin P₀.count) (p₀ p₁ : Fin n),
            let u := nativeSlotBasis n p₀
            let v₁ := nativeSlotBasis n p₁
            let Q := fun l : ↥S₀ => part.radialSiteMomentAtoms rooms order i arity selected (rules (coords (a,l)))
            let actual := fun (l : ↥S₀) (y : X) =>
              (P₀.density a:ℝ) * mass a (center l) *
                ∑ j, (Q l).weight j * part.registeredCommonKernel rooms order i a (center l) d₀
                  ((Q l).point j) τ y u v₁
            ∀ common : RadialFixedMomentPacket arity degree slots,
            let Q₀ := part.radialSiteMomentAtoms rooms order i arity selected common
            let H := fun t : X × X => (P₀.density a:ℝ) * mass a t.1 *
              ∑ j, Q₀.weight j * part.registeredCommonKernel rooms order i a t.1 d₀ (Q₀.point j) τ t.2 u v₁
            ∀ l, ForcingJet J d₀ O O (fun x =>
              actual l (siteOffset d₀ x (center l)) - H (center l,siteOffset d₀ x (center l))) (eps (a,l)) := by
  classical
  choose tariff tariffPos buy using fun s : Fin n × Fin n =>
    OriginalTerminalTemplates.registered_actual_angular_with_prices (cbk:=cbk) (parameter:=parameter)
      (nativeSlotBasis n s.1) (nativeSlotBasis n s.2) degree J weightL α fee rate value ha rp geometry
  let b := fun (s : Fin n × Fin n) (k : Fin (J+1)) =>
    let t := degree+1+k.val
    2*(k.val.factorial:ℝ)*((t.factorial:ℝ)*tariff s k*(max 1 cost)^t*coord^t)*
      coord^(degree+1)/(degree.factorial:ℝ)
  let B₀ := (M₀:ℝ) * ∑ s, ∑ k, |b s k|
  have bn : 0 ≤ B₀ := mul_nonneg M₀.property
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨(count₀:ℝ) * (2*16+3)^n * G * (B₀+B₀),by positivity,?_,?_⟩
  · intro rn stage P target high
    exact (registered_actual_angular_degree P J target).choose_spec degree high _ r (by positivity) rn
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part
    trace seen i order N v width first bumps P₀ cut early joint arity selected
    paid one forward backward x₀ band d₀ τ step K S₀ center coords counted law widthBound slots rules

  have rn := positive.le.trans small
  have nr : 0 ≤ rad^(degree+1) :=
    pow_nonneg (mul_nonneg rn (Real.rpow_pos_of_pos site.positive P.β).le) _
  let eps := fun _ : part.chargedGridIndex rooms i step => G*((B₀+B₀)*rad^(degree+1))
  refine ⟨eps,fun _ => mul_nonneg gn (mul_nonneg bn nr),?_,?_⟩
  · exact registered_angular_grid_total (degree:=degree) P site.positive site.small band
      counted (part.buffer i.val).1.le widthBound gn (add_nonneg bn bn) rn (rooms i.val).center
  intro mass bounded a p₀ p₁ u v₁ Q actual common Q₀ H l
  let slot := (p₀,p₁)
  let gain := fun z => -((P₀.density a:ℝ)*mass a z)
  let O := (part.equation rooms i).domain
  have inside : center l ∈ O := (part.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites K (isCompact_closedBall _ _) step l.val).mp l.property)
  have amount : |gain (center l)| ≤ G := bounded a l
  have lawBound := (part.registered_angular_layout_mass rooms order i arity selected).le.trans law
  have row : (∑ k, |(radialMomentHaar arity).real univ * b slot k|) ≤ B₀ :=
    registered_angular_slot_cap b slot measureReal_nonneg lawBound

  let g₀ := part.registeredAngleGauge rooms i a d₀ τ u v₁ (center l)
  let response := fun (rule : RadialFixedMomentPacket arity degree slots) (x : X) =>
    let atom := part.radialSiteMomentAtoms rooms order i arity selected rule
    (P₀.density a:ℝ)*mass a (center l) *
      ∑ j, atom.weight j * part.registeredCommonKernel rooms order i a (center l) d₀
        (atom.point j) τ (siteOffset d₀ x (center l)) u v₁
  let mean := fun x => (P₀.density a:ℝ)*mass a (center l) *
    (∫ θ, part.registeredCommonKernel rooms order i a (center l) d₀ θ τ
      (siteOffset d₀ x (center l)) u v₁ ∂(part.gaussian rooms order i).law₀)
  let price := G*(B₀*rad^(degree+1))
  have each (rule : RadialFixedMomentPacket arity degree slots) :
      ForcingJet J d₀ O O (fun x => response rule x - mean x) price := by
    let atom := part.radialSiteMomentAtoms rooms order i arity selected rule
    have receipt := buy slot bank failed smooth hμ hμ₁ P phase wave prices (aux:=aux) grade flight source
      rooms part trace seen i a order N v width first bumps cut early joint arity cost coord selected
      paid one forward backward x₀ band slots (fun _ => rule) gain
    have ev := receipt.2.1 O l
    have eq : (fun x => response rule x - mean x) =
        fun x => gain (center l) * atom.read (fun θ => g₀ θ (siteOffset d₀ x (center l))) -
          gain (center l) * (∫ θ, g₀ θ (siteOffset d₀ x (center l)) ∂(part.gaussian rooms order i).law₀) :=
      funext fun x => part.registered_angle_error_eq rooms order i a d₀ τ u v₁ (center l)
        inside atom ((P₀.density a:ℝ)*mass a (center l)) (siteOffset d₀ x (center l))
    rw [eq]
    exact ev.increase (mul_le_mul amount (mul_le_mul_of_nonneg_right row nr)
      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) nr) gn)
  let active := rules (coords (a,l))
  have op : IsOpen O := (part.equation rooms i).openDomain
  have diff := ForcingJet.sub op Subset.rfl (each active) (each common)
  have priceEq : price + price = eps (a,l) := by
    dsimp only [price,eps]
    rw [add_mul,mul_add]
  rw [priceEq] at diff
  have same : (fun x => response active x - mean x) - (fun x => response common x - mean x) =
      (fun x => response active x - response common x) := by
    funext x
    rw [Pi.sub_apply]
    ring
  rw [same] at diff
  exact diff

set_option maxHeartbeats 45000000 in
/-- The bound is chosen before the flight. It pays the full spatial
grid and all sheets, uniformly in the two observer slots. The same
weight read at a node is used for both rules. Their common Haar
integral cancels. The fixed rule may be any member of the selected grid. -/
theorem OriginalTerminalTemplates.registered_angular_limits_of_gain [DecidableEq L]
    (degree J count₀ : ℕ) (weightL α fee rate value cost coord : ℝ) (ha : 0 < α)
    (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (G : ℝ) (gn : 0 ≤ G) :
    ∃ limit : ℝ, 0 ≤ limit ∧
    (0 ≤ r → ∀ stage (P : PhysicalFeedbackParameters n stage), RegisteredAngularGridCap P J degree limit r) ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ}, 1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (order N : ℕ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → part.PhysicalBumps rooms v →
        let P₀ := (rooms i.val).packet
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        ∀ (arity : Fin P₀.count → ℕ),
        ∀ selected : P₀.arity = fun j => arity j+1,
        (∀ k ≤ J, P₀.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
        ∀ x₀ : ℝ, (x₀ = blockExponent failed.stage ∨ x₀ = blockExponent failed.stage+2*P.β) →
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x₀),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        let K := closedBall (rooms i.val).center (part.width i.val)
        let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
        let center := fun l : ↥S₀ => physicalLatticeSite (step:ℝ) l.val
        let coords := Fintype.equivFin (part.chargedGridIndex rooms i step)
        (P₀.count ≤ count₀) →
        (part.gaussian rooms order i).law₀.real univ ≤ M₀ →
        part.width i.val ≤ 16 →
        ∀ (slots : ℕ) (rules : Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket arity degree slots),
        ∃ eps : part.chargedGridIndex rooms i step → ℝ, (∀ l, 0 ≤ eps l) ∧
          (∑ l, eps l) ≤ limit * site.amplitude^(-((blockExponent failed.stage/2+2*P.β)*(n:ℝ))) *
            (r*site.amplitude^P.β)^(degree+1) ∧
          ∀ (mass : Fin P₀.count → X → ℝ), (∀ a l, |-((P₀.density a:ℝ)*mass a (center l))| ≤ G) →
          ∀ (a : Fin P₀.count) (p₀ p₁ : Fin n),
            let u := nativeSlotBasis n p₀
            let v₁ := nativeSlotBasis n p₁
            let Q := fun l : ↥S₀ => part.radialSiteMomentAtoms rooms order i arity selected (rules (coords (a,l)))
            let actual := fun (l : ↥S₀) (y : X) =>
              (P₀.density a:ℝ) * mass a (center l) *
                ∑ j, (Q l).weight j * part.registeredCommonKernel rooms order i a (center l) d₀
                  ((Q l).point j) τ y u v₁
            ∀ common : RadialFixedMomentPacket arity degree slots,
            let Q₀ := part.radialSiteMomentAtoms rooms order i arity selected common
            let H := fun t : X × X => (P₀.density a:ℝ) * mass a t.1 *
              ∑ j, Q₀.weight j * part.registeredCommonKernel rooms order i a t.1 d₀ (Q₀.point j) τ t.2 u v₁
            ∀ l, ForcingJet J d₀ O O (fun x =>
              actual l (siteOffset d₀ x (center l)) - H (center l,siteOffset d₀ x (center l))) (eps (a,l)) := by
  obtain ⟨limit,nn,grid,buy⟩ := OriginalTerminalTemplates.registered_angular_gain_with_prices
    (cbk:=cbk) (parameter:=parameter) degree J count₀ weightL α fee rate value cost coord ha rp geometry M₀ G gn
  refine ⟨limit,nn,grid,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap grade
  exact buy bank failed smooth hμ hμ₁ P phase wave prices (orderCap:=orderCap) (aux:=chosen.block) grade

set_option maxHeartbeats 45000000 in
/-- The bound is chosen before the flight. It pays the full spatial
grid and all sheets, uniformly in the two observer slots. The same
weight read at a node is used for both rules. Their common Haar
integral cancels. The fixed rule may be any member of the selected grid. -/
theorem OriginalTerminalTemplates.registered_angular_limits [DecidableEq L]
    (degree J count₀ p : ℕ) (weightL α fee rate value cost coord : ℝ) (ha : 0 < α)
    (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0)
    (fees : ℕ → ℝ × ℝ) :
    ∃ limit : ℝ, 0 ≤ limit ∧
    (0 ≤ r → ∀ stage (P : PhysicalFeedbackParameters n stage), RegisteredAngularGridCap P J degree limit r) ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      1 ≤ quarticFeedbackOrder (chosen.block (failed.stage+1)).grade (nativeGridFeedbackDepth n failed.stage) →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e chosen.block g Fout μ weightL α room
        failed.stage (quarticFeedbackOrder (chosen.block (failed.stage+1)).grade
          (nativeGridFeedbackDepth n failed.stage)) failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (i : ↥part.labels) (order N : ℕ)
          (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 → 1 ≤ N → part.PhysicalBumps rooms v →
        let P₀ := (rooms i.val).packet
        (rooms i.val).ground.cut = physicalGroundCutoff n →
        P₀.PolynomialGaussianBounds rad rate value →
        (∀ K ⊆ P₀.window, P₀.JointCoefficientPrice N v K fee) →
        ∀ (arity : Fin P₀.count → ℕ),
        ∀ selected : P₀.arity = fun j => arity j+1,
        (∀ k ≤ J, P₀.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).toContinuousLinearMap‖ ≤ coord →
        ‖(nativeMomentEuclidean (fun j=>arity j+1)).symm.toContinuousLinearMap‖ ≤ coord →
        ∀ x₀ : ℝ, (x₀ = blockExponent failed.stage ∨ x₀ = blockExponent failed.stage+2*P.β) →
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x₀),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        let K := closedBall (rooms i.val).center (part.width i.val)
        let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
        let center := fun l : ↥S₀ => physicalLatticeSite (step:ℝ) l.val
        let coords := Fintype.equivFin (part.chargedGridIndex rooms i step)
        (P₀.count ≤ count₀) →
        (part.gaussian rooms order i).law₀.real univ ≤ M₀ →
        (∀ a, (P₀.density a:ℝ) ≤ M₀) →
        part.width i.val ≤ 16 →
        ∀ (scalar : ℝ) (T : ℕ) (w : {s:ℝ // 0<s}), (d₀:ℝ) ≤ w →
        let O := (part.equation rooms i).domain
        (∀ a, ∀ j ≤ p, WeightedJetBound (T-j) w O
          (fun z => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead
            rooms part order j scalar i a z) (fees j).2) →
        ∀ (slots : ℕ) (rules : Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket arity degree slots),
        ∃ eps : part.chargedGridIndex rooms i step → ℝ, (∀ l, 0 ≤ eps l) ∧
          (∑ l, eps l) ≤ limit * site.amplitude^(-((blockExponent failed.stage/2+2*P.β)*(n:ℝ))) *
            (r*site.amplitude^P.β)^(degree+1) ∧
          ∀ (mass : Fin P₀.count → X → ℝ), (∀ a l, |mass a (center l)| ≤
            2*max 0 (part.actualStrength rooms order p scalar i a d₀ (center l))) →
          ∀ (a : Fin P₀.count) (p₀ p₁ : Fin n),
            let u := nativeSlotBasis n p₀
            let v₁ := nativeSlotBasis n p₁
            let Q := fun l : ↥S₀ => part.radialSiteMomentAtoms rooms order i arity selected (rules (coords (a,l)))
            let actual := fun (l : ↥S₀) (y : X) =>
              (P₀.density a:ℝ) * mass a (center l) *
                ∑ j, (Q l).weight j * part.registeredCommonKernel rooms order i a (center l) d₀
                  ((Q l).point j) τ y u v₁
            ∀ common : RadialFixedMomentPacket arity degree slots,
            let Q₀ := part.radialSiteMomentAtoms rooms order i arity selected common
            let H := fun t : X × X => (P₀.density a:ℝ) * mass a t.1 *
              ∑ j, Q₀.weight j * part.registeredCommonKernel rooms order i a t.1 d₀ (Q₀.point j) τ t.2 u v₁
            ∀ l, ForcingJet J d₀ O O (fun x =>
              actual l (siteOffset d₀ x (center l)) - H (center l,siteOffset d₀ x (center l))) (eps (a,l)) := by
  classical
  let G := 2*(M₀:ℝ)*physicalDensityPolynomialFee p 0 fees
  have fp : 0 ≤ physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg fun _ _ => by positivity
  have gn : 0 ≤ G := mul_nonneg (mul_nonneg (by norm_num) M₀.property) fp
  obtain ⟨limit,nn,capGrid,buy⟩ := OriginalTerminalTemplates.registered_angular_limits_of_gain
    (cbk:=cbk) (parameter:=parameter) degree J count₀ weightL α fee rate value cost coord ha rp geometry M₀ G gn
  refine ⟨limit,nn,capGrid,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices grade flight source site t rad owner rooms part
    trace seen i order N v width first bumps P₀ cut early joint arity selected
    paid one forward backward x₀ band d₀ τ step K S₀ center coords counted law sheet widthBound
    scalar T w slow O density slots rules
  obtain ⟨eps,nonneg,sum,read⟩ := buy bank failed smooth hμ hμ₁ P phase wave prices grade flight
    source rooms part trace seen i order N v width first bumps cut early joint arity selected paid
    one forward backward x₀ band counted law widthBound slots rules
  refine ⟨eps,nonneg,sum,?_⟩
  intro mass bounded
  apply read mass
  intro a l
  have mem : center l ∈ K :=
    (mem_physicalLatticeSites K (isCompact_closedBall _ _) step l.val).mp l.property
  exact registered_angular_gain_limit (P₀.density a).property (sheet a) fp
    ((part.registered_angle_placed_gain rooms i order p T scalar a d₀ w slow fees (density a)).2
      (center l) mem) (bounded a l)

#print axioms OriginalTerminalTemplates.registered_angular_limits


private theorem registered_slot_integral_le {N : ℕ} (rate : ℝ)
    (price : Fin n × Fin n → ℝ) (M₀ : ℝ≥0) {density law : ℝ}
    (dp : 0 ≤ density) (lp : 0 ≤ law) (dc : density ≤ M₀) (lc : law ≤ M₀) :
    (∑ s, registeredKernelIntegral n rate
      ((2:ℝ)^N * (density*1) * (law*price s))) ≤
    (M₀:ℝ)*M₀ * ∑ s, |registeredKernelIntegral n rate ((2:ℝ)^N * price s)| := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have eq : registeredKernelIntegral n rate ((2:ℝ)^N * (density*1) * (law*price s)) =
      density*law * registeredKernelIntegral n rate ((2:ℝ)^N * price s) := by
    unfold registeredKernelIntegral
    rw [integral_const_mul,integral_const_mul]
    ring
  rw [eq]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg dp lp)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul dc lc lp M₀.property) (abs_nonneg _))

private theorem registered_slot_sum_cap {num count₀ : ℕ} (counted : num ≤ count₀)
    (per C : ℝ) (cp : 0 ≤ per) (q : ℕ) :
    (∑ _a : Fin num, (per + C * ((q:ℝ)*per))) ≤
      (count₀:ℝ) * (per + |C| * ((q:ℝ)*per)) := by
  apply le_trans (b:=∑ _a : Fin num, (per + |C| * ((q:ℝ)*per)))
  · exact Finset.sum_le_sum fun _ _ => add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr counted) (by positivity)

private theorem registered_slot_scale {I : Type*} [Fintype I] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : I → X → V) (reg : ∀ j, ContDiff ℝ ∞ (f j)) (t : I → ℝ)
    {J : ℕ} {w : {s:ℝ // 0<s}} {O : Set X} {B C : ℝ} (bp : 0 < B)
    (unit : WeightedJetBound J w O (fun y => ∑ j, (B⁻¹*t j) • f j y) C) :
    WeightedJetBound J w O (fun y => ∑ j, t j • f j y) (B*C) := by
  let F := fun y => ∑ j, (B⁻¹*t j) • f j y
  have smooth : ContDiff ℝ ∞ F :=
    ContDiff.sum (s:=Finset.univ) (fun j _ => (reg j).const_smul _)
  have eq : (fun y => ∑ j, t j • f j y) = B • F := by
    funext y
    simp only [Pi.smul_apply,F,Finset.smul_sum,smul_smul,← mul_assoc,mul_inv_cancel₀ bp.ne',one_mul]
  rw [eq]
  refine ⟨mul_nonneg bp.le unit.1,?_⟩
  intro k hk z hz
  have here : ContDiffAt ℝ k F z := smooth.contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' here,norm_smul,Real.norm_eq_abs,abs_of_pos bp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (unit.2 k hk z hz) bp.le


set_option maxHeartbeats 90000000 in
/-- A single fine layer with the actual masks. The same masked grid can
be reused for every mass, and the admission cap does not depend on its
norm. No common rule is chosen for an empty room. -/
theorem OriginalTerminalTemplates.registered_mass_initial_jet_with_prices [DecidableEq L]
    (shell : cbk.originalOuterShell)
    (degree J N count₀ : ℕ) (enough : J ≤ N) (weightL α fee rate value cost coord : ℝ)
    (ha : 0 < α) (rp : 0 < rate) (geometry : MixedPriceGeometry atlas) (M₀ : ℝ≥0) :
    let depth := J+(N+n+1)
    ∃ base limit : ℝ, ∃ nb : 0 ≤ base, ∃ nn : 0 ≤ limit,
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {small : δ₀ ≤ r}
      (bank : cbk.Anchors δ₀ positive small)
      {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
      {e : {v:ℝ // 0<v}} {widthSmall : (e:ℝ) ≤ 1}
      {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
      (failed : RegisteredFailedStage atlas chosen centers e widthSmall g Fout
        ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
      (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
      (P : PhysicalFeedbackParameters n failed.stage)
      (phase : L → Key → X → ℝ) (wave : L → Key → ℝ),
      ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity →
      ∀ {orderCap : ℕ} {aux : ℕ → TransferBlock}, depth+1 ≤ orderCap →
      RegisteredFlightGain P failed.state.amplitude →
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
        failed.stage orderCap failed.state →
      let site := physicalMixedSite atlas geometry centers e widthSmall (chosen.block failed.stage)
        g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase wave
      let t := (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))
      let rad := r*failed.state.amplitude^P.β
      ∀ {owner : M → L}
        (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner y) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner y))) (nativeRadialBodies (ordinaryBody (owner y))) rad y)
        (part : ReachedGaussianPartition rooms),
        (∀ y, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms y) true) →
        (∀ y, (rooms y).active ⊆ site.obs (owner y)) →
        ∀ (order p budget : ℕ) (scalar : ℝ) (v : {s:ℝ // 0<s}), (v:ℝ) = t/128 →
        depth ≤ budget → part.PhysicalBumps rooms v →
        part.width = (fun y => (rooms y).radius/2) → (∀ y, (rooms y).radius = 32*(v:ℝ)) →
        (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ count₀) →
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
        (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
        (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds rad rate value) →
        (∀ i : ↥part.labels, ∀ K ⊆ (rooms i.val).packet.window,
          (rooms i.val).packet.JointCoefficientPrice budget v K fee) →
        ∀ arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1,
        (∀ i : ↥part.labels, ∀ k ≤ J, (rooms i.val).packet.FrozenAngularJets (degree+1+k) cost) →
        1 ≤ coord →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).toContinuousLinearMap‖ ≤ coord) →
        (∀ i, ‖(nativeMomentEuclidean (fun j=>arity i j+1)).symm.toContinuousLinearMap‖ ≤ coord) →
        let x := blockExponent failed.stage+2*P.β
        let band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β := Or.inr rfl
        let w : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^blockExponent failed.stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^P.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
        ∀ (slots : ℕ) (rules : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          RadialFixedMomentPacket (arity i) degree slots),
        let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i) (rules i l)
        let Family := ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M
        let grid := fun (prim : Family) (F : ℕ → ℝ) =>
          part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F
        (∃ (prim : Family) (F : ℕ → ℝ), (∀ k, 0 ≤ F k) ∧ grid prim F) ∧
        ∀ (prim : Family) (F : ℕ → ℝ), grid prim F →
        let loss := (blockExponent failed.stage/2+2*P.β)*(n:ℝ)
        ∀ (target : ℝ) (high : (registered_fine_room_degree P J loss target).choose ≤ degree),
        let threshold := ((registered_fine_room_degree P J loss target).choose_spec
          degree high limit r nn (positive.le.trans small)).choose
        site.amplitude ≤ (threshold:ℝ) →
        let seed := fun j : part.registeredSheetIndex rooms step =>
          part.registeredNormalizedColumn rooms d₀ (atoms j.1 j.2)
            (part.chargedGridPrimary rooms order p scalar P band j.1 d₀ step j.2) (prim j.1 j.2)
        ∀ (B₁ : ℝ) (coeff : part.registeredSheetIndex rooms step → ℝ), 0 < B₁ →
        (∀ i : ↥part.labels, Nonempty (part.chargedGridIndex rooms i step) →
          let idx := Fintype.equivFin (part.chargedGridIndex rooms i step)
          let c := fun j : part.chargedGridIndex rooms i step => physicalLatticeSite (step:ℝ) j.2.val
          let strength := fun j : part.chargedGridIndex rooms i step =>
            part.actualStrength rooms order p scalar i j.1 d₀ (c j)
          let O := (part.equation rooms i).domain
          ∃ mass : Fin (rooms i.val).packet.count → X → ℝ,
            (∀ j, 0 < strength j) ∧ (∀ j, coeff ⟨i,idx j⟩ * strength j = mass j.1 (c j)) ∧
            ∀ a, ForcingJet depth w O O (mass a) B₁) →
        ∀ observer : ↥part.labels,
          WeightedJetBound J w (part.equation rooms observer).domain
            (fun y => ∑ j, coeff j • (seed j).chartRead observer y)
            (B₁ * (‖integerFeedbackStressRead j₀‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
              (materialTensorPullbackPrice J (registeredNodeTransition site J) *
                (registeredRoomAssemblyPrice n*(base+site.amplitude^target)))))) := by

  classical
  intro depth
  obtain ⟨A,oneA,integrals⟩ := OriginalTerminalTemplates.registered_paid_fine_integrals_with_prices
    (cbk:=cbk) (parameter:=parameter) depth weightL α fee ha
  obtain ⟨limit,nn,_,angular⟩ := OriginalTerminalTemplates.registered_angular_gain_with_prices
    (cbk:=cbk) (parameter:=parameter) degree J count₀ weightL α fee rate value cost coord
    ha rp geometry M₀ M₀ M₀.property
  let amp := materialNativeAmplitudePrice atlas geometry (depth+1)
  let price := fun s : Fin n × Fin n =>
    registeredCommonFee depth (nativeSlotBasis n s.1) (nativeSlotBasis n s.2) rate A amp rp
  let per := (M₀:ℝ)*M₀ * ∑ s, |registeredKernelIntegral n rate ((2:ℝ)^depth * price s)|
  let C₀ := (registered_fine_angular_price n J N enough).choose
  let q₀ := N+n+1+1
  let base := (count₀:ℝ) * (per + |C₀| * ((q₀:ℝ)*per))
  have cp : 0 ≤ per := mul_nonneg (mul_nonneg M₀.property M₀.property)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have nb : 0 ≤ base := by dsimp only [base]; positivity
  refine ⟨base,limit,nb,nn,?_⟩
  intro δ₀ positive small bank chosen centers e widthSmall Fout μ init room cap failed smooth
    hμ hμ₁ P phase wave prices orderCap aux grade flight source site t rad owner rooms part trace seen
    order p budget scalar v width enoughBudget bumps widthEq roomEq counted law sheet cut early joint
    arity selected paid one forward backward x band w d₀ τ step admitted slots rules atoms Family grid
  have first : 1 ≤ budget := by dsimp only [depth] at enoughBudget; omega
  have low : 1 ≤ orderCap := by omega
  have narrow : (d₀:ℝ) ≤ v := by
    rw [width]
    change Real.sqrt (failed.state.amplitude^x) ≤
      (1+32:ℝ)*failed.state.amplitude^
        (blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β))/128
    rw [show blockExponent failed.stage/2-P.β-(blockExponent failed.stage/640-P.β) =
      blockExponent failed.stage/2-blockExponent failed.stage/640 by ring]
    exact (flight.2.2 x band).2.1
  have floor (i : ↥part.labels) :=
    RegisteredFailedStage.registered_center_jets_with_prices (aux:=aux) failed smooth hμ hμ₁ P geometry phase wave
      (prices.prices failed.stage).2.1 source 0 low (owner i.val) (part.equation rooms i).domain
      (part.equation rooms i).openDomain
      (fun z hz => (rooms i.val).normal.inside ((rooms i.val).packet.inDomain ((rooms i.val).subset hz)))
      (seen i.val)
  constructor
  · obtain ⟨K,_,right⟩ := OriginalTerminalTemplates.originalOuterShell.pays_right (cbk:=cbk)
      (parameter:=parameter) shell
    obtain ⟨np,prim,actual⟩ := part.registered_gauge_masked_grid rooms
      (fun i => right bank (rooms i.val) (trace i.val)) order p scalar step atoms P band v narrow bumps cut
      rate value rp early weightL α ha admitted (fun i => (floor i).1)
    exact ⟨prim,_,np,actual⟩
  intro prim F actual loss target high threshold under seed B₁ coeff bp data observer
  apply registered_slot_scale (J:=J) (w:=w) (fun j => (seed j).chartRead observer)
    (fun j => (seed j).smooth observer) coeff bp
  let unitCoeff := fun j => B₁⁻¹*coeff j
  refine part.registered_fine_grid_slots rooms order p scalar step atoms P band prim F actual rfl
    J N enough w rfl bumps unitCoeff base loss target nb degree high limit r nn
    (positive.le.trans small) rfl under ?_ observer
  intro i populated idx c strength
  obtain ⟨mass,hit,eq,mp⟩ := data i populated
  let O := (part.equation rooms i).domain
  let unitMass := fun a => B₁⁻¹ • mass a
  have unitJet (a) : ForcingJet depth w O O (unitMass a) 1 := by
    have norm := ForcingJet.scale (part.equation rooms i).openDomain Subset.rfl B₁⁻¹ (mp a)
    rw [abs_of_pos (inv_pos.mpr bp),inv_mul_cancel₀ bp.ne'] at norm
    exact norm
  have widthBound := part.registered_angle_radius rooms (v:ℝ) widthEq roomEq bumps i
  have wide : 16*(v:ℝ) ≤ part.width i.val := by
    rw [widthEq]
    change 16*(v:ℝ) ≤ (rooms i.val).radius/2
    rw [roomEq]
    exact le_of_eq (by ring)
  obtain ⟨eps,_,total,diff⟩ := angular bank failed smooth hμ hμ₁ P phase wave prices (aux:=aux) low flight source
    rooms part trace seen i order budget v width first bumps (cut i) (early i) (joint i)
    (arity i) (selected i) (paid i) one (forward i) (backward i) x band
    (counted i) (law i) widthBound slots (rules i)
  refine ⟨unitMass,fun _ => per,fun _ => (q₀:ℝ)*per,eps,hit,?_,?_,
    registered_slot_sum_cap (counted i) per C₀ cp q₀,total⟩
  · intro j
    change B₁⁻¹ * coeff ⟨i,idx j⟩ * strength j = B₁⁻¹ * mass j.1 (c j)
    rw [mul_assoc,show coeff ⟨i,idx j⟩ * strength j = mass j.1 (c j) from eq j]
  intro p₀ p₁ K S₀ atIndex center domain a
  refine ⟨cp,mul_nonneg (Nat.cast_nonneg _) cp,?_⟩
  intro Q observation
  let root : ↥S₀ := (Classical.choice populated).2
  let common := rules i (atIndex a root)
  let Q₀ := part.radialSiteMomentAtoms rooms order i (arity i) (selected i) common
  obtain ⟨_,_,compact,rows⟩ := integrals bank failed smooth hμ hμ₁ P geometry phase wave prices (aux:=aux) grade
    flight source rooms part trace seen i a budget rate value v width first enoughBudget (early i)
    (joint i) bumps wide (cut i) rp order J N le_rfl Q₀ (unitMass a) 1 (unitJet a)
  obtain ⟨reg,off,dead,slow,fast⟩ := rows p₀ p₁
  have bound := registered_slot_integral_le (N:=depth) rate price M₀
    ((rooms i.val).packet.density a).property measureReal_nonneg (sheet i a) (law i)
  refine ⟨closedBall (0:X) (2/τ),
    part.registeredCommonSource rooms order i a Q₀ (unitMass a) d₀ τ
      (nativeSlotBasis n p₀) (nativeSlotBasis n p₁),compact,reg,off,dead,
    fun k hk z _ => (slow k hk z).trans bound,
    fun k hk z _ => (fast k hk z).trans (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg q₀)),?_⟩
  have capMass (b : Fin (rooms i.val).packet.count) (l : ↥S₀) :
      |-(((rooms i.val).packet.density b:ℝ)*unitMass b (center l))| ≤ (M₀:ℝ) := by
    have mem : center l ∈ K :=
      (mem_physicalLatticeSites K (isCompact_closedBall _ _) step l.val).mp l.property
    have inside : center l ∈ O := (part.buffer i.val).2.trans inter_subset_left mem
    have read : |unitMass b (center l)| ≤ 1 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
        (unitJet b).budget.2.2 0 (Nat.zero_le _) (center l) inside
    rw [abs_neg,abs_mul,abs_of_nonneg ((rooms i.val).packet.density b).property]
    exact (mul_le_of_le_one_right ((rooms i.val).packet.density b).property read).trans (sheet i b)
  exact diff unitMass capMass a p₀ p₁ common

end RegisteredActualAdmission
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
