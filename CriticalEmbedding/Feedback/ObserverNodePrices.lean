import CriticalEmbedding.Feedback.ObserverAggregatePrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section ObserverNodePrices
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

section RegisteredFineRoom

/-- The two integrals are taken before the lattice sum. The last test
uses the actual angular rule attached to each indexed node. -/
def ReachedGaussianPartition.RegisteredFineRoomSlotTests
    (order : ℕ) (step d w : Pos) (τ : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (J N : ℕ) (i : ↥E₀.labels)
    (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) (u v : X) : Prop :=
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let O := (E₀.equation R i).domain
      ∀ a : Fin (R i.val).packet.count, 0 ≤ center a ∧ 0 ≤ mixed a ∧
        let Q := fun m : ↥S₀ => atoms i (idx a m)
        let actual := fun (m : ↥S₀) (y : X) =>
          ((R i.val).packet.density a:ℝ) * mass a (c m) *
            ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
              ((Q m).point j) τ y u v
        ∃ (Z : Set X) (H : X × X → ℝ), IsCompact Z ∧ ContDiff ℝ ∞ H ∧
          (∀ z ∉ K, ∀ y, H (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H (z,y) = 0) ∧
          (∀ k ≤ J, ∀ x ∈ O, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center a) ∧
          (∀ k ≤ J, ∀ x ∈ O, (∑ j ∈ Finset.range (N+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤
              mixed a) ∧
          ∀ m, ForcingJet J d O O (fun x =>
            actual m (siteOffset d x (c m)) - H (c m,siteOffset d x (c m))) (eps (a,m))

set_option maxHeartbeats 14000000 in
/-- A single observer slot of the true source room. Sum the signed
lattice first and then combine the finitely many label prices. -/
theorem ReachedGaussianPartition.registered_fine_room_slot
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (i : ↥E₀.labels)
    (t : E₀.registeredSheetIndex R step → ℝ) (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) :
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let O := (E₀.equation R i).domain
      let e := site.chart (owner i.val)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step
      let seed := fun l => E₀.registeredNormalizedColumn R d (atoms i l) (frozen l) (prim i l)
      let B := fun a (m : ↥S₀) => E₀.actualStrength R order p scalar i a d (c m)
      let jac := ((step:ℝ)/(d:ℝ))^n
      let C := (registered_fine_angular_price n J N enough).choose
      let cost := (∑ a, (center a + C * mixed a)) +
        |jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ j, eps j)
      (step:ℝ) ≤ d → (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) ≤ 1 →
      (∀ a m, 0 < B a m) → (∀ a m, t ⟨i,idx a m⟩ * B a m = mass a (c m)) →
      ∀ u v : X, E₀.RegisteredFineRoomSlotTests R order step d w (site.amplitude^par.β) atoms J N i mass center mixed eps u v →
      ForcingJet J w O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField e (seed l).tensorField.val y u v) cost := by
  classical
  intro K S₀ idx c d O e frozen seed B jac C cost narrow fit pos scale u v tests
  let W := fun l (y : X) => t ⟨i,l⟩ * chartTensorField e (seed l).tensorField.val y u v
  let sheet := fun a (y : X) => ∑ m : ↥S₀, W (idx a m) y
  let ratio := (max 1 ((w:ℝ)/(d:ℝ)))^J
  let fee := fun a => (center a + C * mixed a) + |jac| * (ratio * ∑ m : ↥S₀, eps (a,m))
  have op : IsOpen O := (E₀.equation R i).openDomain
  have per (a) : ForcingJet J w O O (sheet a) (fee a) := by
    let Q := fun m : ↥S₀ => atoms i (idx a m)
    let actual := fun (m : ↥S₀) (y : X) =>
      ((R i.val).packet.density a:ℝ) * mass a (c m) *
        ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
          ((Q m).point j) (site.amplitude^par.β) y u v
    obtain ⟨ca,ma,Z,H,compact,sm,off,tail,slow,fast,angular⟩ := tests a
    have equal := E₀.registered_common_sheet R order p scalar step atoms par band prim F grid i a u v
      (fun m => t ⟨i,idx a m⟩) (mass a) (pos a) (scale a)
    have paid := (registered_fine_angular_price n J N enough).choose_spec.2
      K Z (isCompact_closedBall _ _) compact step d w narrow fit H sm off tail O
      (center a) (mixed a) ca ma
      slow fast op (fun m => W (idx a m)) actual (fun m => eps (a,m))
      (fun m y hy => equal m y ((E₀.equation R i).inside hy)) angular
    exact paid
  have total := ForcingJet.sum op (Subset.rfl : O ⊆ O) Finset.univ sheet fee (fun a _ => per a)
  have bill : (∑ a, fee a) = cost := by
    have split : (∑ j, eps j) = ∑ a, ∑ m : ↥S₀, eps (a,m) := Fintype.sum_prod_type eps
    dsimp only [fee,cost]
    rw [split,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] <;> rfl
  rw [bill] at total
  refine ForcingJet.congr op Subset.rfl total ?_
  intro y _
  let enum := Fintype.equivFin (E₀.chargedGridIndex R i step)
  change (∑ l, W l y) = ∑ a, sheet a y
  rw [← enum.sum_comp (fun l => W l y)]
  exact Fintype.sum_prod_type (fun j : Fin (R i.val).packet.count × ↥S₀ => W (enum j) y)

def ReachedGaussianPartition.RegisteredFineRoomTests
    (order : ℕ) (step d w : Pos) (τ : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (J N : ℕ) (i : ↥E₀.labels)
    (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) : Prop :=
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let O := (E₀.equation R i).domain
      ∀ a : Fin (R i.val).packet.count, 0 ≤ center a ∧ 0 ≤ mixed a ∧ ∀ u v : X,
        let normPair := ‖u‖ * ‖v‖
        let Q := fun m : ↥S₀ => atoms i (idx a m)
        let actual := fun (m : ↥S₀) (y : X) =>
          ((R i.val).packet.density a:ℝ) * mass a (c m) *
            ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
              ((Q m).point j) τ y u v
        ∃ (Z : Set X) (H : X × X → ℝ), IsCompact Z ∧ ContDiff ℝ ∞ H ∧
          (∀ z ∉ K, ∀ y, H (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H (z,y) = 0) ∧
          (∀ k ≤ J, ∀ x ∈ O, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center a * normPair) ∧
          (∀ k ≤ J, ∀ x ∈ O, (∑ j ∈ Finset.range (N+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤
              mixed a * normPair) ∧
          ∀ m, ForcingJet J d O O (fun x =>
            actual m (siteOffset d x (c m)) - H (c m,siteOffset d x (c m))) (eps (a,m) * normPair)

set_option maxHeartbeats 14000000 in
/-- A single observer slot of the true source room. Sum the signed
lattice first and then combine the finitely many label prices. -/
theorem ReachedGaussianPartition.registered_fine_room
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (i : ↥E₀.labels)
    (t : E₀.registeredSheetIndex R step → ℝ) (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) :
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let O := (E₀.equation R i).domain
      let e := site.chart (owner i.val)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step
      let seed := fun l => E₀.registeredNormalizedColumn R d (atoms i l) (frozen l) (prim i l)
      let B := fun a (m : ↥S₀) => E₀.actualStrength R order p scalar i a d (c m)
      let jac := ((step:ℝ)/(d:ℝ))^n
      let C := (registered_fine_angular_price n J N enough).choose
      let cost := (∑ a, (center a + C * mixed a)) +
        |jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ j, eps j)
      (step:ℝ) ≤ d → (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) ≤ 1 →
      (∀ a m, 0 < B a m) → (∀ a m, t ⟨i,idx a m⟩ * B a m = mass a (c m)) →
      E₀.RegisteredFineRoomTests R order step d w (site.amplitude^par.β) atoms J N i mass center mixed eps →
      ∀ u v : X, ForcingJet J w O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField e (seed l).tensorField.val y u v) (cost * (‖u‖ * ‖v‖)) := by
  classical
  intro K S₀ idx c d O e frozen seed B jac C cost narrow fit pos scale tests u v
  let normPair := ‖u‖ * ‖v‖
  have nn : 0 ≤ normPair := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have sc : E₀.RegisteredFineRoomSlotTests R order step d w (site.amplitude^par.β) atoms J N i mass
      (fun a => center a * normPair) (fun a => mixed a * normPair) (fun j => eps j * normPair) u v :=
    fun a => ⟨mul_nonneg (tests a).1 nn,mul_nonneg (tests a).2.1 nn,(tests a).2.2 u v⟩
  have paid := E₀.registered_fine_room_slot R order p scalar step atoms par band prim F grid J N enough w i
    t mass (fun a => center a * normPair) (fun a => mixed a * normPair) (fun j => eps j * normPair)
    narrow fit pos scale u v sc
  have bill : cost * normPair =
      (∑ a, (center a * normPair + C * (mixed a * normPair))) +
      |jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ j, eps j * normPair) := by
    dsimp only [cost]
    simp only [add_mul,Finset.sum_mul,mul_assoc]
  change ForcingJet J w O O _ (cost * normPair)
  rw [bill]
  exact paid

set_option maxHeartbeats 11000000 in
/-- Support follows from the same masked witness, independently of
the sign of the multiplier used in the finite history. -/
theorem ReachedGaussianPartition.registered_room_masked_off
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (j : E₀.registeredSheetIndex R step) :
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let frozen := E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2
      (E₀.registeredNormalizedColumn R d (atoms j.1 j.2) frozen (prim j.1 j.2)).registeredVanish R E₀
        {x | ¬ E₀.registeredFeedbackLive R step d par.β x j} := by
  intro d frozen
  let Q := atoms j.1 j.2
  let G := prim j.1 j.2
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  let jac := ((step:ℝ)/(d:ℝ))^n
  let strength := ((R j.1.val).packet.density loc.1:ℝ) *
    max 0 (E₀.actualStrength R order p scalar j.1 loc.1 d c)
  obtain ⟨T,U,_,_,fields,_⟩ := grid j.1 j.2
  refine E₀.registered_normalized_off R step d par.β j Q frozen G ?_
  let amp := fun a => Real.sqrt jac * Real.sqrt (Q.weight a * strength)
  intro o z hz dead a
  obtain ⟨src,bd,home,held,tight,fr,fi,gr,gi,_⟩ := fields a
  let ob := site.chart o
  have off : ob.symm z ∉ (T a).chart.symm '' (T a).body := by
    intro hit
    apply dead
    refine ⟨held hit,?_⟩
    obtain ⟨y,hy,eq⟩ := hit
    have back : site.chart (owner j.1.val) (ob.symm z) = y := by
      rw [← eq,← home]
      exact (T a).chart.right_inv ((T a).target hy)
    change ∀ k, |(site.chart (owner j.1.val) (ob.symm z)-c) k| ≤ _
    rw [back]
    exact tight y hy
  have gone : ob.symm z ∉ (U a).chart.symm '' (U a).body := by
    rw [show (U a).chart = (T a).chart from congrArg site.chart src,bd]
    exact off
  have atlas := signedObserverAtlas (site:=site) o
  apply le_of_mul_le_mul_left _ (Q.positive a)
  rw [← Q.registered_slot_mass,registeredGaugeSlotLoad,
    registered_slot_off (T a) (Q.positions frozen) a (amp a) fr fi ob atlas z hz off,
    registered_slot_off (U a) (Q.positions G) a (amp a) gr gi ob atlas z hz gone,
    sub_zero,norm_zero,zero_div,mul_zero]

set_option maxHeartbeats 18000000 in
/-- Charge the sum of all angular errors only once. The input is a
per-label continuum estimate and an angular discrepancy at each original
site. An empty product of labels and sites requires neither estimate. -/
theorem ReachedGaussianPartition.registered_fine_grid_source
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (fine : x = blockExponent stage + 2*par.β)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (hw : (w:ℝ) = Real.sqrt (site.amplitude^blockExponent stage))
    {b : Pos} (bumps : E₀.PhysicalBumps R b) (t : E₀.registeredSheetIndex R step → ℝ)
    (base loss target : ℝ) (nb : 0 ≤ base)
    (degree : ℕ) (high : (registered_fine_room_degree par J loss target).choose ≤ degree)
    (B radius : ℝ) (nn : 0 ≤ B) (nr : 0 ≤ radius) :
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let cap := ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose
      let C := (registered_fine_angular_price n J N enough).choose
      let seed := fun j : E₀.registeredSheetIndex R step =>
        E₀.registeredNormalizedColumn R d (atoms j.1 j.2)
          (E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2) (prim j.1 j.2)
      let fee := base + site.amplitude^target
      (step:ℝ) = (d:ℝ) * site.amplitude^par.β → site.amplitude ≤ (cap:ℝ) →
      (∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
        let idx := Fintype.equivFin (E₀.chargedGridIndex R i step)
        let c := fun j : E₀.chargedGridIndex R i step => physicalLatticeSite (step:ℝ) j.2.val
        let strength := fun j : E₀.chargedGridIndex R i step =>
          E₀.actualStrength R order p scalar i j.1 d (c j)
        ∃ (mass : Fin (R i.val).packet.count → X → ℝ)
          (center mixed : Fin (R i.val).packet.count → ℝ) (eps : E₀.chargedGridIndex R i step → ℝ),
          (∀ j, 0 < strength j) ∧ (∀ j, t ⟨i,idx j⟩ * strength j = mass j.1 (c j)) ∧
          E₀.RegisteredFineRoomTests R order step d w (site.amplitude^par.β) atoms J N i mass center mixed eps ∧
          (∑ a, (center a + C * mixed a)) ≤ base ∧
          (∑ j, eps j) ≤ B * site.amplitude^(-loss) * (radius * site.amplitude^par.β)^(degree+1)) →
      ∀ observer : ↥E₀.labels,
        WeightedJetBound J w (E₀.equation R observer).domain
          (fun y => ∑ j, t j • (seed j).chartRead observer y)
          (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
            (materialTensorPullbackPrice J (registeredNodeTransition site J)*(fee*registeredNodeAssemblyPrice n)))) := by
  classical
  intro d cap C seed fee hs entered rooms observer
  have hd : (d:ℝ) = Real.sqrt (site.amplitude^(blockExponent stage + 2*par.β)) := by
    change Real.sqrt (site.amplitude^x) = _
    rw [fine]
  obtain ⟨narrow,fit,angular⟩ :=
    ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose_spec
      site.amplitude site.positive site.small entered w d step hw hd hs
  have one : (w:ℝ) ≤ 1 := by
    rw [hw]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  have fnn : 0 ≤ fee := add_nonneg nb (Real.rpow_pos_of_pos site.positive _).le
  refine E₀.registered_history_grid R step d par.β seed t
    (fun j => E₀.registered_room_masked_off R order p scalar step atoms par band prim F grid j)
    b w bumps one J fee fnn ?_ observer
  intro i u v O
  have np : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases present : Nonempty (E₀.chargedGridIndex R i step)
  · obtain ⟨mass,center,mixed,eps,pos,scale,tests,bulk,err⟩ := rooms i present
    have paid := E₀.registered_fine_room R order p scalar step atoms par band prim F grid J N enough w i
      t mass center mixed eps narrow fit.le (fun a m => pos (a,m)) (fun a m => scale (a,m)) tests u v
    exact paid.increase (mul_le_mul_of_nonneg_right (add_le_add bulk (angular _ err)) np)
  · have empty : IsEmpty (Fin (Fintype.card (E₀.chargedGridIndex R i step))) :=
      ⟨fun l => present ⟨(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩⟩
    letI := empty
    have zero := ForcingJet.const (N:=J) (ell:=w) (U:=O) (Z:=O) (0:ℝ)
    rw [norm_zero] at zero
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using zero.increase (mul_nonneg fnn np)

#print axioms ReachedGaussianPartition.registered_fine_room
#print axioms ReachedGaussianPartition.registered_fine_grid_source


/-- A price supplied separately for each ordered pair of original basis
vectors does not require a bound uniform in arbitrary directions. -/
def registeredRoomAssemblyPrice (n : ℕ) : ℝ := ‖observerNodeAssembler (n:=n)‖

theorem registered_room_basis_matrix {I : Type*} [Fintype I]
    (fields : I → X → ChartForm X) (coeff : I → ℝ)
    (O : Set X) (op : IsOpen O) (J : ℕ) (w : Pos) (fee : ℝ) (nn : 0 ≤ fee)
    (jet : ∀ p q : Fin n, ForcingJet J w O O
      (fun y => ∑ l, coeff l * fields l y (nativeSlotBasis n p) (nativeSlotBasis n q)) fee) :
    ForcingJet J w O O (fun y => ∑ l, coeff l • fields l y)
      (registeredRoomAssemblyPrice n * fee) := by
  classical
  let b := nativeSlotBasis n
  let f := fun (a : Fin n × Fin n) (y : X) => ∑ l, coeff l * fields l y (b a.1) (b a.2)
  have per (a : Fin n × Fin n) : ForcingJet J w O O (f a) fee := jet a.1 a.2
  have regular (a) : ContDiffOn ℝ ∞ (f a) O := (per a).smooth
  have family := weighted_jet_finite_family f op regular Subset.rfl w J fee nn
    (fun a => (per a).budget.2)
  let slot := fun y a => f a y
  have raw : ForcingJet J w O O slot fee :=
    ⟨contDiffOn_pi.mpr regular,(contDiffOn_pi.mpr regular).of_le (by simp),family⟩
  refine ForcingJet.congr op Subset.rfl (ForcingJet.linear op Subset.rfl observerNodeAssembler raw) ?_
  intro y _
  apply signedChartSlots
  intro p q
  change _ = observerNodeSlot (slot y) (b p) (b q)
  rw [observerNodeSlot_read]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  <;> rfl

theorem ReachedGaussianPartition.registered_room_basis_grid (step d : Pos) (β : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (t : E₀.registeredSheetIndex R step → ℝ)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d β x j})
    (w v : Pos) (bumps : E₀.PhysicalBumps R w) (one : (v:ℝ) ≤ 1) (J : ℕ)
    (fee : ℝ) (nn : 0 ≤ fee)
    (paid : ∀ i : ↥E₀.labels, ∀ p q : Fin n,
      let O := (E₀.equation R i).domain
      ForcingJet J v O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField (site.chart (owner i.val)) (seed ⟨i,l⟩).tensorField.val y (nativeSlotBasis n p) (nativeSlotBasis n q))
        fee) (observer : ↥E₀.labels) :
    WeightedJetBound J v (E₀.equation R observer).domain
      (fun x => ∑ j, t j • (seed j).chartRead observer x)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
        (materialTensorPullbackPrice J (registeredNodeTransition site J)*(registeredRoomAssemblyPrice n*fee)))) := by
  let room := fun i : ↥E₀.labels => E₀.registeredAggregateTarget R
    (fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) => seed ⟨i,l⟩) (fun l => t ⟨i,l⟩)
  have gone (i : ↥E₀.labels) : (room i).registeredVanish R E₀ (tsupport (E₀.amplitude R i))ᶜ := by
    intro o z hz hx
    simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
      Fin.sum_univ_one,one_smul]
    apply Finset.sum_eq_zero
    intro l _
    rw [off ⟨i,l⟩ o z hz (fun h => hx h.1),smul_zero]
  have mat (i) : WeightedJetBound J v (E₀.equation R i).domain
      (chartTensorField (site.chart (owner i.val)) (room i).tensorField.val)
      (registeredRoomAssemblyPrice n*fee) := by
    let N := E₀.equation R i
    let field := fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) =>
      chartTensorField (site.chart (owner i.val)) (seed ⟨i,l⟩).tensorField.val
    have h := registered_room_basis_matrix field (fun l => t ⟨i,l⟩) N.domain N.openDomain J v fee nn (paid i)
    have eq : chartTensorField (site.chart (owner i.val)) (room i).tensorField.val =
        fun z => ∑ l, t ⟨i,l⟩ • field l z := by
      funext z
      simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
        Fin.sum_univ_one,one_smul,field]
    rw [eq]
    exact h.budget.2
  simp only [Fintype.sum_sigma]
  exact E₀.registered_history_initial R room gone w v bumps one J _
    (mul_nonneg (show 0 ≤ registeredRoomAssemblyPrice n from norm_nonneg _) nn) mat observer

set_option maxHeartbeats 18000000 in
/-- Charge the sum of all angular errors only once. The input is a
per-label continuum estimate and an angular discrepancy at each original
site. An empty product of labels and sites requires neither estimate. -/
theorem ReachedGaussianPartition.registered_fine_grid_slots
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (fine : x = blockExponent stage + 2*par.β)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (hw : (w:ℝ) = Real.sqrt (site.amplitude^blockExponent stage))
    {b : Pos} (bumps : E₀.PhysicalBumps R b) (t : E₀.registeredSheetIndex R step → ℝ)
    (base loss target : ℝ) (nb : 0 ≤ base)
    (degree : ℕ) (high : (registered_fine_room_degree par J loss target).choose ≤ degree)
    (B radius : ℝ) (nn : 0 ≤ B) (nr : 0 ≤ radius) :
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let cap := ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose
      let C := (registered_fine_angular_price n J N enough).choose
      let seed := fun j : E₀.registeredSheetIndex R step =>
        E₀.registeredNormalizedColumn R d (atoms j.1 j.2)
          (E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2) (prim j.1 j.2)
      let fee := base + site.amplitude^target
      (step:ℝ) = (d:ℝ) * site.amplitude^par.β → site.amplitude ≤ (cap:ℝ) →
      (∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
        let idx := Fintype.equivFin (E₀.chargedGridIndex R i step)
        let c := fun j : E₀.chargedGridIndex R i step => physicalLatticeSite (step:ℝ) j.2.val
        let strength := fun j : E₀.chargedGridIndex R i step =>
          E₀.actualStrength R order p scalar i j.1 d (c j)
        ∃ (mass : Fin (R i.val).packet.count → X → ℝ)
          (center mixed : Fin (R i.val).packet.count → ℝ) (eps : E₀.chargedGridIndex R i step → ℝ),
          (∀ j, 0 < strength j) ∧ (∀ j, t ⟨i,idx j⟩ * strength j = mass j.1 (c j)) ∧
          (∀ p₀ p₁ : Fin n, E₀.RegisteredFineRoomSlotTests R order step d w (site.amplitude^par.β)
            atoms J N i mass center mixed eps (nativeSlotBasis n p₀) (nativeSlotBasis n p₁)) ∧
          (∑ a, (center a + C * mixed a)) ≤ base ∧
          (∑ j, eps j) ≤ B * site.amplitude^(-loss) * (radius * site.amplitude^par.β)^(degree+1)) →
      ∀ observer : ↥E₀.labels,
        WeightedJetBound J w (E₀.equation R observer).domain
          (fun y => ∑ j, t j • (seed j).chartRead observer y)
          (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
            (materialTensorPullbackPrice J (registeredNodeTransition site J)*(registeredRoomAssemblyPrice n*fee)))) := by
  classical
  intro d cap C seed fee hs entered rooms observer
  have hd : (d:ℝ) = Real.sqrt (site.amplitude^(blockExponent stage + 2*par.β)) := by
    change Real.sqrt (site.amplitude^x) = _
    rw [fine]
  obtain ⟨narrow,fit,angular⟩ :=
    ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose_spec
      site.amplitude site.positive site.small entered w d step hw hd hs
  have one : (w:ℝ) ≤ 1 := by
    rw [hw]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  have fnn : 0 ≤ fee := add_nonneg nb (Real.rpow_pos_of_pos site.positive _).le
  refine E₀.registered_room_basis_grid R step d par.β seed t
    (fun j => E₀.registered_room_masked_off R order p scalar step atoms par band prim F grid j)
    b w bumps one J fee fnn ?_ observer
  intro i p₀ p₁ O
  by_cases present : Nonempty (E₀.chargedGridIndex R i step)
  · obtain ⟨mass,center,mixed,eps,pos,scale,tests,bulk,err⟩ := rooms i present
    have paid := E₀.registered_fine_room_slot R order p scalar step atoms par band prim F grid J N enough w i
      t mass center mixed eps narrow fit.le (fun a m => pos (a,m)) (fun a m => scale (a,m))
      (nativeSlotBasis n p₀) (nativeSlotBasis n p₁) (tests p₀ p₁)
    exact paid.increase (add_le_add bulk (angular _ err))
  · have empty : IsEmpty (Fin (Fintype.card (E₀.chargedGridIndex R i step))) :=
      ⟨fun l => present ⟨(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩⟩
    letI := empty
    have zero := ForcingJet.const (N:=J) (ell:=w) (U:=O) (Z:=O) (0:ℝ)
    rw [norm_zero] at zero
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using zero.increase fnn

#print axioms ReachedGaussianPartition.registered_fine_grid_slots

end RegisteredFineRoom

variable (H₁ : ReachedGaussianTarget R E₀)

/-- The price for the signed density on the old, wider integration
domain, obtained from the actual normalized history. -/
theorem ReachedGaussianTarget.registered_signed_density_reprice
    (order m N q : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d w : Pos) (inside : (d:ℝ) ≤ w) («D» : ℝ) :
    let O := (E₀.equation R i).domain
    let K := closedBall (R i.val).center (E₀.width i.val)
    let f := (H₁.registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    WeightedJetBound (N+(q+5)) d O (fun z => (d:ℝ)^m • f z) «D» →
    WeightedJetBound (N+(q+5)) w K f (((w:ℝ)/(d:ℝ))^(N+(q+5)) * («D»/(d:ℝ)^m)) := by
  intro O K f price
  have raw := unscale_material_source (E₀.equation R i).openDomain f
    (((H₁.registeredSignedStage R E₀ order m).densityRead_spec R E₀ order 1 0 i a).1.contDiffOn)
    d m «D» price
  have sub : K ⊆ O := (E₀.buffer i.val).2.trans inter_subset_left
  have small : WeightedJetBound (N+(q+5)) d K f («D»/(d:ℝ)^m) :=
    ⟨raw.1,fun l hl z hz => raw.2 l hl z (sub hz)⟩
  exact weighted_jet_scale_comparison f K d w _ small ((one_le_div d.property).mpr inside)
    (by rw [div_mul_cancel₀ _ d.property.ne'])

#print axioms ReachedGaussianTarget.registered_signed_density_reprice
#print axioms registered_same_band_price_loss
#print axioms registered_narrow_return_depth

end ObserverNodePrices

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
