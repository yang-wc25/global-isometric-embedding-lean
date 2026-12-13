import CriticalEmbedding.Feedback.JoinedSlots
import CriticalEmbedding.Feedback.SelectedStrain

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredPricesRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

section TwoBandPrices

/-- The reserved eta part of the original price can pay both bands. -/
theorem registered_double_entry {η : ℝ} (pos : 0 < η) :
    0 < fixedSourceThreshold 2 η 1 ∧ fixedSourceThreshold 2 η 1 < 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ fixedSourceThreshold 2 η 1 →
    ∀ loss β : ℝ, 1 ≤ loss → 2*h^(-loss*β) ≤ h^(-loss*(β+η)) := by
  have gate := fixedSourceThreshold_spec (by norm_num : (0:ℝ) ≤ 2) pos one_pos
  refine ⟨gate.1,gate.2.1,?_⟩
  intro h hp low loss β one
  have thin := gate.2.2 h 1 hp low one_pos le_rfl 1 le_rfl 2 (by norm_num) le_rfl
  simp only [one_mul,pow_one] at thin
  have spend : h^(loss*η) ≤ h^η :=
    Real.rpow_le_rpow_of_exponent_ge hp (low.trans gate.2.1.le) (le_mul_of_one_le_left pos.le one)
  have two : 2*h^(loss*η) ≤ 1 := by linarith only [thin,spend]
  rw [show -loss*(β+η) = -loss*β - loss*η by ring,Real.rpow_sub hp]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
  calc
    _ = (2*h^(loss*η))*h^(-loss*β) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) two

theorem registered_double_paid {h δ β η x y : ℝ} {rate : ForcingSeedRate}
    (pos : 0 < η) (hp : 0 < h) (low : h ≤ fixedSourceThreshold 2 η 1)
    (loss : 1 ≤ (rate.loss:ℝ))
    (first : rate.Pays h δ β 0 x) (second : rate.Pays h δ β 0 y) :
    rate.Pays h δ (β+η) 0 (x+y) := by
  refine ⟨add_nonneg first.nonneg second.nonneg,(add_le_add first.bound second.bound).trans ?_⟩
  have paid := (registered_double_entry pos).2.2 h hp low rate.loss β loss
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  rw [← mul_add,← two_mul]
  exact mul_le_mul_of_nonneg_left paid rate.coefficient.property

/-- Reuse all four functions of the selected cover. Only the price fields
are changed, and only after checking the reserved small-amplitude entry. -/
theorem registered_cover_at_single_count
    (site : Site) (U : Weight) (P : MixedPrimaryCover site U)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (rate : ForcingSeedRate)
    (one : 1 ≤ (rate.loss:ℝ)) (amount : P.countRate = 2*rate.coefficient)
    (loss : P.loss = rate.loss*⟨par.β,par.beta_pos.le⟩)
    (low : site.amplitude ≤ fixedSourceThreshold 2 par.η 1) :
    ∃ Q : MixedPrimaryCover site U, Q.source = P.source ∧ Q.body = P.body ∧
      Q.primary = P.primary ∧ Q.countRate = rate.coefficient ∧
      (Q.loss:ℝ) = (rate.loss:ℝ)*(par.β+par.η) := by
  let scale : ℝ≥0 := ⟨par.β+par.η,add_nonneg par.beta_pos.le par.eta_pos.le⟩
  refine ⟨⟨P.source,P.body,P.primary,P.closed,P.realBody,P.imagBody,P.label,rate.coefficient,
    rate.loss*scale,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro i z hz
  apply (P.count i z hz).trans
  rw [amount,loss,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_mul]
  change ((2:ℝ≥0):ℝ)*(rate.coefficient:ℝ)*site.amplitude^(-((rate.loss:ℝ)*par.β)) ≤
    (rate.coefficient:ℝ)*site.amplitude^(-((rate.loss:ℝ)*(par.β+par.η)))
  have paid := (registered_double_entry par.eta_pos).2.2 site.amplitude site.positive low rate.loss par.β one
  push_cast
  rw [← neg_mul,← neg_mul]
  exact le_trans (le_of_eq (show 2*(rate.coefficient:ℝ)*site.amplitude^(-(rate.loss:ℝ)*par.β) =
    (rate.coefficient:ℝ)*(2*site.amplitude^(-(rate.loss:ℝ)*par.β)) by ring))
    (mul_le_mul_of_nonneg_left paid rate.coefficient.property)

/-- The number of active keys is computed on the common physical region.
Use the same price for the union of the primary letters. -/
theorem registered_band_occupancy
    (U : Fin 2 → Weight) (B : Set M)
    {h β η : ℝ} (pos : 0 < η) (hp : 0 < h) (low : h ≤ fixedSourceThreshold 2 η 1)
    (rate : ForcingSeedRate) (one : 1 ≤ (rate.loss:ℝ))
    (paid : ∀ t, (((U t).occupiedModes B).card:ℝ) ≤ (rate.coefficient:ℝ)*h^(-(rate.loss:ℝ)*β)) :
    let W := registered_band_weight U
    ∃ K : ℕ, (K:ℝ) ≤ (rate.coefficient:ℝ)*h^(-((rate.loss:ℝ)*(β+η))) ∧
      (W.occupiedModes B).card ≤ K ∧ (W.occupiedLetters B).card ≤ K := by
  intro W
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
  let pool := (Finset.univ : Finset (Fin 2)).sigma (fun t => (U t).occupiedModes B)
  have inside : W.occupiedModes B ⊆ pool.image read.symm := by
    intro a ha
    refine Finset.mem_image.mpr ⟨read a,?_,read.symm_apply_apply a⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩⟩
  have count := (Finset.card_le_card inside).trans Finset.card_image_le
  have ord : W.hasLetterOrder 1 := by
    intro l
    refine ⟨{Sum.inl l.val},integerPrimaryWords_of_letter ?_⟩
    exact (mem_integerPrimaryLetters _ _).mpr (Or.inr ⟨_,Finset.mem_singleton_self _,Or.inl rfl⟩)
  refine ⟨pool.card,?_,count,?_⟩
  · have cap := (registered_double_entry pos).2.2 h hp low rate.loss β one
    rw [← neg_mul]
    calc
      _ = ∑ t : Fin 2, (((U t).occupiedModes B).card:ℝ) := by
        simp only [pool,Finset.card_sigma,Nat.cast_sum]
      _ ≤ ∑ _t : Fin 2, (rate.coefficient:ℝ)*h^(-(rate.loss:ℝ)*β) :=
        Finset.sum_le_sum (fun t _ => paid t)
      _ = (rate.coefficient:ℝ)*(2*h^(-(rate.loss:ℝ)*β)) := by rw [Fin.sum_univ_two]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cap rate.coefficient.property
  · exact (W.occupiedLetters_bound ord B).trans (by simpa only [mul_one] using count)

#print axioms registered_double_paid
#print axioms registered_cover_at_single_count
#print axioms registered_band_occupancy


private theorem registered_join_positions (q:ℕ) (field:GlobalSamplingPrimary (Fin q) n M) :
    (fixedLabelCells q).positions (primaryAtomicLaw (fun _:Fin q=>(1:ℝ))) id field=field:=by
  have one:(fixedLabelCells q).weight (primaryAtomicLaw (fun _:Fin q=>(1:ℝ)))=(fun _=>1):=
    funext fun j=>primaryAtomicLaw_cell_weight (fun _:Fin q=>(1:ℝ)) (fun _=>zero_le_one) j
  cases field with
  | mk re im sre sim =>
    simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,GlobalSamplingPrimary.reweight,
      one,id_eq,Real.sqrt_one,one_smul]

private theorem registered_atomic_weight_diagonal (W : QuarticWeight n M)
    (zero : W.mean = 0)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (W.imagField j))
    (φ : Letter → Model → ℝ) (wave : Letter → ℝ) (e : OpenPartialHomeomorph M Model) (z u v : Model) :
    let T : Weight := ⟨W,sampledPrimaryLabel⟩
    let flat : GlobalSamplingPrimary (Fin W.count) n M := ⟨W.realField,W.imagField,W.realSmooth,smooth⟩
    T.observedGram T φ wave e z u v = ∑ l, flat.chartMean e l z u v := by
  cases W with
  | mk count mean re im regular reSmooth waveAt =>
    change mean = 0 at zero
    subst mean
    intro T flat
    let cells := fixedLabelCells count
    let law := primaryAtomicLaw (fun _ : Fin count => (1:ℝ))
    have same : cells.positions law id flat = flat := registered_join_positions count flat
    have packed : cells.weightField law id flat waveAt = T.weight := by
      unfold MeanSamplingCells.weightField
      rw [same]
      <;> rfl
    have receipt := sampled_registered_zero_coefficient cells law id flat waveAt φ wave e z u v
    dsimp only at receipt
    rw [packed,same] at receipt
    exact receipt

/-- The two actual energy diagonals add exactly. Thus a proposed joint
target must pay their sum, including the second band's contribution. -/
theorem registered_joined_diagonal (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (φ : Letter → Model → ℝ) (wave : Letter → ℝ)
    (e : OpenPartialHomeomorph M Model) (z u v : Model) :
    let W := registered_band_weight U
    W.observedGram W φ wave e z u v = ∑ t, (U t).observedGram (U t) φ wave e z u v := by
  intro W
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
  have mean : W.weight.mean = 0 := by
    change (U 0).weight.mean + (U 1).weight.mean = 0
    rw [zero,zero,add_zero]
  let flat := fun t => (⟨(U t).weight.realField,(U t).weight.imagField,(U t).weight.realSmooth,smooth t⟩ :
    GlobalSamplingPrimary (Fin (U t).weight.count) n M)
  let term := fun p : I => (flat p.1).chartMean e p.2 z u v
  calc
    _ = ∑ l, term (read l) := registered_atomic_weight_diagonal W.weight mean
      (fun a => smooth (read a).1 (read a).2) φ wave e z u v
    _ = ∑ p : I, term p := read.sum_comp term
    _ = _ := by
      unfold I
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro t _
      have key : (⟨(U t).weight,sampledPrimaryLabel⟩ : Weight) = U t := by rw [← named t]
      have receipt := registered_atomic_weight_diagonal (U t).weight (zero t) (smooth t) φ wave e z u v
      dsimp only at receipt
      rw [key] at receipt
      exact receipt.symm

#print axioms registered_joined_diagonal

/-- Uniform reweighting changes the energy of a primary by exactly the
prescribed factor on every chart, with the original labels and wavelengths. -/
theorem registered_rescaled_diagonal (W : Weight)
    (zero : W.weight.mean = 0)
    (smooth : ∀ l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (W.weight.imagField l))
    (named : W.label = sampledPrimaryLabel) (s : ℝ) (hs : 0 ≤ s)
    (φ : Letter → Model → ℝ) (wave : Letter → ℝ)
    (e : OpenPartialHomeomorph M Model) (z u v : Model) :
    let A := W.rescaledModes (fun _ => Real.sqrt s)
    A.observedGram A φ wave e z u v = s * W.observedGram W φ wave e z u v := by
  intro A
  let flat : GlobalSamplingPrimary (Fin W.weight.count) n M :=
    ⟨W.weight.realField,W.weight.imagField,W.weight.realSmooth,smooth⟩
  let mass := fun _ : Fin W.weight.count => s
  have old : W.observedGram W φ wave e z u v = ∑ i, flat.chartMean e i z u v := by
    have eq := registered_atomic_weight_diagonal W.weight zero smooth φ wave e z u v
    dsimp only at eq
    have tag : (⟨W.weight,sampledPrimaryLabel⟩ : Weight) = W := by rw [← named]
    rw [tag] at eq
    exact eq
  have newTag : (⟨A.weight,sampledPrimaryLabel⟩ : Weight) = A := by
    have tag : A.label = sampledPrimaryLabel := named
    rw [← tag]
  have priced := registered_atomic_weight_diagonal A.weight rfl
    (flat.reweight mass).imagSmooth φ wave e z u v
  dsimp only at priced
  rw [newTag] at priced
  calc
    _ = ∑ i, (flat.reweight mass).chartMean e i z u v := priced
    _ = _ := by
      rw [old, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun T : ChartForm Model => T u v)
        (flat.chartMean_reweight mass (fun _ => hs) e i z)

/-- Both bands see the entire demand. Half of each energy therefore
retains exactly one demand, with no restriction on the later weights. -/
theorem registered_half_band_mean (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (installed : Site) (V Z : Weight) (b : L) (u v z : Model) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let read := fun T : Weight =>
      (mixedChartLift installed T V Z (0:Fin 2).castSucc).formalMean b (installed.chart b) u v z
    read A = (1/2:ℝ) * ∑ t, read (U t) := by
  intro A read
  let W := registered_band_weight U
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let atSlot : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
  have sumZero : W.weight.mean = 0 := by
    change (U 0).weight.mean + (U 1).weight.mean = 0
    rw [zero,zero,add_zero]
  let gram := fun T : Weight => T.observedGram T (installed.phase b)
    (installed.wavelength b) (installed.chart b) z u v
  have scaled : gram A = (1/2:ℝ) * gram W :=
    registered_rescaled_diagonal W sumZero (fun i => smooth (atSlot i).1 (atSlot i).2)
      rfl _ (by norm_num) _ _ _ _ _ _
  have joined : gram W = ∑ t, gram (U t) :=
    registered_joined_diagonal U zero smooth named _ _ _ _ _ _
  let demand := quarticPacketComponent (installed.chart b) u v installed.demand.val z
  have extract (T : Weight) : read T = demand - gram T := rfl
  rw [Fin.sum_univ_two, extract, extract, extract, scaled, joined, Fin.sum_univ_two]
  ring

#print axioms registered_rescaled_diagonal
#print axioms registered_half_band_mean

set_option maxHeartbeats 4100000 in
/-- The minimal position charge scales exactly. The reverse inequality
uses the same native chart on the rescaled field. -/
private theorem registered_rescaled_position_price
    (site : Site) (U : Weight) (b : Fin U.weight.count → ℝ)
    (m : ℕ) (o : L) (z : X) (hz : z ∈ site.obs o)
    (j : Fin U.weight.count) (pos : 0 < b j) :
    registeredPrimaryPositionPrice site (U.rescaledModes b) m o z j =
      b j * registeredPrimaryPositionPrice site U m o z j := by
  let W := U.rescaledModes b
  have atlas : site.chart o ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have inside : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have scale : W.weight.realField j = b j • U.weight.realField j := rfl
  apply le_antisymm
  · apply (registered_primary_position_price_le site W m o z j _).mpr
    rw [scale]
    exact nativePacketBound_nonnegative_smul (U.weight.realSmooth j) atlas inside pos.le
      ((registered_primary_position_price_le site U m o z j _).mp le_rfl)
  have back := nativePacketBound_nonnegative_smul (W.weight.realSmooth j) atlas inside
    (inv_nonneg.mpr pos.le) ((registered_primary_position_price_le site W m o z j _).mp le_rfl)
  rw [scale,inv_smul_smul₀ pos.ne'] at back
  have bound := mul_le_mul_of_nonneg_left
    ((registered_primary_position_price_le site U m o z j _).mpr back) pos.le
  rw [← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at bound
  exact bound

/-- The joined alphabet is indexed by the disjoint union even if one or
both bands have no modes. Rescaling preserves the assigned names. -/
theorem registered_joined_position_layout (U : Fin 2 → Weight) :
    let W₀ := registered_band_weight U
    let W := W₀.rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    W.weight.count = (U 0).weight.count + (U 1).weight.count ∧
    W.label = W₀.label ∧ W.weight.wavelength = W₀.weight.wavelength ∧
    ∀ j, W.label j = Finsupp.single (Sum.inl j.val) 1 := by
  intro W₀ W
  refine ⟨?_,rfl,rfl,fun _ => rfl⟩
  change Fintype.card (Σ t : Fin 2, Fin (U t).weight.count) = _
  simp only [Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_two]

set_option maxHeartbeats 6500000 in
/-- Evaluate the actual installed movement table after the two-band
enumeration. The square root factor is applied once per position. -/
theorem registered_joined_position_eq
    (site : Site) (U : Fin 2 → Weight)
    (phase : (ℕ⊕ℕ) → M → ℝ) (waves : (ℕ⊕ℕ) → ℝ)
    (m : ℕ) (o : L) (z : X) (hz : z ∈ site.obs o) :
    let W₀ := registered_band_weight U
    let W := W₀.rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let installed := site.withMaterialPhases phase waves
    (∑ j, registeredPrimaryPositionPrice installed W m o z j) =
      Real.sqrt (1/2:ℝ) * ∑ t, ∑ a, registeredPrimaryPositionPrice site (U t) m o z a := by
  intro W₀ W installed
  let I := Σ t : Fin 2, Fin (U t).weight.count
  let decode : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
  let fee := fun q : I => registeredPrimaryPositionPrice site (U q.1) m o z q.2
  have pos : 0 < Real.sqrt (1/2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  calc
    _ = ∑ j : Fin W.weight.count, Real.sqrt (1/2:ℝ) * fee (decode j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact registered_rescaled_position_price site W₀ (fun _ => Real.sqrt (1/2:ℝ))
        m o z hz j pos
    _ = Real.sqrt (1/2:ℝ) * ∑ q : I, fee q := by rw [← Finset.mul_sum,decode.sum_comp fee]
    _ = _ := by
      dsimp only [I,fee]
      rw [Fintype.sum_sigma]

/-- Direct form for the unnormalized costs in the first conclusion of
`RegisteredFailedStage.registered_grid_strain`. -/
theorem registered_joined_position_sum_le
    (site : Site) (U : Fin 2 → Weight)
    (phase : (ℕ⊕ℕ) → M → ℝ) (waves : (ℕ⊕ℕ) → ℝ)
    (m : ℕ) (cap : Fin 2 → ℝ)
    (paid : ∀ t o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site (U t) m o z a) ≤ cap t) :
    let W := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let installed := site.withMaterialPhases phase waves
    ∀ o z, z ∈ installed.obs o →
      (∑ j, registeredPrimaryPositionPrice installed W m o z j) ≤
        Real.sqrt (1/2:ℝ) * ∑ t, cap t := by
  intro W installed o z hz
  exact (registered_joined_position_eq site U phase waves m o z hz).trans_le
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => paid t o z hz)) (Real.sqrt_nonneg _))

/-- The normalized movement input for the actual installed aggregate,
with the coefficient of each band kept separate. -/
theorem registered_joined_position_le
    (site : Site) (U : Fin 2 → Weight)
    (phase : (ℕ⊕ℕ) → M → ℝ) (waves : (ℕ⊕ℕ) → ℝ)
    (m : ℕ) (K : Fin 2 → ℝ)
    (paid : ∀ t o z, z ∈ site.obs o →
      (∑ a, registeredPrimaryPositionPrice site (U t) m o z a) ≤
        K t * site.amplitude^(-1/40:ℝ)) :
    let W := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let installed := site.withMaterialPhases phase waves
    ∀ o z, z ∈ installed.obs o →
      (∑ j, registeredPrimaryPositionPrice installed W m o z j) ≤
        (Real.sqrt (1/2:ℝ) * ∑ t, K t) * installed.amplitude^(-1/40:ℝ) := by
  intro W installed o z hz
  refine (registered_joined_position_sum_le site U phase waves m
    (fun t => K t * site.amplitude^(-1/40:ℝ)) paid o z hz).trans_eq ?_
  change Real.sqrt (1/2:ℝ) * (∑ t, K t * site.amplitude^(-1/40:ℝ)) =
    (Real.sqrt (1/2:ℝ) * ∑ t, K t) * site.amplitude^(-1/40:ℝ)
  rw [← Finset.sum_mul,mul_assoc]

#print axioms registered_joined_position_layout
#print axioms registered_joined_position_eq
#print axioms registered_joined_position_sum_le
#print axioms registered_joined_position_le

/-- The joined modes are scaled uniformly. Their unscaled mean is zero
at the installed pair, so no mean term is lost by rescaling. -/
theorem registered_half_band_field (U : Fin 2 → Weight)
    (zero : (registered_band_weight U).weight.mean = 0) :
    let W₀ := registered_band_weight U
    let mult := fun _ : Fin W₀.weight.count => Real.sqrt (1/2:ℝ)
    let W := W₀.rescaledModes mult
    W.weight.field = Real.sqrt (1/2:ℝ) • ((U 0).weight.field + (U 1).weight.field) := by
  intro W₀ mult W
  have combined : W₀.weight.field = (U 0).weight.field + (U 1).weight.field :=
    registered_band_weight_field U
  have empty : W₀.weight.mean = 0 := zero
  rw [← combined]
  change (0 : M → CriticalEmbedding.E (criticalDim n)) + (∑ a, Real.sqrt (1/2:ℝ) • W₀.weight.realField a) =
    Real.sqrt (1/2:ℝ) • (W₀.weight.mean + ∑ a, W₀.weight.realField a)
  simp only [empty,zero_add,Finset.smul_sum]

set_option maxHeartbeats 8500000 in
/-- In any chart the actual linear strain scales by the square root of
the common energy share. The two summands use the same reference. -/
theorem registered_half_band_strain (s : Site) (U : Fin 2 → Weight)
    (zero : (registered_band_weight U).weight.mean = 0)
    (e : OpenPartialHomeomorph M X) (u v y : X) :
    let W₀ := registered_band_weight U
    let mult := fun _ : Fin W₀.weight.count => Real.sqrt (1/2:ℝ)
    let W := W₀.rescaledModes mult
    chartTensorField e (linearStrain (I:=IM) s.σ s.reference W.weight.field) y u v =
      Real.sqrt (1/2:ℝ) *
        (chartTensorField e (linearStrain (I:=IM) s.σ s.reference (U 0).weight.field) y u v +
         chartTensorField e (linearStrain (I:=IM) s.σ s.reference (U 1).weight.field) y u v) := by
  intro W₀ mult W
  let P : Fin 2 → QuarticMeanField n M := fun t =>
    ⟨(U t).weight.field,(U t).weight.meanSmooth.add
      (contMDiff_finsetSum' (t:=Finset.univ) (f:=(U t).weight.realField)
        (fun a _ => (U t).weight.realSmooth a))⟩
  have total := finite_normal_mean_strain Finset.univ P s.reference s.σ
  have smooth := total.1
  have pieces := total.2 (e.symm y) (inverseChartTangent e y u) (inverseChartTangent e y v)
  simp only [Fin.sum_univ_two] at smooth pieces
  have field : W.weight.field = Real.sqrt (1/2:ℝ) • ((U 0).weight.field + (U 1).weight.field) :=
    registered_half_band_field U zero
  rw [field]
  exact (CriticalEmbedding.Endpoint.primary_strain_smul s.reference
    ((U 0).weight.field + (U 1).weight.field) smooth s.σ (Real.sqrt (1/2:ℝ)) e u v y).trans
    (congrArg (fun a : ℝ => Real.sqrt (1/2:ℝ)*a) pieces)

set_option maxHeartbeats 8500000 in
/-- Combine both original field estimates on the given sampling set.
The price keeps the common tangent factors outside the sum. -/
theorem registered_half_band_strain_jet (s : Site) (U : Fin 2 → Weight)
    (zero : (registered_band_weight U).weight.mean = 0)
    (e : OpenPartialHomeomorph M X) (k : ℕ) (δ : Pos) (Z : Set X) (inside : Z ⊆ e.target)
    (u v : X) (cost : Fin 2 → ℝ)
    (paid : ∀ t, ForcingJet k δ e.target Z
      (fun y => chartTensorField e (linearStrain (I:=IM) s.σ s.reference (U t).weight.field) y u v)
      (cost t*(‖u‖*‖v‖))) :
    let W₀ := registered_band_weight U
    let mult := fun _ : Fin W₀.weight.count => Real.sqrt (1/2:ℝ)
    let W := W₀.rescaledModes mult
    ForcingJet k δ e.target Z
      (fun y => chartTensorField e (linearStrain (I:=IM) s.σ s.reference W.weight.field) y u v)
      ((Real.sqrt (1/2:ℝ)*(cost 0+cost 1))*(‖u‖*‖v‖)) := by
  intro W₀ mult W
  have both := ForcingJet.add e.open_target inside (paid 0) (paid 1)
  have scaled := ForcingJet.scale e.open_target inside (Real.sqrt (1/2:ℝ)) both
  rw [abs_of_nonneg (Real.sqrt_nonneg _),← add_mul,← mul_assoc] at scaled
  apply ForcingJet.congr e.open_target inside scaled
  intro y _
  exact registered_half_band_strain s U zero e u v y

set_option maxHeartbeats 8500000 in
/-- At the installed phases and wavelengths the original two observations
use the same physical chart and width. -/
theorem registered_half_band_strain_observed (s : Site) (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (waves : (ℕ ⊕ ℕ) → ℝ) (U : Fin 2 → Weight)
    (zero : (registered_band_weight U).weight.mean = 0) (k : ℕ) (cost : Fin 2 → ℝ)
    (paid : ∀ t o y, y ∈ s.obs o → ∀ u v : X,
      ForcingJet k ⟨s.δ,Real.rpow_pos_of_pos s.positive _⟩ (s.chart o).target {y}
        (fun z => chartTensorField (s.chart o)
          (linearStrain (I:=IM) s.σ s.reference (U t).weight.field) z u v)
        (cost t*(‖u‖*‖v‖))) :
    let W₀ := registered_band_weight U
    let mult := fun _ : Fin W₀.weight.count => Real.sqrt (1/2:ℝ)
    let W := W₀.rescaledModes mult
    let installed := s.withMaterialPhases phase waves
    ∀ o y, y ∈ installed.obs o → ∀ u v : X,
      ForcingJet k ⟨installed.δ,Real.rpow_pos_of_pos installed.positive _⟩ (installed.chart o).target {y}
        (fun z => chartTensorField (installed.chart o)
          (linearStrain (I:=IM) installed.σ installed.reference W.weight.field) z u v)
        ((Real.sqrt (1/2:ℝ)*(cost 0+cost 1))*(‖u‖*‖v‖)) := by
  intro W₀ mult W installed o y hy u v
  have hit : y ∈ (s.chart o).target :=
    nativeOuterCutoff_support_in_chart (s.atlas.supportCutoff o) (s.center o) s.scale hy
  exact registered_half_band_strain_jet s U zero (s.chart o) k
    ⟨s.δ,Real.rpow_pos_of_pos s.positive _⟩ {y} (Set.singleton_subset_iff.mpr hit)
    u v cost (fun t => paid t o y hy u v)

#print axioms registered_half_band_field
#print axioms registered_half_band_strain
#print axioms registered_half_band_strain_jet
#print axioms registered_half_band_strain_observed

set_option maxHeartbeats 22000000 in
/-- On the installed equal-energy pair the comparison test is on the
signed sum, so cancellation between bands is allowed. The native
movement prices add across both lists. -/
theorem registered_joined_primary_iff (site : Site) (U : Fin 2 → Weight)
    (zero : (registered_band_weight U).weight.mean = 0)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ) (m : ℕ) (K fee : ℝ) :
    let c := Real.sqrt (1/2:ℝ)
    let W := (registered_band_weight U).rescaledModes (fun _ => c)
    let installed := site.withMaterialPhases phase wave
    let strain := fun (t : Fin 2) (o : L) (u v z : X) => chartTensorField (site.chart o)
      (linearStrain (I:=IM) site.σ site.reference (U t).weight.field) z u v
    (∃ primary : PrimaryFeedbackComponents installed m K fee, primary.selected = W) ↔
      (∀ o z, z ∈ site.obs o →
        c*(∑ t, ∑ a, registeredPrimaryPositionPrice site (U t) m o z a) ≤
          K*site.amplitude^(-1/40:ℝ)) ∧
      (∀ o z, z ∈ site.obs o → ∀ u v : X,
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {z}
          (fun y => c*(strain 0 o u v y + strain 1 o u v y))
          (fee*site.amplitude^(13/8:ℝ)*(‖u‖*‖v‖))) := by
  intro c W installed strain
  have eq (o : L) (u v : X) :
      (fun y => chartTensorField (installed.chart o)
        (linearStrain (I:=IM) installed.σ installed.reference W.weight.field) y u v) =
      (fun y => c*(strain 0 o u v y + strain 1 o u v y)) :=
    funext (fun y => registered_half_band_strain site U zero (site.chart o) u v y)
  rw [registered_primary_selected_iff installed W rfl m K fee]
  apply and_congr
  · constructor
    · intro move o z hz
      exact (registered_joined_position_eq site U phase wave m o z hz).symm.le.trans (move o z hz)
    · intro move o z hz
      exact (registered_joined_position_eq site U phase wave m o z hz).le.trans (move o z hz)
  · constructor
    · intro bound o z hz u v
      have jet := bound o z hz u v
      rw [eq o u v] at jet
      exact jet
    · intro bound o z hz u v
      rw [eq o u v]
      exact bound o z hz u v

#print axioms registered_joined_primary_iff

set_option maxHeartbeats 28000000 in
/-- Assemble the two purchased primary witnesses. Reindexing the
register allows the final phase and wavelength table to be installed
after both purchases. The selected weight is the one in the mean law. -/
theorem registered_joined_primary_components (site : Site) (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0) (m : ℕ) (K fee : Fin 2 → ℝ)
    (oldPhase : Fin 2 → Letter → M → ℝ) (oldWave : Fin 2 → Letter → ℝ)
    (paid : ∀ t, ∃ P : PrimaryFeedbackComponents
      (site.withMaterialPhases (oldPhase t) (oldWave t)) m (K t) (fee t), P.selected = U t)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ) :
    let c := Real.sqrt (1/2:ℝ)
    let W := (registered_band_weight U).rescaledModes (fun _ => c)
    let installed := site.withMaterialPhases phase wave
    ∃ P : PrimaryFeedbackComponents installed m (c*(∑ t, K t)) (c*(fee 0+fee 1)),
      P.selected = W ∧ ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase := by
  intro c W installed
  have plain : (registered_band_weight U).weight.mean = 0 := by
    change (U 0).weight.mean+(U 1).weight.mean = 0
    rw [zero,zero,add_zero]
  have reads (t : Fin 2) := (registered_primary_selected_iff
    (site.withMaterialPhases (oldPhase t) (oldWave t)) (U t) (zero t) m (K t) (fee t)).mp (paid t)
  let cost := fun t => fee t*site.amplitude^(13/8:ℝ)
  have jet := registered_half_band_strain_observed site phase wave U plain m cost
    (fun t o y hy => (reads t).2 o y hy)
  refine registered_primary_with_carrier_of_aggregate_strain installed W rfl m
    (c*(∑ t, K t)) (c*(fee 0+fee 1))
    (fun _ => c*(cost 0+cost 1)) ?_ ?_ ?_
  · intro k hk o y hy u v
    have row := jet o y hy u v
    exact ⟨row.smooth,row.smooth.of_le (by simp),row.budget.2.1,
      fun j hj => row.budget.2.2 j (hj.trans hk)⟩
  · exact registered_joined_position_le site U phase wave m K (fun t => (reads t).1)
  · intro k _
    change c*(fee 0*site.amplitude^(13/8:ℝ)+fee 1*site.amplitude^(13/8:ℝ)) ≤
      c*(fee 0+fee 1)*site.amplitude^(13/8:ℝ)
    exact le_of_eq (by ring)

#print axioms registered_joined_primary_components

/-- Supply the first grid mean on exactly the two selected lists. The
receiver may choose its later fields after the equal-energy normalization. -/
theorem registered_first_mean_of_two_bands [DecidableEq L]
    {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : S ≃ₗ[ℝ] SymmetricSquare Model} {β : Module.Basis J ℝ (StrongDual ℝ Model)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (paid : ∀ t, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      (U t) (U t) (U t) (0:Fin 2).castSucc)) (V Z : Weight) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      A V Z (0:Fin 2).castSucc) := by
  intro A
  obtain ⟨first⟩ := paid 0
  obtain ⟨second⟩ := paid 1
  refine ⟨MaterialGridMeanData.average (U:=A) (V:=V) (Z:=Z) first second ?_⟩
  intro T a u v y
  have eq := registered_half_band_mean U zero smooth named T V Z a u v y
  dsimp only at eq
  rw [Fin.sum_univ_two] at eq
  exact eq

#print axioms registered_first_mean_of_two_bands

/-- On the live support two purchases with the same phase geometry
agree in every chart. Away from it both physical velocities vanish. -/
theorem registered_velocity_slot
    {site : Site} {W U : Weight} {new old : Site}
    (P : MixedPrimaryCover new W) (Q : MixedPrimaryCover old U)
    {src : Fin W.weight.count → FixedGaussianMaterial site}
    {prior : Fin U.weight.count → FixedGaussianMaterial site}
    {geom : Fin W.weight.count → L × Model × StrongDual ℝ Model}
    {geom₀ : Fin U.weight.count → L × Model × StrongDual ℝ Model}
    (layout : ChargedPhaseLayout P src geom) (older : ChargedPhaseLayout Q prior geom₀)
    (other : Letter → M → ℝ) (wave wave₀ : Letter → ℝ)
    (l : Fin W.weight.count) (k : Fin U.weight.count)
    (label : W.label l = Finsupp.single (Sum.inl l.val) 1)
    (label₀ : U.label k = Finsupp.single (Sum.inl k.val) 1)
    (re : W.weight.realField l = U.weight.realField k)
    (im : W.weight.imagField l = U.weight.imagField k)
    (point : geom l = geom₀ k) (freq : wave (Sum.inl l.val) = wave₀ (Sum.inl k.val))
    (o : L) (y : Model) (hy : y ∈ (site.chart o).target)
    (sameChart : new.chart = site.chart) (sameOld : old.chart = site.chart) :
    let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let B := site.withMaterialPhases (chargedPhaseRegister prior other) wave₀
    let tab := WeightCarrierTable.integer W.weight W.label (A.phase o) (A.wavelength o)
    let base := WeightCarrierTable.integer U.weight U.label (B.phase o) (B.wavelength o)
    fullIntegerVelocityOperators tab (site.chart o) y (some l) =
      fullIntegerVelocityOperators base (site.chart o) y (some k) := by
  intro A B tab base
  let e := site.chart o
  by_cases live : e.symm y ∈ tsupport (W.weight.realField l) ∪ tsupport (W.weight.imagField l)
  case neg =>
    have off : e.symm y ∉ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) := by
      rwa [← re,← im]
    exact (fullIntegerVelocityOperators_zero_off_positions tab e y l (fun h => live (Or.inl h))
      (fun h => live (Or.inr h))).trans
      (fullIntegerVelocityOperators_zero_off_positions base e y k (fun h => off (Or.inl h))
        (fun h => off (Or.inr h))).symm
  have live₀ : e.symm y ∈ tsupport (U.weight.realField k) ∪ tsupport (U.weight.imagField k) := by
    rwa [← re,← im]
  have hp : e.symm y ∈ (site.chart (P.source l)).symm '' P.body l := by
    rw [← sameChart]
    exact live.elim (P.realBody l) (P.imagBody l)
  have hq : e.symm y ∈ (site.chart (Q.source k)).symm '' Q.body k := by
    rw [← sameOld]
    exact live₀.elim (Q.realBody k) (Q.imagBody k)
  have choice : P.source l = Q.source k :=
    (layout l).1.trans ((congrArg Prod.fst point).trans (older k).1.symm)
  have phase : A.phase o (Sum.inl l.val) y = B.phase o (Sum.inl k.val) y := by
    have left := (layout.observer_germ other l e hy hp).eq_of_nhds
    have right := (older.observer_germ other k e hy hq).eq_of_nhds
    rw [choice,point] at left
    exact left.trans right.symm
  have carrier : tab.phase l y = base.phase k y := by
    change materialIntegerPhase (W.label l) (A.phase o) wave y =
      materialIntegerPhase (U.label k) (B.phase o) wave₀ y
    rw [label,label₀]
    have support (j : ℕ) : (Finsupp.single (Sum.inl j : Letter) (1:ℤ)).support = {Sum.inl j} := by simp
    simp only [materialIntegerPhase,Finsupp.prod,support,Finset.prod_singleton,phase,freq,Finsupp.single_eq_same]
  simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,carrier,re,im]

/-- The actual singleton tables use one common open domain. Their fees
add once, without a second charge for the zero mean. -/
theorem registered_joined_full_velocity
    (site : Site) (U : Fin 2 → Weight)
    (other : Letter → M → ℝ) (wv : Fin 2 → Letter → ℝ)
    (prior : ∀ t, Fin (U t).weight.count → FixedGaussianMaterial site)
    (geom : ∀ t, Fin (U t).weight.count → L × Model × StrongDual ℝ Model)
    (Q : ∀ t, MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)) (U t))
    (older : ∀ t, ChargedPhaseLayout (Q t) (prior t) (geom t))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (zero : ∀ t, (U t).weight.mean = 0)
    (o : L) (z : Model) (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (β η : ℝ)
    (pos : 0 < η) (low : site.amplitude ≤ fixedSourceThreshold 2 η 1) (one : 1 ≤ (rate.loss:ℝ))
    (observed : ∀ t, (site.withMaterialPhases (chargedPhaseRegister (prior t) other) (wv t)).observedVelocityWindow
      (U t) o N ell rate β 0 z) :
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let picked := fun a => geom (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave : Letter → ℝ),
      let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P : MixedPrimaryCover A W, ChargedPhaseLayout P src picked →
        (∀ a, wave (Sum.inl a.val) = wv (read a).1 (Sum.inl (read a).2.val)) →
        A.observedVelocityWindow W o N ell rate (β+η) 0 z := by
  intro W I read picked src wave A P layout waves
  choose O fee op member target table paid using observed
  let e := site.chart o
  let tab := WeightCarrierTable.integer W.weight W.label (A.phase o) (A.wavelength o)
  let region := ⋂ t, O t
  have opened : IsOpen region := isOpen_iInter_of_finite op
  have here : z ∈ region := Set.mem_iInter.mpr member
  have inside : ({z} : Set Model) ⊆ region := Set.singleton_subset_iff.mpr here
  have sub (t : Fin 2) : region ⊆ O t := Set.iInter_subset _ t
  have chart : region ⊆ e.target := (sub 0).trans (target 0)
  have mean : W.weight.mean = 0 := by
    change (U 0).weight.mean + (U 1).weight.mean = 0
    rw [zero,zero,add_zero]
  let cost := fun a => fee (read a).1 (some (read a).2)
  refine ⟨region,Option.elim' 0 cost,opened,here,chart,?_,?_⟩
  · apply fullVelocityJetTable_of_zero_mean_modes tab e
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) N ell region {z}
      opened inside chart mean cost
    intro a
    let t := (read a).1
    let k := (read a).2
    have modes := table t (some k)
    have eq (y : Model) (hy : y ∈ region) :=
      registered_velocity_slot P (Q t) layout (older t) other wave (wv t) a k rfl
        (by rw [named] <;> rfl) rfl rfl rfl (waves a) o y (chart hy) rfl rfl
    exact ⟨ForcingJet.congr opened inside (modes.1.restrict_domain (sub t))
        (fun y hy => congrArg Prod.fst (eq y hy)),
      ForcingJet.congr opened inside (modes.2.restrict_domain (sub t))
        (fun y hy => congrArg Prod.snd (eq y hy))⟩
  · let raw := fun p : I => fee p.1 (some p.2)
    have costSum : (∑ a, Option.elim' (0:ℝ) cost a) = ∑ t, ∑ k, fee t (some k) := by
      rw [Fintype.sum_option]
      change 0 + (∑ a, raw (read a)) = _
      rw [zero_add,read.sum_comp raw]
      dsimp only [I,raw]
      rw [Fintype.sum_sigma]
    have each (t : Fin 2) : rate.Pays site.amplitude site.δ β 0 (∑ k, fee t (some k)) := by
      refine (paid t).down (Finset.sum_nonneg (fun k _ => (table t (some k)).1.budget.2.1)) ?_
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (table t none).1.budget.2.1
    rw [costSum,Fin.sum_univ_two]
    exact registered_double_paid pos site.positive low one (each 0) (each 1)

#print axioms registered_joined_full_velocity
/-- For a fixed physical primary, a fresh receipt may use different
extensions of the phases. On the support the two charts and phase germs
agree, and outside it the corresponding velocities are zero. -/
theorem registered_same_primary_velocity
    (site : Site) (U : Weight) (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (src prior : Fin U.weight.count → FixedGaussianMaterial site)
    (geom : Fin U.weight.count → L × Model × StrongDual ℝ Model)
    (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other) wave) U)
    (Q : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister prior other) wave) U)
    (current : ChargedPhaseLayout P src geom) (previous : ChargedPhaseLayout Q prior geom)
    (named : U.label = sampledPrimaryLabel) (zero : U.weight.mean = 0)
    {o : L} {z : Model} {N : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ}
    (observed : (site.withMaterialPhases (chargedPhaseRegister prior other) wave).observedVelocityWindow
      U o N ell rate τ 0 z) :
    (site.withMaterialPhases (chargedPhaseRegister src other) wave).observedVelocityWindow
      U o N ell rate τ 0 z := by
  obtain ⟨O,fee,opened,here,chart,table,paid⟩ := observed
  let A := site.withMaterialPhases (chargedPhaseRegister src other) wave
  let e := site.chart o
  let tab := WeightCarrierTable.integer U.weight U.label (A.phase o) (A.wavelength o)
  let cost := fun a => fee (some a)
  have inside : ({z} : Set Model) ⊆ O := Set.singleton_subset_iff.mpr here
  refine ⟨O,Option.elim' 0 cost,opened,here,chart,?_,?_⟩
  · apply fullVelocityJetTable_of_zero_mean_modes tab e
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
      N ell O {z} opened inside chart zero cost
    intro a
    have label : U.label a = Finsupp.single (Sum.inl a.val) 1 := by rw [named] <;> rfl
    have eq (y : Model) (hy : y ∈ O) :=
      registered_velocity_slot P Q current previous other wave wave a a label label
        rfl rfl rfl rfl o y (chart hy) rfl rfl
    have modes := table (some a)
    exact ⟨ForcingJet.congr opened inside modes.1 (fun y hy => congrArg Prod.fst (eq y hy)),
      ForcingJet.congr opened inside modes.2 (fun y hy => congrArg Prod.snd (eq y hy))⟩
  · have total : (∑ a, Option.elim' (0:ℝ) cost a) = ∑ a, fee (some a) := by
      rw [Fintype.sum_option]
      exact zero_add _
    rw [total]
    refine paid.down (Finset.sum_nonneg (fun a _ => (table (some a)).1.budget.2.1)) ?_
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (table none).1.budget.2.1

#print axioms registered_same_primary_velocity

/-- Only the change of observation width costs powers of the amplitude.
Keeping the original width still uses the tariff at the full jet order. -/
def registeredPrimaryWidthRate (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (N transit : ℕ) : ForcingSeedRate :=
  count.times ⟨chart*(sample*shape*(1+(2:ℝ≥0)^N*freq)),transit⟩

theorem registered_primary_width_native (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (N : ℕ) :
    registeredPrimaryWidthRate count sample shape freq chart N N =
      sampledPrimarySeedRate count sample shape freq chart N := rfl

theorem registered_primary_width_loss (count : ForcingSeedRate) (sample shape freq chart : ℝ≥0)
    (N : ℕ) :
    (registeredPrimaryWidthRate count sample shape freq chart N 0).loss = count.loss := by
  change count.loss + ((0:ℕ):ℝ≥0) = count.loss
  rw [Nat.cast_zero,add_zero]

#print axioms registered_primary_width_native
#print axioms registered_primary_width_loss

/-- Read a primary at the exponent used by the owner estimate. At index
zero the increased exponent preserves the same coefficient and loss. -/
theorem registered_primary_velocity_raise
    (site : Site) (U : Weight) {o : L} {z : Model} {N : ℕ} {ell : Pos}
    {rate : ForcingSeedRate} {β η : ℝ} (extra : 0 ≤ η)
    (observed : site.observedVelocityWindow U o N ell rate β 0 z) :
    site.observedVelocityWindow U o N ell rate (β+η) 0 z := by
  obtain ⟨O,fee,op,here,inside,table,paid⟩ := observed
  refine ⟨O,fee,op,here,inside,table,paid.nonneg,paid.bound.trans ?_⟩
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ rate.coefficient.property
  apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
  rw [neg_mul,neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right extra) rate.loss.property)

#print axioms registered_primary_velocity_raise

/-- The primary count has loss at least two. One copy of eta absorbs
the whole extra transit and a second remains available to sum both bands. -/
theorem registered_primary_transit_loss {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 0 < n) (reserve : ℕ) (funded : (reserve:ℝ)*par.β < par.η)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (N transit : ℕ) :
    let count := primaryGridCountRate n tags 2 2
    let high := registeredPrimaryWidthRate count sample shape freq chart N (transit+reserve)
    let low := registeredPrimaryWidthRate count sample shape freq chart N transit
    (high.loss:ℝ)*par.β + par.η ≤ (low.loss:ℝ)*(par.β+par.η) := by
  intro count high low
  have two : 2 ≤ (low.loss:ℝ) := by
    change 2 ≤ (((n:ℝ≥0)*2 + transit : ℝ≥0):ℝ)
    push_cast
    have np : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    linarith only [np,Nat.cast_nonneg transit (α:=ℝ)]
  have lossEq : (high.loss:ℝ) = (low.loss:ℝ)+(reserve:ℝ) := by
    change ((count.loss+((transit+reserve:ℕ):ℝ≥0):ℝ≥0):ℝ) =
      ((count.loss+(transit:ℝ≥0):ℝ≥0):ℝ) + (reserve:ℝ)
    simp only [Nat.cast_add,NNReal.coe_add,NNReal.coe_natCast,add_assoc]
  rw [lossEq]
  linarith only [funded,mul_le_mul_of_nonneg_right two par.eta_pos.le]

#print axioms registered_primary_transit_loss

/-- Transfer a raw physical observation across either band at the
original count exponent. The coefficient still quotes the full order. -/
theorem registered_primary_velocity_reserved
    (site : Site) (U : Weight) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (hn : 0 < n) (reserve : ℕ) (funded : (reserve:ℝ)*par.β < par.η)
    {tags : ℕ} {sample shape freq chart : ℝ≥0} {N transit : ℕ}
    {o : L} {z : Model} {ell : Pos}
    (observed : site.observedVelocityWindow U o N ell
      (registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
        sample shape freq chart N (transit+reserve)) par.β 0 z) :
    site.observedVelocityWindow U o N ell
      (registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
        sample shape freq chart N transit) (par.β+par.η) 0 z := by
  let count := primaryGridCountRate n tags 2 2
  let high := registeredPrimaryWidthRate count sample shape freq chart N (transit+reserve)
  let low := registeredPrimaryWidthRate count sample shape freq chart N transit
  have eq : high.coefficient = low.coefficient := rfl
  have bound : (high.loss:ℝ)*par.β + par.η ≤ (low.loss:ℝ)*(par.β+par.η) :=
    registered_primary_transit_loss par hn reserve funded tags sample shape freq chart N transit
  obtain ⟨O,fee,op,here,inside,table,paid⟩ := observed
  refine ⟨O,fee,op,here,inside,table,paid.nonneg,paid.bound.trans ?_⟩
  change high.value site.amplitude site.δ par.β 0 ≤
    low.value site.amplitude site.δ (par.β+par.η) 0
  simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ low.coefficient.property
  apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
  rw [neg_mul,neg_mul]
  exact neg_le_neg ((le_add_of_nonneg_right par.eta_pos.le).trans bound)

#print axioms registered_primary_velocity_reserved

end TwoBandPrices

section RegisteredGridSingle
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare Model} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The spatial Jacobian, each corrected angular mass, and the center strength all
have separate bounds on the same grid. This estimate uses only the zeroth-order
entries of the already funded coefficients and allows a zero density. -/
private theorem ReachedGaussianPartition.registered_one_band_magnitude (order p J:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (d w step:{t:ℝ//0<t}) (small:(d:ℝ)≤w) (mesh:(step:ℝ)≤d)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (fees:ℕ→ℝ×ℝ)
    (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (μcap sheetCap:ℝ≥0) (hm:(E₀.gaussian R order i).law₀.real univ≤μcap)
    (hs:((R i.val).packet.density a:ℝ)≤sheetCap)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let jac:=((step:ℝ)/(d:ℝ))^n
    Real.sqrt (atoms.weight l)*Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) ≤
      Real.sqrt μcap*Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees) := by
  intro jac
  have mass : atoms.weight l≤μcap := (Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>(atoms.positive j).le) (Finset.mem_univ l)).trans (atoms.mass.le.trans hm)
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order C j).densityRead R E₀ order j C i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val|≤(fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p C i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have space : jac≤1 := pow_le_one₀ (div_nonneg step.property.le d.property.le) ((div_le_one d.property).mpr mesh)
  have sheet : jac*((R i.val).packet.density a:ℝ)≤sheetCap :=
    (mul_le_of_le_one_left ((R i.val).packet.density a).property space).trans hs
  exact mul_le_mul (Real.sqrt_le_sqrt mass)
    (Real.sqrt_le_sqrt (mul_le_mul sheet (max_le nonneg strength) (le_max_left _ _) sheetCap.property))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- All observations of the actual primary fields, at their coarse and fine return
widths. The count and the velocity prices use the same finite register. Only active
supports contribute, and the zero Fourier mean carries zero velocity. -/
theorem ReachedGaussianPartition.registered_one_band_velocity [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨cover,countEq,lossEq,src,geom,letter⟩ := E₀.charged_sitewise_native_velocities_on_buffer R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms angleBound other later
  refine ⟨src,?_⟩
  intro phase observed
  let originalCover : MixedPrimaryCover observed U :=
    ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
      cover.label,cover.countRate,cover.loss,cover.count⟩
  refine ⟨originalCover,countEq,lossEq,geom,?_⟩
  intro k grade chart chartBound y receiver o z hz v
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac:=((step:ℝ)/(d:ℝ))^n
  let scalar := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
    Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
      max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  have mesh : (step:ℝ)≤d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le small par.beta_pos.le))
  have scalarCap (a:Fin U.weight.count) : scalar a≤(mass*material:ℝ≥0) := by
    have hc : center a∈(E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact E₀.registered_one_band_magnitude R order p J C (room a) (pick a).1 d w step within mesh
      (center a) hc fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
  let tab := fun t:L=>WeightCarrierTable.integer U.weight U.label (observed.phase t) (observed.wavelength t)
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let τ := par.β
  let sourceCap := ((mass*material:ℝ≥0):ℝ)*(tariff.toNNReal:ℝ)*(1+(2:ℝ)^N*(value.toNNReal:ℝ))
  let moved := site.amplitude^(-(N:ℝ)*τ)
  let eachFee := (chart:ℝ)*(moved*sourceCap)
  let list : Option (Fin U.weight.count) → ℝ := Option.elim' 0 (fun a=>if a∈active then eachFee else 0)
  have target : z∈(site.chart o).target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have y0 : 0≤y := by rcases receiver with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have smallV : (v:ℝ)≤1 := (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le small y0)).trans_eq Real.sqrt_one
  have mv : 0≤moved := Real.rpow_nonneg site.positive.le _
  have sc : 0≤sourceCap := by dsimp only [sourceCap]; positivity
  have ef : 0≤eachFee := mul_nonneg chart.property (mul_nonneg mv sc)
  have carried (a:Fin U.weight.count) (hit:a∈active) :
      ∃O:Set Model,IsOpen O ∧ z∈O ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) eachFee := by
    obtain ⟨_,_,_,_,freq,window,Ω,openΩ,marked,domain,re,im⟩ := letter a
    obtain ⟨p₀,hp₀,eqp⟩ := (Finset.mem_filter.mp hit).2
    let e := site.chart (cover.source a)
    have atSource : (site.chart o).symm z∈e.source := eqp ▸ e.map_target (domain (marked hp₀))
    have atP : e ((site.chart o).symm z)=p₀ := by rw [←eqp];exact e.right_inv (domain (marked hp₀))
    let rawFee := scalar a*tariff*(1+(2:ℝ)^N*‖(src a).frequency‖)
    let factor := (max 1 ((v:ℝ)/(d:ℝ)))^k
    have fr : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).1) (factor*rawFee) :=
      re.change_width grade Subset.rfl Subset.rfl
    have fi : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).2) (factor*rawFee) :=
      im.change_width grade Subset.rfl Subset.rfl
    have factorBound : factor≤moved :=
      (forcingSeed_width_ratio site.positive small par.beta_pos.le (le_refl (0:ℝ)) band receiver k).trans
        (Real.rpow_le_rpow_of_exponent_ge site.positive small (by
          have kk:(k:ℝ)≤N:=by exact_mod_cast grade
          dsimp only [τ]
          nlinarith only [mul_le_mul_of_nonneg_right kk par.beta_pos.le]))
    have rawCap : rawFee≤sourceCap := mul_le_mul
      (mul_le_mul (scalarCap a) (Real.le_coe_toNNReal _) (by
        dsimp only [tariff]
        have nn := E₀.physical_amplitude_observer R w bumps siteSmall (N+1) (owner (room a).val)
          (∅:Set Model) (empty_subset _)
        obtain ⟨_,q⟩:=nn
        exact mul_nonneg (mul_nonneg (by positivity) (q (room a)).1) (NNReal.coe_nonneg _))
        (NNReal.coe_nonneg _))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freq.trans (Real.le_coe_toNNReal _)) (by positivity)))
      (by positivity) (by positivity)
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    obtain ⟨V,op,mem,rr,ii⟩ := returnedVelocity_at_observer U site phase wave
      (cover.source a) o (some a) k v smallV Ω (cover.body a) openΩ z target atSource T (by exact_mod_cast tr.1)
      (by change e ((site.chart o).symm z)∈Ω;rw [atP];exact marked hp₀)
      (by change e ((site.chart o).symm z)∈cover.body a;rw [atP];exact hp₀)
      (fun l positive enough=>tr.2 site.center site.scale site.smallScale _ _ z hz
        (window ⟨p₀,hp₀,eqp⟩) l positive (by omega)) (factor*rawFee) ⟨fr,fi⟩
    have price : (returnedVelocityChartPrice T k:ℝ)*(factor*rawFee)≤eachFee :=
      mul_le_mul (by exact_mod_cast chartBound) (mul_le_mul factorBound rawCap re.budget.2.1 mv)
        fr.budget.2.1 chart.property
    exact ⟨V,op,mem,rr.increase price,ii.increase price⟩
  have off (a:Fin U.weight.count) (outside:a∉active) :
      (site.chart o).symm z∉tsupport (U.weight.realField a)∪tsupport (U.weight.imagField a) := by
    intro hit
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.elim (cover.realBody a) (cover.imagBody a)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab o) (site.chart o)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) k v (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _:Model=>(0:PacketTarget)) y‖≤0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:PacketTarget),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,member,ins,table⟩ := exists_singleton_fullVelocityJetTable (tab o) (site.chart o) z target
    k v (site.chart o).target (site.chart o).open_target target active (fun _=>eachFee) 0 off mean carried
  refine ⟨O,list,op,member,ins,table,?_⟩
  have countPaid : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count o z hz).trans ?_⟩
    rw [countEq,lossEq]
    dsimp only [τ,ForcingSeedRate.value,NNReal.coe_mul]
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ count.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive small
    exact le_of_eq (by ring)
  let word : ForcingSeedRate := ⟨chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal)),N⟩
  have single : word.Pays site.amplitude site.δ τ 0 eachFee := by
    refine ⟨ef,?_⟩
    dsimp only [word,eachFee,moved,sourceCap,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have total : (∑a,list a)=(active.card:ℝ)*eachFee := by
    rw [Fintype.sum_option]
    have restrict : (∑i,list (some i))=∑i∈active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi=>by simp [list,hi])).symm
    have constant : (∑i∈active,list (some i))=∑_i∈active,eachFee :=
      Finset.sum_congr rfl (fun i hi=>by simp [list,hi])
    rw [restrict,constant]
    simp [list,nsmul_eq_mul]
  rw [total]
  exact countPaid.mul site.positive (Real.rpow_pos_of_pos site.positive _) single

#print axioms ReachedGaussianPartition.registered_one_band_velocity

section RegisteredActualSpeed

open Metric
set_option maxHeartbeats 45000000 in
theorem ReachedGaussianPartition.registered_return_sampled
    (order p N sheets : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count) :
    let Q := atoms i l
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let a := loc.1
    let z := physicalLatticeSite (step:ℝ) loc.2.val
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := ((step:ℝ)/(d:ℝ))^n
    let strength := ((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d z)
    let G := E₀.gaussian R order i
    let e := site.chart (owner i.val)
    let «D» := E₀.chargedGridBody R order par (x:=x) site.positive i a z
    let B := Q.positions ((raw i l).reweight (fun _ => gain ⟨i,l⟩))
    let magnitude := Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt (Q.weight j*strength))
    let fee := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1)) value (K/α)
    ∃ src : FixedGaussianMaterial site, src.source=owner i.val ∧ src.center=z ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (Q.point j) ((d:ℝ),z)).frequency ∧
      src.body=closedBall (R i.val).center (E₀.width i.val) ∧ «D»⊆src.body ∧
      e.symm '' «D» ⊆ site.window (owner i.val) ∧
      tsupport (B.realPosition j) ⊆ e.symm '' «D» ∧ tsupport (B.imagPosition j) ⊆ e.symm '' «D» ∧
      ∃ fr fi : M → PacketTarget,
      ∃ data : SampledGaussianMaterial e «D» fr fi
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=z ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        B.realPosition j=magnitude • fr ∧ B.imagPosition j=magnitude • fi := by
  classical
  intro Q loc a z d jac strength G e «D» B magnitude fee
  have hz : z ∈ (E₀.equation R i).domain :=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step _).mp loc.2.property)
  obtain ⟨src,home,ctr,wd,freq,wide,subset,window,old,oc,ow,ofr,ob,_⟩ :=
    E₀.charged_site_sampled_material_with_buffer R order p N C i a (cut i) rate value positive
      (early i) par band site.positive small (admitted i a) w within bumps siteSmall z hz jac Q j
  obtain ⟨T,U,masked,_,info,strain⟩ := grid i l
  obtain ⟨_,_,source,held,_,_,_,re,im,_⟩ := info j
  obtain ⟨spot,inside,f,g,fr,fi,jr,ji⟩ :=
    E₀.registered_actual_profiles R order N i a z hz (Q.point j) (T j) (U j) (cut i) rate value
      positive (early i) ha (right i) (floor i z hz) par band w within bumps (masked j) source held (strain j)
  let V := U j
  let r₀ := V.onManifold V.nativeReal
  let r₁ := V.onManifold V.nativeImag
  obtain ⟨er₀,ei₀,_⟩ := Q.registered_reweighted_position (raw i l) j V step d
    ((R i.val).packet.density a) (E₀.actualStrength R order p C i a d z) (gain ⟨i,l⟩) re im
  have er : B.realPosition j = magnitude • r₀ := er₀
  have ei : B.imagPosition j = magnitude • r₁ := ei₀
  have eq : V.chart = e := congrArg site.chart spot
  have cap : V.chart.symm '' V.body ⊆ e.symm '' «D» := by rw [eq]; exact Set.image_mono inside
  refine ⟨src,home,ctr,wd,freq,wide,subset,window,?_,?_,r₀,r₁,?_⟩
  · rw [er]
    exact (tsupport_smul_subset_right (fun _ : M => magnitude) _).trans (V.real_spec.2.1.trans cap)
  · rw [ei]
    exact (tsupport_smul_subset_right (fun _ : M => magnitude) _).trans (V.imag_spec.2.1.trans cap)
  · refine ⟨⟨z,src.frequency,d,rfl,f,g,old.native,univ,old.openNative,isOpen_univ,
      old.marked,old.target,(fun _ _ => mem_univ _),by
        have phase := old.phase
        rw [oc,ofr] at phase
        exact phase,by
        intro y hy
        have same := (V.real_spec.2.2 y (by rw [eq]; exact old.target hy)).eq_of_nhds
        rw [eq] at same
        rw [freq,← fr]
        exact same,by
        intro y hy
        have same := (V.imag_spec.2.2 y (by rw [eq]; exact old.target hy)).eq_of_nhds
        rw [eq] at same
        rw [freq,← fi]
        exact same,⟨fee,jr.budget.2.1⟩,jr,ji⟩,rfl,rfl,rfl,?_,rfl,er,ei⟩
    exact ofr ▸ ob


set_option maxHeartbeats 80000000 in
theorem ReachedGaussianPartition.registered_return_native_reach [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a : Fin U.weight.count => Real.sqrt (gain (enum a).1) * (Real.sqrt jac *
      Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2 *
        (((R (room a).val).packet.density (pick a).1:ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))))
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      (∀a:Fin U.weight.count,cover.body a⊆closedBall (center a)
        (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let angle := fun a:Fin U.weight.count=>(enum a).2.2
  let sites (i:↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have receipt (a:Fin U.weight.count) := E₀.registered_return_sampled R order p N sheets C
    par band small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted
    atoms raw F grid gain ha right floor (room a) (enum a).1.2 (angle a)
  choose src sourceEq centerEq widthEq frequencies wideBody inOriginal carried realSupp imagSupp
    f g data dataCenter dataWidth dataFreq freqCap profileEq realEq imagEq using receipt
  have hc (a:Fin U.weight.count) : center a∈(E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have bodies (a:Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,(angle a).val,-(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  obtain ⟨cover,countEq,lossEq,_,sourceId,bodyId⟩ := E₀.grid_cover_with_data R order par (x:=x) small
    step spacing w bumps sheets angles sheetBound U room pick (fun a=>(angle a).val)
    (fun a=>(angle a).isLt.trans_le (angleBound _ _)) inj (fun _=>rfl) (by
      intro a e
      obtain ⟨closed,target,_,_,amp,size⟩ := bodies a
      exact ⟨closed,target,realSupp a,imagSupp a,amp,size⟩)
  refine ⟨cover,countEq,lossEq,src,?_,?_,?_⟩
  · constructor
    · intro a
      rw [sourceId,bodyId]
      exact ⟨rfl,sourceEq a,centerEq a,frequencies a,inOriginal a⟩
    · intro a
      refine ⟨sourceEq a,wideBody a,?_⟩
      change (site.chart (src a).source).symm '' cover.body a⊆tsupport (E₀.amplitude R (room a))
      rw [sourceEq a,bodyId]
      exact (bodies a).2.2.2.2.1
  · intro a z hz
    rw [bodyId] at hz
    let cap:ℝ:=(d:ℝ)*(2/site.amplitude^par.β)
    have nonnegative:0≤cap:=mul_nonneg d.property.le (div_nonneg (by norm_num) (Real.rpow_pos_of_pos site.positive _).le)
    have coord (k:Fin n):|(z-center a) k|≤cap:=by
      apply (bodies a).2.2.2.2.2 (2:ℝ≥0) _ z hz k
      intro v hv k
      have q:v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v k).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using q)
    have squared:‖z-center a‖^2≤(n:ℝ)*cap^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑k:Fin n,‖(z-center a) k‖^2≤∑_k:Fin n,cap^2:=by
          apply Finset.sum_le_sum
          intro k _
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using coord k) 2
        _=(n:ℝ)*cap^2:=by simp
    change _root_.Dist.dist z (center a)≤Real.sqrt (n:ℝ)*cap
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg (z-center a)),
      Real.sqrt_mul (Nat.cast_nonneg n : (0:ℝ)≤n),Real.sqrt_sq nonnegative] using Real.sqrt_le_sqrt squared
  intro a e φ tab fee
  dsimp only [e,φ,tab]
  rw [sourceId,bodyId]
  let e := site.chart (owner (room a).val)
  let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
  let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
  let F₀ := data a
  have tagged : φ (.inl a.val)=(src a).extension.phase ∘ (e.symm:Model→M) := by
    simp [φ,chargedPhaseRegister,a.isLt]
  have re : EqOn ((U.weight.realField a) ∘ (e.symm:Model→M))
      (magnitude a • GaussianPrimary.realPosition F₀.frequency F₀.realShape F₀.imagShape F₀.center F₀.spatial) F₀.native := by
    intro z hz
    change U.weight.realField a (e.symm z)=magnitude a • _
    rw [show U.weight.realField a = _ from realEq a]
    exact congrArg (fun y:PacketTarget=>magnitude a • y) (F₀.realPosition hz)
  have im : EqOn ((U.weight.imagField a) ∘ (e.symm:Model→M))
      (magnitude a • GaussianPrimary.imagPosition F₀.frequency F₀.realShape F₀.imagShape F₀.center F₀.spatial) F₀.native := by
    intro z hz
    change U.weight.imagField a (e.symm z)=magnitude a • _
    rw [show U.weight.imagField a = _ from imagEq a]
    exact congrArg (fun y:PacketTarget=>magnitude a • y) (F₀.imagPosition hz)
  have sm : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ (U.weight.imagField a) :=
    ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (angle a)
  have smallD : (F₀.spatial:ℝ)≤1 := (congrArg Subtype.val (dataWidth a)).le.trans (admitted (room a) (pick a).1).1
  have phase := F₀.phase
  rw [←tagged] at phase
  have wkey : chargedWaveRegister U.weight.count d later (.inl a.val)=(F₀.spatial:ℝ)^2 := by
    simpa only [chargedWaveRegister,if_pos a.isLt] using F₀.width
  have native := sampled_gaussian_native_velocity (W:=U.weight) a (.inl a.val) tab φ (chargedWaveRegister U.weight.count d later)
    rfl e (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner (room a).val)) (site.center _) site.scale) sm N F₀.spatial smallD wkey
    F₀.native F₀.normalized (E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a))
    F₀.openNative F₀.openNormalized F₀.marked F₀.target F₀.center F₀.frequency F₀.realShape F₀.imagShape
    (magnitude a) (F₀.profile:ℝ) F₀.maps phase re im F₀.realJets F₀.imagJets
  refine ⟨rfl,sourceEq a,centerEq a,widthEq a, (by simpa only [dataFreq a] using freqCap a),carried a,
    F₀.native,F₀.openNative,F₀.marked,F₀.target,?_⟩
  have nonneg : 0≤magnitude a := by dsimp only [magnitude]; positivity
  simpa only [F₀,fee,abs_of_nonneg nonneg,dataWidth a,profileEq a,dataFreq a] using native

set_option maxHeartbeats 80000000 in
theorem ReachedGaussianPartition.registered_return_native [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a : Fin U.weight.count => Real.sqrt (gain (enum a).1) * (Real.sqrt jac *
      Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2 *
        (((R (room a).val).packet.density (pick a).1:ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))))
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  obtain ⟨cover,countEq,lossEq,src,geom,_,letter⟩ := E₀.registered_return_native_reach R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms raw F grid gain ha right floor angleBound other later
  exact ⟨cover,countEq,lossEq,src,geom,letter⟩

set_option maxHeartbeats 90000000 in
/-- Full nonzero modes of the reweighted, corrected grid. The profiles
are those of the corrected material, demodulated with the original mark. -/
theorem ReachedGaussianPartition.registered_actual_band_velocity_reach_width [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {η : ℝ} (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η))
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        (∀ a,cover.body a ⊆ closedBall (E₀.chargedGridPhaseData R order step d atoms a).2.1
          (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→
        ∀ transit : ℕ, (k ≤ transit ∨ (transit = 0 ∧ y = x)) →
        ∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (registeredPrimaryWidthRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N transit) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨cover,countEq,lossEq,src,geom,reach,letter⟩ := E₀.registered_return_native_reach R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms raw F grid gain ha right floor angleBound other later
  refine ⟨src,?_⟩
  intro phase observed
  let originalCover : MixedPrimaryCover observed U :=
    ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
      cover.label,cover.countRate,cover.loss,cover.count⟩
  refine ⟨originalCover,countEq,lossEq,geom,reach,?_⟩
  intro k grade chart chartBound y receiver transit mode o z hz v
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac:=((step:ℝ)/(d:ℝ))^n
  let scalar := fun a : Fin U.weight.count => Real.sqrt (gain (enum a).1) * (Real.sqrt jac *
      Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2 *
        (((R (room a).val).packet.density (pick a).1:ℝ) *
          max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))))
  have mesh : (step:ℝ)≤d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le small par.beta_pos.le))
  have scalarCap (a:Fin U.weight.count) : scalar a≤(mass*material:ℝ≥0) := by
    have hc : center a∈(E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    have mag := E₀.registered_one_band_magnitude R order p J C (room a) (pick a).1 d w step within mesh
      (center a) hc fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
    have limit : η/(1-η) ≤ 1 := (div_le_one (by linarith : 0 < 1-η)).mpr (by linarith)
    have gt : gain (enum a).1 ≤ 2 := by
      have z := ((le_abs_self _).trans (close (enum a).1)).trans limit
      linarith
    have root : Real.sqrt (gain (enum a).1) ≤ 2 :=
      (Real.sqrt_le_iff.mpr ⟨by norm_num,gt.trans (by norm_num)⟩)
    have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
    dsimp only [scalar]
    rw [← Real.sqrt_mul jp,mul_left_comm jac,← mul_assoc jac,Real.sqrt_mul
      ((atoms (room a) (enum a).1.2).positive (enum a).2.2).le]
    have purchased := mul_le_mul root mag (by positivity) (by norm_num)
    simpa only [mass,material,NNReal.coe_mul,mul_assoc] using purchased
  let tab := fun t:L=>WeightCarrierTable.integer U.weight U.label (observed.phase t) (observed.wavelength t)
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let τ := par.β
  let sourceCap := ((mass*material:ℝ≥0):ℝ)*(tariff.toNNReal:ℝ)*(1+(2:ℝ)^N*(value.toNNReal:ℝ))
  let moved := site.amplitude^(-(transit:ℝ)*τ)
  let eachFee := (chart:ℝ)*(moved*sourceCap)
  let list : Option (Fin U.weight.count) → ℝ := Option.elim' 0 (fun a=>if a∈active then eachFee else 0)
  have target : z∈(site.chart o).target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have y0 : 0≤y := by rcases receiver with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have smallV : (v:ℝ)≤1 := (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le small y0)).trans_eq Real.sqrt_one
  have mv : 0≤moved := Real.rpow_nonneg site.positive.le _
  have sc : 0≤sourceCap := by dsimp only [sourceCap]; positivity
  have ef : 0≤eachFee := mul_nonneg chart.property (mul_nonneg mv sc)
  have carried (a:Fin U.weight.count) (hit:a∈active) :
      ∃O:Set Model,IsOpen O ∧ z∈O ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) eachFee := by
    obtain ⟨_,_,_,_,freq,window,Ω,openΩ,marked,domain,re,im⟩ := letter a
    obtain ⟨p₀,hp₀,eqp⟩ := (Finset.mem_filter.mp hit).2
    let e := site.chart (cover.source a)
    have atSource : (site.chart o).symm z∈e.source := eqp ▸ e.map_target (domain (marked hp₀))
    have atP : e ((site.chart o).symm z)=p₀ := by rw [←eqp];exact e.right_inv (domain (marked hp₀))
    let rawFee := scalar a*tariff*(1+(2:ℝ)^N*‖(src a).frequency‖)
    let factor := (max 1 ((v:ℝ)/(d:ℝ)))^k
    have fr : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).1) (factor*rawFee) :=
      re.change_width grade Subset.rfl Subset.rfl
    have fi : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).2) (factor*rawFee) :=
      im.change_width grade Subset.rfl Subset.rfl
    have factorBound : factor ≤ moved := by
      rcases mode with enough | ⟨free,same⟩
      · have kk : (k:ℝ) ≤ transit := by exact_mod_cast enough
        exact (forcingSeed_width_ratio site.positive small par.beta_pos.le
          (le_refl (0:ℝ)) band receiver k).trans
            (Real.rpow_le_rpow_of_exponent_ge site.positive small (by
              dsimp only [τ]
              nlinarith only [mul_le_mul_of_nonneg_right kk par.beta_pos.le]))
      · have widthEq : (v:ℝ) = (d:ℝ) := by
          change Real.sqrt (site.amplitude^y) = Real.sqrt (site.amplitude^x)
          rw [same]
        dsimp only [factor,moved]
        simpa only [widthEq,div_self d.property.ne',max_self,one_pow,free,Nat.cast_zero,neg_zero,
          zero_mul,Real.rpow_zero] using (le_refl (1:ℝ))
    have rawCap : rawFee ≤ sourceCap := by
      have mag : 0 ≤ scalar a := by dsimp only [scalar]; positivity
      exact mul_le_mul
        ((mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal tariff) mag).trans
          (mul_le_mul_of_nonneg_right (scalarCap a) (NNReal.coe_nonneg _)))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freq.trans (Real.le_coe_toNNReal _)) (by positivity)))
        (by positivity) (by positivity)
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    obtain ⟨V,op,mem,rr,ii⟩ := returnedVelocity_at_observer U site phase wave
      (cover.source a) o (some a) k v smallV Ω (cover.body a) openΩ z target atSource T (by exact_mod_cast tr.1)
      (by change e ((site.chart o).symm z)∈Ω;rw [atP];exact marked hp₀)
      (by change e ((site.chart o).symm z)∈cover.body a;rw [atP];exact hp₀)
      (fun l positive enough=>tr.2 site.center site.scale site.smallScale _ _ z hz
        (window ⟨p₀,hp₀,eqp⟩) l positive (by omega)) (factor*rawFee) ⟨fr,fi⟩
    have price : (returnedVelocityChartPrice T k:ℝ)*(factor*rawFee)≤eachFee :=
      mul_le_mul (by exact_mod_cast chartBound) (mul_le_mul factorBound rawCap re.budget.2.1 mv)
        fr.budget.2.1 chart.property
    exact ⟨V,op,mem,rr.increase price,ii.increase price⟩
  have off (a:Fin U.weight.count) (outside:a∉active) :
      (site.chart o).symm z∉tsupport (U.weight.realField a)∪tsupport (U.weight.imagField a) := by
    intro hit
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.elim (cover.realBody a) (cover.imagBody a)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab o) (site.chart o)
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale) k v (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _:Model=>(0:PacketTarget)) y‖≤0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:PacketTarget),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,member,ins,table⟩ := exists_singleton_fullVelocityJetTable (tab o) (site.chart o) z target
    k v (site.chart o).target (site.chart o).open_target target active (fun _=>eachFee) 0 off mean carried
  refine ⟨O,list,op,member,ins,table,?_⟩
  have countPaid : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count o z hz).trans ?_⟩
    rw [countEq,lossEq]
    dsimp only [τ,ForcingSeedRate.value,NNReal.coe_mul]
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ count.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive small
    exact le_of_eq (by ring)
  let word : ForcingSeedRate := ⟨chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal)),transit⟩
  have single : word.Pays site.amplitude site.δ τ 0 eachFee := by
    refine ⟨ef,?_⟩
    dsimp only [word,eachFee,moved,sourceCap,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have total : (∑a,list a)=(active.card:ℝ)*eachFee := by
    rw [Fintype.sum_option]
    have restrict : (∑i,list (some i))=∑i∈active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi=>by simp [list,hi])).symm
    have constant : (∑i∈active,list (some i))=∑_i∈active,eachFee :=
      Finset.sum_congr rfl (fun i hi=>by simp [list,hi])
    rw [restrict,constant]
    simp [list,nsmul_eq_mul]
  rw [total]
  exact countPaid.mul site.positive (Real.rpow_pos_of_pos site.positive _) single

#print axioms ReachedGaussianPartition.registered_actual_band_velocity_reach_width

set_option maxHeartbeats 90000000 in
theorem ReachedGaussianPartition.registered_actual_band_velocity_reach [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {η : ℝ} (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η))
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        (∀ a,cover.body a ⊆ closedBall (E₀.chargedGridPhaseData R order step d atoms a).2.1
          (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,amount,loss,geom,reach,allWidths⟩ :=
    E₀.registered_actual_band_velocity_reach_width R order p N J sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early
      admitted atoms raw F grid gain ha right floor low close angleBound other later fees μcap
      sheetCap lawBound sheetMass paid
  refine ⟨src,?_⟩
  intro phase observed
  refine ⟨cover,amount,loss,geom,reach,?_⟩
  intro k grade chart chartBound y receiver
  exact allWidths k grade chart chartBound y receiver N (Or.inl grade)

#print axioms ReachedGaussianPartition.registered_actual_band_velocity_reach

set_option maxHeartbeats 90000000 in
/-- Full nonzero modes of the reweighted, corrected grid. The profiles
are those of the corrected material, demodulated with the original mark. -/
theorem ReachedGaussianPartition.registered_actual_band_velocity [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p C step atoms par band raw F)
    (gain : E₀.registeredSheetIndex R step → ℝ)
    {weight α K : ℝ} (ha : 0 < α) (right : ∀ i : ↥E₀.labels, (R i.val).packet.RightPrice K)
    (floor : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
        ((site.chart (owner i.val)).symm : Model → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {η : ℝ} (low : η < 1/2) (close : ∀ i, |gain i - 1| ≤ η/(1-η))
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i l => (raw i l).reweight (fun _ => gain ⟨i,l⟩)
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨2*Real.sqrt μcap,by positivity⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
      value (K/α)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) par.β 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,hc,hl,geom,_,speed⟩ := E₀.registered_actual_band_velocity_reach R
    order p N J sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut
    rate value positive early admitted atoms raw F grid gain ha right floor low close angleBound other later
    fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,cover,hc,hl,geom,speed⟩

#print axioms ReachedGaussianPartition.registered_actual_band_velocity

end RegisteredActualSpeed

/-- Joint receipt on the actual two-band grid. The cost uses the original
coefficient, and the diagonal is the sum of both physical contributions. -/
theorem ReachedGaussianPartition.registered_two_band_prices [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (nPos : 0<n) (low : site.amplitude ≤ fixedSourceThreshold 2 par.η 1)
    (x:Fin 2→ℝ) (band:∀t,x t=blockExponent stage ∨ x t=blockExponent stage+2*par.β)
    (step:Fin 2→{s:ℝ//0<s})
    (spacing:∀t,(step t:ℝ)=Real.sqrt (site.amplitude^(x t))*site.amplitude^par.β)
    (w:{s:ℝ//0<s})
    (within:∀t,Real.sqrt (site.amplitude^(x t))≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate)
    (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀t i a,E₀.admitsBand R order par (x t) site.amplitude i a)
    (atoms:∀t:Fin 2,∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀t i l,(atoms t i l).count≤angles) (other:Letter→M→ℝ) (later:Letter→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d:=fun t:Fin 2=>(⟨Real.sqrt (site.amplitude^(x t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
    let prim:=fun t i=>E₀.chargedGridPrimary R order p C par (band t) i (d t) (step t)
    let U:=fun t:Fin 2=>(⟨originalSiteLatticeWeight (atoms t) (prim t) (fun _=>(d t:ℝ)^2),
        sampledPrimaryLabel⟩:MixedPhysicalWeight (ℕ⊕ℕ) n M)
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let W := registered_band_weight U
    let I := Σ t : Fin 2, Fin (U t).weight.count
    let read : Fin W.weight.count ≃ I := (Fintype.equivFin I).symm
    let geometry := fun t => E₀.chargedGridPhaseData R order (step t) (d t) (atoms t)
    let picked := fun a => geometry (read a).1 (read a).2
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (wave:Letter→ℝ),
      let live := site.withMaterialPhases (chargedPhaseRegister src other) wave
      ∀ P:MixedPrimaryCover live W, ChargedPhaseLayout P src picked →
        (∀ l, W.weight.wavelength l = wave (Sum.inl l.val)) →
        (∀ (φ : Letter → Model → ℝ) (waves:Letter→ℝ) (e:OpenPartialHomeomorph M Model) (z u v:Model),
          W.observedGram W φ waves e z u v = ∑ t, ∑ i, ∑ l, (atoms t i l).diagonal (prim t i l) e z u v) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          live.observedVelocityWindow W o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  classical
  intro d prim U mass material tariff count W I read geometry picked src wave live P layout wavelengths
  have selected (t:Fin 2) := E₀.registered_one_band_velocity R order p N J sheets angles C par
    (band t) site.small (step t) (spacing t) w (within t) bumps siteSmall sheetBound cut rate value
    positive early (admitted t) (atoms t) (angleBound t) other later fees μcap sheetCap lawBound sheetMass paid
  let prior := fun t => (selected t).choose
  let Q := fun t => (selected t).choose_spec.choose
  have both (t:Fin 2) := (selected t).choose_spec.choose_spec
  have smooth (t:Fin 2) (l:Fin (U t).weight.count) :
      ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l) := by
    let slots := Σ q:(Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t)))),Fin 1×Fin (atoms t q.1 q.2).count
    let a := (Fintype.equivFin slots).symm l
    exact ((atoms t a.1.1 a.1.2).positions (prim t a.1.1 a.1.2)).imagSmooth a.2.2
  constructor
  · intro φ waves e z u v
    apply (registered_joined_diagonal U (fun _ => rfl) smooth (fun _ => rfl) φ waves e z u v).trans
    apply Finset.sum_congr rfl
    intro t _
    simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using originalLatticeWeight_registered_zero
      (I₁:=Σ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i (step t))))
      (angle:=fun j=>(R j.1.val).packet.commonBody)
      (law₁:=fun j=>(E₀.gaussian R order j.1).law₀) (points:=fun _=>1)
      (fun j=>atoms t j.1 j.2) (fun j _=>prim t j.1 j.2) (fun _=>(d t:ℝ)^2) φ waves e z u v
  · intro k grade chart cap y yb o z hz width
    let wv := fun t => chargedWaveRegister (U t).weight.count (d t) later
    let cost := sampledPrimarySeedRate count (mass*material) tariff.toNNReal value.toNNReal chart N
    have one : 1 ≤ (cost.loss:ℝ) := by
      change 1 ≤ (((n:ℝ≥0)*2 + N : ℝ≥0):ℝ)
      push_cast
      have np : (1:ℝ) ≤ n := by exact_mod_cast nPos
      linarith [Nat.cast_nonneg N (α:=ℝ)]
    refine registered_joined_full_velocity site U other wv prior geometry Q
      (fun t => (both t).2.2.1.1) (fun _ => rfl) (fun _ => rfl) o z k width cost par.β par.η par.eta_pos low one
      (fun t => (both t).2.2.2 k grade chart cap y yb o z hz) src wave P layout ?_
    intro l
    rw [← wavelengths l]
    change (d (read l).1:ℝ)^2 = _
    simp only [wv,chargedWaveRegister,if_pos (read l).2.isLt]

#print axioms ReachedGaussianPartition.registered_two_band_prices
end RegisteredGridSingle

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
