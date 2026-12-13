import CriticalEmbedding.Feedback.JoinedSlots
import CriticalEmbedding.Feedback.MeanGram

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

set_option maxHeartbeats 14000000 in
/-- Normalize the two bands first and place one mean in the joined
weight. The first formal forcing is demand minus Gram, so the entire
metric of that mean is subtracted once. -/
theorem registered_half_band_normal_mean (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (installed : Site) (V Z : Weight) (b : L) (u v z : X) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let read := fun T : Weight =>
      (mixedChartLift installed T V Z (0:Fin 2).castSucc).formalMean b (installed.chart b) u v z
    read (registeredWithMean A P) = (1/2:ℝ)*(∑ t, read (U t)) -
      chartTensorField (installed.chart b) (inducedMetric (I:=IM) P.field) z u v := by
  intro A read
  have average : read A = (1/2:ℝ)*(∑ t, read (U t)) :=
    registered_half_band_mean U zero smooth named installed V Z b u v z
  let demand := quarticPacketComponent (installed.chart b) u v installed.demand.val z
  have extract (T : Weight) : read T = demand -
      T.observedGram T (installed.phase b) (installed.wavelength b) (installed.chart b) z u v := rfl
  rw [← average,extract,extract,registered_with_mean_gram A P rfl rfl]
  abel

#print axioms registered_half_band_normal_mean

set_option maxHeartbeats 17000000 in
/-- The mean price already bought for this joined primary controls
the change in the first formal forcing through order m+2. The
observation chart and width are unchanged by the material phases. -/
theorem registered_half_band_normal_error_jet (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (V Z : Weight) (b : L) (z : X) (hz : z ∈ site.obs b) (m k : ℕ) (hk : k ≤ m+2)
    (u v : X) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let W := registeredWithMean A P
    let installed := site.withMaterialPhases phase wave
    let read := fun T : Weight =>
      (mixedChartLift installed T V Z (0:Fin 2).castSucc).formalMean b (installed.chart b) u v
    let C := registeredPrimaryMeanPrice site W m b z
    ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart b).target {z}
      (fun y => read W y - (1/2:ℝ)*(∑ t, read (U t) y)) (2^k*C^2*(‖u‖*‖v‖)) := by
  intro A W installed read C
  let e := site.chart b
  have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
  have paid : NativePacketBound e z k site.δ P.field C :=
    ((registered_primary_mean_price_le site W m b z C).mp le_rfl).lower_order hk
  have tensor := registered_mean_metric_jet P e he z hit k
    ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ C paid
  have charge := ForcingJet.bilinear_component e.open_target sub tensor u v
  apply ForcingJet.congr e.open_target sub (ForcingJet.neg e.open_target sub charge)
  intro y _
  have eq : read W y = (1/2:ℝ)*(∑ t, read (U t) y) -
      chartTensorField e (inducedMetric (I:=IM) P.field) y u v :=
    registered_half_band_normal_mean U zero smooth named P installed V Z b u v y
  change read W y - (1/2:ℝ)*(∑ t, read (U t) y) =
    -(chartTensorField e (inducedMetric (I:=IM) P.field) y u v)
  rw [eq]
  abel

#print axioms registered_half_band_normal_error_jet

set_option maxHeartbeats 21000000 in
/-- Carry the old band estimates through the joined observation.
A bound from the normal payment can be used directly as C, including
the least price itself. The mean square is outside the average. -/
theorem registered_half_band_normal_mean_jet (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (site : Site) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (V Z : Weight) (b : L) (z : X) (hz : z ∈ site.obs b) (m k : ℕ) (hk : k ≤ m+2)
    (u v : X) (cost : Fin 2 → ℝ) (C : ℝ) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let W := registeredWithMean A P
    let installed := site.withMaterialPhases phase wave
    let read := fun T : Weight =>
      (mixedChartLift installed T V Z (0:Fin 2).castSucc).formalMean b (installed.chart b) u v
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    registeredPrimaryMeanPrice site W m b z ≤ C →
    (∀ t, ForcingJet k δ (site.chart b).target {z} (read (U t)) (cost t*(‖u‖*‖v‖))) →
    ForcingJet k δ (site.chart b).target {z} (read W)
      (((1/2:ℝ)*(cost 0+cost 1)+2^k*C^2)*(‖u‖*‖v‖)) := by
  intro A W installed read δ mean paid
  let e := site.chart b
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
  have both := ForcingJet.add e.open_target sub (paid 0) (paid 1)
  have avg := ForcingJet.scale e.open_target sub (1/2:ℝ) both
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),← add_mul,← mul_assoc] at avg
  let D₀ := registeredPrimaryMeanPrice site W m b z
  have nn : 0 ≤ D₀ :=
    (norm_nonneg _).trans ((registered_primary_mean_price_le site W m b z D₀).mp le_rfl).1
  have loss : 2^k*D₀^2*(‖u‖*‖v‖) ≤ 2^k*C^2*(‖u‖*‖v‖) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn mean 2)
      (by positivity)) (by positivity)
  have err := (registered_half_band_normal_error_jet U zero smooth named P site phase wave
    V Z b z hz m k hk u v).increase loss
  have sum := ForcingJet.add e.open_target sub avg err
  rw [← add_mul] at sum
  apply ForcingJet.congr e.open_target sub sum
  intro y _
  change read W y = (1/2:ℝ)*(read (U 0) y+read (U 1) y) +
    (read W y - (1/2:ℝ)*(∑ t, read (U t) y))
  rw [Fin.sum_univ_two]
  abel

#print axioms registered_half_band_normal_mean_jet

section RegisteredPaidMean

set_option maxHeartbeats 12000000 in
/-- At the first stage the later weights are immaterial. The new
forcing uses the unchanged demand and the new neutral velocity. -/
theorem registered_first_mean_shift (installed : Site) (U : Weight)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (V Z : Weight) (a : L) (u v y : X) :
    (mixedChartLift installed (registeredWithMean U P) V Z (0:Fin 2).castSucc).formalMean
      a (installed.chart a) u v y =
    (mixedChartLift installed U V Z (0:Fin 2).castSucc).formalMean a (installed.chart a) u v y -
      chartTensorField (installed.chart a) (inducedMetric (I:=IM) P.field) y u v := by
  let demand := quarticPacketComponent (installed.chart a) u v installed.demand.val y
  let gram := fun T : Weight => T.observedGram T (installed.phase a) (installed.wavelength a)
    (installed.chart a) y u v
  have shifted : gram (registeredWithMean U P) = gram U +
      chartTensorField (installed.chart a) (inducedMetric (I:=IM) P.field) y u v :=
    registered_with_mean_gram U P zero named _ _ _ _ _ _
  change demand - gram (registeredWithMean U P) = demand - gram U -
    chartTensorField (installed.chart a) (inducedMetric (I:=IM) P.field) y u v
  rw [shifted]
  abel

set_option maxHeartbeats 15000000 in
/-- Each half of the comparison uses the same actual mean. After
averaging there is exactly one copy of the induced metric of P. -/
theorem registered_half_band_shared_mean (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (installed : Site) (V Z : Weight) (a : L) (u v y : X) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let read := fun T : Weight =>
      (mixedChartLift installed T V Z (0:Fin 2).castSucc).formalMean a (installed.chart a) u v y
    read (registeredWithMean A P) =
      (1/2:ℝ)*(read (registeredWithMean (U 0) P) + read (registeredWithMean (U 1) P)) := by
  intro A read
  let g := chartTensorField (installed.chart a) (inducedMetric (I:=IM) P.field) y u v
  have joined : read (registeredWithMean A P) = (1/2:ℝ)*(∑ t, read (U t)) - g :=
    registered_half_band_normal_mean U zero smooth named P installed V Z a u v y
  have changeBand (t) : read (registeredWithMean (U t) P) = read (U t)-g :=
    registered_first_mean_shift installed (U t) (zero t) (named t) P V Z a u v y
  rw [joined,Fin.sum_univ_two,changeBand,changeBand]
  ring

#print axioms registered_first_mean_shift
#print axioms registered_half_band_shared_mean

/-- Only the first comparison allowance is divided between the
old lattice and the new mean. The movement allowance, velocity
rates, masks and determinant budgets are kept fixed. -/
def registeredFirstMeanShare (raw : NativeGridSeedCosts) (portion : ℝ≥0) : NativeGridSeedCosts :=
  { raw with meanError := fun i => if i = 0 then portion else raw.meanError i }

theorem registered_first_share_movement (raw : NativeGridSeedCosts) (portion : ℝ≥0) :
    registeredFirstMovement (registeredFirstMeanShare raw portion) =
      registeredFirstMeanShare (registeredFirstMovement raw) portion := rfl

/-- A velocity of size B times the amplitude spends one unit of
the first comparison allowance at this entry threshold. -/
theorem registered_first_mean_square_entry (N : ℕ) {h B C : ℝ}
    (hp : 0 < h) (nn : 0 ≤ C) (small : C ≤ B*h)
    (entry : (2:ℝ)^N*B^2*h^(7/8:ℝ) ≤ 1) :
    (2:ℝ)^N*C^2 ≤ h^(9/8:ℝ) := by
  have gate := mul_le_mul_of_nonneg_right entry (Real.rpow_nonneg hp.le (9/8))
  rw [mul_assoc,← Real.rpow_add hp,show (7/8:ℝ)+9/8 = 2 by norm_num,
    Real.rpow_two,one_mul] at gate
  have step := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn small 2) (by positivity : 0 ≤ (2:ℝ)^N)
  rw [mul_pow,← mul_assoc] at step
  exact step.trans gate

variable [DecidableEq L] {q : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 12000000 in
theorem registered_first_share_parameters (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : Site) (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
    (raw : NativeGridSeedCosts) (portion : ℝ≥0) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates
        (registeredFirstMeanShare raw portion) =
      pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates raw := by
  intro win
  unfold pricedGridParameters
  apply original_native_grid_parameters_of_losses
    (Key₁:=Letter) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) j β basis r m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

#print axioms registered_first_share_movement
#print axioms registered_first_mean_square_entry
#print axioms registered_first_share_parameters

variable {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {site : Site} {phase : Letter → M → ℝ} {wave : Letter → ℝ}
    {r m : ℕ} {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}

set_option maxHeartbeats 52000000 in
/-- Keep the purchased list and continuum. The change in the actual
first forcing is charged to the left comparison jet. Its width,
observation set, and all right comparison jets are unchanged. -/
theorem registered_first_mean_charge_normal
    (U : Weight) (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (portion : ℝ≥0) (reserve : ℝ)
    (budget : (portion:ℝ)+reserve ≤ (raw.meanError 0:ℝ))
    (old : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw portion) U U U (0:Fin 2).castSucc)
    (M₀ : ℕ) :
    let W := registeredWithMean U P
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    N ≤ M₀+2 →
    (∀ a z, z ∈ site.obs a → (2:ℝ)^N*(registeredPrimaryMeanPrice site W M₀ a z)^2 ≤
      reserve * site.amplitude^(9/8:ℝ)) →
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      W W W (0:Fin 2).castSucc) := by
  intro W N enough extra
  let T := site.withMaterialPhases phase wave
  let C := registeredPrimaryMeanPrice site W M₀
  let cost := fun (a : L) (z : X) (k : ℕ) => (2:ℝ)^k*(C a z)^2
  let error := fun a z k => old.error a z k + cost a z k
  have δp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  refine ⟨⟨old.count,old.summands,old.value,error,old.movement,?_,old.paidPosition,?_,?_⟩⟩
  · intro a z hz k hk u v
    obtain ⟨O,read,f,c,d,op,mem,active,price,left,right⟩ := old.remaining a z hz k hk u v
    let e := site.chart a
    have hit : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
    have he : e ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    have sub : ({z} : Set X) ⊆ e.target := singleton_subset_iff.mpr hit
    have native : NativePacketBound e z k site.δ P.field (C a z) :=
      ((registered_primary_mean_price_le site W M₀ a z (C a z)).mp le_rfl).lower_order (hk.trans enough)
    have jet := registered_mean_metric_jet P e he z hit k ⟨site.δ,δp⟩ (C a z) native
    have changeJet := ForcingJet.neg e.open_target sub
      (ForcingJet.bilinear_component e.open_target sub jet u v)
    let delta := fun y => -(chartTensorField e (inducedMetric (I:=IM) P.field) y u v)
    have paid : Nonempty (QuarticComponentJet delta z k site.δ (cost a z k*(‖u‖*‖v‖))) := by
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
          (mixedChartLift T W W W (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y) =
          before + delta := by
        funext y
        have shift := registered_first_mean_shift T U zero named P W W a u v y
        change (mixedChartLift T (registeredWithMean U P) W W (0:Fin 2).castSucc).formalMean
          a (T.chart a) u v y - f y =
          ((mixedChartLift T U W W (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y) +
            -(chartTensorField (T.chart a) (inducedMetric (I:=IM) P.field) y u v)
        rw [shift]
        abel
      change Nonempty (QuarticComponentJet (fun y =>
        (mixedChartLift T W W W (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y)
        z k site.δ (c+cost a z k*(‖u‖*‖v‖)))
      rw [eq]
      exact registered_two_components δp.le left paid le_rfl
  · intro a z hz k hk
    have hp := site.positive
    have oldFee := old.paidError a z hz k hk
    have same : ((registeredFirstMeanShare raw portion).meanError (0:Fin 2).castSucc : ℝ) = portion := by
      change ((registeredFirstMeanShare raw portion).meanError 0 : ℝ) = portion
      simp [registeredFirstMeanShare]
    change (Real.sqrt site.amplitude)^2 * old.error a z k ≤
      ((registeredFirstMeanShare raw portion).meanError (0:Fin 2).castSucc : ℝ) *
        site.amplitude^(2+1/8:ℝ) at oldFee
    rw [same] at oldFee
    change (Real.sqrt site.amplitude)^2 * (old.error a z k + cost a z k) ≤
      (raw.meanError 0:ℝ) * site.amplitude^(2+1/8:ℝ)
    rw [mul_add]
    have cap := mul_le_mul_of_nonneg_right budget (Real.rpow_nonneg hp.le (2+1/8))
    rw [add_mul] at cap
    refine le_trans (add_le_add oldFee ?_) cap
    have fee : cost a z k ≤ reserve * site.amplitude^(9/8:ℝ) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
        (sq_nonneg (C a z))).trans (extra a z hz)
    rw [Real.sq_sqrt hp.le,show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add hp,Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left fee hp.le).trans_eq (by ring)
  · intro l hl a z hz
    obtain ⟨fees,pay,reg⟩ := old.jets l hl a z hz
    refine ⟨fees,?_,reg⟩
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := fun K => pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates K
    have fixed : par (registeredFirstMeanShare raw portion) = par raw :=
      registered_first_share_parameters (q:=q) j β basis site r m rates raw portion
    change (raw.mean l).Pays site.amplitude site.δ ((par raw).β+(par raw).η) (l.val+1) (∑ i,fees i)
    rw [← fixed]
    exact pay

#print axioms registered_first_mean_charge_normal

set_option maxHeartbeats 34000000 in
/-- Use the two original zero-mean purchases at their reserved
allowance. Pay the common mean on each list, then invoke the original
average with the exact corrected readings. No velocity charge is
duplicated and the two later weights are arbitrary. -/
theorem registered_first_mean_of_normal_bands (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (portion : ℝ≥0) (reserve : ℝ)
    (budget : (portion:ℝ)+reserve ≤ (raw.meanError 0:ℝ))
    (old : ∀ t, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw portion) (U t) (U t) (U t) (0:Fin 2).castSucc))
    (M₀ : ℕ) (V Z : Weight) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let W := registeredWithMean A P
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    N ≤ M₀+2 →
    (∀ a z, z ∈ site.obs a → (2:ℝ)^N*(registeredPrimaryMeanPrice site W M₀ a z)^2 ≤
      reserve * site.amplitude^(9/8:ℝ)) →
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      W V Z (0:Fin 2).castSucc) := by
  intro A W N enough extra
  let B := fun t => registeredWithMean (U t) P
  have charged (t : Fin 2) : Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m
      rates raw (B t) (B t) (B t) (0:Fin 2).castSucc) := by
    obtain ⟨base⟩ := old t
    exact registered_first_mean_charge_normal (q:=q) (raw:=raw) (U t) (zero t) (named t)
      P portion reserve budget base M₀ enough extra
  obtain ⟨first⟩ := charged 0
  obtain ⟨second⟩ := charged 1
  refine ⟨MaterialGridMeanData.average (U:=W) (V:=V) (Z:=Z) first second ?_⟩
  intro T a u v y
  exact registered_half_band_shared_mean U zero smooth named P T V Z a u v y

#print axioms registered_first_mean_of_normal_bands

set_option maxHeartbeats 32000000 in
/-- In a three-unit comparison budget, two units pay the original
lattice and one pays the square of the actual added mean. The entry
coefficient B is common to all observations. -/
theorem registered_first_mean_normal_entry (U : Fin 2 → Weight)
    (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (budget : 3 ≤ (raw.meanError 0:ℝ))
    (old : ∀ t, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) (U t) (U t) (U t) (0:Fin 2).castSucc))
    (M₀ : ℕ) (B : ℝ) (V Z : Weight) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let W := registeredWithMean A P
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    N ≤ M₀+2 →
    (2:ℝ)^N*B^2*site.amplitude^(7/8:ℝ) ≤ 1 →
    (∀ a z, z ∈ site.obs a → registeredPrimaryMeanPrice site W M₀ a z ≤ B*site.amplitude) →
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      W V Z (0:Fin 2).castSucc) := by
  intro A W N enough entry small
  refine registered_first_mean_of_normal_bands (q:=q) (raw:=raw) U zero smooth named P 2 1
    (by norm_num <;> exact budget) old M₀ V Z enough ?_
  intro a z hz
  have nn : 0 ≤ registeredPrimaryMeanPrice site W M₀ a z :=
    (norm_nonneg _).trans ((registered_primary_mean_price_le site W M₀ a z _).mp le_rfl).1
  rw [one_mul]
  exact registered_first_mean_square_entry N site.positive nn (small a z hz) entry

#print axioms registered_first_mean_normal_entry


/-- The two old measured errors fit in the smaller comparison
allowance at the same entry as the diagonal perturbation. -/
theorem registered_first_mean_diagonal_share {eps : ℝ} (small : eps ≤ 1/2) :
    (2*eps+eps)+eps ≤ (↑(2:ℝ≥0):ℝ) := by
  norm_num
  linarith only [small]

/-- Select this threshold before observing the installed site. -/
theorem registered_first_mean_square_threshold (N : ℕ) (B : ℝ) :
    let K := (2:ℝ)^N*B^2
    0 < fixedSourceThreshold K (7/8) 1 ∧ fixedSourceThreshold K (7/8) 1 < 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ fixedSourceThreshold K (7/8) 1 → K*h^(7/8:ℝ) ≤ 1 := by
  intro K
  have nn : 0 ≤ K := mul_nonneg (by positivity) (sq_nonneg _)
  have gate := fixedSourceThreshold_spec nn (by norm_num : (0:ℝ) < 7/8) one_pos
  refine ⟨gate.1,gate.2.1,?_⟩
  intro h hp low
  have thin := gate.2.2 h 1 hp low one_pos le_rfl 1 le_rfl K nn le_rfl
  rw [one_mul,pow_one,mul_comm] at thin
  exact thin

#print axioms registered_first_mean_diagonal_share
#print axioms registered_first_mean_square_threshold

set_option maxHeartbeats 54000000 in
/-- Buy the smaller first allowance from the original broad normal
sources. This consumes the two scalar comparison jets on the old
weight. The chart geometry, sources and movement tariff are reused.
The output has precisely the discounted book expected after repricing. -/
theorem registered_first_mean_purchased_share (U : Weight)
    {cnt : ℕ} (means : Fin cnt → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q:=q) j β basis site phase wave r m rates raw
      (0:Fin 2).castSucc cnt means 0)
    (portion : ℝ≥0) (sampling eps : ℝ) (split : sampling+eps ≤ (portion:ℝ)) :
    let T := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let par := pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates raw
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0:Fin 2).castSucc
    site.exponent = blockExponent r+2*par.β →
    (raw.mean 0).loss = 0 →
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 →
    (raw.meanMovement 0:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 →
    (∀ a z, z ∈ T.obs a → ∀ k ≤ N, ∀ u v : X, ∃ f : X → ℝ,
      Nonempty (QuarticComponentJet (fun y =>
        (mixedChartLift T U U U (0:Fin 2).castSucc).formalMean a (T.chart a) u v y - f y)
        z k T.δ ((sampling*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
      Nonempty (QuarticComponentJet (fun y => f y - quarticPacketComponent (T.chart a) u v
        (linearStrain (I:=IM) T.slope T.G (finiteNormalMean Finset.univ means).field) y)
        z k T.δ ((eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare (registeredFirstMovement raw) portion) U U U (0:Fin 2).castSucc) := by
  intro T win par N width loss movement gate components
  let K := registeredFirstMeanShare raw portion
  have fixed : pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates K = par :=
    registered_first_share_parameters (q:=q) j β basis site r m rates raw portion
  have src : SpatialNormalMeanSources (q:=q) j β basis site phase wave r m rates K
      (0:Fin 2).castSucc cnt means 0 := by
    refine ⟨source.owner,source.rank,source.chart,source.body,source.support,source.kernel,
      source.germ,source.source,?_⟩
    intro b z hz
    rw [fixed]
    exact source.price b z hz
  have width' : site.exponent = blockExponent r+2*
      (pricedGridParameters (κ:=Letter) (q:=q) j β basis site.atlas win r m rates K).β := by
    rw [fixed]
    exact width
  let price : ℝ≥0 := ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
  have paid : (price:ℝ)*site.amplitude^(1/40:ℝ) ≤ 3 :=
    (mul_le_mul_of_nonneg_right (show (price:ℝ) ≤ (raw.meanMovement 0:ℝ) from movement)
      (Real.rpow_nonneg site.positive.le _)).trans gate
  rw [← registered_first_share_movement]
  refine registered_reprice_first_mean (q:=q) j β basis site phase wave r m rates K U
    (MaterialGridMeanData.of_broad_physical_error_jets (q:=q) j β basis site phase wave
      r m rates K U U U means src width' loss movement ?_) price (fun _ _ => rfl) paid
  intro a z hz k hk u v
  obtain ⟨f,first,second⟩ := components a z hz k hk u v
  refine ⟨f,(sampling*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖),
    (eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖),?_,first,second⟩
  change _ ≤ ((K.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*(‖u‖*‖v‖)
  have same : (K.meanError 0:ℝ) = portion := by simp [K,registeredFirstMeanShare]
  rw [same,show (1+1/8:ℝ)=9/8 by norm_num,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right split
    (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

#print axioms registered_first_mean_purchased_share

open GlobalEmbedding.Upgrade

set_option maxHeartbeats 78000000 in
/-- Use the same normal field as in the selected primary. At the
first comparison grade N its native price needs the source through
N+1, which lies within the common feedback order. Only the scalar
square of the resulting tariff is charged to the reserved unit. -/
theorem ReachedGaussianPartition.registered_first_mean_normal_from_strain
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) j metric
      (laws (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)
    (U : Fin 2 → Weight) (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (P : QuarticMeanField n M) (budget : 3 ≤ (raw.meanError 0:ℝ))
    (old : ∀ t, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) (U t) (U t) (U t) (0:Fin 2).castSucc))
    (V Z : Weight) (limit : ℕ)
    (d w : Pos) (fine : site.δ ≤ (d:ℝ)) (small : (d:ℝ) ≤ 1) (thin : (d:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w) (B K t : ℝ) (fit : (d:ℝ) ≤ 2*t)
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric limit (R x).packet.window t B K)
    (inside : ∀ a, site.obs a ⊆ CenteredGaussianMenu.sourceInterior site a)
    (C : L → X → ℝ) (nonneg : ∀ a z, z ∈ site.obs a → 0 ≤ C a z) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let D := nativeGridFeedbackDepth n r
    let N := quarticFeedbackBase m D (0:Fin 2).castSucc
    let tariff := fun a z => registeredFourthFieldPrice h (N+1) j site.atlas
      ⟨site.window,site.closed,site.inside⟩ B K (C a z) / (d:ℝ)
    P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
      (registeredPrimaryOpposite site A) (E₀.part i) →
    quarticFeedbackOrder m D ≤ limit →
    (∀ a z, z ∈ site.obs a → ∀ u v : X, ForcingJet (quarticFeedbackOrder m D) d
      (site.chart a).target {z} (fun y => chartTensorField (site.chart a)
        (linearStrain (I:=IM) site.σ site.reference A.weight.field) y u v)
      (C a z*(‖u‖*‖v‖))) →
    (∀ a z, z ∈ site.obs a → (2:ℝ)^N*(tariff a z)^2 ≤ site.amplitude^(9/8:ℝ)) →
    Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
      (registeredWithMean A P) V Z (0:Fin 2).castSucc) := by
  intro A D N tariff placed high strain square
  let M₀ := m+2*D
  have grade : N = M₀+2 := by
    change m+(2-0)*(D+1) = m+2*D+2
    omega
  have enough : M₀+3 ≤ quarticFeedbackOrder m D := by
    change m+2*D+3 ≤ m+5+3*D
    omega
  obtain ⟨Q,field,_,paid,_⟩ := E₀.registered_primary_normal_payment R A rfl M₀ limit
    (enough.trans high) d w fine small thin bumps B K t fit rows inside C nonneg (by
      intro a z hz u v
      have jet := strain a z hz u v
      exact ⟨jet.smooth,jet.smooth.of_le (by simp),jet.budget.2.1,
        fun k hk => jet.budget.2.2 k (hk.trans enough)⟩)
  have same : P = Q := by
    have eq : P.field = Q.field := placed.trans field.symm
    cases P
    cases Q
    dsimp only at eq
    cases eq
    rfl
  refine registered_first_mean_of_normal_bands (q:=q) (raw:=raw) U zero smooth named P 2 1
    (by norm_num <;> exact budget) old M₀ V Z grade.le ?_
  intro a z hz
  have amount : registeredPrimaryMeanPrice site (registeredWithMean A P) M₀ a z ≤ tariff a z := by
    dsimp only [tariff]
    rw [same,grade]
    exact paid a z hz
  have nn : 0 ≤ registeredPrimaryMeanPrice site (registeredWithMean A P) M₀ a z :=
    (norm_nonneg _).trans ((registered_primary_mean_price_le site (registeredWithMean A P)
      M₀ a z _).mp le_rfl).1
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn amount 2)
    (by positivity : 0 ≤ (2:ℝ)^N)).trans (square a z hz)

#print axioms ReachedGaussianPartition.registered_first_mean_normal_from_strain

/-- Changing the neutral field leaves every counted key and its
support intact. In particular no new oscillatory source is charged. -/
def MixedPrimaryCover.registeredWithNormal {L₀ : Site} {A : Weight}
    (c : MixedPrimaryCover L₀ A) (P : QuarticMeanField n M) :
    MixedPrimaryCover L₀ (registeredWithMean A P) :=
  ⟨c.source,c.body,c.primary,c.closed,c.realBody,c.imagBody,c.label,c.countRate,c.loss,c.count⟩

theorem registered_square_pays_movement (site : Site) {N : ℕ} (grade : 2 ≤ N)
    {C : ℝ} (square : (2:ℝ)^N*C^2 ≤ site.amplitude^(9/8:ℝ)) :
    C ≤ (1/2:ℝ)*site.amplitude^(-1/40:ℝ) := by
  have four : (2:ℝ)^2*C^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) grade)
      (sq_nonneg _)).trans (square.trans (Real.rpow_le_one site.positive.le site.small (by norm_num)))
  have half : C ≤ (1/2:ℝ) := by nlinarith [sq_nonneg (C-1/2)]
  have large : (1:ℝ) ≤ site.amplitude^(-1/40:ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (show (-1/40:ℝ) ≤ 0 by norm_num)
  exact half.trans (le_mul_of_one_le_right (by norm_num) large)

#print axioms registered_square_pays_movement

open GlobalEmbedding.Upgrade

set_option maxHeartbeats 54000000 in
/-- Compute the correction before choosing tests or later fields. One
square allowance pays both the first comparison and half the unit
position budget. The other half and the kernel tests refer only to
the original joined table. -/
theorem ReachedGaussianPartition.registered_unit_primary_and_first_mean
    {owner : M → L} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) j metric
      (laws (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)
    (U : Fin 2 → Weight) (zero : ∀ t, (U t).weight.mean = 0)
    (smooth : ∀ t l, ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ ((U t).weight.imagField l))
    (named : ∀ t, (U t).label = sampledPrimaryLabel)
    (budget : 3 ≤ (raw.meanError 0:ℝ))
    (old : ∀ t, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates
      (registeredFirstMeanShare raw 2) (U t) (U t) (U t) (0:Fin 2).castSucc)) :
    let A := (registered_band_weight U).rescaledModes (fun _ => Real.sqrt (1/2:ℝ))
    let D := nativeGridFeedbackDepth n r
    let N := quarticFeedbackBase m D (0:Fin 2).castSucc
    let T := site.withMaterialPhases phase wave
    ∃ P : QuarticMeanField n M,
      P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
        (registeredPrimaryOpposite site A) (E₀.part i) ∧
      (∀ a z, z ∈ (site.chart a).target →
        P.field ((site.chart a).symm z) ∈ Installation.PolarGap.firstJetNormal
          (fderiv ℝ (site.reference ∘ ((site.chart a).symm : X → M)) z)) ∧
      let W := registeredWithMean A P
      (∀ a z, z ∈ site.obs a →
        (2:ℝ)^N*(registeredPrimaryMeanPrice site W (m+2*D) a z)^2 ≤ site.amplitude^(9/8:ℝ)) →
      (∀ a z, z ∈ site.obs a → (∑ l, registeredPrimaryPositionPrice site A m a z l) ≤
        (1/2:ℝ)*site.amplitude^(-1/40:ℝ)) →
      (∀ a z, z ∈ site.obs a → E₀.registeredPrimaryKernelPrice R A a m z ≤
        site.amplitude^(13/8:ℝ)) →
      ∃ primary : PrimaryFeedbackComponents T m 1 1, primary.selected = W ∧
        (∀ a, primary.data.carrier a = (registeredPrimaryCarrierTable T primary.selected a).phase) ∧
        ∀ V Z : Weight, Nonempty (MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw
          primary.selected V Z (0:Fin 2).castSucc) := by
  intro A D N T
  obtain ⟨P,field,normal,install⟩ := E₀.registered_finite_test_normal R A rfl
  refine ⟨P,field,normal,?_⟩
  intro W square position kernel
  have grade : N = m+2*D+2 := by
    change m+(2-0)*(D+1) = m+2*D+2
    omega
  have move (a : L) (z : X) (hz : z ∈ site.obs a) :
      registeredPrimaryMeanPrice site W m a z + (∑ l, registeredPrimaryPositionPrice site A m a z l) ≤
        1 * site.amplitude^(-1/40:ℝ) := by
    let C := registeredPrimaryMeanPrice site W (m+2*D) a z
    have low : registeredPrimaryMeanPrice site W m a z ≤ C :=
      (registered_primary_mean_price_le site W m a z C).mpr
        (((registered_primary_mean_price_le site W (m+2*D) a z C).mp le_rfl).lower_order (by omega))
    have high : C ≤ (1/2:ℝ)*site.amplitude^(-1/40:ℝ) :=
      registered_square_pays_movement site (N:=N) (by omega) (square a z hz)
    exact (add_le_add (low.trans high) (position a z hz)).trans_eq (by ring)
  obtain ⟨primary,selected,carrier⟩ :=
    install m 1 1 move (fun a z hz => by rw [one_mul]; exact kernel a z hz) phase wave
  refine ⟨primary,selected,carrier,?_⟩
  intro V Z
  rw [selected]
  refine registered_first_mean_of_normal_bands (q:=q) (raw:=raw) U zero smooth named P 2 1
    (by norm_num <;> exact budget) old (m+2*D) V Z grade.le ?_
  intro a z hz
  rw [one_mul]
  exact square a z hz

#print axioms ReachedGaussianPartition.registered_unit_primary_and_first_mean

end RegisteredPaidMean

end TwoBandPrices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
