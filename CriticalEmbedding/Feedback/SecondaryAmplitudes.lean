import CriticalEmbedding.Feedback.FourthExitOrders

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

/-- Keep the exact supplied cover, including its attained loss bound. -/
theorem registered_selected_history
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
    (stencil : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box)
    (U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (zero : U.weight.mean = 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a) :
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let R := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m R Q (nativeGridCountRate «ι» n)
    let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis m d R Q (nativeGridCountRate «ι» n)
    let rates := prepaidGridRates (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
      j dual basis r m d R Q (nativeGridCountRate «ι» n) P
    let order := quarticFeedbackSourceOrder m d
    let stage := fun (i : Fin 3) (V : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) =>
      MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (q:=q)
        j dual basis L (R i) (rates i) (quarticFeedbackBase m d i) d U V U i cover
    let source := fun (V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (i : Fin 3) =>
      SelectedMaterialGridForcing (q:=q) j dual basis site phase wave r m raw cost o b box U cover V Z i
    (b:ℝ) ≤ 1 →
    (∀ y, y = blockExponent r ∨ y = blockExponent r + 2*P.β → Real.sqrt (site.amplitude^y) ≤ b) →
    site.exponent = blockExponent r + 2*P.β →
    site.amplitude ≤ prepaidGridCap (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M) j dual basis r m d R Q →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent r ∨ y = blockExponent r + 2*P.β) →
      ∀ a z, z ∈ L.obs a →
        let w : {t : ℝ // 0 < t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        L.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    source U U 0 →
    (∀ s : stage 0 U, MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      SelectedMaterialGridWords (q:=q) j dual basis site phase wave r m raw cost o b box U cover
        (s.output j dual basis) U 1) →
    (∀ (s : stage 0 U) (t : stage 1 (s.output j dual basis)),
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover s →
      MaterialGridReturn j dual basis site phase wave r m raw cost box U cover t →
      (t.output j dual basis).weight.mean = 0 →
      let T := mixedFourthZeroTensor L U (s.output j dual basis) (t.output j dual basis)
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let w : {v : ℝ // 0 < v} := ⟨Real.sqrt (site.amplitude^(blockExponent r)),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
      (∀ a z, z ∈ L.obs a → ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart a).target ∧
        ForcingJet (order 2) w O {z} (A₀⁻¹ • chartTensorField (L.chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M (E n), ob ∈ maximalAtlas 𝓘(ℝ,E n) ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      Nonempty (source (s.output j dual basis) (t.output j dual basis) 2)) →
    Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m inverse cost box U cover) := by
  intro L d Q raw R P book rates order stage source small fits width cap loss velocity
    firstData secondWords fourthData
  obtain ⟨s,hs,t,ht,_,v,hv⟩ := exists_selected_history_with_zero_cubic_mean (q:=q)
    j dual basis site phase wave r m raw cost o b box stencil U cover small fits width cap
    many loss carry velocity firstData zero secondWords
    (fun s t hs ht cubic => fourthData s t hs ht cubic
      (MaterialGridReturn.normalized_fourth_tensor_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2))
      (MaterialGridReturn.normalized_fourth_tensor_regular_of_modes j dual basis site phase wave r m
        raw cost box U cover s t hs ht.1 width cap many loss zero (velocity 2)))
  exact ⟨⟨s,hs,t,ht,v,hv⟩⟩

#print axioms registered_selected_history

end CriticalEmbedding.Convergence

end

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_mean_of_forcing {n m : ℕ} {δ «D» : ℝ} (hp : 0 < δ) (small : δ ≤ 1)
    {w : {t : ℝ // 0 < t}} (fits : δ ≤ w) {z : E n} {O : Set (E n)}
    {f : E n → E (criticalDim n)}
    (paid : ForcingJet (m+3) w O {z} f «D») :
    meanObservationPrice f z m δ ≤ ((m+3:ℕ):ℝ)*«D»*δ^(-1:ℝ) := by
  have one : 1 ≤ ((m+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ m+3)
  have d : 1 ≤ δ^(-1:ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small
      (by norm_num : (-1:ℝ) ≤ 0)
  have nn := paid.budget.2.1
  apply max_le
  · have raw : ‖f z‖ ≤ «D» := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        paid.budget.2.2 0 (Nat.zero_le _) z (mem_singleton z)
    exact raw.trans ((le_mul_of_one_le_left nn one).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans one) nn) d))
  · have each (i : Fin (m+3)) :
        δ^i.val * ‖iteratedFDeriv ℝ i.val (fderiv ℝ f) z‖ ≤ «D»*δ^(-1:ℝ) := by
      rw [norm_iteratedFDeriv_fderiv,Real.rpow_neg hp.le,Real.rpow_one,← div_eq_mul_inv]
      apply (le_div_iff₀ hp).mpr
      rw [mul_right_comm,←pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le fits _) (norm_nonneg _)).trans
        (paid.budget.2.2 (i.val+1) i.isLt z (mem_singleton z))
    calc
      _ ≤ ∑ _i : Fin (m+3), «D»*δ^(-1:ℝ) := Finset.sum_le_sum fun i _ => each i
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,mul_assoc]

theorem registered_fourth_scale {h e d : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (pos : 0 ≤ e) (fine : e ≤ d) :
    ((h^e)^(-3:ℝ)*h^(-(e/32))) * (h^d)^(-1:ℝ) ≤ (h^d)^(-9/2:ℝ) := by
  rw [←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,
    ←Real.rpow_add hp,←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [pos,fine])

/-- A bound on the normalized actual field, at any width covering the
observation scale, suffices to pay the fourth movement. -/
theorem registered_fourth_movement_of_forcing {n m : ℕ} {h e d C J : ℝ}
    (hp : 0 < h) (small : h ≤ 1) (pos : 0 ≤ e) (fine : e ≤ d)
    (gate : ((m+3:ℕ):ℝ)*C*h^(1/40:ℝ) ≤ J)
    {w : {t : ℝ // 0 < t}} (fits : h^d ≤ w)
    {z : E n} {O : Set (E n)} (op : IsOpen O) (hit : z ∈ O)
    (f : E n → E (criticalDim n)) :
    let A₀ := (h^e)^(-3:ℝ)*h^(-(e/32))
    ForcingJet (m+3) w O {z} (A₀⁻¹ • f) C →
    meanObservationPrice f z m (h^d) ≤ J*h^(-(1/40:ℝ))*(h^d)^(-9/2:ℝ) := by
  intro A₀ normalized
  have positive : 0 < A₀ := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) _)
    (Real.rpow_pos_of_pos hp _)
  have original : ForcingJet (m+3) w O {z} f (A₀*C) := by
    have jet := ForcingJet.scale op (singleton_subset_iff.mpr hit) A₀ normalized
    change ForcingJet (m+3) w O {z} (A₀ • (A₀⁻¹ • f)) (|A₀| * C) at jet
    rwa [smul_smul,mul_inv_cancel₀ positive.ne',one_smul,abs_of_pos positive] at jet
  have δp := Real.rpow_pos_of_pos hp d
  have δ1 := Real.rpow_le_one hp.le small (pos.trans fine)
  have raw := registered_mean_of_forcing δp δ1 fits original
  have bill : ((m+3:ℕ):ℝ)*C ≤ J*h^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg hp.le,←div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr gate
  refine raw.trans ?_
  calc
    _ = ((m+3:ℕ):ℝ)*C*(A₀*(h^d)^(-1:ℝ)) := by ring
    _ ≤ ((m+3:ℕ):ℝ)*C*(h^d)^(-9/2:ℝ) :=
      mul_le_mul_of_nonneg_left (registered_fourth_scale hp small pos fine)
        (mul_nonneg (Nat.cast_nonneg _) normalized.budget.2.1)
    _ ≤ _ := mul_le_mul_of_nonneg_right bill (Real.rpow_nonneg δp.le _)

#print axioms registered_fourth_movement_of_forcing

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Smoothing
open scoped ContDiff Topology

def secondaryAmplitude (h : ℝ) : ℝ := h^(4097/4096:ℝ)

variable {n r : ℕ}

/-- The new amplitude is only used to read the existing sampling laws.
Both angular and radial tests keep their old numerical thresholds. -/
def PhysicalFeedbackParameters.secondary (P : PhysicalFeedbackParameters n r) :
    PhysicalFeedbackParameters n r where
  β := (4096/4097:ℝ)*P.β
  η := (4096/4097:ℝ)*P.η
  beta_pos := mul_pos (by norm_num) P.beta_pos
  eta_pos := mul_pos (by norm_num) P.eta_pos
  fine_width := by linarith only [P.beta_pos, P.fine_width]
  determinant_loss := by
    have h : 0 ≤ (n:ℝ)*P.β := mul_nonneg (Nat.cast_nonneg n) P.beta_pos.le
    linarith only [P.eta_pos,h,P.determinant_loss]

theorem secondaryAmplitude_angular {h : ℝ} (pos : 0 < h)
    (P : PhysicalFeedbackParameters n r) :
    secondaryAmplitude h ^ P.secondary.β = h^P.β ∧
    secondaryAmplitude h ^ P.secondary.η = h^P.η ∧
    secondaryAmplitude h ^ P.secondary.detLoss = h^P.detLoss ∧
    secondaryAmplitude h ^ blockExponent r = h^(blockExponent r + 2*fourthExitSlope r) := by
  simp only [secondaryAmplitude,PhysicalFeedbackParameters.detLoss,
    PhysicalFeedbackParameters.secondary,fourthExitSlope,← Real.rpow_mul pos.le]
  refine ⟨?_,?_,?_,?_⟩ <;> congr 1 <;> ring

/-- The same chart and phase table read the smaller physical cells. -/
def MixedPhysicalSite.secondary {κ «ι» M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (L : MixedPhysicalSite κ «ι» n M) (r : ℕ) :
    MixedPhysicalSite κ «ι» n M :=
  { L with
    amplitude := secondaryAmplitude L.amplitude
    exponent := blockExponent r
    positive := Real.rpow_pos_of_pos L.positive _
    small := Real.rpow_le_one L.positive.le L.small (by norm_num : (0:ℝ) ≤ 4097/4096)
    exponent_nonneg := (blockExponent_pos r).le
    exponent_small := (blockExponent_le r).trans (by norm_num) }

theorem MixedPhysicalSite.secondary_width {κ «ι» M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] (L : MixedPhysicalSite κ «ι» n M)
    (P : PhysicalFeedbackParameters n r) :
    (L.secondary r).δ = L.amplitude ^ (blockExponent r + 2*fourthExitSlope r) ∧
    (L.secondary r).amplitude ^ P.secondary.β = L.amplitude ^ P.β ∧
    (L.secondary r).amplitude ^ P.secondary.detLoss = L.amplitude ^ P.detLoss ∧
    (L.secondary r).δ ≤ L.amplitude ^ (blockExponent r + 2*P.β) := by
  obtain ⟨angular,_,loss,width⟩ := secondaryAmplitude_angular L.positive P
  exact ⟨width,angular,loss,width.le.trans (fourthExitSlope_width P L.positive L.small)⟩

/-- When the first letter is fastest, the distinguished mixed
coefficient charges the small second letter twice. -/
theorem fourthExitSlope_pair_loss {η : ℝ} (hη : η ≤ blockExponent r/8192) :
    4*fourthExitSlope r + η ≤ physicalFeedbackMargin r / 4 := by
  unfold fourthExitSlope physicalFeedbackMargin
  linarith only [hη,blockExponent_pos r]

theorem fourthExitSlope_pair_power {h : ℝ} (hp : 0 < h) (r : ℕ) (η : ℝ) :
    (h^(2*fourthExitSlope r))^2 * h^η = h^(4*fourthExitSlope r + η) := by
  rw [pow_two,← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  ring

#print axioms PhysicalFeedbackParameters.secondary
#print axioms secondaryAmplitude_angular
#print axioms MixedPhysicalSite.secondary_width
#print axioms fourthExitSlope_pair_loss
#print axioms fourthExitSlope_pair_power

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
open Installation.PolarGap

variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {r : ℝ}

/-- The secondary scale preserves the physical chart, center, row,
Haar packet, two cutoffs, original demand and their proofs. -/
def OriginalSpatialSiteRoom.secondary {Hh : Type*} {i : L} {x : M}
    {laws : Hh → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (NativeMarkSource 96 k)}
    (R : OriginalSpatialSiteRoom (h:=h) site i tensor metric laws bodies r x) (stage : ℕ) :
    OriginalSpatialSiteRoom (h:=h) (site.secondary stage) i tensor metric laws bodies r x :=
  ⟨R.center,R.normal,R.material,R.inside,R.tensor_eq,R.metric_eq,R.packet,R.sample_eq,
   R.forcing,R.radius,R.positive,R.subset,R.signed,R.source,R.haar,R.compact,
   ⟨R.ground.gate,R.ground.smoothGate,R.ground.gateSupport,R.ground.signedDomain,
    R.ground.openSignedDomain,R.ground.gateInside,R.ground.domainInside,R.ground.signed,
    R.ground.plateau,R.ground.cut,R.ground.smoothCut,R.ground.compactCut,
    R.ground.cutSupport,R.ground.unitCut,R.ground.compactCenter⟩⟩

variable {owner : M → L} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)

/-- The original partition itself supplies the secondary rooms. -/
def ReachedGaussianPartition.secondary (E₀ : ReachedGaussianPartition R) (stage : ℕ) :
    ReachedGaussianPartition (fun x ↦ (R x).secondary stage) :=
  ⟨E₀.labels,E₀.width,E₀.gap,E₀.positiveGap,E₀.buffer,E₀.gap_le,E₀.covers,E₀.part,
    E₀.subordinate,E₀.sum,E₀.charts,E₀.prices,E₀.amplitudeBase,E₀.squares⟩

theorem ReachedGaussianPartition.secondary_bumps (E₀ : ReachedGaussianPartition R)
    (stage : ℕ) {w : ℝ} (bumps : E₀.PhysicalBumps R w) :
    (E₀.secondary R stage).PhysicalBumps (fun x ↦ (R x).secondary stage) w :=
  bumps

#print axioms OriginalSpatialSiteRoom.secondary
#print axioms ReachedGaussianPartition.secondary
#print axioms ReachedGaussianPartition.secondary_bumps

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
