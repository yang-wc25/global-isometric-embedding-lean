import CriticalEmbedding.Feedback.InitialMeanCosts
import CriticalEmbedding.Feedback.RadialPrimaryInstallation

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Row" => κ →₀ ℤ

/-- Only equal or opposite formal characters contribute. The formula
retains duplicate positions carrying the same formal label. -/
theorem fourth_gram_resonant_slots {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Row) (kb : LiftedWeightCarriers pb Row)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    formalTrigMean (physicalGramCoefficients ka kb e z u v) =
      ∑ i, ∑ j,
        let x := realVelocityCoefficients pa e z u i
        let y := realVelocityCoefficients pb e z v j
        (if ka.slotLabel i = kb.slotLabel j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
        (if ka.slotLabel i+kb.slotLabel j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0) := by
  classical
  rw [physicalGramCoefficients_mean]
  simp [Fintype.sum_sum_type,jointVelocityLabels,jointLeftVelocity,jointRightVelocity] <;>
    congr! 24 <;> first | exact Subsingleton.elim _ _ | rfl

/-- The ordered primary/cubic contribution contains only the exact signed
primary characters. The two mean slots have disappeared. -/
theorem fourth_primary_cubic_slots
    (L : MixedPhysicalSite κ «ι» n M) (A C : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover L A) (primaryMean : A.weight.mean = 0)
    (a : «ι») (z u v : X) (hz : z ∈ (L.chart a).target) :
    let p := fun W : MixedPhysicalWeight κ n M ↦
      WeightCarrierTable.integer W.weight W.label (L.phase a) (L.wavelength a)
    let k := fun W : MixedPhysicalWeight κ n M ↦ W.carriers (L.phase a) (L.wavelength a)
    formalTrigMean (physicalGramCoefficients (k A) (k C) (L.chart a) z u v) =
      ∑ i : Fin A.weight.count, ∑ j : Fin C.weight.count,
        let x := realVelocityCoefficients (p A) (L.chart a) z u (some i)
        let y := realVelocityCoefficients (p C) (L.chart a) z v (some j)
        (if A.label i = C.label j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
        (if A.label i+C.label j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0) := by
  classical
  intro p k
  have nonzero (i : Fin A.weight.count) : (k A).label i ≠ 0 := by
    change A.label i ≠ 0
    intro zero
    have read := DFunLike.congr_fun zero (cover.primary i)
    rcases cover.label i with plus | minus
    · simpa only [plus,Finsupp.single_eq_same,Finsupp.zero_apply,one_ne_zero] using read
    · simpa [minus] using read
  have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart a) (L.center a) L.scale
  have primaryZero : realVelocityCoefficients (p A) (L.chart a) z u none = (0,0) := by
    have deriv := fderiv_chart_repr_apply (0 : M → Y) (L.chart a) he hz
      (mdifferentiableAt_const : MDifferentiableAt IM 𝓘(ℝ,Y) (0 : M → Y) ((L.chart a).symm z)) u
    change fderiv ℝ (fun _ : X ↦ (0 : Y)) z u = weightChartVelocity (L.chart a) (0 : M → Y) z u at deriv
    have vanishes : weightChartVelocity (L.chart a) (0 : M → Y) z u = 0 := by
      simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply] using deriv.symm
    apply Prod.ext <;> ext j <;>
      simp [realVelocityCoefficients,weightFourierVelocity,weightPhaseSlot,weightRealSlot,weightImagSlot,
        primaryMean,vanishes,demodulatedVelocity]
  let G (i : Option (Fin A.weight.count)) (j : Option (Fin C.weight.count)) :=
    let x := realVelocityCoefficients (p A) (L.chart a) z u i
    let y := realVelocityCoefficients (p C) (L.chart a) z v j
    (if (k A).slotLabel i = (k C).slotLabel j then (inner ℝ x.1 y.1+inner ℝ x.2 y.2)/2 else 0)+
    (if (k A).slotLabel i+(k C).slotLabel j = 0 then (inner ℝ x.1 y.1-inner ℝ x.2 y.2)/2 else 0)
  have row (j) : G none j = 0 := by simp [G,primaryZero]
  have col (i) : G (some i) none = 0 := by
    have h : (k A).slotLabel (some i) ≠ (k C).slotLabel none := nonzero i
    have h' : (k A).slotLabel (some i)+(k C).slotLabel none ≠ 0 := by
      change (k A).label i + 0 ≠ 0
      rw [add_zero]
      exact nonzero i
    simp only [G,if_neg h,if_neg h',zero_add]
  rw [fourth_gram_resonant_slots]
  change (∑ i, ∑ j, G i j) = ∑ i, ∑ j, G (some i) (some j)
  simp only [Fintype.sum_option,row,col,Finset.sum_const_zero,zero_add,add_zero]

#print axioms fourth_primary_cubic_slots

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» J S F M : Type*} {n q : ℕ} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype J] [DecidableEq J]
  {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
  {basis : Module.Basis J ℝ F} {«D» : MixedIntegerWord κ «ι» S F n q}
  {e : OpenPartialHomeomorph M (E n)} {G : M → E (criticalDim n)}
  {μ h : ℝ} {rates : MixedInverseRates} {N : ℕ}

/-- The determinant paid on the current word controls the actual mixed
inverse throughout its solving domain. -/
theorem MixedIntegerWord.purchased_mixed_bijective
    (raw : rates.words j β basis «D» e G μ h N)
    (positive : 0 < «D».determinant) (z : E n) (hz : z ∈ «D».domain) :
    Bijective ((«D».geometry j e G μ h).mixed z) := by
  let ξ := «D».xi (h^«D».exponent) z
  let A := normedMixedStressPencil j («D».B z) ξ
  let c := «D».kernel
  have here : z ∈ c.domain := raw.inKernel hz
  apply integerFeedback_bijective_of_reading β basis (c.fiberEquiv z here) A
  have same : (fun i l ↦ A (β l) (c.fiberEquiv z here (basis i)) : Matrix J J ℝ) =
      fun i l ↦ coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)
        (β l) (c.inclusion z (basis i)) := by
    funext i l
    change mixedStressCovector j ξ (β l) (c.fiberEquiv z here (basis i) : S) =
      mixedStressCovector j ξ (β l) (c.inclusion z (basis i))
    rw [c.inclusion_eq z here (basis i)]
  rw [same]
  exact abs_pos.mp (positive.trans_le (raw.det z hz))

/-- The purchased finite inverse sends a homogeneous principal on its
whole solving chart to the zero pair of physical fields. This includes
every lower transport and both zero extensions. -/
theorem MixedIntegerWord.purchased_homogeneous_mode_zero
    (raw : rates.words j β basis «D» e G μ h N)
    (positive : 0 < «D».determinant) {m depth : ℕ} {C K : ℝ}
    (paid : «D».sourcePlaced j e G m depth μ h C K)
    (homogeneous : ∀ z ∈ «D».domain, ∀ u v, integerReturnPrincipal j «D».forcing u v z = 0) :
    paid.some.mode.realField = 0 ∧ paid.some.mode.imagField = 0 := by
  classical
  let geo := «D».geometry j e G μ h
  let pos := geo.positions «D».forcing «D».carrier
  have inj (z) (hz : z ∈ «D».domain) : Injective (geo.mixed z) :=
    (MixedIntegerWord.purchased_mixed_bijective raw positive z hz).injective
  have zero (z) (hz : z ∈ «D».domain) : «D».forcing.1 z = 0 ∧ «D».forcing.2 z = 0 :=
    integerReturnPrincipal_zero_at j «D».forcing z (homogeneous z hz)
  have vanish (d : ℕ) (z) (hz : z ∈ «D».domain) : (pos d).1 z = 0 ∧ (pos d).2 z = 0 :=
    geo.positions_zero_on «D».forcing «D».carrier «D».domain raw.openDomain inj zero d z hz
  have placed (P : Fin (depth+1) → E n → E (criticalDim n))
      (off : ∀ i z, z ∈ «D».domain → P i z = 0) :
      integerReturnPlace e «D».domain (∑ i, P i) = 0 := by
    funext x
    rw [integerReturnPlace_apply]
    split_ifs with hx
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦ off i _ hx.2
    · rfl
  constructor
  · rw [paid.some.realPlacement]
    exact placed (fun i ↦ (pos i.val).1) (fun i z hz ↦ (vanish i.val z hz).1)
  · rw [paid.some.imagPlacement]
    exact placed (fun i ↦ (pos i.val).2) (fun i z hz ↦ (vanish i.val z hz).2)

#print axioms MixedIntegerWord.purchased_mixed_bijective
#print axioms MixedIntegerWord.purchased_homogeneous_mode_zero

end CriticalEmbedding.Convergence

end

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

/-- The first source is bought at loss zero. Its actual coefficient is
read from the row prices below. The second mean and all three determinant
prices are left unchanged. -/
def registeredCalibratedSeed (base : NativeGridSeedCosts) : NativeGridSeedCosts :=
  { base with
    mean := fun i => if i = 0 then {base.mean i with loss := 0} else base.mean i
    meanError := fun i => if i = 0 then max (base.meanError i) ⟨3, by norm_num⟩ else base.meanError i }

theorem registered_calibrated_seed_paid (base : NativeGridSeedCosts) :
    let cost := registeredCalibratedSeed base
    (cost.mean 0).loss = 0 ∧ cost.mean 1 = base.mean 1 ∧
    cost.determinant = base.determinant ∧
    ∀ eps : ℝ, eps ≤ 1 → 2*eps+eps ≤ (cost.meanError 0 : ℝ) := by
  intro cost
  refine ⟨?_,?_,rfl,?_⟩
  · simp only [cost,registeredCalibratedSeed,ite_true]
  · simp only [cost,registeredCalibratedSeed,if_neg (by decide : (1 : Fin 2) ≠ 0)]
  · intro eps small
    have fee : (⟨3,by norm_num⟩ : ℝ≥0) ≤ cost.meanError 0 := by
      simp only [cost,registeredCalibratedSeed,ite_true]
      exact le_max_right _ _
    have price : (3:ℝ) ≤ (cost.meanError 0 : ℝ) := fee
    exact (show 2*eps+eps ≤ (3:ℝ) by linarith only [small]).trans price

/-- The first ceiling uses only the four prices at zero. Later ceilings
may use the actual returned prices. A positive amplitude cap and a mass
coefficient can both be accommodated without changing the first ceiling. -/
theorem registered_calibrated_ceilings
    (cap : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v})
    (weight : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (A₀ B₀ u₀ v₀ : ℝ) :
    ∃ tolerance : ℝ, 0 < tolerance ∧ tolerance ≤ (cap 0 A₀ B₀ u₀ v₀ : ℝ) ∧
      ∀ A B u v : ℕ → ℝ, A 0 = A₀ → B 0 = B₀ → u 0 = u₀ → v 0 = v₀ →
        ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) ∧ ceiling 0 = tolerance ∧
          ∀ k, ceiling k ≤ 1 ∧ ceiling k ≤ (cap k (A k) (B k) (u k) (v k) : ℝ) ∧
            |weight k (A k) (B k) (u k) (v k)| * ceiling k ≤ 1 := by
  let bound (k : ℕ) (a b s t : ℝ) :=
    min 1 (min (cap k a b s t : ℝ) (1+|weight k a b s t|)⁻¹)
  have pos (k : ℕ) (a b s t : ℝ) : 0 < bound k a b s t :=
    lt_min zero_lt_one (lt_min (cap k a b s t).property
      (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))))
  have fits (k : ℕ) (a b s t : ℝ) : bound k a b s t ≤ (cap k a b s t : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨_,pos 0 A₀ B₀ u₀ v₀,fits 0 A₀ B₀ u₀ v₀,?_⟩
  intro A B u v hA hB hu hv
  refine ⟨fun k => bound k (A k) (B k) (u k) (v k),fun k => pos k _ _ _ _,?_,?_⟩
  · rw [hA,hB,hu,hv]
  · intro k
    let W := |weight k (A k) (B k) (u k) (v k)|
    have hW : 0 ≤ W := abs_nonneg _
    have hD : 0 < 1+W := add_pos_of_pos_of_nonneg zero_lt_one hW
    have room : bound k (A k) (B k) (u k) (v k) ≤ (1+W)⁻¹ :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min_le_left _ _,fits k _ _ _ _,?_⟩
    exact (mul_le_mul_of_nonneg_left room hW).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : W ≤ 1+W)
        (inv_pos.mpr hD).le).trans_eq (mul_inv_cancel₀ hD.ne'))

theorem registered_material_ceilings
    (cap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v})
    (weight : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (A₀ B₀ u₀ v₀ w₀ : ℝ) :
    ∃ tolerance : ℝ, 0 < tolerance ∧ tolerance ≤ (cap 0 A₀ B₀ u₀ v₀ w₀ : ℝ) ∧
      ∀ A B u v w : ℕ → ℝ, A 0 = A₀ → B 0 = B₀ → u 0 = u₀ → v 0 = v₀ → w 0 = w₀ →
        ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k) ∧ ceiling 0 = tolerance ∧
          ∀ k, ceiling k ≤ 1 ∧ ceiling k ≤ (cap k (A k) (B k) (u k) (v k) (w k) : ℝ) ∧
            |weight k (A k) (B k) (u k) (v k) (w k)| * ceiling k ≤ 1 := by
  let bound (k : ℕ) (a b s t z : ℝ) :=
    min 1 (min (cap k a b s t z : ℝ) (1+|weight k a b s t z|)⁻¹)
  have pos (k : ℕ) (a b s t z : ℝ) : 0 < bound k a b s t z :=
    lt_min zero_lt_one (lt_min (cap k a b s t z).property
      (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))))
  have fits (k : ℕ) (a b s t z : ℝ) : bound k a b s t z ≤ (cap k a b s t z : ℝ) :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨_,pos 0 A₀ B₀ u₀ v₀ w₀,fits 0 A₀ B₀ u₀ v₀ w₀,?_⟩
  intro A B u v w hA hB hu hv hw
  refine ⟨fun k => bound k (A k) (B k) (u k) (v k) (w k),fun k => pos k _ _ _ _ _,?_,?_⟩
  · rw [hA,hB,hu,hv,hw]
  · intro k
    let W := |weight k (A k) (B k) (u k) (v k) (w k)|
    have hW : 0 ≤ W := abs_nonneg _
    have hD : 0 < 1+W := add_pos_of_pos_of_nonneg zero_lt_one hW
    have room : bound k (A k) (B k) (u k) (v k) (w k) ≤ (1+W)⁻¹ :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min_le_left _ _,fits k _ _ _ _ _,?_⟩
    exact (mul_le_mul_of_nonneg_left room hW).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : W ≤ 1+W)
        (inv_pos.mpr hD).le).trans_eq (mul_inv_cancel₀ hD.ne'))

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

/-- This parameter is available immediately after choosing the grade,
before reserving the degree, angular slots and their positive masses. -/
def registeredCalibratedStart
    (k m : ℕ) (early : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s}) : PhysicalFeedbackParameters n k :=
  pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m early
    (calibratedSpatialMomentGaussianSeedCosts (registeredCalibratedSeed base) atlas geometry k m
      1 1 (fun _ : Unit => d) (fun _ : Unit => power) 1 1 1 1)

/-- Real inverse prices may arrive after the degree. The same calibrated
spatial loss and the same two mean losses give the entire selected parameter. -/
theorem registered_calibrated_start_eq
    (k m : ℕ) (early rates : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s}) :
    let cost := registeredCalibratedSeed base
    let fixed := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    ∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates
        (calibratedSpatialMomentGaussianSeedCosts cost atlas geometry k m N nodes
          (fun _ : Unit => d) (fun _ : Unit => power) mass intensity shape frequency) = fixed := by
  intro cost fixed N nodes mass intensity shape frequency
  dsimp only [fixed,registeredCalibratedStart,pricedGridParameters]
  apply original_native_grid_parameters_of_losses
    (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis k m
  · intro i
    rfl
  · rfl
  · rfl
  · intro i
    rfl

/-- The actual source and both movement quotes are read before choosing
the amplitude cap. The determinant prices agree with the row return. -/
theorem registered_calibrated_first_purchase
    (k m : ℕ) (early rates : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s})
    (grade mult nodes : ℕ) (source position speed mass intensity shape frequency : ℝ≥0)
    (fraction : {s : ℝ // 0 < s}) :
    let cost := registeredCalibratedSeed base
    let fixed := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    let purchased := originalFirstMeanSeedCosts cost grade source position speed
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased atlas geometry k m mult nodes
      (fun _ : Unit => d) (fun _ : Unit => power) mass intensity shape frequency
    pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates raw = fixed ∧
    raw.determinant = cost.determinant ∧ (raw.mean 0).loss = 0 ∧
    source ≤ (raw.mean 0).coefficient ∧ position ≤ (raw.mean 0).coefficient ∧
    speed ≤ (raw.mean 0).coefficient ∧
    ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 ∧
    (∀ eps : ℝ, eps ≤ 1 → 2*eps+eps ≤ (raw.meanError 0:ℝ)) ∧
    0 < pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates raw fraction := by
  intro cost fixed purchased raw
  have seed := registered_calibrated_seed_paid base
  have buy := originalFirstMeanSeedCosts_paid cost grade source position speed
  have late := registered_calibrated_start_eq (q:=q) tensor dual basis geometry k m early rates
    base d power mult nodes mass intensity shape frequency
  refine ⟨?_,rfl,seed.1,buy.1,buy.2.1,buy.2.2.1,buy.2.2.2.1,seed.2.2.2,?_⟩
  · exact (original_calibrated_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=q)
      tensor dual basis atlas geometry k m rates purchased cost (fun _ : Unit => d)
      (fun _ : Unit => power) (fun _ => rfl) mult nodes mult nodes
      mass intensity shape frequency mass intensity shape frequency).trans late
  · exact (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry
      k m rates raw fraction).1

/-- Specialize the grid cap to the very same row price, fine and
coarse density tables, source order and slot count as the receiver.
Neither the amplitude nor the selected Gaussian partition is an input. -/
def registeredFirstReceiverCap
    (h k m count slots : ℕ) (rates : Fin 3 → MixedInverseRates) (base : NativeGridSeedCosts)
    (d : ℕ) (power : {s : ℝ // 0 < s}) (meanPosition meanVelocity : ℝ≥0)
    (rate value capMass joint : ℝ) (positive : 0 < rate) (mpos : 1 ≤ capMass)
    (B K : ℝ) (fee : ℕ → ℝ × ℝ) (fraction : {s : ℝ // 0 < s}) : {v : ℝ // 0 < v} :=
  let depth := nativeGridFeedbackDepth n k
  let p := depth-520
  let N := quarticFeedbackBase m depth (0:Fin 2).castSucc
  let H₀ := quarticFeedbackOrder m depth
  let μcap : ℝ≥0 := ⟨capMass,zero_le_one.trans mpos⟩
  let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
  let intensity : ℝ≥0 := ⟨Real.sqrt ((μcap:ℝ)*physicalDensityPolynomialFee p 0 fee),Real.sqrt_nonneg _⟩
  let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice atlas geometry (H₀+1)*
    ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
  let pre := registeredFirstSourcePrice h tensor atlas geometry p N count
    rate value capMass joint positive B K fee
  let purchased := originalFirstMeanSeedCosts (registeredCalibratedSeed base) N
    pre.toNNReal meanPosition meanVelocity
  let raw := calibratedSpatialMomentGaussianSeedCosts purchased atlas geometry k m
    (physicalMaterialOverlap (n:=n) M L*count) slots (fun _ : Unit => d) (fun _ : Unit => power)
    mass intensity tariff.toNNReal value.toNNReal
  ⟨_,(pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry
    k m rates raw fraction).1⟩

/-- Use the chosen tolerance also as the initial upper bound. The
actual exit then enters the same ceiling at every positive stage. -/
theorem RegisteredFailedStage.entered_registered_ceiling
    {chosen : PhysicalTransferBlocks atlas}
    {centers : L → CriticalEmbedding.E n} {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fout : M → CriticalEmbedding.E (criticalDim n)}
    {σ : ℝ} {β : ℕ → ℝ} {h₀ room tolerance : ℝ} {positive : 0 < room}
    {caps ceiling : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout σ β h₀ room
      (finiteExitCap atlas chosen caps room positive))
    (upper : h₀ ≤ tolerance) (zero : ceiling 0 = tolerance)
    (successor : ∀ k, k ≠ 0 → caps k ≤ ceiling k) :
    failed.state.amplitude ≤ ceiling failed.stage := by
  by_cases atZero : failed.stage = 0
  · rw [atZero,zero]
    exact failed.initial.trans upper
  · exact failed.exit.trans ((finiteExitCap_le_uniform atlas chosen caps room positive failed.stage).trans
      ((min_le_left _ _).trans (successor failed.stage atZero)))

#print axioms registeredFirstReceiverCap
#print axioms RegisteredFailedStage.entered_registered_ceiling
#print axioms registered_calibrated_seed_paid
#print axioms registered_calibrated_ceilings
#print axioms registered_calibrated_start_eq
#print axioms registered_calibrated_first_purchase

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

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
open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

/-- Use a single reserved exponent for all later estimates. An arbitrary
finite quote, including the sum of several fees, is paid at the failed
stage whenever its remaining power is at least one fortieth. -/
theorem registered_power_reserve {h u «D» : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (big : 1 ≤ «D») (price : «D»*u ≤ 1)
    (weighted : ∀ W mass : ℝ, 0 ≤ W → W * u ≤ 1 → mass ≤ W*h^(-(17/20:ℝ)) →
      mass*h^(7/8:ℝ) ≤ u) :
    ∀ cost gain : ℝ, cost ≤ «D» → 1/40 ≤ gain → cost*h^gain ≤ u := by
  have nn : 0 ≤ «D» := zero_le_one.trans big
  have paid := weighted «D» («D»*h^(-(17/20:ℝ))) nn price le_rfl
  rw [mul_assoc,← Real.rpow_add hp,show -(17/20:ℝ)+7/8=1/40 by norm_num] at paid
  intro cost gain under margin
  exact (mul_le_mul_of_nonneg_right under (Real.rpow_pos_of_pos hp _).le).trans
    ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small margin) nn).trans paid)

#print axioms registered_power_reserve

attribute [local instance 2500] registeredRootRiemannianENorm

/-- If no embedding exists, the registered selection fails even after
booking any desired finite function of the actual four prices. The
first tolerance is fixed before the choice of initial allowance.
Every later tolerance is determined before selecting the centers. -/
def RegisteredRadialData.FailureAtPricesUsing (route : RegisteredExitRule n)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames data.inventory) (atlas:=atlas)
      (g:=metric) (spray:=data.live) (q:=data.p) (fields:=data.fields) (registeredMaterialTensor n) data.b chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius → ∀ comparison velocity : ℕ → ℝ≥0,
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen comparison velocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (parAt : ∀ k, PhysicalFeedbackParameters n k) (required : ℕ → ℝ),
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : (↥data.indices), Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧
    ∀ K : ℝ, 0 ≤ K →
    ∀ (costs : ℕ → NativeGridSeedCosts) (charges : RegisteredRadialCharges)
      (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance metric atlas mc ∧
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
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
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
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw' data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code data.weight (fun _ _=>1)
          data.B' data.p (fun i x=>(data.fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          metric (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:(↥data.indices),Fintype.card (bank.Label o true)) ∧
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
            ((G i).labels z a).1 ((G i).labels z a).2
abbrev RegisteredRadialData.FailureAtEveryPrice {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) : Prop :=
  RegisteredRadialData.FailureAtPricesUsing (registeredOriginalExit n) data

/-- Choose the initial tolerance using only the first quote, then allow
each successor tolerance to read the prices of its own installed chart. -/
theorem RegisteredRadialData.failure_at_every_price_using (route : RegisteredExitRule n)
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PivotInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    RegisteredRadialData.FailureAtPricesUsing route data := by
  classical
  have old := OriginalRadialPrimaryInstallationAt.registered_paid_obstruction_with_immersion_at_using route
    (keepPivot:=true) (r:=data.radius) (tol:=data.tolerance)
    (chart:=fun i : ↥data.indices => i.val) (basis₀:=data.b) (g:=target) (dist:=distance)
    (hh:=data.hh) (seed:=data.seed) (core:=data.core) (copies:=data.copies)
    (live:=data.live) (p:=data.p) (rawSmooth:=data.smoothRaw)
    (atlas:=data.preferredAtlas) (fields:=data.fields) pivot data.unitCut data.bounds.1 data.bounds.2.1
    hdist absent (fun _ => (17/20:ℝ)) (fun _ => by norm_num)
  unfold RegisteredRadialData.FailureAtPricesUsing
  intro atlas chart r tol
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := old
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
  intro K hK costs charges W limit upperBound hUpper
  obtain ⟨first,positive₀,_,cut⟩ := registered_calibrated_ceilings limit W
    (max 1 (tol+quote.Kfast+quote.η)) quote.K quote.initialSlowFee quote.initialJointFee
  obtain ⟨mc,hmc,metric,respond⟩ := ask K first hK positive₀ costs charges upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,requested,upper,Fout,e,widthSmall,slope,sp,so,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,schedule⟩ := respond request req
  refine ⟨hp,h1,requested,upper,Fout,e,widthSmall,slope,sp,so,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,?_⟩
  obtain ⟨ceiling,ceilingPos,zero,bound⟩ :=
    cut rowCost inverseCost slow joint rowZero inverseZero feesAtZero.2 feesAtZero.1
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos zero
  refine ⟨ceiling,fun k => ⟨ceilingPos k,bound k⟩,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,atStage⟩ := atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  let debit := |W k (rowCost k) (inverseCost k) (slow k) (joint k)|
  have fit : max 1 debit * ceiling k ≤ 1 := by
    rcases le_total 1 debit with bigger | smaller
    · rw [max_eq_right bigger]
      exact (bound k).2.2
    · rw [max_eq_left smaller,one_mul]
      exact (bound k).1
  have spend := registered_power_reserve state.positive state.small.le (le_max_left 1 debit)
    fit atStage.2.1
  have entered : h ≤ ceiling k := by
    simpa only [Real.rpow_one,one_mul] using
      spend 1 1 (le_max_left _ _) (by norm_num)
  exact ⟨atStage.1,entered,spend,atStage.2.2⟩

#print axioms RegisteredRadialData.failure_at_every_price_using

theorem RegisteredRadialData.failure_at_every_price
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PivotInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    data.FailureAtEveryPrice := by
  exact RegisteredRadialData.failure_at_every_price_using (registeredOriginalExit n) data pivot hdist absent

#print axioms RegisteredRadialData.failure_at_every_price

/-- A counterexample supplies one registered book at
every finite stage price, including its enlarged pivot radius. -/
theorem _root_.CriticalEmbedding.Endpoint.registered_obstruction_for_original_metric
    (target : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) := ⟨target.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal
    ∃ data : RegisteredRadialData target distance, data.PivotInstallation ∧ data.FailureAtEveryPrice := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) := ⟨target.toRiemannianMetric⟩
  obtain ⟨data,pivot⟩ := Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot target dimension
  exact ⟨data,pivot,data.failure_at_every_price pivot rfl absent⟩

#print axioms CriticalEmbedding.Endpoint.registered_obstruction_for_original_metric

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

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

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

/-- Keep the observed mesh entry beside the actual first receiver cap. -/
def registeredGridAndMeshCap {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (spectral determinant gridCap : {s : ℝ // 0 < s}) : {s : ℝ // 0 < s} :=
  let entry := exists_original_charged_radial_mesh_entry atlas geometry par spectral determinant
  ⟨min (gridCap:ℝ) entry.choose,lt_min gridCap.property entry.choose_spec.1⟩

theorem registered_grid_and_mesh_paid {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (spectral determinant gridCap : {s : ℝ // 0 < s}) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (registeredGridAndMeshCap geometry par spectral determinant gridCap : ℝ)) :
    h ≤ (gridCap:ℝ) ∧ OriginalChargedRadialMeshAt atlas geometry par spectral determinant h hp := by
  let entry := exists_original_charged_radial_mesh_entry atlas geometry par spectral determinant
  have both : h ≤ min (gridCap:ℝ) entry.choose := small
  exact ⟨both.trans (min_le_left _ _),entry.choose_spec.2.2 h hp (both.trans (min_le_right _ _))⟩

/-- The two fees are those of the full-radius packet choice. The
reserved mass and counts are the ones returned by the installation. -/
theorem registered_calibrated_mixed_charges
    (grade : ℕ → ℕ) (early : ℕ → Fin 3 → MixedInverseRates) (base : ℕ → NativeGridSeedCosts)
    (dᵥ : ℕ) (exponent : {v : ℝ // 0 < v}) (ε₀ : ℝ) (thin : 0 < ε₀) (sheets : ℕ)
    (slots : ℕ → ℕ) (reserve : ℕ → ℝ) (positive : ∀ k, 0 < reserve k)
    (single pair : ℝ≥0)
    (transfer : ℕ → ℝ → ℝ → ℝ → ℝ≥0) (tolerance : ℕ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}) :
    let chart:=original_charged_chart_displacement_near atlas geometry
    let A:=chart.choose_spec.2.choose
    let span:=(A+1)*(A*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
    let par := fun k => registeredCalibratedStart (q:=q) tensor dual basis geometry k (grade k)
      (early k) (base k) dᵥ exponent
    ∃charge:RegisteredRadialCharges,charge.transferFee=transfer ∧ charge.tolerance=tolerance ∧
      ∀ k, ∀ slow joint eps h : ℝ, 0 < h → h ≤ (charge.cap atlas geometry (par k) slow joint eps : ℝ) →
          let e:=blockExponent k
          let δ:=chart.choose
          let μ:=tolerance k slow joint eps
          let fee:=transfer k slow joint eps
          let halo:=span*h^(e/2-(par k).β)
          let w:=33*h^(e/2-e/640)/128
          let x:=fun t:Fin 2=>if t=0 then e else e+2*(par k).β
          let step:=fun t=>Real.sqrt (h^(x t))*h^(par k).β
          let c:=⌈∑t:Fin 2,((materialClusterRoomPrice (n:=n) M L*sheets*slots k:ℕ):ℝ)*(2*(halo/step t)+5)^n⌉₊
          let one:=(single:ℝ)*h^((par k).η-(par k).β)
          let two:=(pair:ℝ)*h^((exponent:ℝ)*(par k).η-2*(dᵥ:ℝ)*(par k).β)
          h≤(exists_charged_lattice_reference_entry_with_span (par k) A δ fee μ
            chart.choose_spec.2.choose_spec.1 chart.choose_spec.1 fee.property μ.property).choose ∧
          h^((par k).η/2)<ε₀ ∧ 0≤halo ∧ halo≤w ∧ (∀t,0<step t) ∧
            Real.exp 1*(one/(reserve k)+two/(reserve k)^2)*
              ((4*(Fintype.card (Option (Fin 4→Fin 3))*c^4):ℕ)+1:ℝ)<1 := by
  let held (k : ℕ) : {v : ℝ≥0 // 0 < v} :=
    ⟨⟨reserve k,(positive k).le⟩,show (0:ℝ) < reserve k from positive k⟩
  intro chart A span par
  obtain ⟨charge,fee,allowed,paid⟩ :=
    exists_calibrated_radial_charges (j₀:=tensor) (codim₁:=q) dual basis geometry grade early
      (fun k => registeredCalibratedSeed (base k)) dᵥ exponent ε₀ thin sheets slots held
      (fun _ _ _ _ => single) (fun _ _ _ _ => pair) transfer tolerance
  exact ⟨charge,fee,allowed,fun k => (paid k).2⟩

#print axioms registered_grid_and_mesh_paid
#print axioms registered_calibrated_mixed_charges

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ M «ι» : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)

section
variable {J S V : Type*} {q : ℕ} [Fintype J] [DecidableEq J] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Word" => MixedIntegerWord κ «ι» S V n q

/-- A later source order can be tested on the same placed fields. The
transport depth stays fixed. At the word's own width the new numerical
coefficient has no grade-dependent loss in the amplitude exponent. -/
theorem exists_late_native_velocity_on_installed_word
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ V) (R : MixedInverseRates) (N depth : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ coefficient : ℝ≥0, 1 ≤ gain ∧
    ∀ («D» : Word) (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
    ∀ G : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ G →
    ∀ (μ h δ : ℝ), |μ| ≤ 1 → ∀ hh : 0 < h, 0 < δ →
    let w := h^«D».exponent
    δ ≤ w → w ≤ 1 → δ^(1/2:ℝ) ≤ (det:ℝ)*«D».determinant →
    gain*(w/(Real.sqrt w*«D».determinant)) ≤ 1 →
    ∀ seed : ℝ, R.words j basisX basis ({«D» with seed := seed} : Word) e G μ h (N+3+depth) →
    ∀ (m : ℕ) (C K : ℝ) (paid : «D».sourcePlaced j e G m depth μ h C K),
    ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (i : Fin W.count),
    W.realField i = paid.some.mode.realField → W.imagField i = paid.some.mode.imagField →
    tab.phase i = materialIntegerPhase «D».label «D».phase «D».wavelength →
    ∃ fee : ℝ, let ell : {r : ℝ // 0 < r} := ⟨Real.sqrt w,Real.sqrt_pos.2 (Real.rpow_pos_of_pos hh _)⟩
      ForcingJet (N+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).1) fee ∧
      ForcingJet (N+2) ell «D».domain «D».samples (fun z ↦ (fullIntegerVelocityOperators tab e z (some i)).2) fee ∧
      ∀ (old : ForcingSeedRate) (τ : ℝ) (degree : ℕ), old.Pays h δ τ degree seed →
        (old.times (ForcingSeedRate.fixed coefficient)).Pays h δ τ (degree+1) fee := by
  obtain ⟨gain,slot,hgain,_,buy⟩ := exists_rawWord_native_velocity_price_of_germ
    (κ:=κ) (M:=M) («ι»:=«ι») (q:=q) j basisX basis R N depth det
  refine ⟨gain,slot.coefficient,hgain,?_⟩
  intro «D» e he G smooth μ h δ hμ hh hδ w dw w1 floor small seed raw m C K paid W tab i hr hi same
  let next : Word := {«D» with seed := seed}
  let piece := «D».purchasedPiece j e G m depth μ h C K raw.openDomain raw.inChart paid
  obtain ⟨fee,fee0,bound,read⟩ := buy next e he G smooth μ h δ hμ hh hδ dw w1 floor small raw
  have jets := read W tab i same (by
    intro y hy c
    rw [hr,hi,same]
    exact piece.position_germ y hy c)
  refine ⟨fee,jets.1,jets.2,?_⟩
  intro old τ degree bought
  apply bought.mul_slot hh hδ fee0
  change fee ≤ (slot.coefficient:ℝ)*δ^(-3/2:ℝ)*seed at bound
  rw [mul_comm] at bound
  simpa [ForcingSeedRate.fixed,ForcingSeedRate.value] using bound

#print axioms exists_late_native_velocity_on_installed_word

end

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ M «ι» J S V : Type*} {n q : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [T2Space M]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "X" => E n

/-- Re-test the original fourth field at any late order on the coarse
observation width. The coefficients may depend on this order. The losses
are those of the original book chosen before the exponents. -/
theorem late_coarse_fourth_tensor_price
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (basisX : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ V) (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (A B C : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) A)
    (primaryMean : A.weight.mean = 0)
    (o : «ι») (N : ℕ) (O Z : Set X) (opened : IsOpen O) (inside : Z ⊆ O)
    (target : O ⊆ (site.chart o).target)
    (a : Option (Fin A.weight.count) → ℝ) (b : Option (Fin B.weight.count) → ℝ)
    (c : Fin C.weight.count → ℝ) (prices : Fin 3 → ℝ≥0) :
    let L := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n r
    let book := prepaidGridBook (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j basisX basis m d R K count
    let P := nativeGridFeedbackParameters (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
      j basisX basis r m R K count
    let coarse := blockExponent r
    let fine := coarse + 2 * P.β
    let w : {t : ℝ // 0 < t} :=
      ⟨Real.sqrt (site.amplitude^coarse),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    let δ := site.amplitude^fine
    let τ := P.β + P.η
    let src := fun i : Fin 3 ↦ (⟨prices i,(book.2 i).loss⟩ : ForcingSeedRate)
    let rate := quarticGramSeedRate N (src 0) (src 1) (src 2) 2
    let A₀ := (site.amplitude^coarse)^(-3:ℝ)*site.amplitude^(-(coarse/32))
    let tab := fun W : MixedPhysicalWeight κ n M ↦
      WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
    FullVelocityJetTable (tab A) (L.chart o) N w O Z a →
    FullVelocityJetTable (tab B) (L.chart o) N w O Z b →
    (∀ i, ForcingJet N w O Z (fun z ↦ (fullIntegerVelocityOperators (tab C) (L.chart o) z (some i)).1) (c i) ∧
      ForcingJet N w O Z (fun z ↦ (fullIntegerVelocityOperators (tab C) (L.chart o) z (some i)).2) (c i)) →
    (src 0).Pays site.amplitude δ τ 0 (∑ i,a i) →
    (src 1).Pays site.amplitude δ τ 1 (∑ i,b i) →
    (src 2).Pays site.amplitude δ τ 2 (∑ i,c i) →
    ForcingJet N w O Z (A₀⁻¹ • chartTensorField (L.chart o) (mixedFourthZeroTensor L A B C).val)
      ((rate.coefficient:ℝ)*site.amplitude^(coarse/64)) := by
  intro L d book P coarse fine w δ τ src rate A₀ tab ja jb jc ma mb mc
  have jet := normalized_fourth_seed_fee_of_modes L A B C o cover N w O Z opened inside target
    primaryMean a b c (src 0) (src 1) (src 2) (e:=coarse) (x:=fine)
    site.positive site.small (add_nonneg P.beta_pos.le P.eta_pos.le) ja jb jc ma mb mc
  have reserve := nativeGridFeedbackParameters_fourth_reserve (κ:=κ) («ι»:=«ι») (q:=q) (M:=M)
    j basisX basis r m R K count N
  change (rate.loss:ℝ)*τ+6*P.β < coarse/64 at reserve
  have exponent : coarse/64 ≤ coarse/32-(rate.loss:ℝ)*τ-3*(fine-coarse) := by
    dsimp only [fine]
    linarith only [reserve]
  have bound := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small exponent) rate.coefficient.property
  apply ForcingJet.congr opened inside (jet.increase bound)
  intro y hy
  change A₀⁻¹ • chartTensorField (L.chart o) (mixedFourthZeroTensor L A B C).val y =
    A₀⁻¹ • mixedFourthZeroForm L A B C o y
  exact congrArg (A₀⁻¹ • ·) (mixed_fourth_zero_tensor_chart site phase wave A B C o y (target hy))

#print axioms late_coarse_fourth_tensor_price

end CriticalEmbedding.Convergence

end
