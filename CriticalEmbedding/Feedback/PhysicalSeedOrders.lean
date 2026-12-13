import CriticalEmbedding.Feedback.TerminalCubicSupport

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Reserve the last 520 derivative rows for the measured normal charts.
Only the quadratic inverse has to stop early. Its output is still read at
the original base grade by the cubic and quartic sources. -/
theorem registered_quadratic_orders (n r m : ℕ) :
    let d := nativeGridFeedbackDepth n r
    let p := d-520
    let g := quarticFeedbackBase m d 0
    let J := quarticFeedbackBase ((Coefficients.FlagStarRows.SmallPaths.PaidMaterialGrades.fixedFlight n).grade r m)
      d (0:Fin 2).castSucc + 3
    g+3+p ≤ J ∧ g+3+p ≤ quarticFeedbackSourceOrder m d 0 ∧
      quarticFeedbackSourceOrder m d 1 ≤ J ∧ quarticFeedbackSourceOrder m d 2 ≤ J ∧
      3 ≤ (2*physicalFeedbackGain r)*((p+1:ℕ):ℝ) := by
  intro d p g J
  have room : g+p+5 ≤ J := (Coefficients.FlagStarRows.SmallPaths.registered_radial_order_bounds n r m).1
  have step : g+2 = quarticFeedbackSourceOrder m d 1 := quarticFeedback_successive_orders m d 0
  have last : quarticFeedbackSourceOrder m d 2 ≤ g+2 :=
    quarticFeedback_earlier_order m d 0 2 (by decide)
  refine ⟨by omega,?_,by omega,by omega,?_⟩
  · change g+3+p ≤ g+3+d
    dsimp only [p]
    omega
  · have high := (fourthExitSlope_order n r m).2
    change 1/8+3*blockExponent r+blockExponent r/32+1/40 <
      ((p+1:ℕ):ℝ)*(blockExponent r/8192) at high
    rw [mul_comm (2*physicalFeedbackGain r)]
    unfold physicalFeedbackGain physicalFeedbackMargin
    linarith only [high,blockExponent_pos r]

/-- On the actual grid the ratio in the inverse uses the square
root of the wavelength alone. The extra gap compensates for the
shorter quadratic iteration. -/
theorem registered_quadratic_band {n r : ℕ} (P : PhysicalFeedbackParameters n r) {h Δ x C : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (price : 0 < C) (floor : h^P.detLoss ≤ C*Δ)
    (kind : x = blockExponent r ∨ x = blockExponent r+2*P.β) :
    let δ := h^(blockExponent r+2*P.β)
    let w := h^x
    δ ≤ w ∧ w ≤ 1 ∧ 0 < Δ ∧ δ^(1/2:ℝ) ≤ C*Δ ∧ w/(Real.sqrt w*Δ) ≤ C*h^(2*physicalFeedbackGain r) := by
  intro δ w
  have ordinary := prepaid_nativeGrid_band P hh small price floor kind
  refine ⟨ordinary.1,ordinary.2.1,ordinary.2.2.1,ordinary.2.2.2.1,?_⟩
  have det : P.detLoss ≤ physicalFeedbackMargin r/4 := P.determinant_loss
  have gap : 2*physicalFeedbackGain r ≤ blockExponent r/2-P.detLoss := by
    unfold physicalFeedbackGain
    unfold physicalFeedbackMargin at det ⊢
    linarith only [det,blockExponent_pos r]
  have half : P.detLoss ≤ (blockExponent r+2*P.β)/2 := by
    linarith only [gap,P.beta_pos,physicalFeedbackGain_pos r]
  have windows := integerReturn_paper_windows hh small (blockExponent_pos r).le P.beta_pos.le
    ordinary.2.2.1 floor gap half kind
  have root : Real.sqrt w = h^(x/2) := by
    dsimp only [w]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le]
    congr 1 <;> ring
  rw [root]
  exact windows.2.2.2

variable {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- Both envelope purchases use the same grade and the same shortened depth. -/
def registeredQuadraticCap (r m : ℕ) (R : MixedInverseRates) (K : NativeGridSeedCosts) : ℝ :=
  let d := nativeGridFeedbackDepth n r
  let g := quarticFeedbackBase m d 0
  let p := d-520
  let fast := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R g p
  let slow := prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R g p (K.det 0)
  physicalFeedbackEntryCap r (K.det 0) (max fast.1 slow.1)

theorem registeredQuadraticCap_spec (r m : ℕ) (R : MixedInverseRates) (K : NativeGridSeedCosts) :
    let d := nativeGridFeedbackDepth n r
    let g := quarticFeedbackBase m d 0
    let p := d-520
    let fast := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R g p
    let slow := prepaidGridReturn (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R g p (K.det 0)
    let cap := registeredQuadraticCap (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis r m R K
    0 < cap ∧ cap < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
      fast.1*((K.det 0:ℝ)*h^(2*physicalFeedbackGain r)) ≤ 1 ∧
      slow.1*((K.det 0:ℝ)*h^(2*physicalFeedbackGain r)) ≤ 1 := by
  intro d g p fast slow cap
  have lower : 1 ≤ fast.1 := (mixedUnitFees_spec (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R g p).1
  have unit := physicalFeedbackEntryCap_spec (r:=r) (K.determinant 0).property
    (lower.trans (le_max_left fast.1 slow.1))
  refine ⟨unit.1,unit.2.1,?_⟩
  intro h hh hc
  have small : h ≤ 1 := hc.trans unit.2.1.le
  have gain : h^(2*physicalFeedbackGain r) ≤ h^(physicalFeedbackGain r) :=
    Real.rpow_le_rpow_of_exponent_ge hh small (by linarith only [physicalFeedbackGain_pos r])
  have up := mul_le_mul_of_nonneg_left gain (K.det 0).property
  have paid := (mul_le_mul_of_nonneg_left up
    (zero_le_one.trans (lower.trans (le_max_left fast.1 slow.1)))).trans (unit.2.2 h hh hc).1
  have pos := mul_nonneg (K.det 0).property (Real.rpow_nonneg hh.le (2*physicalFeedbackGain r))
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left fast.1 slow.1) pos).trans paid,
    (mul_le_mul_of_nonneg_right (le_max_right fast.1 slow.1) pos).trans paid⟩

#print axioms registered_quadratic_orders
#print axioms registered_quadratic_band
#print axioms registeredQuadraticCap_spec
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

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

local notation "Pos" => {s : ℝ // 0 < s}

/-- The zero cubic mean has no coefficient. The first coefficient is
bought from the actual normal rows, and all physical means have price
three after discounting. Atlas masks and chart costs are set by
`physicalAtlasPrices` independently of this initial record. -/
def registeredPhysicalSeed (det : Fin 3 → Pos) : NativeGridSeedCosts where
  mask := fun _ => ForcingSeedRate.fixed 0
  primary := ForcingSeedRate.fixed 0
  primaryCount := ForcingSeedRate.fixed 0
  mean := fun _ => ForcingSeedRate.fixed 0
  chart := fun _ => 0
  determinant := det
  meanMovement := fun _ => 3
  meanError := fun _ => 3

/-- Pay the selected rectangle loss in the unused second mean. Its
coefficient remains zero. All the first source prices are retained. -/
def registeredReservedSeed (det : Fin 3 → Pos) (K : ℕ) : NativeGridSeedCosts :=
  { registeredPhysicalSeed det with
    mean := fun i => ⟨0,match K with
      | 0 => 0
      | m+1 => if i = 0 then 0 else ((m+1:ℕ) : ℝ≥0)⟩ }

theorem registered_reserved_seed_zero (det : Fin 3 → Pos) :
    registeredReservedSeed det 0 = registeredPhysicalSeed det := rfl

theorem registered_reserved_seed_loss (det : Fin 3 → Pos) (K : ℕ) :
    ((registeredReservedSeed det K).mean 1).loss = (K:ℝ≥0) := by
  cases K <;> simp [registeredReservedSeed]

#print axioms registered_reserved_seed_zero
#print axioms registered_reserved_seed_loss

def registeredPhysicalAtomsFrom
    (k m count slots : ℕ) (base : NativeGridSeedCosts) (d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  let N := quarticFeedbackBase m (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
  let cost := registeredCalibratedSeed base
  let bought := originalFirstMeanSeedCosts cost N pre.toNNReal 0 0
  calibratedSpatialMomentGaussianSeedCosts bought atlas geometry k m
    count slots (fun _ : Unit => d) (fun _ : Unit => power) mass intensity shape frequency

/-- The rate of every used mean, including the charged first source,
is independent of the angular node count in the exponent election. -/
def registeredPhysicalAtoms
    (k m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) : NativeGridSeedCosts :=
  registeredPhysicalAtomsFrom geometry k m count slots (registeredPhysicalSeed det) d power pre
    mass intensity shape frequency

theorem registered_reserved_atoms_paid
    (k m count slots reserve : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let raw := registeredPhysicalAtomsFrom geometry k m count slots (registeredReservedSeed det reserve) d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    (raw.mean 0).loss = 0 ∧ pre ≤ ((raw.mean 0).coefficient:ℝ) ∧
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 ∧
    (∀ eps : ℝ, eps ≤ 1 → 2*eps+eps ≤ (raw.meanError 0:ℝ)) ∧
    actual.determinant = det ∧ 2*(n:ℝ) ≤ (actual.primaryCount.loss:ℝ) ∧
    (∀ i, (actual.meanMovement i:ℝ) = 3) ∧ (∀ i, (actual.meanError i:ℝ) = 3) := by
  intro N raw actual
  let cost := registeredCalibratedSeed (registeredReservedSeed det reserve)
  have bought := originalFirstMeanSeedCosts_paid cost N pre.toNNReal 0 0
  have calibrated := registered_calibrated_seed_paid (registeredReservedSeed det reserve)
  refine ⟨calibrated.1,(Real.le_coe_toNNReal pre).trans
      (show (pre.toNNReal:ℝ) ≤ ((raw.mean 0).coefficient:ℝ) from bought.1),
    bought.2.2.2.1,calibrated.2.2.2,rfl,
    samplingGridCountRate_spatial n (count*slots) 2 (fun _ : Unit => d) (fun _ => power),?_,?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      rfl
    · simp only [actual,registeredFirstMovement,if_neg hi,raw,registeredPhysicalAtomsFrom,
        calibratedSpatialMomentGaussianSeedCosts,NativeGridSeedCosts.withSampledPrimary,
        originalFirstMeanSeedCosts,registeredCalibratedSeed,registeredReservedSeed,registeredPhysicalSeed] <;> norm_num
  · intro i
    change (↑(if i = 0 then max (3:ℝ≥0) ⟨3,by norm_num⟩ else (3:ℝ≥0)) : ℝ) = 3
    split
    · rw [NNReal.coe_max]
      change max ((↑(3:ℝ≥0)):ℝ) 3 = 3
      norm_num
    · norm_num

#print axioms registered_reserved_atoms_paid

theorem registered_physical_atoms_paid
    (k m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0) :
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let raw := registeredPhysicalAtoms geometry k m count slots det d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    (raw.mean 0).loss = 0 ∧ pre ≤ ((raw.mean 0).coefficient:ℝ) ∧
    ((N+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient ≤ raw.meanMovement 0 ∧
    (∀ eps : ℝ, eps ≤ 1 → 2*eps+eps ≤ (raw.meanError 0:ℝ)) ∧
    actual.determinant = det ∧ 2*(n:ℝ) ≤ (actual.primaryCount.loss:ℝ) ∧
    (∀ i, (actual.meanMovement i:ℝ) = 3) ∧ (∀ i, (actual.meanError i:ℝ) = 3) := by
  exact registered_reserved_atoms_paid geometry k m count slots 0 det d power pre mass intensity shape frequency

variable [DecidableEq L]

theorem registered_physical_election_from
    (k m count slots : ℕ) (base : NativeGridSeedCosts) (d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0)
    (early rates : Fin 3 → MixedInverseRates) :
    let raw := registeredPhysicalAtomsFrom geometry k m count slots base d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let select := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early
      base d power
    select raw = P ∧ select actual = P ∧ spatialPrimaryLoss n P.β P.β ≤ 1/160 := by
  intro raw actual select P
  have same : select raw = P := (registered_calibrated_first_purchase (q:=q)
    tensor dual basis geometry k m early rates base d power
    (quarticFeedbackBase m (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
    count slots pre.toNNReal 0 0 mass intensity shape frequency ⟨1,one_pos⟩).1
  have repriced : select actual = select raw := by
    dsimp only [select,pricedGridParameters]
    apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q) (Manifold₁:=M) tensor dual basis k m
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      rfl
  have counted : 2*(n:ℝ) ≤ (actual.primaryCount.loss:ℝ) :=
    samplingGridCountRate_spatial n (count*slots) 2 (fun _ : Unit => d) (fun _ => power)
  refine ⟨same,repriced.trans same,?_⟩
  rw [← (repriced.trans same)]
  exact registered_primary_loss (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis k m (fun i => (rates i).buffered)
    (actual.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside k m)
    (nativeGridCountRate L n) counted

#print axioms registered_physical_election_from

/-- The elected parameters survive both the measured inverse and the
replacement of the large first movement coefficient by price three. -/
theorem registered_physical_election
    (k m count slots : ℕ) (det : Fin 3 → Pos) (d : ℕ) (power : Pos)
    (pre : ℝ) (mass intensity shape frequency : ℝ≥0)
    (early rates : Fin 3 → MixedInverseRates) :
    let raw := registeredPhysicalAtoms geometry k m count slots det d power pre
      mass intensity shape frequency
    let actual := registeredFirstMovement raw
    let select := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry k m rates
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early
      (registeredPhysicalSeed det) d power
    select raw = P ∧ select actual = P ∧ spatialPrimaryLoss n P.β P.β ≤ 1/160 := by
  exact registered_physical_election_from (q:=q) tensor dual basis geometry k m count slots
    (registeredPhysicalSeed det) d power pre mass intensity shape frequency early rates

#print axioms registered_physical_atoms_paid
#print axioms registered_physical_election

/-- Before the test nodes or material prices are known, the selected
parameter already pays for any sequence of rectangles whose total
spatial degree is bounded by K. -/
theorem registered_reserved_spatial_loss
    (k m : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (d : ℕ) (power : Pos) (K : ℕ) :
    let base := registeredReservedSeed det K
    let P := registeredCalibratedStart (q:=q) tensor dual basis geometry k m early base d power
    (K:ℝ)*P.β < P.η ∧
    ∀ ℓ : ℕ, ∀ rect : Fin (ℓ+1) → Finset (ℕ × ℕ),
      let degree := fun j => (rect j).sup Prod.fst
      let total := ∑ j, degree j
      total ≤ K →
      ∀ h R H : ℝ, 0 < h → h ≤ 1 → 0 ≤ H →
        (∀ i : ℕ, R^i ≤ H^i*h^(-((i:ℝ)*P.β))) →
        ∀ s : ℕ, (∏ j, R^(degree j))*(h^(-P.η))^s ≤
          H^total*h^(-(((s+1:ℕ):ℝ)*P.η)) := by
  intro base P
  let raw := calibratedSpatialMomentGaussianSeedCosts (registeredCalibratedSeed base) atlas geometry k m
    1 1 (fun _ : Unit => d) (fun _ : Unit => power) 1 1 1 1
  let book := raw.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside k m
  have amount : ((book.mean 1).loss:ℝ) = (K:ℝ) := by
    exact (congrArg (fun x : ℝ≥0 => (x:ℝ)) (registered_reserved_seed_loss det K)).trans
      (NNReal.coe_natCast K)
  have pay := original_prepaid_second_mean_loss (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=q)
    (Manifold₁:=M) tensor dual basis k m (fun i => (early i).buffered) book (nativeGridCountRate L n)
  refine ⟨?_,?_⟩
  · rw [← amount]
    exact pay.1
  intro ℓ rect degree total small h R H hp one nn radius s
  have fit : (total:ℝ) ≤ ((book.mean 1).loss:ℝ) := by
    rw [amount]
    exact_mod_cast small
  exact (pay.2 ℓ rect fit h R H hp one nn radius s).1

#print axioms registered_reserved_spatial_loss

/-- A common positive ceiling pays the weak fourth tensor, the grid
contraction and the charged radial mesh. The separate numerical debit
contains the actual primary, both mean movements and all mixed prices. -/
theorem registered_physical_price
    (stage m : ℕ) (inverse : Fin 3 → MixedInverseRates) (kernel : Fin 3 → MaterialGridKernelCosts)
    (raw : NativeGridSeedCosts) (tags : ℕ) (halo radius freq shape err : ℝ≥0)
    (B K shift : ℝ) :
    let cost := registeredFirstMovement raw
    let depth := nativeGridFeedbackDepth n stage
    let H := quarticFeedbackOrder m depth
    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry stage m rates cost
    let spectral := commonMaterialSpectralFraction
      (fun i => (kernel i).spectralFraction tensor dual basis (inverse i))
    let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage m
    let R := fun i : Fin 3 => (rates i).buffered
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis m depth R Q (nativeGridCountRate L n)
    let fourth := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
      (book.2 0) (book.2 1) (book.2 2) 2
    let N := quarticFeedbackBase m depth 2
    let movement := registeredFourthFieldPrice q (N+3) tensor atlas geometry B K 1
    let mixed := spatialFeedbackPrices (q:=q) tensor dual basis atlas geometry stage m inverse cost
    let tariff := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
      tensor dual basis stage m depth R Q (nativeGridCountRate L n) P
    let early := earlyMixedPrice (κ:=ℕ⊕ℕ) (q:=q) tensor dual basis atlas geometry (R 0)
      {(tariff 0) with gap := 2*physicalFeedbackGain stage} (quarticFeedbackBase m depth 0)
      (depth-520) 2 cost.primaryCount.coefficient
    let A := spatialPrimaryTotalPrice n tags 1 halo radius
    let T := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside H
    let V := A*(packetTransitionPrice T H * spatialPrimaryNativePrice H freq shape)
    let E := A*(gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m*err)
    ∃ W : ℝ, ∃ cap : Pos, ∀ u a : ℝ, ∀ hp : 0 < a, a ≤ u → u ≤ 1 → u ≤ (cap:ℝ) →
      (∀ c g : ℝ, c ≤ max 1 |W| → 1/40 ≤ g → c*a^g ≤ u) →
      OriginalChargedRadialMeshAt atlas geometry P spectral
        (commonMaterialDeterminantPrice cost.determinant) a hp ∧
      a ≤ prepaidGridCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m depth R Q ∧
      (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 ∧
      registeredMixedSquares mixed ≤ max 1 |W| ∧
      a ≤ registeredQuadraticCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m (R 0) Q ∧
      early.1*a^(3/160:ℝ) ≤ 1 ∧ early.2*a^(3/160:ℝ) ≤ 1 ∧
      (raw.meanMovement 0:ℝ)*a^(1/40:ℝ) ≤ 3 ∧
      ((N+3:ℕ):ℝ)*movement*a^(1/40:ℝ) ≤ 3 ∧
      V*a^(3/160:ℝ) ≤ 1 ∧ E*a^(3/160:ℝ) ≤ 1 ∧
      u ≤ 1/2 ∧ shift*a^(7/8:ℝ) ≤ u ∧
      ∀ (chosen : PhysicalTransferBlocks atlas)
        (prices : QuarticBlockPrices chosen registeredBlockComparison registeredBlockVelocity)
        (_ : (chosen.block (stage+1)).grade = m)
        (centers : L → CriticalEmbedding.E n) (e : Pos) (small : (e:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fout : M → CriticalEmbedding.E (criticalDim n))
        (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
        (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
        (sampling : PhysicalFeedbackParameters n stage)
        (state : PhysicalIterationState (n:=n) (M:=M)) (_ : state.amplitude = a)
        (phase₀ : L → (ℕ ⊕ ℕ) → CriticalEmbedding.E n → ℝ) (wave₀ : L → (ℕ ⊕ ℕ) → ℝ)
        (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ)
        (U : MixedPhysicalWeight (ℕ⊕ℕ) n M),
        let site := physicalMixedSite atlas geometry centers e small (chosen.block stage) g Fout smooth
          μ μpos μone stage sampling.β sampling.beta_pos.le sampling.fine_width state phase₀ wave₀
        let installed := site.withMaterialPhases phase wave
        (∀ i, (cost.meanMovement i:ℝ) = 3) → (∀ i, (cost.meanError i:ℝ) = 3) →
        (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
        ∀ (cover : MixedPrimaryCover installed U), cover.countRate ≤ cost.primaryCount.coefficient →
          (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
          (∃ box : Finset (Fin n → ℤ), Nonempty (SpatialQuarticHistory (q:=q)
            tensor dual basis site phase wave stage m inverse cost box U cover)) →
          PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ)
            stage (fourthExitSlope stage) state := by
  intro cost depth H rates P spectral Q R book fourth N movement mixed tariff early A T V E
  let amount := registeredBlockWeight mixed (raw.meanMovement 0) V E
  let last := ((N+3:ℕ):ℝ)*movement
  let square := registeredMixedSquares (fun _ => early)
  let W := max (max amount last) (max shift square)
  let short := registeredQuadraticCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M) tensor dual basis stage m (R 0) Q
  have shortPaid := registeredQuadraticCap_spec (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage m (R 0) Q
  let grid := pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=q)
    tensor dual basis atlas geometry stage m rates cost spectral
  have gridPaid := pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=q)
    tensor dual basis atlas geometry stage m rates cost spectral
  let scale := fixedSourceThreshold (fourth.coefficient:ℝ) (blockExponent stage/64) 1
  have buy := fixedSourceThreshold_spec fourth.coefficient.2
    (show 0 < blockExponent stage/64 from div_pos (blockExponent_pos stage) (by norm_num))
    zero_lt_one
  let entry : Pos := ⟨min grid (min scale short),lt_min gridPaid.1 (lt_min buy.1 shortPaid.1)⟩
  let det := commonMaterialDeterminantPrice cost.determinant
  let limit := registeredGridAndMeshCap geometry P spectral det entry
  refine ⟨W,⟨min (limit:ℝ) (1/2),lt_min limit.property (by norm_num)⟩,?_⟩
  intro u a hp below one cap paid
  have splitCap : u ≤ min (limit:ℝ) (1/2) := cap
  obtain ⟨small,mesh⟩ := registered_grid_and_mesh_paid geometry P spectral det entry hp
    (below.trans (splitCap.trans (min_le_left _ _)))
  have bound : W ≤ max 1 |W| := (le_abs_self _).trans (le_max_right _ _)
  have main : max amount last ≤ max 1 |W| := (le_max_left _ _).trans bound
  have debit : amount ≤ max 1 |W| := (le_max_left _ _).trans main
  have gate := registered_block_gate hp one paid mixed (raw.meanMovement 0) V E debit
  have extra : max shift square ≤ max 1 |W| := (le_max_right _ _).trans bound
  have earlyPaid := registered_mixed_discount hp one paid (fun _ => early) ((le_max_right _ _).trans extra) 0
  have fine : a ≤ scale := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have reduced : a ≤ short := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have tiny : (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 := by
    simpa only [one_mul,pow_one,mul_comm] using
      buy.2.2 a 1 hp fine zero_lt_one le_rfl 1 le_rfl
        (fourth.coefficient:ℝ) fourth.coefficient.2 le_rfl
  have final : last*a^(1/40:ℝ) ≤ 3 :=
    (paid last _ ((le_max_right _ _).trans main) le_rfl).trans (one.trans (by norm_num))
  refine ⟨mesh,(small.trans (min_le_left _ _)).trans gridPaid.2.2.2,tiny,
    gate.1,reduced,earlyPaid.1,earlyPaid.2,gate.2.1,final,gate.2.2.1,gate.2.2.2,splitCap.trans (min_le_right _ _),
    paid shift (7/8) ((le_max_left _ _).trans extra) (by norm_num),?_⟩
  intro chosen prices grade centers e eone g Fout smooth μ μpos μone sampling state amplitude
    phase₀ wave₀ phase wave U site installed move error bought cover many loss history
  obtain ⟨box,⟨chain⟩⟩ := history
  obtain ⟨primary,rfl⟩ := bought
  subst m
  have settle (c g : ℝ) (hc : c ≤ max 1 |W|) (hg : 1/40 ≤ g) :
      c*state.amplitude^g ≤ u := by
    rw [amplitude]
    exact paid c g hc hg
  apply PhysicalQuarticPacketSolve.atFourthExit sampling
  exact registered_fixed_packet_of_history (q:=q) tensor dual basis atlas geometry inverse cost
    chosen centers e eone g Fout smooth μ μpos μone stage sampling state phase₀ wave₀ prices
    (fun i => (move i).le) (fun i => (error i).le) one settle gate.1 phase wave box primary
    cover many loss chain

#print axioms registered_physical_price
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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Weight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

/-- Every part is carried by the original cutoff body for its own
preferred chart. This uses the plateau at the point itself. -/
theorem registered_part_carried
    (atlas : BufferedScalarAtlas L n M) (chart : L → M)
    (charted : ∀ a, (atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (a : L) : tsupport (atlas.part a) ⊆ originalCutoffBody atlas chart a := by
  intro x hx
  have one : atlas.cutoff a (atlas.chart a x) = 1 :=
    atlas.plateau a x hx (Metric.mem_ball_self atlas.radius_pos)
  refine ⟨atlas.chart a x,subset_tsupport _ (ne_of_eq_of_ne one one_ne_zero),?_⟩
  rw [←charted a]
  exact (atlas.chart a).left_inv (atlas.subordinate a hx)

theorem registered_width_cover {a e β : ℝ} (positive : 0 < a) (small : a ≤ 1)
    (he : 0 < e) (hβ : 0 < β) :
    Real.sqrt (a^e) ≤ 1 ∧
      ∀ y : ℝ, y = e ∨ y = e+2*β → Real.sqrt (a^y) ≤ Real.sqrt (a^e) := by
  refine ⟨(Real.sqrt_le_sqrt (Real.rpow_le_one positive.le small he.le)).trans_eq Real.sqrt_one,?_⟩
  intro y band
  apply Real.sqrt_le_sqrt
  apply Real.rpow_le_rpow_of_exponent_ge positive small
  rcases band with rfl | rfl
  · exact le_rfl
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hβ.le)

variable [DecidableEq L] {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- The remaining error at weight four consists of the observed
components of the kernel of each owner row with its actual mask. -/
def ReachedGaussianPartition.RegisteredKernelJets
    (stage m : ℕ) (cost : NativeGridSeedCosts)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (U V Z : Weight) : Prop :=
  let T := mixedFourthZeroTensor (site.withMaterialPhases phase wave) U V Z
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
  ∀ a z, z ∈ site.obs a → ∀ k ≤ grade, ∀ u v : X,
    Nonempty (QuarticComponentJet (fun y ↦ ∑ i : ↥E₀.labels, E₀.part i ((site.chart a).symm y) *
      normalKernelRead (registeredOwnerChart R E₀ i) T (site.chart a) y u v) z k site.δ
        (((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖)))

/-- Use the registered positions and the same three word inputs to
obtain the physical history. The cubic mean is the one forced by the
selected quadratic labels. The residual test is only on the realized
second and third outputs, and may use both of their grid returns. -/
theorem ReachedGaussianPartition.registered_history_from_rows
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (stage m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (chart : L → M)
    (charted : ∀ a, (site.atlas.chart a).toPartialEquiv = extChartAt IM (chart a))
    (covering : ∀ a, originalCutoffBody site.atlas chart a ⊆ interior (site.window a))
    (J : ℕ) (B K t : ℝ) (positive : 0 < t/128) (bumps : E₀.PhysicalBumps R (t/128))
    (rows : ∀ x : M, PurchasedNormalRowBounds (R x).normal metric J (R x).packet.window t B K)
    (thin : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ t/128)
    (U : Weight) (zero : U.weight.mean = 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (many : cover.countRate ≤ cost.primaryCount.coefficient)
    (o : L → X) :
    let installed := site.withMaterialPhases phase wave
    let d := nativeGridFeedbackDepth n stage
    let Q := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m
    let raw := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (inverse i)
    let rates := fun i : Fin 3 => (raw i).buffered
    let P := nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=h) (M:=M)
      tensor dual basis stage m rates Q (nativeGridCountRate L n)
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=h) (M:=M)
      tensor dual basis m d rates Q (nativeGridCountRate L n)
    let tariff := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=h) (M:=M)
      tensor dual basis stage m d rates Q (nativeGridCountRate L n) P
    let N := quarticFeedbackBase m d 2
    let order := quarticFeedbackSourceOrder m d
    let price := registeredFourthFieldPrice h (N+3) tensor site.atlas
      ⟨site.window,site.closed,site.inside⟩ B K 1
    let rate := quarticGramSeedRate (order 2) (book.2 0) (book.2 1) (book.2 2) 2
    let b : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
    site.exponent = blockExponent stage + 2*P.β →
    site.amplitude ≤ prepaidGridCap (κ:=ℕ⊕ℕ) («ι»:=L) (q:=h) (M:=M) tensor dual basis stage m d rates Q →
    (cover.loss:ℝ) ≤ (cost.primaryCount.loss:ℝ)*(P.β+P.η) →
    N+3 ≤ J →
    ((N+3:ℕ):ℝ)*price*site.amplitude^(1/40:ℝ) ≤ (cost.meanMovement 2:ℝ) →
    (rate.coefficient:ℝ)*site.amplitude^(blockExponent stage/64) ≤ 1 →
    (∀ (i : Fin 3) (y : ℝ), (y = blockExponent stage ∨ y = blockExponent stage + 2*P.β) →
      ∀ a z, z ∈ site.obs a →
        let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
        installed.observedVelocityWindow U a (order i) w (book.2 0) (P.β+P.η) 0 z) →
    MaterialGridMeanData (q:=h) tensor dual basis site phase wave stage m raw cost U U U 0 →
    (∀ box : Finset (Fin n → ℤ),
      (∀ a x, x ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b x) ⊆ box) →
      let input := fun (i : Fin 3) (V : Weight) =>
        MixedStageInput (Cut:=(Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))) (q:=h)
          tensor dual basis installed (rates i) (tariff i) (quarticFeedbackBase m d i) d U V U i cover
      (∀ (V Z : Weight) (i : Fin 3),
        (1 ≤ i.val → installed.uses V (installed.forcing U U U 0)) →
        (2 ≤ i.val → installed.uses Z (installed.forcing U V U 1)) →
        SelectedMaterialGridWords (q:=h) tensor dual basis site phase wave stage m raw cost o b box U cover V Z i) ∧
      (∀ (s : input 0 U) (v : input 1 (s.output tensor dual basis)),
        MaterialGridReturn tensor dual basis site phase wave stage m raw cost box U cover s →
        MaterialGridReturn tensor dual basis site phase wave stage m raw cost box U cover v →
        (v.output tensor dual basis).weight.mean = 0 →
        E₀.RegisteredKernelJets R stage m cost phase wave U (s.output tensor dual basis)
          (v.output tensor dual basis))) →
    ∃ box : Finset (Fin n → ℤ), Nonempty (SpatialQuarticHistory (q:=h)
      tensor dual basis site phase wave stage m inverse cost box U cover) := by
  intro installed d Q raw rates P book tariff N order price rate b width cap loss high gate
    cheap velocity first place
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale o b
  obtain ⟨words,kernel⟩ := place box stencil
  have carried (a : L) : tsupport (site.atlas.part a) ⊆ site.window a :=
    (registered_part_carried site.atlas chart charted a).trans ((covering a).trans interior_subset)
  have inside (a : L) : site.obs a ⊆ CenteredGaussianMenu.sourceInterior site a :=
    observed_inside_physical_source site chart charted covering a
  have covers := registered_width_cover site.positive site.small (blockExponent_pos stage) P.beta_pos
  have fine : blockExponent stage ≤ site.exponent := by
    rw [width]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) P.beta_pos.le)
  refine ⟨box,registered_selected_history (q:=h) tensor dual basis site phase wave stage m inverse
    cost o b box stencil U zero cover many carried covers.1 covers.2 width cap loss velocity
    ⟨words U U 0 (by simp) (by simp),first⟩ ?_ ?_⟩
  · intro s _
    exact words _ U 1 (fun _ => s.uses_source tensor dual basis) (by simp)
  · intro s v hs hv cubic T A₀ w amount jets smooth
    let V := s.output tensor dual basis
    let Z := v.output tensor dual basis
    have residual := kernel s v hs hv cubic
    have normal : Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m U V Z) := by
      refine E₀.registered_fourth_mean_of_kernel R phase wave stage m cost U V Z J B K t
        positive bumps rows thin fine inside high gate _ cheap jets smooth ?_
      intro a z hz k hk u p
      let name := (Fintype.equivFin ↥E₀.labels).symm
      let f := fun (i : ↥E₀.labels) (y : X) => E₀.part i ((site.chart a).symm y) *
        normalKernelRead (registeredOwnerChart R E₀ i) T (site.chart a) y u p
      have equality : (fun y => ∑ i, f (name i) y) = (fun y => ∑ i, f i y) :=
        funext fun y => name.sum_comp (fun i => f i y)
      change Nonempty (QuarticComponentJet (fun y => ∑ i, f (name i) y) z k site.δ _)
      rw [equality]
      exact residual a z hz k hk u p
    obtain ⟨mean⟩ := normal
    exact ⟨⟨words V Z 2 (fun _ => s.uses_source tensor dual basis) (fun _ => v.uses_source tensor dual basis),
      mean.materialMean (q:=h) tensor dual basis inverse cost site phase wave stage m U V Z⟩⟩

#print axioms registered_part_carried
#print axioms ReachedGaussianPartition.registered_history_from_rows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
