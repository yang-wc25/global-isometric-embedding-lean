import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds
import CriticalEmbedding.Convergence.PhysicalPrepaidFourierGrid
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import CriticalEmbedding.Endpoint.QuarticWeightEndpoint

/-! The three nonzero-mode stages use the actual native partition. Its
overlap counts the active folded bodies even when the geometric outer
buffers overlap more often. All three seed prices, both unit purchases
and one amplitude cap are selected before the current material state. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
variable {κ «ι» Base J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype Base] [DecidableEq Base]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Row" => κ →₀ ℤ
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance ppgsDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ppgsDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance ppgsChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ppgsChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

/-- Costs of the original geometry, primary and smooth means. The
mixed returned-mode costs are supplied by the unit inverse itself. -/
structure NativeGridSeedCosts where
  mask : Fin 3 → ForcingSeedRate
  primary : ForcingSeedRate
  primaryCount : ForcingSeedRate
  mean : Fin 2 → ForcingSeedRate
  chart : Fin 2 → ℝ≥0
  determinant : Fin 3 → {v : ℝ // 0 < v}
  meanMovement : Fin 3 → ℝ≥0
  meanError : Fin 3 → ℝ≥0

def NativeGridSeedCosts.det (K : NativeGridSeedCosts) (i : Fin 3) : ℝ≥0 :=
  ⟨K.determinant i,(K.determinant i).property.le⟩

def nativeGridCountRate (B : Type*) [Fintype B] (n : ℕ) : ℝ≥0 :=
  (Fintype.card B:ℝ≥0)*2^n

variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J ℝ F)

/-- The gain and the slow velocity rate belong to the same preselected
unit inverse. They do not depend on any cell, material phase or h. -/
def prepaidGridReturn (R : MixedInverseRates) (m d : ℕ) (det : ℝ≥0) : ℝ × ForcingSeedRate :=
  let buy := exists_purchasedWord_velocity_proportional (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m d det
  (buy.choose,buy.choose_spec.choose)

theorem prepaidGridReturn_spec (R : MixedInverseRates) (m d : ℕ) (det : ℝ≥0) :
    let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m d det
    1 ≤ offer.1 ∧ offer.2.loss = (m+2:ℕ) := by
  let buy := exists_purchasedWord_velocity_proportional (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m d det
  exact ⟨buy.choose_spec.choose_spec.1,buy.choose_spec.choose_spec.2.1⟩

/-- Prices of the sources and of the three earlier-velocity lists.
Each new mixed velocity incurs the actual P/Q return and the true native
cut multiplicity at the next source order. -/
def prepaidGridBook (m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) : (Fin 3 → ForcingSeedRate) × (Fin 3 → ForcingSeedRate) :=
  let word := fun i : Fin 2 ↦ (prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    (R i.castSucc) (quarticFeedbackBase m d i.castSucc) d (K.det i.castSucc)).2
  quarticSuccessiveSeedRates j (quarticFeedbackSourceOrder m d) (fun _ ↦ 1) K.mask K.primary
    K.primaryCount (fun _ ↦ ForcingSeedRate.fixed count) word K.mean K.chart

theorem prepaidGridBook_stage (m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) (i : Fin 3) :
    let B := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
    B.1 i = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m d i) 1
      (K.mask i) (B.2 0) (B.2 1) (B.2 2) i := by
  intro B
  fin_cases i <;> rfl

/-- The native grid cut multiplicity has no h-loss. The only
degree-dependent source loss is computed by the successive seed book. -/
def prepaidGridBase (r : ℕ) (K : NativeGridSeedCosts) (count : ℝ≥0) (i : Fin 3) : MixedStageRates where
  cut := count
  seed := 0
  determinant := K.det i
  cutLoss := 0
  seedLoss := 0
  gap := physicalFeedbackGain r
  meanMovement := K.meanMovement i
  meanError := K.meanError i

def prepaidGridRates (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) (P : PhysicalFeedbackParameters n r) (i : Fin 3) : MixedStageRates :=
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
  (book.1 i).stageRates (prepaidGridBase r K count i) (P.β+P.η)

/-- A single threshold for both the fast native output and the slow
quadrature envelopes, at all three physical grades. -/
def prepaidGridCap (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) : ℝ :=
  let cap := fun i : Fin 3 ↦
    let grade := quarticFeedbackBase m d i
    let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) grade d
    let slow := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) grade d (K.det i)
    physicalFeedbackEntryCap r (K.det i) (max fast.1 slow.1)
  min (cap 0) (min (cap 1) (cap 2))

theorem prepaidGridCap_spec (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) :
    let cap := prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K
    0 < cap ∧ cap < 1 ∧ ∀ i : Fin 3, ∀ h : ℝ, 0 < h → h ≤ cap →
      let g := quarticFeedbackBase m d i
      let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d
      let slow := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d (K.det i)
      fast.1*((K.det i:ℝ)*h^(physicalFeedbackGain r)) ≤ 1 ∧
        slow.1*((K.det i:ℝ)*h^(physicalFeedbackGain r)) ≤ 1 := by
  intro cap
  let fast := fun i : Fin 3 ↦ (mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    (R i) (quarticFeedbackBase m d i) d).1
  let slow := fun i : Fin 3 ↦ (prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    (R i) (quarticFeedbackBase m d i) d (K.det i)).1
  let c := fun i : Fin 3 ↦ physicalFeedbackEntryCap r (K.det i) (max (fast i) (slow i))
  have lower (i : Fin 3) : 1 ≤ fast i := (mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    (R i) (quarticFeedbackBase m d i) d).1
  have unit (i : Fin 3) := physicalFeedbackEntryCap_spec (r := r) (K.determinant i).property
    ((lower i).trans (le_max_left (fast i) (slow i)))
  have sub (i : Fin 3) : cap ≤ c i := by
    change min (c 0) (min (c 1) (c 2)) ≤ c i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨lt_min (unit 0).1 (lt_min (unit 1).1 (unit 2).1),(sub 0).trans_lt (unit 0).2.1,?_⟩
  intro i h hh hc
  have paid := ((unit i).2.2 h hh (hc.trans (sub i))).1
  have pos := mul_nonneg (K.det i).2 (Real.rpow_nonneg hh.le (physicalFeedbackGain r))
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left (fast i) (slow i)) pos).trans paid,
    (mul_le_mul_of_nonneg_right (le_max_right (fast i) (slow i)) pos).trans paid⟩

/-- The measured determinant floor on the elected cell implies every
inequality of the stage band. The word may cancel fast letters and
therefore take the coarser of the two physical wavelengths. -/
theorem prepaid_nativeGrid_band {r : ℕ} (P : PhysicalFeedbackParameters n r) {h Δ x C : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (price : 0 < C) (floor : h^P.detLoss ≤ C*Δ)
    (kind : x = blockExponent r ∨ x = blockExponent r+2*P.β) :
    let δ := h^(blockExponent r+2*P.β)
    let w := h^x
    δ ≤ w ∧ w ≤ 1 ∧ 0 < Δ ∧ δ^(1/2:ℝ) ≤ C*Δ ∧ w/(Real.sqrt w*Δ) ≤ C*h^(physicalFeedbackGain r) := by
  intro δ w
  have hΔ : 0 < Δ := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hh _).trans_le floor) price.le
  have det : P.detLoss ≤ physicalFeedbackMargin r/4 := P.determinant_loss
  have margin : physicalFeedbackMargin r ≤ blockExponent r/2 := by
    unfold physicalFeedbackMargin
    linarith only [blockExponent_pos r]
  have gap : physicalFeedbackGain r ≤ blockExponent r/2-P.detLoss := by
    unfold physicalFeedbackGain
    linarith only [det,margin]
  have half : P.detLoss ≤ (blockExponent r+2*P.β)/2 := by
    linarith only [det,margin,physicalFeedbackMargin_pos r,P.beta_pos]
  have windows := integerReturn_paper_windows hh small (blockExponent_pos r).le P.beta_pos.le hΔ floor gap half kind
  have root : Real.sqrt w = h^(x/2) := by
    dsimp [w]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le]; congr 1 <;> ring
  exact ⟨windows.1,windows.2.1,hΔ,windows.2.2.1,by simpa only [root] using windows.2.2.2⟩

/-- The depth may be used to size the high reference table before the
geometric coefficients of the current block have been supplied. -/
def nativeGridFeedbackDepth (n r : ℕ) : ℕ := (exists_seed_feedback_parameters n r).choose

theorem nativeGridFeedbackDepth_spec (n r : ℕ) :
    4 < ((nativeGridFeedbackDepth n r+1:ℕ):ℝ)*physicalFeedbackMargin r ∧
      3 ≤ physicalFeedbackGain r*((nativeGridFeedbackDepth n r+1:ℕ):ℝ) :=
  ⟨(exists_seed_feedback_parameters n r).choose_spec.1,(exists_seed_feedback_parameters n r).choose_spec.2.1⟩

/-- The exponent-only book underlying the registered two-tier return.
The two word losses are the native purchased word grades plus two. The
constant chart and cutoff coefficients contribute no loss in this table. -/
def nativeRegisteredReturnLossBook (n r m : ℕ) (p c μ₀ μ₁ : ℝ≥0) :
    (Fin 3 → ℝ≥0) × (Fin 3 → ℝ≥0) :=
  let d := nativeGridFeedbackDepth n r
  let w₀ : ℝ≥0 := ((quarticFeedbackBase m d 0 + 2 : ℕ) : ℝ≥0)
  let w₁ : ℝ≥0 := ((quarticFeedbackBase m d 1 + 2 : ℕ) : ℝ≥0)
  let pair := fun a b : ℝ≥0 => max (0+a+b) (0+b+a)
  let both := fun a : ℝ≥0 => (0+0)+max a a
  let recost := fun (i : ℕ) (old x w : ℝ≥0) => max old ((0+(i:ℝ≥0)*c)+(0+(x+w)))
  let f := both (pair p p)
  let y := recost 2 μ₀ f w₀
  let f₁ := both (pair p y)
  let z := recost 3 μ₁ f₁ w₁
  let f₂ := both (max (pair p z) (0+y+y))
  (![f,f₁,f₂],![p,y,z])

/-- Close the numerical half-mean charge in the same three-stage book
before choosing either exponent. No geometric rate or room is selected. -/
def nativeRegisteredTwoTierLoss (n r m : ℕ) (count : ℝ≥0) : Fin 3 → ℝ :=
  let d := nativeGridFeedbackDepth n r
  let p := count + ((quarticFeedbackOrder m d : ℕ) : ℝ≥0)
  let μ₁ : ℝ≥0 := ((8 * (quarticFeedbackBase m d 0 + 3) : ℕ) : ℝ≥0)
  let first := nativeRegisteredReturnLossBook n r m p count 0 μ₁
  let last := nativeRegisteredReturnLossBook n r m p count
    (max (first.2 1) (p+(first.1 2/2+1))) (max (first.2 2) μ₁)
  fun i => ((i.val+2:ℕ):ℝ)*(count:ℝ)+(last.1 i:ℝ)

def nativeRegisteredTwoTierSampling (n r m : ℕ) (count : ℝ≥0) :
    PhysicalFeedbackParameters n r :=
  let loss := nativeRegisteredTwoTierLoss n r m count
  physicalSamplingParameters n r (feedbackLossTotal Finset.univ loss)
    (feedbackLossTotal_nonneg Finset.univ loss)

theorem nativeRegisteredTwoTierLoss_count (n r m : ℕ) (count : ℝ≥0) :
    (count:ℝ) ≤ feedbackLossTotal Finset.univ (nativeRegisteredTwoTierLoss n r m count) := by
  have h := feedbackLossTotal_term Finset.univ (nativeRegisteredTwoTierLoss n r m count)
    (i:=0) (Finset.mem_univ _)
  apply le_trans _ h
  unfold nativeRegisteredTwoTierLoss
  simp only [Fin.val_zero,zero_add,Nat.cast_ofNat]
  exact (show (count:ℝ) ≤ 2*(count:ℝ) by linarith only [count.property]).trans
    (le_add_of_nonneg_right (NNReal.coe_nonneg _))

/-- The pad buys the true aperture exponent, not a replacement angular
dimension. Both losses refer to the same single early sampler. -/
theorem nativeRegisteredTwoTierSampling_halo (n r m d aperture : ℕ) (hn : 1 ≤ n)
    (exponent : {s:ℝ // 0<s}) (exponent_le : (exponent:ℝ) ≤ 1)
    (count : ℝ≥0)
    (paid : spectralCalibration n (d+6*n*(aperture+2)) exponent ≤ count) :
    let P := nativeRegisteredTwoTierSampling n r m count
    let haloLoss := (n:ℝ)*((aperture:ℝ)+2)*P.β
    12*haloLoss < P.η-P.β ∧
      12*haloLoss < (exponent:ℝ)*P.η-2*(d:ℝ)*P.β := by
  intro P haloLoss
  let loss := nativeRegisteredTwoTierLoss n r m count
  let K := feedbackLossTotal Finset.univ loss
  let nn : 0≤K := feedbackLossTotal_nonneg Finset.univ loss
  have calibration : (36*(n:ℝ)+2*((d+6*n*(aperture+2):ℕ):ℝ))/(exponent:ℝ) ≤ K :=
    (NNReal.coe_le_coe.mpr paid).trans (nativeRegisteredTwoTierLoss_count n r m count)
  have gap := physicalSamplingParameters_spectral_gap n r K nn exponent exponent.property
    (d+6*n*(aperture+2)) calibration
  change 12*(n:ℝ)*(P.β+P.β+P.β) <
    min (P.η-P.β) ((exponent:ℝ)*P.η-2*((d+6*n*(aperture+2):ℕ):ℝ)*P.β) at gap
  have mixed := (lt_min_iff.mp gap).2
  push_cast at mixed
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have b := P.beta_pos
  have a : 0 ≤ ((d:ℝ)*P.β) := mul_nonneg (Nat.cast_nonneg _) b.le
  have c : 0 ≤ ((36*(n:ℝ)-1)*P.β) := mul_nonneg (by linarith only [hn']) b.le
  have upper := mul_le_mul_of_nonneg_right exponent_le P.eta_pos.le
  dsimp only [haloLoss]
  constructor <;> nlinarith only [mixed,a,c,upper,b]

#print axioms nativeRegisteredTwoTierLoss_count
#print axioms nativeRegisteredTwoTierSampling_halo

/-- The complete three-stage finite loss inventory is known before
either sampling exponent or the amplitude is chosen. -/
def nativeGridParameterLoss (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) : Fin 3 → ℝ :=
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m (nativeGridFeedbackDepth n r) R K count
  fun i ↦ ((i.val+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ)

/-- Choose the single beta and eta used by the physical determinant,
the three-stage book and the original simultaneous sampling. Beta is
strictly smaller than eta; their equality would erase the ordinary
small-ball exponent. -/
def nativeGridFeedbackParameters (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) : PhysicalFeedbackParameters n r :=
  let loss := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  physicalSamplingParameters n r (feedbackLossTotal Finset.univ loss) (feedbackLossTotal_nonneg Finset.univ loss)

theorem nativeGridFeedbackParameters_reserve (r m : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) (i : Fin 3) :
    let d := nativeGridFeedbackDepth n r
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K count P
    ∀ loss : ℝ, loss ≤ (K.primaryCount.loss:ℝ)*(P.β+P.η) →
      (rates i).cutLoss+((i.val+2:ℕ):ℝ)*loss+(rates i).seedLoss ≤ 1/40 := by
  intro d P rates loss hl
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  have p := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ i)
  change (((i.val+2:ℕ):ℝ)*(K.primaryCount.loss:ℝ)+((book.1 i).loss:ℝ))*(P.β+P.η) ≤ 1/160 at p
  have cap : 0+((i.val+2:ℕ):ℝ)*((K.primaryCount.loss:ℝ)*(P.β+P.η))+
      ((book.1 i).loss:ℝ)*(P.β+P.η) ≤ 1/40 := by nlinarith only [p]
  exact (add_le_add (add_le_add (le_refl (0:ℝ))
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((i.val+2:ℕ):ℝ))))
    (le_refl (((book.1 i).loss:ℝ)*(P.β+P.η)))).trans cap

/-- Pick the depth, then the graded raw geometric prices, then beta and
eta once. The three reserve inequalities and two contractions are
available before choosing a state or an amplitude. -/
theorem exists_prepaid_nativeGrid_parameters (r m : ℕ) :
    ∃ d : ℕ, 4 < ((d+1:ℕ):ℝ)*physicalFeedbackMargin r ∧
      3 ≤ physicalFeedbackGain r*((d+1:ℕ):ℝ) ∧
      ∀ (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) (count : ℝ≥0),
      ∃ P : PhysicalFeedbackParameters n r,
      let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K count P
      (∀ i : Fin 3, (rates i).cutLoss+((i.val+2:ℕ):ℝ)*((K.primaryCount.loss:ℝ)*(P.β+P.η))+
        (rates i).seedLoss ≤ 1/40) ∧
      let cap := prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K
      0 < cap ∧ cap < 1 ∧ ∀ i : Fin 3, ∀ h : ℝ, 0 < h → h ≤ cap →
        let g := quarticFeedbackBase m d i
        let fast := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d
        let slow := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d (K.det i)
        fast.1*((rates i).determinant*h^(rates i).gap) ≤ 1 ∧ slow.1*((rates i).determinant*h^(rates i).gap) ≤ 1 := by
  refine ⟨nativeGridFeedbackDepth n r,(nativeGridFeedbackDepth_spec n r).1,
    (nativeGridFeedbackDepth_spec n r).2,?_⟩
  intro R K count
  let d := nativeGridFeedbackDepth n r
  let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
  refine ⟨P,?_,prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K⟩
  intro i
  exact nativeGridFeedbackParameters_reserve (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis r m R K count i ((K.primaryCount.loss:ℝ)*(P.β+P.η)) le_rfl

/-- The three velocity lists of the elected book pay the fourth Gram source,
including the loss from the width exponent `blockExponent r + 2 * P.β`. -/
theorem nativeGridFeedbackParameters_fourth_reserve (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (count : ℝ≥0) (N : ℕ) :
    let L := nativeGridFeedbackDepth n r
    let bk := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m L R cost count
    let rate := quarticGramSeedRate N (bk.2 0) (bk.2 1) (bk.2 2) 2
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R cost count
    (rate.loss : ℝ) * (P.β + P.η) + 6 * P.β < blockExponent r / 64 := by
  intro L bk rate P
  let inv := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R cost count
  let K := feedbackLossTotal Finset.univ inv
  have hK : 0 ≤ K := feedbackLossTotal_nonneg _ _
  have stage : bk.1 2 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m L 2) 1
      (cost.mask 2) (bk.2 0) (bk.2 1) (bk.2 2) 2 :=
    prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m L R cost count 2
  have fold : rate.loss ≤ (bk.1 2).loss := by
    rw [stage]
    change rate.loss ≤ (0 + (cost.mask 2).loss) + max rate.loss rate.loss
    rw [zero_add, max_self]
    exact le_add_of_nonneg_left bot_le
  have budget : (rate.loss : ℝ) ≤ K := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (2 : Fin 3)))
    change (rate.loss : ℝ) ≤ 4 * (cost.primaryCount.loss : ℝ) + ((bk.1 2).loss : ℝ)
    have bound : (rate.loss : ℝ) ≤ ((bk.1 2).loss : ℝ) := by exact_mod_cast fold
    linarith only [bound, cost.primaryCount.loss.property]
  have fee := (mul_le_mul_of_nonneg_right budget (add_nonneg P.beta_pos.le P.eta_pos.le)).trans
    (show K * (P.β + P.η) ≤ blockExponent r / 160 from physicalSamplingParameters_stage_total_fee n r K hK)
  linarith only [fee, P.fine_width, blockExponent_pos r]

theorem nativeGridFeedbackParameters_separated (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    P.β < P.η :=
  physicalSamplingParameters_separated _ _ _ (feedbackLossTotal_nonneg _ _)

theorem nativeGridParameterLoss_primary (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) :
    (K.primaryCount.loss:ℝ) ≤ feedbackLossTotal Finset.univ
      (nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count) := by
  let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis
    m (nativeGridFeedbackDepth n r) R K count
  have term := feedbackLossTotal_term Finset.univ
    (nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count)
    (Finset.mem_univ (0:Fin 3))
  have paid : (K.primaryCount.loss:ℝ) ≤
      nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count 0 := by
    change (K.primaryCount.loss:ℝ) ≤ (2:ℝ)*(K.primaryCount.loss:ℝ)+((book.1 0).loss:ℝ)
    linarith only [K.primaryCount.loss.property, (book.1 0).loss.property]
  exact paid.trans term

/-- An early enlargement of the primary loss budget can pay the
sublevel exponent of the same original angular sampling law. -/
theorem nativeGridFeedbackParameters_spectral_gap (r m : ℕ) (R : Fin 3 → MixedInverseRates)
    (K : NativeGridSeedCosts) (count : ℝ≥0) (c : {v:ℝ // 0<v}) (dv : ℕ)
    (calibration : spectralCalibration n dv c ≤ K.primaryCount.loss) :
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count
    12*(n:ℝ)*(P.β+P.β+P.β) < min (P.η-P.β) ((c:ℝ)*P.η-2*(dv:ℝ)*P.β) := by
  intro P
  apply physicalSamplingParameters_spectral_gap n r _ (feedbackLossTotal_nonneg _ _) c c.property dv
  exact (NNReal.coe_le_coe.mpr calibration).trans
    (nativeGridParameterLoss_primary (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K count)

/-- The preselected slow return used in the recursive rates is the
one actually available for the purchased word at any block amplitude
under the common cap. -/
theorem prepaidGridReturn_at_cell_proportional (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (i : Fin 3) (P : PhysicalFeedbackParameters n r) (L : Site) (width : L.exponent = blockExponent r+2*P.β)
    (amplitudeCap : L.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K)
    («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (y : ℝ)
    (oldKind : «D».exponent = blockExponent r ∨ «D».exponent = blockExponent r+2*P.β)
    (baseWidth spread reserve : ℝ) (hs : 0 ≤ spread) (hr : 0 ≤ reserve)
    (oldWidth : «D».exponent = baseWidth ∨ «D».exponent = baseWidth+2*spread)
    (newWidth : y = baseWidth ∨ y = baseWidth+2*spread)
    (floor : L.amplitude^P.detLoss ≤ (K.det i:ℝ)*«D».determinant) :
    let g := quarticFeedbackBase m d i
    let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d (K.det i)
    ∀ raw : (R i).words j β basis «D» e L.G L.slope L.amplitude (g+3+d),
    ∀ C K' (paid : «D».sourcePlaced j e L.G g d L.slope L.amplitude C K'),
    let piece := «D».purchasedPiece j e L.G g d L.slope L.amplitude C K' raw.openDomain raw.inChart paid
    ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (a : Fin W.count),
    W.realField a = piece.paid.mode.realField → W.imagField a = piece.paid.mode.imagField →
    tab.phase a = materialIntegerPhase «D».label «D».phase «D».wavelength →
    ∃ fee : ℝ, let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (L.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    ForcingJet (g+2) v «D».domain «D».samples (fun x ↦ (fullIntegerVelocityOperators tab e x (some a)).1) fee ∧
      ForcingJet (g+2) v «D».domain «D».samples (fun x ↦ (fullIntegerVelocityOperators tab e x (some a)).2) fee ∧
      fee ≤ «D».seed*offer.2.value L.amplitude L.δ (spread+reserve) 1 := by
  intro g offer
  let buy := exists_purchasedWord_velocity_proportional (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d (K.det i)
  have band := prepaid_nativeGrid_band P L.positive L.small (K.determinant i).property floor oldKind
  have hδ : L.δ = L.amplitude^(blockExponent r+2*P.β) := congrArg (fun t : ℝ ↦ L.amplitude^t) width
  have bound := (prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K).2.2
    i L.amplitude L.positive amplitudeCap
  have gain : offer.1*((L.amplitude^«D».exponent)/(Real.sqrt (L.amplitude^«D».exponent)*«D».determinant)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left band.2.2.2.2 (zero_le_one.trans buy.choose_spec.choose_spec.1)).trans bound.2
  exact buy.choose_spec.choose_spec.2.2 «D» e he L.G
    (contMDiff_const_rescale L.reference L.smooth (L.scale:ℝ)⁻¹) L.slope L.amplitude L.δ baseWidth
    spread reserve y L.slope_le L.positive L.small (Real.rpow_pos_of_pos L.positive _) hs hr oldWidth newWidth
    (hδ.trans_le band.1) band.2.1 band.2.2.1 (by rw [hδ]; exact band.2.2.2.1) gain

/-- Use the original seed receipt with the cell's preselected velocity multiplier. -/
theorem prepaidGridReturn_at_cell (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (i : Fin 3) (P : PhysicalFeedbackParameters n r) (L : Site) (width : L.exponent = blockExponent r+2*P.β)
    (amplitudeCap : L.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K)
    («D» : Word) (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (y : ℝ)
    (oldKind : «D».exponent = blockExponent r ∨ «D».exponent = blockExponent r+2*P.β)
    (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (floor : L.amplitude^P.detLoss ≤ (K.det i:ℝ)*«D».determinant) :
    let g := quarticFeedbackBase m d i
    let offer := prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d (K.det i)
    ∀ raw : (R i).words j β basis «D» e L.G L.slope L.amplitude (g+3+d),
    ∀ C K' (paid : «D».sourcePlaced j e L.G g d L.slope L.amplitude C K'),
    let piece := «D».purchasedPiece j e L.G g d L.slope L.amplitude C K' raw.openDomain raw.inChart paid
    ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (a : Fin W.count),
    W.realField a = piece.paid.mode.realField → W.imagField a = piece.paid.mode.imagField →
    tab.phase a = materialIntegerPhase «D».label «D».phase «D».wavelength →
    ∀ (seed : ForcingSeedRate) (degree : ℕ), seed.Pays L.amplitude L.δ (P.β+P.η) degree «D».seed →
    ∃ fee : ℝ, let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (L.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
    ForcingJet (g+2) v «D».domain «D».samples (fun x ↦ (fullIntegerVelocityOperators tab e x (some a)).1) fee ∧
      ForcingJet (g+2) v «D».domain «D».samples (fun x ↦ (fullIntegerVelocityOperators tab e x (some a)).2) fee ∧
      (seed.times offer.2).Pays L.amplitude L.δ (P.β+P.η) (degree+1) fee := by
  intro g offer raw C K' paid piece W tab a realField imagField phase seed degree seedPaid
  obtain ⟨fee,re,im,bound⟩ := prepaidGridReturn_at_cell_proportional j β basis r m d R K i P L
    width amplitudeCap «D» e he y oldKind (blockExponent r) P.β P.η P.beta_pos.le P.eta_pos.le
    oldKind newKind floor raw C K' paid W tab a realField imagField phase
  exact ⟨fee,re,im,seedPaid.mul_slot L.positive (Real.rpow_pos_of_pos L.positive _) re.budget.2.1 bound⟩

/-- Lower the number of derivative rows at exactly the same observation
width, with the same real field and the same purchased fee. -/
private theorem lowerPurchasedVelocity {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {N k : ℕ} {ell : {s : ℝ // 0 < s}} {O Z : Set X} {f : X → A} {C : ℝ}
    (v : ForcingJet N ell O Z f C) (hk : k ≤ N) : ForcingJet k ell O Z f C :=
  ⟨v.smooth,v.smooth.of_le (by simp),v.budget.2.1,fun a ha ↦ v.budget.2.2 a (ha.trans hk)⟩

/-- The selected positive seed in a purchased earlier cell goes straight
into the source-order table of a later weight. The old seed, output fee,
grade and two velocity quadratures all refer to the same material word. -/
theorem prepaidGridWord_into_later_weight (r m d : ℕ) (R : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts)
    (count : ℝ≥0) (P : PhysicalFeedbackParameters n r) (L : Site) (width : L.exponent = blockExponent r+2*P.β)
    (cap : L.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m d R K)
    (i k : Fin 3) (earlier : i < k) («D» : Word) (U V Z : Weight) (mask : X → ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) (y : ℝ)
    (oldKind : «D».exponent = blockExponent r ∨ «D».exponent = blockExponent r+2*P.β)
    (newKind : y = blockExponent r ∨ y = blockExponent r+2*P.β)
    (floor : L.amplitude^P.detLoss ≤ (K.det i:ℝ)*«D».determinant) :
    let book := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count
    let τ := P.β+P.η
    let g := quarticFeedbackBase m d i
    let N := quarticFeedbackSourceOrder m d i
    let word := «D».prepaidMaterialCell j L U V Z i mask N (K.mask i) (book.2 0) (book.2 1) (book.2 2) τ
    let slot := (prepaidGridReturn (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) g d (K.det i)).2
    ∀ raw : (R i).words j β basis word e L.G L.slope L.amplitude N,
    ∀ C K' (paid : word.sourcePlaced j e L.G g d L.slope L.amplitude C K'),
    let piece := word.purchasedPiece j e L.G g d L.slope L.amplitude C K' raw.openDomain raw.inChart paid
    ∀ (W : QuarticWeight n M) (tab : WeightCarrierTable W) (a : Fin W.count),
    W.realField a = piece.paid.mode.realField → W.imagField a = piece.paid.mode.imagField →
    tab.phase a = materialIntegerPhase word.label word.phase word.wavelength →
    ∃ fee : ℝ, let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (L.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)⟩
      ForcingJet (quarticFeedbackSourceOrder m d k) v word.domain word.samples
        (fun x ↦ (fullIntegerVelocityOperators tab e x (some a)).1) fee ∧
      ForcingJet (quarticFeedbackSourceOrder m d k) v word.domain word.samples
        (fun x ↦ (fullIntegerVelocityOperators tab e x (some a)).2) fee ∧
      ((book.1 i).positiveRate.times slot).Pays L.amplitude L.δ τ (i.val+1) fee := by
  intro book τ g N word slot raw C K' paid piece W tab a re im phase
  have identity : word.seed = (book.1 i).positiveRate.value L.amplitude L.δ τ i.val := by
    have eq := prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d R K count i
    change _ = (book.1 i).positiveRate.value L.amplitude L.δ τ i.val
    rw [eq]
    rfl
  have old : (book.1 i).positiveRate.Pays L.amplitude L.δ τ i.val word.seed := by
    rw [identity]
    exact ⟨(book.1 i).positiveRate.value_nonneg L.positive.le (Real.rpow_nonneg L.positive.le _) _ _,le_rfl⟩
  obtain ⟨fee,jr,ji,charge⟩ := prepaidGridReturn_at_cell j β basis r m d R K i P L width cap
    word e he y oldKind newKind floor raw C K' paid W tab a re im phase (book.1 i).positiveRate i.val old
  have degree := quarticFeedback_earlier_order m d i k earlier
  exact ⟨fee,lowerPurchasedVelocity jr degree,lowerPurchasedVelocity ji degree,charge⟩

section Grid
variable (base : Base → OpenPartialHomeomorph M (E n)) (window : Base → Set M) (o : Base → E n)
  (s : {a : ℝ // 0 < a}) (I : Finset (Base × (Fin n → ℤ)))
  (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wavelength : κ → ℝ) (R : Fin 3 → MixedInverseRates)
  (K : NativeGridSeedCosts) (r m : ℕ) (U B C : MixedPhysicalWeight κ n M) (i : Fin 3)
  (cover : MixedPrimaryCover (site.withMaterialPhases phase wavelength) U)
  (grid : MixedFourierCells (Cut := I) (S := S) (F := F) (q := q)
    (site.withMaterialPhases phase wavelength) U B C i)
  (subordinate : grid.partition.IsSubordinate
    (fun c ↦ nativeGridWindow (base c.val.1) (window c.val.1) (o c.val.1) s c.val.2))

local notation "Lᵍ" => site.withMaterialPhases phase wavelength
local notation "dᵍ" => nativeGridFeedbackDepth n r
local notation "kᵍ" => nativeGridCountRate Base n
local notation "pᵍ" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K kᵍ
local notation "τᵍ" => ((pᵍ).β+(pᵍ).η)
local notation "gᵢ" => quarticFeedbackBase m dᵍ i
local notation "nᵢ" => quarticFeedbackSourceOrder m dᵍ i
local notation "bᵍ" => prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m dᵍ R K kᵍ
local notation "cᵢ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵍ R K kᵍ pᵍ i
local notation "labelsᵍ" => (fun c : I ↦ selectedReturnWordSet (grid.palette c) (i.val+2) (grid.window c) ((Lᵍ).forcing U B C i (grid.origin c)))
local notation "Nᵍ" => Fintype.card (MixedGridEntries labelsᵍ)
local notation "cellᵍ" => mixedGridCell labelsᵍ
local notation "wordᵍ" => mixedGridWord Lᵍ labelsᵍ grid.origin grid.geometry
local notation "maskᵍ" => (fun (a : Fin Nᵍ) (y : X) ↦ grid.partition (cellᵍ a) (((Lᵍ).chart (wordᵍ a).source).symm y))
local notation "outᵍ" => (fun a ↦ (wordᵍ a).prepaidMaterialCell j Lᵍ U B C i (maskᵍ a) nᵢ
    (K.mask i) ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ)
local notation "feeᵍ" => mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis (R i) gᵢ dᵍ

/-- The priced stage at the actual elected grid. The raw cells have
unit blank rows and their original symbol/placement geometry. The
determinant floor and the coarse/fine designation give the full band.
The derivative inputs are local tables of the earlier physical slots.

The remaining continuum-mean and normal-sampling terms are read
on the original partition. Its exact signed-symbol calculation yields
the complete Fourier mean book of these same prepaid positions. -/
def mixedStageInput_of_prepaid_native_grid_on_mask
    (siteWidth : site.exponent = blockExponent r+2*(pᵍ).β)
    (siteCap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵍ R K)
    (primaryLoss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τᵍ)
    (shape : ∀ a, (R i).words j β basis ({(wordᵍ a).blank with seed := 1} : Word)
      ((Lᵍ).chart (wordᵍ a).source) (Lᵍ).G (Lᵍ).slope (Lᵍ).amplitude nᵢ)
    (support : ∀ a, (wordᵍ a).domain ∩ tsupport (maskᵍ a) ⊆ (wordᵍ a).outerBody)
    (point : ∀ a z, z ∈ (wordᵍ a).samples ∩ tsupport (maskᵍ a) →
      MixedCellPointTables (wordᵍ a) Lᵍ U B C i nᵢ (maskᵍ a) (K.mask i)
        ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ z)
    (inWindow : ∀ a, ((Lᵍ).chart (wordᵍ a).source).symm '' (wordᵍ a).outerBody ⊆ (Lᵍ).window (wordᵍ a).source)
    (kind : ∀ a, (wordᵍ a).exponent = blockExponent r ∨ (wordᵍ a).exponent = blockExponent r+2*(pᵍ).β)
    (floor : ∀ a, (Lᵍ).amplitude^(pᵍ).detLoss ≤ (K.det i:ℝ)*(wordᵍ a).determinant)
    (nMean : ℕ) (means : Fin nMean → QuarticMeanField n M) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (upper : ∀ b z, z ∈ (Lᵍ).obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((Lᵍ).chart b).symm : X → M)) z gᵢ (Lᵍ).δ ≤ meanValue b z)
    (remaining : grid.RemainingMeanErrors site phase wavelength U B C i j dᵍ gᵢ (feeᵍ).1 (feeᵍ).2
      ((Lᵍ).transition gᵢ) (Lᵍ).δ meanValue meanError (Lᵍ).slope Finset.univ means)
    (move : ∀ b z, z ∈ (Lᵍ).obs b → (Real.sqrt (Lᵍ).amplitude)^(i.succ.val+1)*meanValue b z ≤
      (K.meanMovement i:ℝ)*((Lᵍ).amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lᵍ).δ^(-3*(i.succ.val:ℝ)/2)))
    (err : ∀ b z, z ∈ (Lᵍ).obs b → ∀ k ≤ gᵢ, (Real.sqrt (Lᵍ).amplitude)^(i.succ.val+1)*meanError b z k ≤
      (K.meanError i:ℝ)*(Lᵍ).amplitude^(2+1/8:ℝ)) :
    MixedStageInput (Cut := I) (q := q) j β basis Lᵍ (R i) cᵢ gᵢ dᵍ U B C i cover := by
  have tau0 : 0 ≤ τᵍ := add_nonneg (pᵍ).beta_pos.le (pᵍ).eta_pos.le
  have width : (Lᵍ).δ = (Lᵍ).amplitude^(blockExponent r+2*(pᵍ).β) := congrArg (fun t : ℝ ↦ site.amplitude^t) siteWidth
  have off (a : Fin Nᵍ) (y : X) (hy : y ∈ (wordᵍ a).domain) (miss : y ∉ (wordᵍ a).outerBody) : maskᵍ a y = 0 := by
    have exterior : y ∉ tsupport (maskᵍ a) := fun h ↦ miss (support a ⟨hy,h⟩)
    exact (notMem_tsupport_iff_eventuallyEq.mp exterior).eq_of_nhds
  have band (a : Fin Nᵍ) := prepaid_nativeGrid_band pᵍ (Lᵍ).positive (Lᵍ).small
    (K.determinant i).property (floor a) (kind a)
  have raw (a : Fin Nᵍ) := (wordᵍ a).prepaid_geometry_of_mask_samples j β basis Lᵍ (R i) U B C i nᵢ
    (maskᵍ a) (K.mask i) ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ tau0 (shape a) (off a) (band a).2.1 (point a)
  have inTarget (a : Fin Nᵍ) : (outᵍ a).body ⊆ ((Lᵍ).chart (outᵍ a).source).target := by
    have subset : (outᵍ a).body ⊆ (outᵍ a).outerBody :=
      mixedWordBody_subset (outᵍ a).forcing (raw a).compact.isClosed (raw a).input.2.2.1
    exact subset.trans ((raw a).sampledBody.trans ((raw a).sample.trans (raw a).inChart))
  have count := mixedGrid_cutCount_of_partition base window o s I grid.partition subordinate Lᵍ j U B C i wordᵍ cellᵍ maskᵍ
    (fun _ _ _ h ↦ h) inTarget
  have hs := (prepaidGridCap_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵍ R K).2.2
    i (Lᵍ).amplitude (Lᵍ).positive siteCap
  have book := grid.prepaidGrid_fourierMeanErrorBounds site phase wavelength U B C i j nᵢ
    (K.mask i) ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ dᵍ gᵢ (feeᵍ).1 (feeᵍ).2
    ((Lᵍ).transition gᵢ) (Lᵍ).δ meanValue meanError (Lᵍ).slope Finset.univ means remaining
  refine ⟨Nᵍ,outᵍ,cellᵍ,mixedGridWord_unique Lᵍ labelsᵍ grid.origin grid.geometry,maskᵍ,?_,raw,inWindow,?_,
    (nativeGridFeedbackDepth_spec n r).2,hs.1,
    nativeGridFeedbackParameters_reserve (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m R K kᵍ i cover.loss primaryLoss,
    ?_,?_,nMean,means,meanValue,meanError,upper,book,move,err⟩
  · intro b a
    exact (wordᵍ a).prepaidMaterialCell_reads j site phase wavelength U B C i nᵢ (maskᵍ a)
      (K.mask i) ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ (shape a).inChart b
  · intro a
    exact ⟨width.trans_le (band a).1,(band a).2.1,(band a).2.2.1,
      by rw [width]; exact (band a).2.2.2.1,(band a).2.2.2.2⟩
  · intro a
    have receipt := ((wordᵍ a).prepaidMaterialCell_seed_value j Lᵍ U B C i nᵢ (maskᵍ a)
      (K.mask i) ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ (prepaidGridBase r K kᵍ i)).le
    change _ ≤ ((((bᵍ).1 i).stageRates (prepaidGridBase r K kᵍ i) τᵍ).seed:ℝ)*
      (Lᵍ).amplitude^(-(((bᵍ).1 i).stageRates (prepaidGridBase r K kᵍ i) τᵍ).seedLoss)*(Lᵍ).δ^(-3*(i.val:ℝ)/2)
    rw [prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m dᵍ R K kᵍ i]
    exact receipt
  · intro b z _
    have h := count b z
    change _ ≤ (nativeGridCountRate Base n:ℝ)*(Lᵍ).amplitude^(-(0:ℝ))
    rw [neg_zero,Real.rpow_zero,mul_one]
    have h' : ((Finset.image cellᵍ (activeIntegerPacketModes (Lᵍ).chart (fun a ↦ (outᵍ a).source) (fun a ↦ (outᵍ a).body) b z)).card : ℝ) ≤
        (Fintype.card Base : ℝ) * 2 ^ n := h
    simpa only [nativeGridCountRate, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat] using h'

/-- A caller with earlier fields available on the full sample set
can use the same stage and the same output without restricting its
own tables in advance. -/
def mixedStageInput_of_prepaid_native_grid
    (siteWidth : site.exponent = blockExponent r+2*(pᵍ).β)
    (siteCap : site.amplitude ≤ prepaidGridCap (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m dᵍ R K)
    (primaryLoss : (cover.loss:ℝ) ≤ (K.primaryCount.loss:ℝ)*τᵍ)
    (shape : ∀ a, (R i).words j β basis ({(wordᵍ a).blank with seed := 1} : Word)
      ((Lᵍ).chart (wordᵍ a).source) (Lᵍ).G (Lᵍ).slope (Lᵍ).amplitude nᵢ)
    (support : ∀ a, (wordᵍ a).domain ∩ tsupport (maskᵍ a) ⊆ (wordᵍ a).outerBody)
    (point : ∀ a z, z ∈ (wordᵍ a).samples →
      MixedCellPointTables (wordᵍ a) Lᵍ U B C i nᵢ (maskᵍ a) (K.mask i)
        ((bᵍ).2 0) ((bᵍ).2 1) ((bᵍ).2 2) τᵍ z)
    (inWindow : ∀ a, ((Lᵍ).chart (wordᵍ a).source).symm '' (wordᵍ a).outerBody ⊆ (Lᵍ).window (wordᵍ a).source)
    (kind : ∀ a, (wordᵍ a).exponent = blockExponent r ∨ (wordᵍ a).exponent = blockExponent r+2*(pᵍ).β)
    (floor : ∀ a, (Lᵍ).amplitude^(pᵍ).detLoss ≤ (K.det i:ℝ)*(wordᵍ a).determinant)
    (nMean : ℕ) (means : Fin nMean → QuarticMeanField n M) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ)
    (upper : ∀ b z, z ∈ (Lᵍ).obs b →
      meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((Lᵍ).chart b).symm : X → M)) z gᵢ (Lᵍ).δ ≤ meanValue b z)
    (remaining : grid.RemainingMeanErrors site phase wavelength U B C i j dᵍ gᵢ (feeᵍ).1 (feeᵍ).2
      ((Lᵍ).transition gᵢ) (Lᵍ).δ meanValue meanError (Lᵍ).slope Finset.univ means)
    (move : ∀ b z, z ∈ (Lᵍ).obs b → (Real.sqrt (Lᵍ).amplitude)^(i.succ.val+1)*meanValue b z ≤
      (K.meanMovement i:ℝ)*((Lᵍ).amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*(Lᵍ).δ^(-3*(i.succ.val:ℝ)/2)))
    (err : ∀ b z, z ∈ (Lᵍ).obs b → ∀ k ≤ gᵢ, (Real.sqrt (Lᵍ).amplitude)^(i.succ.val+1)*meanError b z k ≤
      (K.meanError i:ℝ)*(Lᵍ).amplitude^(2+1/8:ℝ)) :
    MixedStageInput (Cut := I) (q := q) j β basis Lᵍ (R i) cᵢ gᵢ dᵍ U B C i cover :=
  mixedStageInput_of_prepaid_native_grid_on_mask (base := base) (window := window) (o := o)
    (s := s) (I := I) (subordinate := subordinate) (site := site) (phase := phase) (wavelength := wavelength)
    (R := R) (K := K) (r := r) (m := m) (U := U) (B := B) (C := C) (i := i) (cover := cover) (grid := grid)
    (j := j) (β := β) (basis := basis) siteWidth siteCap primaryLoss shape support
    (fun a z hz ↦ point a z hz.1) inWindow kind floor nMean means meanValue meanError upper remaining move err

end Grid

/-- Both prices of the actual mixed weight increase with the primary
count coefficient. The cut and seed factors and the degree of the
signed word count stay at their original stage values. -/
theorem mixedChainPrices_mono_primaryCount (L : Site) (R : MixedInverseRates) (c : MixedStageRates)
    (m depth degree : ℕ) {actual prepaid : ℝ≥0} (many : actual ≤ prepaid) :
    let seen := mixedChainPrices (q := q) j β basis L R c m depth degree actual
    let bought := mixedChainPrices (q := q) j β basis L R c m depth degree prepaid
    seen.1 ≤ bought.1 ∧ seen.2 ≤ bought.2 := by
  let fees := mixedUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have spec := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
  have hC : 0 ≤ fees.1 := zero_le_one.trans spec.1
  have hK : 0 ≤ fees.2 := spec.2.1
  have hT : 0 ≤ L.transition m :=
    zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
  have move : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
    dsimp [mixedMovementPrice,packetTransitionPrice]
    positivity
  have err : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
    dsimp [mixedLastPrice,packetTransportPrice]
    positivity
  have letters : 1+2*(actual:ℝ) ≤ 1+2*(prepaid:ℝ) := by
    linarith [NNReal.coe_le_coe.mpr many]
  have mass : (c.cut:ℝ)*(1+2*(actual:ℝ))^degree*c.seed ≤ (c.cut:ℝ)*(1+2*(prepaid:ℝ))^degree*c.seed :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) letters degree) c.cut.property) c.seed.property
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left mass move),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left mass err)⟩

/-- Send the observed cover's stage to a block that has prepaid an upper
bound on its count. The same output, character support, native prices and
observation width are used for the following two weights. -/
def MixedStageInput.paidStage_at_primaryCount {Cut : Type*} [DecidableEq Cut]
    {L : Site} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ} {U V Z : Weight}
    {i : Fin 3} {cover : MixedPrimaryCover L U}
    (stage : MixedStageInput (Cut := Cut) (q := q) j β basis L R c m depth U V Z i cover)
    (primaryCount : ℝ≥0) (many : cover.countRate ≤ primaryCount) :
    PaidQuarticStage L m U V Z i (mixedChainPrices (q := q) j β basis L R c m depth (i.val+2) primaryCount) := by
  let paid := stage.paidStage j β basis
  have lift := mixedChainPrices_mono_primaryCount (q := q) j β basis L R c m depth (i.val+2) many
  exact ⟨paid.output,paid.native,paid.usesSource,fun priorB priorC b z hz ↦
    (paid.weightPrices priorB priorC b z hz).map (fun w ↦
      w.enlarge L.positive.le (Real.rpow_nonneg L.positive.le _) lift.1 lift.2)⟩

/-- Restrict the inspected derivatives of a realized stage. Its output,
source identity and all movement and error fees are the original ones. -/
def PaidQuarticStage.lower_order {L : Site} {m high : ℕ} {U V Z : Weight} {i : Fin 3} {price : ℝ × ℝ}
    (stage : PaidQuarticStage L high U V Z i price) (order : m ≤ high) :
    PaidQuarticStage L m U V Z i price where
  output := stage.output
  native := stage.native.lower (Nat.add_le_add_right order 2)
  usesSource := stage.usesSource
  weightPrices := fun priorB priorC b z hz ↦
    (stage.weightPrices priorB priorC b z hz).map (fun p ↦ p.lower_order order)

/-- Three realized stages bought with the observation reserve assemble the
same four fields at the block's output grade. Their original prices apply
whether each stage used a pure or a mixed word construction. -/
theorem quarticPacketPrices_of_reserved_paid_stages (L : Site) (m N d : ℕ) (block : TransferBlock)
    (U : Weight) (price : Fin 3 → ℝ × ℝ)
    (s : PaidQuarticStage L (quarticFeedbackBase (max m N) d 0) U U U 0 (price 0))
    (t : PaidQuarticStage L (quarticFeedbackBase (max m N) d 1) U s.output U 1 (price 1))
    (u : PaidQuarticStage L (quarticFeedbackBase (max m N) d 2) U s.output t.output 2 (price 2))
    (K₀ E₀ : ℝ) (primary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀))
    (K E₁ : ℝ) (pos : 0 ≤ K) (baseK : K₀ ≤ K) (baseE : E₀ ≤ E₁)
    (budget : 4*K ≤ block.velocityPrice ∧ 4*E₁+2^m*(10*K^2) ≤ block.comparisonPrice)
    (caps : ∀ i, (price i).1 ≤ K ∧ (price i).2 ≤ E₁) :
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,s.output.weight,t.output.weight,u.output.weight]
    ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
      L.demand L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  have order (i : Fin 3) : quarticFeedbackBase m d i ≤ quarticFeedbackBase (max m N) d i :=
    Nat.add_le_add_right (Nat.le_max_left m N) _
  exact quarticPacketPrices_of_paidStages L m d block U price
    (s.lower_order (order 0)) (t.lower_order (order 1)) (u.lower_order (order 2))
    K₀ E₀ primary K E₁ pos baseK baseE budget caps

/-- Assemble the fixed primary and the three installed component families
from their mean and mode germs and their finite sums. The high-order
two-quadrature tables and the final packet use the same labeled fields. -/
theorem quarticPacketPrices_of_reserved_components (L : Site) (m N d : ℕ) (block : TransferBlock)
    (U : Weight) (count : Fin 3 → ℕ) («D» : ∀ i, QuarticComponentData n «ι» (count i))
    (P : Fin 3 → QuarticMeanField n M) (modes : ∀ i, Fin (count i) → QuarticModeField n M)
    (label : ∀ i, Fin (count i) → Row) (price : Fin 3 → ℝ × ℝ)
    (K₀ E₀ : ℝ) (primary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀))
    (K E₁ : ℝ) (pos : 0 ≤ K) (baseK : K₀ ≤ K) (baseE : E₀ ≤ E₁)
    (budget : 4*K ≤ block.velocityPrice ∧ 4*E₁+2^m*(10*K^2) ≤ block.comparisonPrice)
    (caps : ∀ i, (price i).1 ≤ K ∧ (price i).2 ≤ E₁) :
    let W : Fin 3 → Weight := fun i ↦
      ⟨QuarticWeight.fromComponents («D» i).wavelength (P i) (modes i),label i⟩
    let ws : Fin 4 → QuarticWeight n M := ![U.weight,(W 0).weight,(W 1).weight,(W 2).weight]
    let pack := QuarticPacketFamily.ofWeights ws
    let grade := quarticFeedbackBase (max m N) d
    (∀ i : Fin 3, («D» i).MeanReady L.chart L.obs (pack.forcing L.demand i.succ)
      L.reference L.σ L.δ (grade i) (P i)) →
    (∀ i a, («D» i).ModeReady L.chart L.obs L.reference L.σ L.δ (grade i) a (modes i a)) →
    (∀ i a b z, z ∈ L.obs b → NativePacketBound (L.chart b) z (grade i+2) L.δ
      (modes i a).imagField ((«D» i).packetValue b z a)) →
    (∀ i : Fin 3, ∀ b z, z ∈ L.obs b →
      |Real.sqrt L.amplitude|^(i.succ.val+1)*((«D» i).meanValue b z+∑ a, («D» i).packetValue b z a) ≤
        (price i).1*(L.amplitude^(((i.succ.val:ℝ)+1)/2-1/40)*L.δ^(-3*(i.succ.val:ℝ)/2)) ∧
      ∀ k ≤ grade i, |Real.sqrt L.amplitude|^(i.succ.val+1)*((«D» i).meanError b z k+∑ a, («D» i).packetError b z k a) ≤
        (price i).2*L.amplitude^(2+1/8:ℝ)) →
    (∀ i, ∃ table : (W i).Native L.chart L.obs (grade i+2) L.δ,
      table.meanPrice = («D» i).meanValue ∧ table.wordPrice = («D» i).packetValue) ∧
      ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices pack L.demand L.reference (L.chart b) z
        block m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  classical
  intro W ws pack grade mean mode imag sums
  constructor
  · intro i
    exact ⟨MixedPhysicalWeight.nativeOfComponents («D» i) (P i) (modes i) (label i)
      (fun b z hz ↦ (mean i b z hz).1)
      (fun b z hz a ↦ ⟨(mode i a b z hz).1,imag i a b z hz⟩),rfl,rfl⟩
  · intro b z hz
    have hv : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
    have lower (i : Fin 3) : m ≤ grade i :=
      (Nat.le_max_left m N).trans (quarticFeedbackBase_ge (max m N) d i)
    have stage (i : Fin 3) := («D» i).weightPricesOfComponents (i := i.succ) (P i) (modes i)
      (mean i) (mode i) (sums i) b z hz
    refine ⟨quarticPacketPrices_of_weightPrices ws L.demand L.reference (L.chart b) z block m
      (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K E₁ pos budget.1 budget.2 ?_⟩
    intro i
    match i with
    | ⟨0, _⟩ => exact (primary b z hz).some.enlarge L.positive.le hv baseK baseE
    | ⟨1, _⟩ => exact ((stage 0).lower_order (lower 0)).enlarge L.positive.le hv (caps 0).1 (caps 0).2
    | ⟨2, _⟩ => exact ((stage 1).lower_order (lower 1)).enlarge L.positive.le hv (caps 1).1 (caps 1).2
    | ⟨3, _⟩ => exact ((stage 2).lower_order (lower 2)).enlarge L.positive.le hv (caps 2).1 (caps 2).2

section ReservedOrder

variable {Cuts : Type*} [DecidableEq Cuts]
variable (r m N : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) (count : ℝ≥0)
variable (L : MixedPhysicalSite κ «ι» n M) (U : MixedPhysicalWeight κ n M) (cover : MixedPrimaryCover L U)
local notation "depthₕ" => nativeGridFeedbackDepth n r
local notation "gradeₕ" => quarticFeedbackBase (max m N) depthₕ
local notation "paramsₕ" => nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
  j β basis r (max m N) R cost count
local notation "ratesₕ" => prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
  j β basis r (max m N) depthₕ R cost count paramsₕ
local notation "stageₕ" => (fun (i : Fin 3) (V Z : Weight) ↦
  MixedStageInput (Cut := Cuts) (q := q) j β basis L (R i) (ratesₕ i) (gradeₕ i) depthₕ U V Z i cover)
local notation "sourceₕ" => (fun (i : Fin 3) («D» : Word) ↦ 0 < «D».seed ∧
  IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (L.amplitude^«D».exponent)) N «D».seed «D».forcing ∧
  «D».seed ≤ ((ratesₕ i).seed:ℝ)*L.amplitude^(-(ratesₕ i).seedLoss)*L.δ^(-3*(i.val:ℝ)/2))

/-- Buy the three source orders at the fixed observation demand before
choosing the shared exponents and words. The actual rows retain their
seeds at order N, while the same four weights pay the block at order m. -/
theorem quarticPacketPrices_of_reserved_grid_stages (block : TransferBlock)
    (s : stageₕ 0 U U) (t : stageₕ 1 (s.output j β basis) U)
    (u : stageₕ 2 (s.output j β basis) (t.output j β basis))
    (K₀ E₀ : ℝ) (primary : ∀ b z, z ∈ L.obs b →
      Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
        (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀))
    (K E₁ : ℝ) (pos : 0 ≤ K) (baseK : K₀ ≤ K) (baseE : E₀ ≤ E₁)
    (budget : 4*K ≤ block.velocityPrice ∧ 4*E₁+2^m*(10*K^2) ≤ block.comparisonPrice)
    (caps : ∀ i : Fin 3, let price := mixedChainPrices (q := q) j β basis L (R i) (ratesₕ i) (gradeₕ i) depthₕ (i.val+2) cover.countRate
      price.1 ≤ K ∧ price.2 ≤ E₁) :
    let ws : Fin 4 → QuarticWeight n M :=
      ![U.weight,(s.output j β basis).weight,(t.output j β basis).weight,(u.output j β basis).weight]
    (∀ a, sourceₕ 0 (s.words a)) ∧ (∀ a, sourceₕ 1 (t.words a)) ∧ (∀ a, sourceₕ 2 (u.words a)) ∧
      ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
        L.demand L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  classical
  intro ws
  have source {i : Fin 3} {V Z : Weight} (step : stageₕ i V Z) (a : Fin step.count) :
      sourceₕ i (step.words a) := by
    have paid := (step.geometry a).input
    have hn : N ≤ gradeₕ i+3+depthₕ := by
      have base := quarticFeedbackBase_ge (max m N) depthₕ i
      have reserve := Nat.le_max_right m N
      omega
    exact ⟨(step.geometry a).seed_pos,
      ⟨paid.1,paid.2.1,paid.2.2.1,fun k hk z hz ↦ paid.2.2.2 k (hk.trans hn) z hz⟩,step.seedBound a⟩
  let price (i : Fin 3) := mixedChainPrices (q := q) j β basis L (R i) (ratesₕ i)
    (gradeₕ i) depthₕ (i.val+2) cover.countRate
  exact ⟨source s,source t,source u,
    quarticPacketPrices_of_reserved_paid_stages L m N depthₕ block U price
      (s.paidStage j β basis) (t.paidStage j β basis) (u.paidStage j β basis)
      K₀ E₀ primary K E₁ pos baseK baseE budget caps⟩

end ReservedOrder

/-- Reserve the actual high-order three-stage book before the material site.
The same block pays the four weights at order `m` and retains the three original
word sources at order `N`. -/
theorem exists_reserved_prepaid_grid_block_of_count_bound
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m N : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (count primaryCount : ℝ≥0) (K₀ E₀ : ℝ) :
    let d := nativeGridFeedbackDepth n r
    let top := max m N
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r top R cost count
    let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r top d R cost count P
    let total := earlyMixedTotals (κ := κ) (q := q) j β basis A windows top d R rates primaryCount K₀ E₀
    ∃ block : TransferBlock,
      block.grade = Checks.outputGrade (blockExponent r) ∧ block.ε = blockExponent r/2048 ∧
      4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice ∧
      CorrectionSourceObservation A block (quarticFeedbackOrder top d) ∧
      ∀ (Cuts : Type*) [DecidableEq Cuts] (L : Site) (U : Weight) (cover : MixedPrimaryCover L U),
        L.atlas = A → L.window = windows.window → cover.countRate ≤ primaryCount →
        let stage := fun (i : Fin 3) (V Z : Weight) ↦
          MixedStageInput (Cut := Cuts) (q := q) j β basis L (R i) (rates i)
            (quarticFeedbackBase top d i) d U V Z i cover
        ∀ (s : stage 0 U U) (t : stage 1 (s.output j β basis) U)
          (u : stage 2 (s.output j β basis) (t.output j β basis)),
        (∀ b z, z ∈ L.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
          (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀)) →
        let source := fun (i : Fin 3) («D» : Word) ↦ 0 < «D».seed ∧
          IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (L.amplitude^«D».exponent)) N «D».seed «D».forcing ∧
          «D».seed ≤ ((rates i).seed:ℝ)*L.amplitude^(-(rates i).seedLoss)*L.δ^(-3*(i.val:ℝ)/2)
        let ws : Fin 4 → QuarticWeight n M :=
          ![U.weight,(s.output j β basis).weight,(t.output j β basis).weight,(u.output j β basis).weight]
        (∀ a, source 0 (s.words a)) ∧ (∀ a, source 1 (t.words a)) ∧ (∀ a, source 2 (u.words a)) ∧
          ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
            L.demand L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  intro d top P rates total
  have bounds := earlyMixedTotals_spec (κ := κ) (q := q) j β basis A windows top d R rates
    primaryCount.property K₀ E₀
  have movement : 0 ≤ total.1 := bounds.1
  have remainder : 0 ≤ total.2 := bounds.2.1
  let velocity : ℝ≥0 := ⟨4*total.1,by positivity⟩
  let comparison : ℝ≥0 := ⟨4*total.2+2^m*(10*total.1^2),by positivity⟩
  obtain ⟨block,grade,exponent,error,speed,observe⟩ :=
    exists_correctionOrder_block A r (quarticFeedbackOrder top d) comparison velocity
  have budget : 4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice :=
    ⟨by rw [speed]; exact le_rfl,
      by rw [error]; exact le_rfl⟩
  refine ⟨block,grade,exponent,budget.1,budget.2,observe,?_⟩
  intro Cuts _ L U cover atlas window population stage s t u primary
  apply quarticPacketPrices_of_reserved_grid_stages (Cuts := Cuts) j β basis r m N R cost count L U cover
    block s t u K₀ E₀ primary total.1 total.2 movement bounds.2.2.1 bounds.2.2.2.1 budget
  intro i
  let bought := mixedChainPrices (q := q) j β basis L (R i) (rates i)
    (quarticFeedbackBase top d i) d (i.val+2) primaryCount
  have charges : bought.1 ≤ total.1 ∧ bought.2 ≤ total.2 := by
    dsimp only [bought]
    rw [mixedChainPrices_eq_early j β basis A windows L atlas window]
    exact bounds.2.2.2.2 i
  have grow := mixedChainPrices_mono_primaryCount (q := q) j β basis L (R i) (rates i)
    (quarticFeedbackBase top d i) d (i.val+2) population
  exact ⟨grow.1.trans charges.1,grow.2.trans charges.2⟩

/-- The exact-count specialization uses the same block and all its original observations. -/
theorem exists_reserved_prepaid_grid_block
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (r m N : ℕ) (R : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (count primaryCount : ℝ≥0) (K₀ E₀ : ℝ) :
    let d := nativeGridFeedbackDepth n r
    let top := max m N
    let P := nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r top R cost count
    let rates := prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r top d R cost count P
    let total := earlyMixedTotals (κ := κ) (q := q) j β basis A windows top d R rates primaryCount K₀ E₀
    ∃ block : TransferBlock,
      block.grade = Checks.outputGrade (blockExponent r) ∧ block.ε = blockExponent r/2048 ∧
      4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice ∧
      CorrectionSourceObservation A block (quarticFeedbackOrder top d) ∧
      ∀ (Cuts : Type*) [DecidableEq Cuts] (L : Site) (U : Weight) (cover : MixedPrimaryCover L U),
        L.atlas = A → L.window = windows.window → cover.countRate = primaryCount →
        let stage := fun (i : Fin 3) (V Z : Weight) ↦
          MixedStageInput (Cut := Cuts) (q := q) j β basis L (R i) (rates i)
            (quarticFeedbackBase top d i) d U V Z i cover
        ∀ (s : stage 0 U U) (t : stage 1 (s.output j β basis) U)
          (u : stage 2 (s.output j β basis) (t.output j β basis)),
        (∀ b z, z ∈ L.obs b → Nonempty (QuarticWeightPrices 0 0 U.weight L.reference (L.chart b) z m
          (Real.sqrt L.amplitude) L.σ L.amplitude L.δ K₀ E₀)) →
        let source := fun (i : Fin 3) («D» : Word) ↦ 0 < «D».seed ∧
          IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (L.amplitude^«D».exponent)) N «D».seed «D».forcing ∧
          «D».seed ≤ ((rates i).seed:ℝ)*L.amplitude^(-(rates i).seedLoss)*L.δ^(-3*(i.val:ℝ)/2)
        let ws : Fin 4 → QuarticWeight n M :=
          ![U.weight,(s.output j β basis).weight,(t.output j β basis).weight,(u.output j β basis).weight]
        (∀ a, source 0 (s.words a)) ∧ (∀ a, source 1 (t.words a)) ∧ (∀ a, source 2 (u.words a)) ∧
          ∀ b z, z ∈ L.obs b → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights ws)
            L.demand L.reference (L.chart b) z block m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ) := by
  intro d top P rates total
  obtain ⟨block,grade,exponent,velocity,comparison,observed,assemble⟩ :=
    exists_reserved_prepaid_grid_block_of_count_bound (κ := κ) (q := q)
      j β basis A windows r m N R cost count primaryCount K₀ E₀
  refine ⟨block,grade,exponent,velocity,comparison,observed,?_⟩
  intro Cuts _ L U cover atlas window countEq
  exact assemble Cuts L U cover atlas window countEq.le

/-- Apply the reserved four-weight prices to the given blocks. The high-order
observations, the packet prices and the finite step all refer to that schedule. -/
theorem reserved_prepaid_grid_packets_and_steps_on_blocks
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (blocks : ℕ → TransferBlock)
    (demand : ℕ → ℕ) (inverse : ℕ → Fin 3 → MixedInverseRates) (cost : ℕ → NativeGridSeedCosts)
    (count primaryCount : ℕ → ℝ≥0) (primaryMove primaryError : ℕ → ℝ) :
    let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
    let top := fun r ↦ max (output r) (demand r)
    let depth := nativeGridFeedbackDepth n
    let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (inverse r) (cost r) (count r)
    let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (depth r) (inverse r) (cost r) (count r) (params r)
    let total := fun r ↦ earlyMixedTotals (κ := κ) (q := q) j β basis A windows (top r) (depth r)
      (inverse r) (rates r) (primaryCount r) (primaryMove r) (primaryError r)
    (∀ r, (blocks r).grade = Checks.outputGrade (blockExponent r) ∧
      (blocks r).ε = blockExponent r/2048) →
    (∀ r, 4*(total r).1 ≤ (blocks r).velocityPrice) →
    (∀ r, 4*(total r).2+2^(output r)*(10*(total r).1^2) ≤ (blocks r).comparisonPrice) →
    (∀ r, CorrectionSourceObservation A (blocks r) (quarticFeedbackOrder (top r) (depth r))) →
      (∀ r, (blocks r).grade = Checks.outputGrade (blockExponent r) ∧
        (blocks r).ε = blockExponent r/2048 ∧
        CorrectionSourceObservation A (blocks r) (quarticFeedbackOrder (top r) (depth r))) ∧
      (∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1) r i z,
        z ∈ A.observationSet c s i → ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs)
          (blocks r) (blocks (r+1)).grade (A.nativeCharts c s i) z) ∧
      ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
        (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (cap : ℕ → ℝ) (ρ : ℝ) (r : ℕ)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ),
        let site := physicalMixedSite A windows c s hs (blocks r) g Fstar smooth μ positive unit
          r (params r).β (params r).beta_pos.le (params r).fine_width p phase wavelength
        let amount := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β basis site (inverse r i)
          (rates r i) (quarticFeedbackBase (top r) (depth r) i) (depth r) (i.val+2) (primaryCount r)
        ∀ (U : Weight)
          (second : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 0) U U U 0 (amount 0))
          (third : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 1) U second.output U 1 (amount 1))
          (fourth : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 2) U second.output third.output 2 (amount 2)),
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z
          (output r) (Real.sqrt p.amplitude) site.σ p.amplitude site.δ (primaryMove r) (primaryError r))) →
        PhysicalIterationStandard A c s hs blocks g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
        let W : Fin 4 → QuarticWeight n M := ![U.weight,second.output.weight,third.output.weight,fourth.output.weight]
        PhysicalQuarticPacketSolve A c s hs blocks g Fstar ((s:ℝ)*μ) r (params r).β p ∧
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights W)
          site.demand site.reference (site.chart a) z (blocks r) (blocks (r+1)).grade
          (Real.sqrt p.amplitude) site.σ p.amplitude site.δ)) ∧
        ∃ next, PhysicalFiniteStep A c s hs blocks g Fstar ((s:ℝ)*μ) (fun i ↦ (params i).β) cap ρ r p next ∧
          p.move next = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) := by
  classical
  intro output top depth params rates total shape moveBudget errorBudget sourceObservation
  have grades (r : ℕ) := (shape r).1
  refine ⟨fun r ↦ ⟨grades r,(shape r).2,sourceObservation r⟩,?_,?_⟩
  · intro c s hs r i z hz
    apply (sourceObservation r c s hs i z hz).lower_grade
    rw [grades (r+1)]
    apply (Nat.le_max_left (output r) (demand r)).trans
    change top r ≤ top r + 5 + 3 * depth r
    omega
  intro c s hs g Fstar smooth μ positive unit cap ρ r p phase wavelength site amount U second third fourth
    primary standard entry low W
  let table (r : ℕ) := earlyMixedWeightPrices (κ := κ) (q := q) j β basis A windows (top r) (depth r)
    (inverse r) (rates r) (primaryCount r)
  have nonneg (r : ℕ) (i : Fin 3) : 0 ≤ (table r i).1 ∧ 0 ≤ (table r i).2 :=
    earlyMixedPrice_nonneg (κ := κ) (q := q) j β basis A windows (inverse r i) (rates r i)
      _ _ _ (primaryCount r).property
  let K (r : ℕ) : Fin 4 → ℝ≥0 := Fin.cases (⟨max 0 (primaryMove r),le_max_left _ _⟩ : ℝ≥0)
    (fun i ↦ ⟨(table r i).1,(nonneg r i).1⟩)
  let E₁ (r : ℕ) : Fin 4 → ℝ≥0 := Fin.cases (⟨max 0 (primaryError r),le_max_left _ _⟩ : ℝ≥0)
    (fun i ↦ ⟨(table r i).2,(nonneg r i).2⟩)
  have sumK : ∑ i, (K r i : ℝ) = (total r).1 := Fin.sum_univ_succ (fun i : Fin 4 ↦ (K r i : ℝ))
  have sumE : ∑ i, (E₁ r i : ℝ) = (total r).2 := Fin.sum_univ_succ (fun i : Fin 4 ↦ (E₁ r i : ℝ))
  have velocity : quarticBlockVelocityPrice (K r) ≤ (blocks r).velocityPrice := by
    change (↑(4 * ∑ i, K r i : ℝ≥0) : ℝ) ≤ _
    push_cast
    rw [sumK]
    exact moveBudget r
  have comparison : quarticBlockComparisonPrice (blocks (r+1)).grade (K r) (E₁ r) ≤ (blocks r).comparisonPrice := by
    change (↑(4 * (∑ i, E₁ r i) + 2^(blocks (r+1)).grade * (10 * (∑ i, K r i)^2) : ℝ≥0) : ℝ) ≤ _
    push_cast
    rw [sumE,sumK,grades (r+1)]
    exact errorBudget r
  have slot (i : Fin 3) : (amount i).1 ≤ (K r i.succ : ℝ) ∧ (amount i).2 ≤ (E₁ r i.succ : ℝ) := by
    have same : amount i = table r i :=
      mixedChainPrices_eq_early j β basis A windows site rfl rfl _ _ _ _ _ _
    change (amount i).1 ≤ (table r i).1 ∧ (amount i).2 ≤ (table r i).2
    rw [same]
    exact ⟨le_rfl,le_rfl⟩
  have order (i : Fin 3) : output r ≤ quarticFeedbackBase (top r) (depth r) i :=
    (Nat.le_max_left (output r) (demand r)).trans (quarticFeedbackBase_ge _ _ _)
  have hv : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have fees : PricedQuarticWeights A c s hs blocks g Fstar ((s:ℝ)*μ) r (params r).β p (K r) (E₁ r) W := by
    intro i a z hz
    change Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing site.demand i)
      (W i) site.reference (site.chart a) z (blocks (r+1)).grade (Real.sqrt p.amplitude)
      site.σ p.amplitude site.δ (K r i) (E₁ r i))
    rw [grades (r+1)]
    fin_cases i
    · exact (primary a z hz).map (fun w ↦ w.enlarge site.positive.le hv (le_max_right _ _) (le_max_right _ _))
    · have w := (second.weightPrices (fun no ↦ by omega) (fun no ↦ by omega) a z hz).some
      exact ⟨(w.lower_order (order 0)).enlarge site.positive.le hv (slot 0).1 (slot 0).2⟩
    · have w := (third.weightPrices (fun _ ↦ second.usesSource) (fun no ↦ by omega) a z hz).some
      exact ⟨(w.lower_order (order 1)).enlarge site.positive.le hv (slot 1).1 (slot 1).2⟩
    · have w := (fourth.weightPrices (fun _ ↦ second.usesSource) (fun _ ↦ third.usesSource) a z hz).some
      exact ⟨(w.lower_order (order 2)).enlarge site.positive.le hv (slot 2).1 (slot 2).2⟩
  have monotone : (blocks r).grade ≤ (blocks (r+1)).grade := by
    rw [grades r,grades (r+1)]
    exact physicalOutputGrade_mono r
  have packet := PricedQuarticWeights.packet A c s hs blocks g Fstar ((s:ℝ)*μ)
    fees velocity comparison
  refine ⟨⟨QuarticPacketFamily.ofWeights W,packet⟩,packet,?_⟩
  exact exists_step_of_priced_quartic_weights A c s hs blocks g Fstar ((s:ℝ)*μ) smooth
    (mul_pos s.property positive).ne' (fun i ↦ (params i).β) cap ρ K E₁ r p (params r).beta_pos.le
    (params r).fine_width monotone velocity comparison standard entry low fees

/-- Buy blocks and their exit observations before the chart centers and
scale. At a later state the primary and three paid stages solve the packet
problem on its smoothed demand. The same four weights retain their pointwise
prices and their displacement is the move of the resulting finite step. -/
theorem exists_reserved_prepaid_grid_packets_and_steps_with_first
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A) (first : TransferBlock)
    (demand : ℕ → ℕ) (inverse : ℕ → Fin 3 → MixedInverseRates) (cost : ℕ → NativeGridSeedCosts)
    (count primaryCount : ℕ → ℝ≥0) (primaryMove primaryError : ℕ → ℝ) :
    let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
    let top := fun r ↦ max (output r) (demand r)
    let depth := nativeGridFeedbackDepth n
    let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (inverse r) (cost r) (count r)
    let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (depth r) (inverse r) (cost r) (count r) (params r)
    let total := fun r ↦ earlyMixedTotals (κ := κ) (q := q) j β basis A windows (top r) (depth r)
      (inverse r) (rates r) (primaryCount r) (primaryMove r) (primaryError r)
    first.grade = Checks.outputGrade (blockExponent 0) → first.ε = blockExponent 0/2048 →
    4*(total 0).1 ≤ first.velocityPrice →
    4*(total 0).2+2^(output 0)*(10*(total 0).1^2) ≤ first.comparisonPrice →
    CorrectionSourceObservation A first (quarticFeedbackOrder (top 0) (depth 0)) →
    ∃ blocks : ℕ → TransferBlock, blocks 0 = first ∧
      (∀ r, (blocks r).grade = Checks.outputGrade (blockExponent r) ∧
        (blocks r).ε = blockExponent r/2048 ∧
        CorrectionSourceObservation A (blocks r) (quarticFeedbackOrder (top r) (depth r))) ∧
      (∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1) r i z,
        z ∈ A.observationSet c s i → ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs)
          (blocks r) (blocks (r+1)).grade (A.nativeCharts c s i) z) ∧
      ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
        (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (cap : ℕ → ℝ) (ρ : ℝ) (r : ℕ)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ),
        let site := physicalMixedSite A windows c s hs (blocks r) g Fstar smooth μ positive unit
          r (params r).β (params r).beta_pos.le (params r).fine_width p phase wavelength
        let amount := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β basis site (inverse r i)
          (rates r i) (quarticFeedbackBase (top r) (depth r) i) (depth r) (i.val+2) (primaryCount r)
        ∀ (U : Weight)
          (second : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 0) U U U 0 (amount 0))
          (third : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 1) U second.output U 1 (amount 1))
          (fourth : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 2) U second.output third.output 2 (amount 2)),
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z
          (output r) (Real.sqrt p.amplitude) site.σ p.amplitude site.δ (primaryMove r) (primaryError r))) →
        PhysicalIterationStandard A c s hs blocks g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
        let W : Fin 4 → QuarticWeight n M := ![U.weight,second.output.weight,third.output.weight,fourth.output.weight]
        PhysicalQuarticPacketSolve A c s hs blocks g Fstar ((s:ℝ)*μ) r (params r).β p ∧
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights W)
          site.demand site.reference (site.chart a) z (blocks r) (blocks (r+1)).grade
          (Real.sqrt p.amplitude) site.σ p.amplitude site.δ)) ∧
        ∃ next, PhysicalFiniteStep A c s hs blocks g Fstar ((s:ℝ)*μ) (fun i ↦ (params i).β) cap ρ r p next ∧
          p.move next = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) := by
  classical
  intro output top depth params rates total firstGrade firstExp firstMove firstError firstObs
  have bounds (r : ℕ) := earlyMixedTotals_spec (κ := κ) (q := q) j β basis A windows (top r)
    (depth r) (inverse r) (rates r) (primaryCount r).property (primaryMove r) (primaryError r)
  let speed (r : ℕ) : ℝ≥0 := if r = 0 then first.velocityPrice else
    ⟨4*(total r).1,by
      have h : 0 ≤ (total r).1 := (bounds r).1
      positivity⟩
  let error (r : ℕ) : ℝ≥0 := if r = 0 then first.comparisonPrice else
    ⟨4*(total r).2+2^(output r)*(10*(total r).1^2),by
      have h : 0 ≤ (total r).2 := (bounds r).2.1
      positivity⟩
  obtain ⟨blocks,sameFirst,numerical,sourceObservation⟩ := exists_correctionOrder_blockFamily_with_first
    A (fun r ↦ quarticFeedbackOrder (top r) (depth r)) first error speed firstGrade firstExp
    (by dsimp only [error]; simp) (by dsimp only [speed]; simp) firstObs
  have moveBudget (r : ℕ) : 4*(total r).1 ≤ (blocks r).velocityPrice := by
    rw [(numerical r).2.2.2]
    by_cases hz : r = 0
    · subst r
      rw [show speed 0 = first.velocityPrice from if_pos rfl]; exact firstMove
    · rw [show speed r = ⟨4*(total r).1, by have h : 0 ≤ (total r).1 := (bounds r).1; positivity⟩ from if_neg hz]; exact le_rfl
  have errorBudget (r : ℕ) : 4*(total r).2+2^(output r)*(10*(total r).1^2) ≤
      (blocks r).comparisonPrice := by
    rw [(numerical r).2.2.1]
    by_cases hz : r = 0
    · subst r
      rw [show error 0 = first.comparisonPrice from if_pos rfl]; exact firstError
    · rw [show error r = ⟨4*(total r).2+2^(output r)*(10*(total r).1^2), by have h : 0 ≤ (total r).2 := (bounds r).2.1; positivity⟩ from if_neg hz]; exact le_rfl
  refine ⟨blocks,sameFirst,?_⟩
  exact reserved_prepaid_grid_packets_and_steps_on_blocks (κ := κ) (q := q) j β basis A windows
    blocks demand inverse cost count primaryCount primaryMove primaryError
    (fun r ↦ ⟨(numerical r).1,(numerical r).2.1⟩) moveBudget errorBudget sourceObservation

/-- Purchase the first block from the original grid book and extend that very block
to a full schedule with its high-order observations and paid steps. -/
theorem exists_reserved_prepaid_grid_packets_and_steps
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (demand : ℕ → ℕ) (inverse : ℕ → Fin 3 → MixedInverseRates) (cost : ℕ → NativeGridSeedCosts)
    (count primaryCount : ℕ → ℝ≥0) (primaryMove primaryError : ℕ → ℝ) :
    let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
    let top := fun r ↦ max (output r) (demand r)
    let depth := nativeGridFeedbackDepth n
    let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (inverse r) (cost r) (count r)
    let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (depth r) (inverse r) (cost r) (count r) (params r)
    ∃ blocks : ℕ → TransferBlock,
      (∀ r, (blocks r).grade = Checks.outputGrade (blockExponent r) ∧
        (blocks r).ε = blockExponent r/2048 ∧
        CorrectionSourceObservation A (blocks r) (quarticFeedbackOrder (top r) (depth r))) ∧
      (∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1) r i z,
        z ∈ A.observationSet c s i → ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs)
          (blocks r) (blocks (r+1)).grade (A.nativeCharts c s i) z) ∧
      ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
        (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (cap : ℕ → ℝ) (ρ : ℝ) (r : ℕ)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ),
        let site := physicalMixedSite A windows c s hs (blocks r) g Fstar smooth μ positive unit
          r (params r).β (params r).beta_pos.le (params r).fine_width p phase wavelength
        let amount := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β basis site (inverse r i)
          (rates r i) (quarticFeedbackBase (top r) (depth r) i) (depth r) (i.val+2) (primaryCount r)
        ∀ (U : Weight)
          (second : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 0) U U U 0 (amount 0))
          (third : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 1) U second.output U 1 (amount 1))
          (fourth : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 2) U second.output third.output 2 (amount 2)),
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z
          (output r) (Real.sqrt p.amplitude) site.σ p.amplitude site.δ (primaryMove r) (primaryError r))) →
        PhysicalIterationStandard A c s hs blocks g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
        let W : Fin 4 → QuarticWeight n M := ![U.weight,second.output.weight,third.output.weight,fourth.output.weight]
        PhysicalQuarticPacketSolve A c s hs blocks g Fstar ((s:ℝ)*μ) r (params r).β p ∧
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticPacketPrices (QuarticPacketFamily.ofWeights W)
          site.demand site.reference (site.chart a) z (blocks r) (blocks (r+1)).grade
          (Real.sqrt p.amplitude) site.σ p.amplitude site.δ)) ∧
        ∃ next, PhysicalFiniteStep A c s hs blocks g Fstar ((s:ℝ)*μ) (fun i ↦ (params i).β) cap ρ r p next ∧
          p.move next = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) := by
  intro output top depth params rates
  obtain ⟨first,grade,exponent,move,error,observation,hcuts⟩ := exists_reserved_prepaid_grid_block
    (κ := κ) (q := q) j β basis A windows 0 (output 0) (demand 0) (inverse 0) (cost 0)
    (count 0) (primaryCount 0) (primaryMove 0) (primaryError 0)
  have _ := hcuts Unit
  obtain ⟨blocks,_,paid⟩ := exists_reserved_prepaid_grid_packets_and_steps_with_first (κ := κ) (q := q)
    j β basis A windows first demand inverse cost count primaryCount primaryMove primaryError
    grade exponent move error observation
  exact ⟨blocks,paid⟩

/-- The finite-step projection of the same prepaid blocks and packet families. -/
theorem exists_reserved_prepaid_grid_steps
    (A : BufferedScalarAtlas «ι» n M) (windows : MixedPriceGeometry A)
    (demand : ℕ → ℕ) (inverse : ℕ → Fin 3 → MixedInverseRates) (cost : ℕ → NativeGridSeedCosts)
    (count primaryCount : ℕ → ℝ≥0) (primaryMove primaryError : ℕ → ℝ) :
    let output := fun r : ℕ ↦ Checks.outputGrade (blockExponent (r+1))
    let top := fun r ↦ max (output r) (demand r)
    let depth := nativeGridFeedbackDepth n
    let params := fun r ↦ nativeGridFeedbackParameters (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (inverse r) (cost r) (count r)
    let rates := fun r ↦ prepaidGridRates (κ := κ) («ι» := «ι») (q := q) (M := M)
      j β basis r (top r) (depth r) (inverse r) (cost r) (count r) (params r)
    ∃ blocks : ℕ → TransferBlock,
      (∀ r, (blocks r).grade = Checks.outputGrade (blockExponent r) ∧
        (blocks r).ε = blockExponent r/2048 ∧
        CorrectionSourceObservation A (blocks r) (quarticFeedbackOrder (top r) (depth r))) ∧
      ∀ (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
        (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
        (μ : ℝ) (positive : 0 < μ) (unit : μ ≤ 1) (cap : ℕ → ℝ) (ρ : ℝ) (r : ℕ)
        (p : PhysicalIterationState (n := n) (M := M))
        (phase : «ι» → κ → X → ℝ) (wavelength : «ι» → κ → ℝ),
        let site := physicalMixedSite A windows c s hs (blocks r) g Fstar smooth μ positive unit
          r (params r).β (params r).beta_pos.le (params r).fine_width p phase wavelength
        let amount := fun i : Fin 3 ↦ mixedChainPrices (q := q) j β basis site (inverse r i)
          (rates r i) (quarticFeedbackBase (top r) (depth r) i) (depth r) (i.val+2) (primaryCount r)
        ∀ (U : Weight)
          (second : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 0) U U U 0 (amount 0))
          (third : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 1) U second.output U 1 (amount 1))
          (fourth : PaidQuarticStage site (quarticFeedbackBase (top r) (depth r) 2) U second.output third.output 2 (amount 2)),
        (∀ a z, z ∈ site.obs a → Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z
          (output r) (Real.sqrt p.amplitude) site.σ p.amplitude site.δ (primaryMove r) (primaryError r))) →
        PhysicalIterationStandard A c s hs blocks g Fstar ((s:ℝ)*μ) r p →
        p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
        let W : Fin 4 → QuarticWeight n M := ![U.weight,second.output.weight,third.output.weight,fourth.output.weight]
        ∃ next, PhysicalFiniteStep A c s hs blocks g Fstar ((s:ℝ)*μ) (fun i ↦ (params i).β) cap ρ r p next ∧
          p.move next = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt p.amplitude) := by
  intro output top depth params rates
  obtain ⟨blocks,shape,_,produce⟩ := exists_reserved_prepaid_grid_packets_and_steps (κ := κ) (q := q)
    j β basis A windows demand inverse cost count primaryCount primaryMove primaryError
  refine ⟨blocks,shape,?_⟩
  intro c s hs g Fstar smooth μ positive unit cap ρ r p phase wavelength site amount U second third fourth
    primary standard entry low W
  exact (produce c s hs g Fstar smooth μ positive unit cap ρ r p phase wavelength
    U second third fourth primary standard entry low).2.2

#print axioms exists_reserved_prepaid_grid_packets_and_steps
#print axioms reserved_prepaid_grid_packets_and_steps_on_blocks
#print axioms exists_reserved_prepaid_grid_packets_and_steps_with_first
#print axioms exists_reserved_prepaid_grid_steps
#print axioms mixedStageInput_of_prepaid_native_grid
#print axioms mixedStageInput_of_prepaid_native_grid_on_mask
#print axioms exists_prepaid_nativeGrid_parameters
#print axioms nativeGridFeedbackParameters_reserve
#print axioms prepaid_nativeGrid_band
#print axioms prepaidGridWord_into_later_weight
#print axioms PaidQuarticStage.lower_order
#print axioms mixedChainPrices_mono_primaryCount
#print axioms MixedStageInput.paidStage_at_primaryCount
#print axioms quarticPacketPrices_of_reserved_paid_stages
#print axioms quarticPacketPrices_of_reserved_components
#print axioms quarticPacketPrices_of_reserved_grid_stages
#print axioms exists_reserved_prepaid_grid_block
#print axioms exists_reserved_prepaid_grid_block_of_count_bound
#print axioms prepaidGridReturn_at_cell
#print axioms prepaidGridReturn_at_cell_proportional
#print axioms prepaidGridCap_spec
end CriticalEmbedding.Convergence
end

