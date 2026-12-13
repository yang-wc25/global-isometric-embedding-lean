import CriticalEmbedding.Feedback.PaidPalette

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

section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}


/-- The two degrees belong to the same installation. The larger angular
request and the spare projection derivative are both visible here. -/
def RegisteredHermiteBudget (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (d : ℕ) (power : Pos) (a material degree : ℕ) : Prop :=
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
  let rect := registeredPrimaryRectangles ids N J ℓ
  let K := registeredPrimaryReserve ids N J ℓ
  let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
  need ≤ a ∧ need+1 ≤ degree ∧ need+1 ≤ material ∧
    (∀ i, (rect i).sup Prod.fst + N ≤ need ∧ (rect i).sup Prod.snd ≤ need) ∧
    (K:ℝ)*par.β < par.η ∧
    ∀ s : ℕ, s ≤ ℓ+1 →
      (K:ℝ)*par.β + (s:ℝ)*par.η + 4*C*(par.β+par.η) ≤ 1/160

/-- Carry the scalar payment through to unequal radii on every visit.
Only the actual moments occur in the constant. -/
theorem RegisteredHermiteBudget.product
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (R : Fin (ℓ+1) → ℝ) (p : Fin (ℓ+1) → ℕ) (h H : ℝ) (s : ℕ)
    (hp : 0 < h) (small : h ≤ 1) (hn : 0 ≤ H) (one : ∀ i, 1 ≤ R i)
    (orders : ∀ i, p i ≤ (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst)
    (step : ∀ i, ∀ b : ℕ, (R i)^b ≤ H^b*h^(-((b:ℝ)*par.β))) (hs : s ≤ ℓ+1) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    (∏ i, (R i)^(p i))*(h^(-par.η))^s*h^(-(4*C*(par.β+par.η))) ≤
      H^(registeredPrimaryReserve ids N J ℓ)*h^(-(1:ℝ)/160) := by
  intro C
  exact registered_slot_product_joint (registeredPrimaryRectangles ids N J ℓ) R p h H
    par.β par.η C s hp small hn one orders step (paid.2.2.2.2.2 s hs)

#print axioms RegisteredHermiteBudget.product

/-- A finite chain needs no division by intermediate prices. A zero
initial datum or a vanishing step is allowed. -/
theorem registered_primary_price_chain {L : ℕ}
    (vals : Fin (L+1) → ℝ) (b : Fin L → ℝ) (nn : ∀ i, 0 ≤ b i)
    (step : ∀ i : Fin L, vals i.succ ≤ b i*vals i.castSucc) :
    vals (Fin.last L) ≤ (∏ i, b i)*vals 0 := by
  induction L with
  | zero => simp [Fin.last]
  | succ L ih =>
    have tail := ih (fun i => vals i.succ) (fun i => b i.succ)
      (fun i => nn i.succ) (fun i => step i.succ)
    rw [Fin.prod_univ_succ]
    apply tail.trans
    have nt : 0 ≤ ∏ i : Fin L, b i.succ := Finset.prod_nonneg fun i _ => nn i.succ
    exact (mul_le_mul_of_nonneg_left (step 0) nt).trans_eq (by
        change (∏ i : Fin L, b i.succ)*(b 0*vals 0) = _
        ring)

set_option maxHeartbeats 4500000 in
/-- Apply the paid exponent to the full recurrence. Radius and spectral
charges are counted once per visit, including the last one. The four
count factors are charged once for the whole product. -/
theorem RegisteredHermiteBudget.chain
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (R : Fin (ℓ+1) → ℝ) (p : Fin (ℓ+1) → ℕ) (h H δ : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (hn : 0 ≤ H) (one : ∀ i, 1 ≤ R i)
    (orders : ∀ i, p i ≤ (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst)
    (bill : ∀ i, ∀ b : ℕ, (R i)^b ≤ H^b*h^(-((b:ℝ)*par.β)))
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i) (vals : Fin (ℓ+1+1) → ℝ) (start : 0 ≤ vals 0)
    (step : ∀ i : Fin (ℓ+1),
      vals i.succ ≤ (fee i*(R i)^(p i)*h^(-par.η)*h^δ)*vals i.castSucc)
    (depth : 3 ≤ δ*((ℓ+1:ℕ):ℝ)) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let K := registeredPrimaryReserve ids N J ℓ
    vals (Fin.last (ℓ+1))*h^(-(4*C*(par.β+par.η))) ≤
      (∏ i, fee i)*H^K*vals 0*h^(3-(1:ℝ)/160) := by
  intro C K
  let b := fun i => fee i*(R i)^(p i)*h^(-par.η)*h^δ
  have nonneg (i) : 0 ≤ b i := by
    have h₁ := nn i
    have h₂ := zero_le_one.trans (one i)
    unfold b
    positivity
  have chain := registered_primary_price_chain vals b nonneg step
  have moments := paid.product R p h H (ℓ+1) hp small hn one orders bill le_rfl
  let counts := h^(-(4*C*(par.β+par.η)))
  have endPower : (h^δ)^(ℓ+1) ≤ h^(3:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small depth
  have np : 0 ≤ ∏ i, fee i := Finset.prod_nonneg fun i _ => nn i
  have nc : 0 ≤ counts := Real.rpow_nonneg hp.le _
  apply (mul_le_mul_of_nonneg_right chain nc).trans
  calc
    _ = ((∏ i, fee i)*vals 0)*
        (((∏ i, (R i)^(p i))*(h^(-par.η))^(ℓ+1)*counts)*(h^δ)^(ℓ+1)) := by
      simp only [b,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      ring
    _ ≤ ((∏ i, fee i)*vals 0)*((H^K*h^(-(1:ℝ)/160))*h^(3:ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul moments endPower
        (pow_nonneg (Real.rpow_nonneg hp.le _) _) (by positivity)) (mul_nonneg np start)
    _ = _ := by
      rw [show (3-(1:ℝ)/160) = -(1:ℝ)/160+3 by ring,Real.rpow_add hp]
      ring

#print axioms registered_primary_price_chain
#print axioms RegisteredHermiteBudget.chain

set_option maxHeartbeats 7700000 in
/-- The cut is chosen from fixed prices before reading the amplitude,
centres or bands. The recurrence uses the gross annular power. Its
spectral cost is already included in the joint purchase. -/
theorem RegisteredHermiteBudget.terminal
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (old err : Pos) (H initial : ℝ) (hn : 0 ≤ H) :
    let K := registeredPrimaryReserve ids 7 J ℓ
    let fixed := (∏ i, fee i)*H^K*initial
    let limit := registeredGainCut old err fixed
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    (limit:ℝ) ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    ∀ (R : Fin (ℓ+1) → ℝ) (p : Fin (ℓ+1) → ℕ) (vals : Fin (ℓ+1+1) → ℝ),
      (∀ i, 1 ≤ R i) →
      (∀ i, p i ≤ (registeredPrimaryRectangles ids 7 J ℓ i).sup Prod.fst) →
      (∀ i, ∀ b : ℕ, (R i)^b ≤ H^b*h^(-((b:ℝ)*par.β))) →
      0 ≤ vals 0 → vals 0 ≤ initial →
      (∀ i : Fin (ℓ+1),
        vals i.succ ≤ (fee i*(R i)^(p i)*h^(-par.η)*h^gain)*vals i.castSucc) →
      vals (Fin.last (ℓ+1))*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro K fixed limit C gain
  refine ⟨registered_gain_cut_le old err fixed,?_⟩
  intro h hp small entered R p vals one orders bill start cap step
  have enough : physicalFeedbackGain k ≤ 2*gain := by
    unfold physicalFeedbackGain physicalFeedbackMargin gain
    linarith only [blockExponent_pos k]
  have depth : 3 ≤ gain*((ℓ+1:ℕ):ℝ) := by
    apply ((nativeGridFeedbackDepth_spec n k).2.trans
      (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg _))).trans_eq
    rw [schedule]
    push_cast
    ring
  have high := paid.chain R p h H gain hp small hn one orders bill fee nn vals start step depth
  have nf : 0 ≤ ∏ i, fee i := Finset.prod_nonneg fun i _ => nn i
  have allowance := registered_gain_absorb (C:=fixed) (loss:=1/160)
    old err hp small (by norm_num) entered
  apply high.trans
  calc
    _ ≤ fixed*h^(3-(1:ℝ)/160) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap (mul_nonneg nf (pow_nonneg hn _))) (Real.rpow_nonneg hp.le _)
    _ = fixed*h^(-((1:ℝ)/160))*h^(3:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hp,show -((1:ℝ)/160)+3 = 3-(1:ℝ)/160 by ring]
    _ ≤ _ := allowance

#print axioms RegisteredHermiteBudget.terminal

/-- In translated Schwartz coordinates the weighted visit never uses
a support-radius bound. Its spatial price is one, at every moment,
including post-election moments above the old reserve. -/
theorem RegisteredHermiteBudget.fine_terminal
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (old err : Pos) (initial : ℝ) :
    let limit := registeredGainCut old err ((∏ i, fee i)*initial)
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    (limit:ℝ) ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    ∀ vals : Fin (ℓ+1+1) → ℝ, 0 ≤ vals 0 → vals 0 ≤ initial →
      (∀ i : Fin (ℓ+1), vals i.succ ≤ (fee i*h^(-par.η)*h^gain)*vals i.castSucc) →
      vals (Fin.last (ℓ+1))*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro limit C gain
  have high := paid.terminal schedule fee nn old err 1 initial zero_le_one
  simp only [one_pow,mul_one] at high
  refine ⟨high.1,?_⟩
  intro h hp small entered vals start cap step
  refine high.2 h hp small entered (fun _ => 1) (fun _ => 0) vals (fun _ => le_rfl)
    (fun _ => Nat.zero_le _) ?_ start cap ?_
  · intro _ b
    simp only [one_pow,one_mul]
    rw [← Real.rpow_zero h]
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le)
  · intro i
    simpa only [one_pow,mul_one] using step i

#print axioms RegisteredHermiteBudget.fine_terminal

/-- Use one angular fee and one pair of rectangle tables for the
singleton Gaussian and every subsequent inverse. -/
def registeredFineFee (fee : ℕ → ℕ → ℝ) (k l : ℕ) := max 2 (fee k l)

theorem registered_fine_fee_nonneg (fee : ℕ → ℕ → ℝ) (k l : ℕ) :
    0 ≤ registeredFineFee fee k l := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)

theorem registered_fine_series_cost (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (fee₀ : ℕ → ℕ → ℝ)
    (p : ℕ) (A B : SchwartzMap (CriticalEmbedding.E n) ℂ)
    (input : Fin 2 → SchwartzMap (CriticalEmbedding.E n) ℂ)
    (W : Matrix (Fin n) (Fin 2) ℂ) {gap : ℝ} (pg : 0 < gap) :
    let ids := if p = 0 then fun k l => ({(k,l)} : Finset (ℕ × ℕ)) else ids₀
    let fee := if p = 0 then fun _ _ => (1:ℝ) else fee₀
    let u := 1+ordinaryPrimitiveGramPrice 2 W
    let v := (1+ordinaryPhysicalRowPrice 2 W)^2
    let request := fun (s : Finset (ℕ × ℕ)) =>
      ∑ i : Fin 2, (s.sup (schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ)) (input i)
    (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*(if p = 0 then 1 else u)*(if p = 0 then 1 else v)*
        (1+(if p = 0 then 1 else gap)⁻¹)*request (ids k l)) →
    0 ≤ u ∧ 0 ≤ v ∧
    ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      registeredFineFee fee₀ k l*u*v*(1+gap⁻¹)*request (registeredFineSlots ids₀ k l) := by
  intro ids fee u v request paid
  have hu : 1 ≤ u := le_add_of_nonneg_right (by unfold ordinaryPrimitiveGramPrice; positivity)
  have hv : 1 ≤ v := one_le_pow₀ (le_add_of_nonneg_right
    (by unfold ordinaryPhysicalRowPrice; positivity))
  have hg : 1 ≤ 1+gap⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr pg.le)
  have nu := zero_le_one.trans hu
  have nv := zero_le_one.trans hv
  have ng := zero_le_one.trans hg
  refine ⟨nu,nv,?_⟩
  intro k l
  have sub : ids k l ⊆ registeredFineSlots ids₀ k l := by
    intro z hz
    unfold ids at hz
    split at hz
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hz))
    · exact Finset.mem_insert_of_mem hz
  have grow : request (ids k l) ≤ request (registeredFineSlots ids₀ k l) := by
    let family := schwartzSeminormFamily ℂ (CriticalEmbedding.E n) ℂ
    have h : (ids k l).sup family ≤ (registeredFineSlots ids₀ k l).sup family := Finset.sup_mono sub
    exact Finset.sum_le_sum fun i _ => h (input i)
  have nf := registered_fine_fee_nonneg fee₀ k l
  apply (paid k l).trans
  refine mul_le_mul ?_ grow (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (by positivity)
  by_cases first : p = 0
  · simp only [fee,if_pos first,mul_one,inv_one,one_mul]
    have low : (1:ℝ)+1 ≤ registeredFineFee fee₀ k l :=
      (by norm_num : (1:ℝ)+1 ≤ 2).trans (le_max_left _ _)
    have high := le_mul_of_one_le_right nf hu
    have next := le_mul_of_one_le_right (mul_nonneg nf nu) hv
    exact low.trans (high.trans (next.trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg nf nu) nv) hg)))
  · simp only [fee,if_neg first]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nu) nv) ng

#print axioms registered_fine_fee_nonneg
#print axioms registered_fine_series_cost

section RegisteredFineReadings
open Matrix Metric
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Carry both tests and both real sections with their actual norms. -/
def RegisteredFineReading (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) : Prop :=
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    0 ≤ value ∧
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * value) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * value ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * value

theorem RegisteredFineReading.increase {rect : Finset (ℕ × ℕ)} {tests : Fin 2 → V}
    {F : SchwartzMap X (V →L[ℝ] ℂ)} {a b : ℝ} (read : RegisteredFineReading rect tests F a)
    (le : a ≤ b) : RegisteredFineReading rect tests F b :=
  ⟨read.1.trans le,fun j => (read.2.1 j).trans (mul_le_mul_of_nonneg_left le (norm_nonneg _)),
    read.2.2.1.trans (mul_le_mul_of_nonneg_left le (norm_nonneg _)),
    read.2.2.2.trans (mul_le_mul_of_nonneg_left le (norm_nonneg _))⟩
#print axioms RegisteredFineReading.increase

theorem registered_fine_first_input (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (A B : SchwartzMap X ℂ) (p : ℕ) {value : ℝ}
    (read : RegisteredFineReading rect tests F value)
    (seed : p = 0 → B = 0 ∧ (rect.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ value) :
    let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
    let input : Fin 2 → SchwartzMap X ℂ := if p = 0 then ![A,B] else
      fun i => SchwartzMap.postcompCLM (evaluate i) F
    ∀ i, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤ max 1 ‖evaluate i‖*value := by
  intro evaluate input i
  by_cases h : p = 0
  · have unit : value ≤ max 1 ‖evaluate i‖*value :=
      le_mul_of_one_le_left read.1 (le_max_left _ _)
    apply le_trans _ unit
    unfold input
    rw [if_pos h]
    fin_cases i
    · exact (seed h).2
    · change (rect.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ value
      rw [(seed h).1,map_zero]
      exact read.1
  · unfold input
    rw [if_neg h]
    exact (read.2.1 i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) read.1)

#print axioms registered_fine_first_input

/-- The cubic normalization gives a uniform initial value. -/
theorem registered_fine_vacuum_entry {floor cap : ℝ} {d : Pos} {A B : SchwartzMap X ℂ}
    (small : (d:ℝ) ≤ 1) (zero : B = 0)
    (paid : ∀ k l, SchwartzMap.seminorm ℂ k l A ≤
      ‖registeredPrimaryScale d‖ * registeredVacuumPrice n floor cap k l)
    (rect : Finset (ℕ × ℕ)) :
    let initial := ∑ r ∈ rect, registeredVacuumPrice n floor cap r.1 r.2
    0 ≤ initial ∧ (rect.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ initial := by
  intro initial
  have nn : 0 ≤ initial := Finset.sum_nonneg fun _ _ => registeredVacuumPrice_nonneg _ _ _ _ _
  have bounded : ‖registeredPrimaryScale d‖ ≤ 1 := by
    have cube : (d:ℝ)^3 ≤ 1 := pow_le_one₀ d.property.le small
    have four : ‖(4:ℂ)‖ = (4:ℝ) := by
      rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.norm_real,Real.norm_eq_abs]
      norm_num
    unfold registeredPrimaryScale
    rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos d.property,four]
    linarith only [cube]
  have first : (∑ i : Fin 2, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (![A,B] i)) ≤
      ‖registeredPrimaryScale d‖*initial :=
    registered_vacuum_rectangle (scale:=registeredPrimaryScale d) zero paid rect
  rw [Fin.sum_univ_two] at first
  change (rect.sup (schwartzSeminormFamily ℂ X ℂ)) A +
    (rect.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ ‖registeredPrimaryScale d‖*initial at first
  exact ⟨nn,(le_add_of_nonneg_right (apply_nonneg _ _)).trans
    (first.trans (mul_le_of_le_one_left nn bounded))⟩

#print axioms registered_fine_vacuum_entry

/-- Unscaled observations for the final estimate. -/
def RegisteredFineRaw (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → V)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) : Prop :=
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤ value) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM re F) ≤ value ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V)))
      (SchwartzMap.postcompCLM im F) ≤ value

/-- No maximum over realized fields enters this recurrence. -/
def registeredFineValues {L : ℕ} (fee : Fin L → ℝ) (h η gain initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | i+1 => if hi : i < L then (fee ⟨i,hi⟩ * h^(-η) * h^gain) *
      registeredFineValues fee h η gain initial i else 0

theorem RegisteredHermiteBudget.fine_path
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (old err : Pos) (initial : ℝ) (start : 0 ≤ initial) :
    let limit := registeredGainCut old err ((∏ i, fee i)*initial)
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    let slots := registeredFineSlots ids
    let N := registeredFineMoments par
    let grade := fun i => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles slots N J (ℓ+1)
    (limit:ℝ) ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    ∀ (tests : Fin 2 → V) (src : ℕ → SchwartzMap X (V →L[ℝ] ℂ)) (A B : ℕ → SchwartzMap X ℂ),
      src 0 = 0 → B 0 = 0 → ((rect 0).sup (schwartzSeminormFamily ℂ X ℂ)) (A 0) ≤ initial →
      (∀ (i : Fin (ℓ+1)) (v : ℝ),
        RegisteredFineReading (rect i.castSucc) tests (src i.val) v →
        (i.val = 0 → B i.val = 0 ∧
          ((rect i.castSucc).sup (schwartzSeminormFamily ℂ X ℂ)) (A i.val) ≤ v) →
        (rect i.succ).sup Prod.fst+N ≤ grade i.val → (rect i.succ).sup Prod.snd ≤ grade i.val →
        let nextValue := fee i*h^(-par.η)*h^gain*v
        RegisteredFineReading (rect i.succ) tests (src (i.val+1)) nextValue ∧
        RegisteredFineRaw (rect i.succ) tests (src (i.val+1)) nextValue) →
      let vals := registeredFineValues fee h par.η gain initial
      (∀ i : Fin (ℓ+1+1),
        RegisteredFineReading (rect i) tests (src i.val) (vals i.val) ∧
        RegisteredFineRaw (rect i) tests (src i.val) (vals i.val)) ∧
      vals (ℓ+1)*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro limit C gain slots N grade rect
  have endPrice := paid.fine_terminal schedule fee nn old err initial
  refine ⟨endPrice.1,?_⟩
  intro h hp small entered tests src A B first zero seed step vals
  have head : vals 0 = initial := rfl
  have move (i : Fin (ℓ+1)) :
      vals i.succ.val = fee i*h^(-par.η)*h^gain*vals i.castSucc.val := by
    change registeredFineValues fee h par.η gain initial (i.val+1) = _
    rw [registeredFineValues,dif_pos i.isLt]
  have span := registered_primary_profile_orders slots N J (ℓ+1)
  refine ⟨?_,endPrice.2 h hp small entered (fun i => vals i.val) start le_rfl
    (fun i => (move i).le)⟩
  intro i
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero,head,first,RegisteredFineReading,RegisteredFineRaw,map_zero]
    exact ⟨⟨start,fun _ => mul_nonneg (norm_nonneg _) start,mul_nonneg (norm_nonneg _) start,
      mul_nonneg (norm_nonneg _) start⟩,fun _ => start,start,start⟩
  | succ i ih =>
    rw [move i]
    have fit := span.2.2 i.val i.isLt
    refine step i (vals i.castSucc.val) ih.1 ?_ fit.1 fit.2
    intro hi
    have iz : i = 0 := Fin.ext hi
    subst i
    exact ⟨zero,seed⟩

#print axioms RegisteredHermiteBudget.fine_path


set_option maxHeartbeats 12000000 in
/-- The last rectangle contains each pair (0,i) through order J.
Use the supremum separately at each derivative order. -/
theorem registered_fine_terminal_unit
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ)
    (F : SchwartzMap X (V →L[ℝ] ℂ)) (value : ℝ) :
    let rect := registeredPrimaryRectangles ids N J (ℓ+1) (Fin.last (ℓ+1))
    let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
    let family := schwartzSeminormFamily ℝ X (StrongDual ℝ V)
    (rect.sup family) (SchwartzMap.postcompCLM re F) ≤ value →
    (rect.sup family) (SchwartzMap.postcompCLM im F) ≤ value →
    ForcingJet J ⟨1,one_pos⟩ univ univ (F : X → V →L[ℝ] ℂ) (2*value) := by
  intro rect re im family realPart imagPart
  have finalRect : rect = registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) J := by
    change registeredPrimaryRequest ids (registeredPrimarySectionSlots ids)
      (registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1-(ℓ+1))) = _
    rw [Nat.sub_self] <;> rfl
  have direct (i : ℕ) (hi : i ≤ J) : (0,i) ∈ rect := by
    rw [finalRect]
    exact Finset.mem_union_right _ (Finset.mem_Iic.mpr
      (show ((0,i) : ℕ × ℕ) ≤ (J,J+1) from ⟨Nat.zero_le _,hi.trans (Nat.le_succ _)⟩))
  have paid (g : SchwartzMap X (StrongDual ℝ V)) (cap : (rect.sup family) g ≤ value) :
      ForcingJet J ⟨1,one_pos⟩ univ univ (g : X → StrongDual ℝ V) value := by
    have sm : ContDiff ℝ ∞ (g : X → StrongDual ℝ V) := g.smooth'
    refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),(apply_nonneg _ _).trans cap,?_⟩
    intro i hi y _
    have bound : SchwartzMap.seminorm ℝ 0 i g ≤ value :=
      (Seminorm.le_finset_sup_apply (p:=family) (x:=g) (direct i hi)).trans cap
    change (1:ℝ)^i * ‖iteratedFDeriv ℝ i (g : X → StrongDual ℝ V) y‖ ≤ value
    rw [one_pow,one_mul]
    apply le_trans _ bound
    simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℝ 0 i g y
  have lift (f : ℝ →L[ℝ] ℂ) (iso : ∀ t, ‖f t‖ = ‖t‖)
      (g : SchwartzMap X (StrongDual ℝ V)) (cap : (rect.sup family) g ≤ value) :
      ForcingJet J ⟨1,one_pos⟩ univ univ (fun y => f.comp (g y)) value := by
    let L := (ContinuousLinearMap.compL ℝ V ℝ ℂ) f
    have norm : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro q
      change ‖f (v q)‖ ≤ ‖v‖*‖q‖
      rw [iso]
      exact v.le_opNorm q
    have jet := paid g cap
    exact (ForcingJet.linear isOpen_univ (Subset.refl univ) L jet).increase
      (mul_le_of_le_one_left jet.budget.2.1 norm)
  have hr := lift Complex.ofRealCLM (fun t => by
    change ‖(t:ℂ)‖ = ‖t‖
    rw [Complex.norm_real]) (SchwartzMap.postcompCLM re F) realPart
  have hi := lift (Complex.I • Complex.ofRealCLM) (fun t => by
    change ‖Complex.I*(t:ℂ)‖ = ‖t‖
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]) (SchwartzMap.postcompCLM im F) imagPart
  rw [two_mul]
  apply ForcingJet.congr isOpen_univ (Subset.refl univ)
    (ForcingJet.add isOpen_univ (Subset.refl univ) hr hi)
  intro y _
  apply ContinuousLinearMap.ext
  intro q
  change F y q = ((F y q).re : ℂ) + Complex.I * ((F y q).im : ℂ)
  rw [mul_comm Complex.I,Complex.re_add_im]

#print axioms registered_fine_terminal_unit

/-- Pull the full jet back by the inverse physical translation and
dilation. The width in the jet cancels each inverse derivative power. -/
theorem registered_fine_terminal_shift {J : ℕ} {value : ℝ} {g : X → V}
    (jet : ForcingJet J ⟨1,one_pos⟩ univ univ g value) (c : X) (d : Pos) :
    ForcingJet J d univ univ (fun x => g ((d:ℝ)⁻¹ • (x-c))) value := by
  let f := fun x : X => g ((d:ℝ)⁻¹ • (x-c))
  have sm : ContDiff ℝ ∞ f :=
    (contDiffOn_univ.mp jet.smooth).comp ((contDiff_id.sub contDiff_const).const_smul _)
  have same : (fun y : X => f (c+(d:ℝ) • y)) = g := by
    funext y
    simp only [f,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
  intro i hi x _
  let y := (d:ℝ)⁻¹ • (x-c)
  have back : c+(d:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have b : (1:ℝ)^i * ‖iteratedFDeriv ℝ i g y‖ ≤ value := jet.budget.2.2 i hi y (mem_univ _)
  rw [one_pow,one_mul,← same,registered_affine_jet_norm,back] at b
  exact b

#print axioms registered_fine_terminal_shift

/-- Apply this to the final source in the series. All centers and
positive physical widths have the same terminal charge. -/
theorem RegisteredFineRaw.terminal
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ : ℕ} {tests : Fin 2 → V}
    {F : SchwartzMap X (V →L[ℝ] ℂ)} {value : ℝ}
    (read : RegisteredFineRaw
      (registeredPrimaryRectangles ids N J (ℓ+1) (Fin.last (ℓ+1))) tests F value) :
    ForcingJet J ⟨1,one_pos⟩ univ univ (F : X → V →L[ℝ] ℂ) (2*value) ∧
    ∀ (c : X) (d : Pos), ForcingJet J d univ univ (fun x => F ((d:ℝ)⁻¹ • (x-c))) (2*value) := by
  have jet := registered_fine_terminal_unit ids N J ℓ F value read.2.1 read.2.2
  exact ⟨jet,fun c d => registered_fine_terminal_shift jet c d⟩

#print axioms RegisteredFineRaw.terminal


/-- Select the last member of the purchased path and restrict the
translated estimate to the observation domain and its sample set. -/
theorem registered_fine_terminal_source
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ : ℕ} {tests : Fin 2 → V}
    {src : ℕ → SchwartzMap X (V →L[ℝ] ℂ)} {vals : ℕ → ℝ}
    (path : ∀ i : Fin (ℓ+1+1),
      RegisteredFineReading (registeredPrimaryRectangles ids N J (ℓ+1) i) tests (src i.val) (vals i.val) ∧
      RegisteredFineRaw (registeredPrimaryRectangles ids N J (ℓ+1) i) tests (src i.val) (vals i.val)) :
    ForcingJet J ⟨1,one_pos⟩ univ univ (src (ℓ+1) : X → V →L[ℝ] ℂ) (2*vals (ℓ+1)) ∧
    ∀ (c : X) (d : Pos) (U Z : Set X),
      ForcingJet J d U Z (fun x => src (ℓ+1) ((d:ℝ)⁻¹ • (x-c))) (2*vals (ℓ+1)) := by
  have last := RegisteredFineRaw.terminal (ids:=ids) (N:=N) (J:=J) (ℓ:=ℓ)
    (path (Fin.last (ℓ+1))).2
  refine ⟨last.1,?_⟩
  intro c d U Z
  simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
    (last.2 c d).change_width (v:=d) (le_refl J) (subset_univ U) (subset_univ Z)

#print axioms registered_fine_terminal_source


section RegisteredTerminalProjection
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 24000000

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The centre need not belong to the cell. Apply the projection estimate
at order zero to a constant row with the purchased window inverse. -/
theorem registered_fine_projection_centers
    (dim : ℕ) (metric : W ≃L[ℝ] StrongDual ℝ W) (invoice : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
      {body : Host → ∀ i, Set (NativeMarkSource 96 i)}
      {F₁ : M → CriticalEmbedding.E (criticalDim n)}
      {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart W dim F₁ chart σ₁}
      {yc : X} (P : MaterialHaarRoom law body N₁ yc) (c : X), c ∈ P.window →
    ∀ {ord : ℕ} {t rows : ℝ},
      N₁.metric = (fun _ => metric) →
      PurchasedNormalRowBounds N₁ metric ord P.window t rows invoice →
      ‖metricKernelProjection (N₁.metric c) (N₁.row c)‖ ≤ B := by
  by_cases positive : ∀ v : W, v ≠ 0 → 0 < metric v v
  · obtain ⟨inverse,_,win⟩ := registered_visit_window_inverse (n:=n) (M:=M) dim metric invoice
    obtain ⟨B,bn,pay⟩ := Endpoint.exists_physical_projection_positive_jet_price
      (n:=n) (q:=dim) metric positive 0 inverse 0
    refine ⟨B,bn,?_⟩
    intro Host law body F₁ chart σ₁ N₁ yc P c hc ord t rows same purchased
    have paid := pay ⟨1,one_pos⟩ univ univ (fun _ : X => N₁.row c) isOpen_univ Subset.rfl
      (fun _ _ => N₁.onto c (P.inDomain hc)) contDiffOn_const
      (fun k lo hi => by omega) (fun _ _ => win N₁ purchased c hc)
    simpa only [same,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      paid.budget.2.2 0 le_rfl c (mem_univ _)
  refine ⟨0,le_rfl,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P c hc ord t rows same purchased
  exact (positive (by simpa only [same] using N₁.positive c (P.inDomain hc))).elim

#print axioms registered_fine_projection_centers

/-- Finite projection sums have a polynomial price at arbitrary drift.
The terminal power is kept separate for the sum of homogeneous stresses. -/
theorem registered_fine_projection_truncation
    {J : ℕ} {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    (proj : X → W →L[ℝ] W) (c : X) {C Δ : ℝ}
    (paid : ForcingJet J d U Z proj C)
    (diff : ForcingJet J d U Z (fun x => proj x - proj c) Δ)
    (v : W) (m : ℕ) :
    let rate := (2:ℝ)^J*Δ
    ForcingJet J d U Z (fun x => registeredProjectionSeries (proj x - proj c) v m)
      ((1+rate)^m*‖v‖) ∧
    ForcingJet J d U Z (fun x => -proj x ((⇑(proj x-proj c))^[m+1] v))
      ((2:ℝ)^J*C*(rate^(m+1)*‖v‖)) := by
  intro rate
  have applyJet {A : X → W →L[ℝ] W} {t : X → W} {K T : ℝ}
      (a : ForcingJet J d U Z A K) (b : ForcingJet J d U Z t T) :
      ForcingJet J d U Z (fun x => A x (t x)) ((2:ℝ)^J*K*T) :=
    ForcingJet.bilinear (V:=W →L[ℝ] W) (P:=W) (Q:=W) op sub
      (ContinuousLinearMap.id ℝ (W →L[ℝ] W))
      (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=W →L[ℝ] W)) a b
  have nn : 0 ≤ rate := mul_nonneg (by positivity) diff.budget.2.1
  have powers (k : ℕ) : ForcingJet J d U Z
      (fun x => (⇑(proj x-proj c))^[k] v) (rate^k*‖v‖) := by
    induction k with
    | zero => simpa using (ForcingJet.const (N:=J) (ell:=d) (U:=U) (Z:=Z) v)
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      simpa only [Function.iterate_succ_apply'] using applyJet diff ih
  refine ⟨?_,ForcingJet.neg op sub (applyJet paid (powers (m+1)))⟩
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact ForcingJet.const v
  | succ m ih =>
    apply (ForcingJet.add op sub (ForcingJet.const v) (applyJet diff ih)).increase
    change ‖v‖+rate*((1+rate)^m*‖v‖) ≤ (1+rate)^(m+1)*‖v‖
    rw [pow_succ']
    have bound : ‖v‖ ≤ (1+rate)^m*‖v‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right nn))
    linarith only [bound]

#print axioms registered_fine_projection_truncation

/-- Evaluate the translated terminal source on precisely the test of the
lifted identity. A bound at c suffices even outside the active window. -/
theorem RegisteredFineRaw.terminal_projection
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ : ℕ} {K : Submodule ℝ W}
    {tests : Fin 2 → K} {src : ℕ → SchwartzMap X (K →L[ℝ] ℂ)} {value : ℝ}
    (read : RegisteredFineRaw
      (registeredPrimaryRectangles ids N J (ℓ+1) (Fin.last (ℓ+1))) tests (src (ℓ+1)) value)
    {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    (proj : X → W →L[ℝ] W) (c : X) (onKer : ∀ v, proj c v ∈ K) {C B : ℝ}
    (paid : ForcingJet J d U Z proj C) (frozen : ‖proj c‖ ≤ B)
    (v : W) (m : ℕ) :
    let back := (proj c).codRestrict K onKer
    let q := fun x => back (registeredProjectionSeries (proj x - proj c) v m)
    let rate := (2:ℝ)^J*(C+B)
    let testPrice := B*((1+rate)^m*‖v‖)
    ForcingJet J d U Z q testPrice ∧
    ForcingJet J d U Z (fun x => src (ℓ+1) ((d:ℝ)⁻¹ • (x-c)) (q x))
      ((2:ℝ)^J*(2*value)*testPrice) ∧
    ForcingJet J d U Z (fun x => -proj x ((⇑(proj x-proj c))^[m+1] v))
      ((2:ℝ)^J*C*(rate^(m+1)*‖v‖)) := by
  intro back q rate testPrice
  have bn := (norm_nonneg _).trans frozen
  have fixed : ForcingJet J d U Z (fun _ => proj c) B := (ForcingJet.const _).increase frozen
  have moving := registered_fine_projection_truncation op sub proj c paid
    (ForcingJet.sub op sub paid fixed) v m
  have hb : ‖back‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ bn
    intro t
    change ‖proj c t‖ ≤ B*‖t‖
    exact ((proj c).le_opNorm t).trans (mul_le_mul_of_nonneg_right frozen (norm_nonneg _))
  have test : ForcingJet J d U Z q testPrice :=
    (ForcingJet.linear op sub back moving.1).increase
      (mul_le_mul_of_nonneg_right hb moving.1.budget.2.1)
  have globalJet := (RegisteredFineRaw.terminal (ids:=ids) (N:=N) (J:=J) (ℓ:=ℓ) read).2 c d
  have localJet : ForcingJet J d U Z (fun x => src (ℓ+1) ((d:ℝ)⁻¹ • (x-c))) (2*value) := by
    simpa only [div_self d.property.ne',max_self,one_pow,one_mul] using
      globalJet.change_width (v:=d) (le_refl J) (subset_univ U) (subset_univ Z)
  exact ⟨test,ForcingJet.bilinear (V:=K →L[ℝ] ℂ) (P:=K) (Q:=ℂ) op sub
    (ContinuousLinearMap.id ℝ (K →L[ℝ] ℂ))
    (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=K →L[ℝ] ℂ)) localJet test,moving.2⟩

#print axioms RegisteredFineRaw.terminal_projection

/-- At visit i every remaining transition contributes N available
spatial moments. The lower bound also covers i = 0. -/
theorem registered_fine_remaining_moments
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (extra : ℕ → Finset (ℕ × ℕ)) (N J k : ℕ) :
    J + k*N ≤ registeredPrimaryOrder ids extra N J k := by
  induction k with
  | zero => simp [registeredPrimaryOrder]
  | succ k ih =>
    let prev := registeredPrimaryOrder ids extra N J k
    let rect := registeredPrimaryRequest ids extra prev
    have mem : (prev,prev+1) ∈ rect := Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    have below : prev ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) mem
    rw [Nat.succ_mul,← Nat.add_assoc,registeredPrimaryOrder]
    exact (Nat.add_le_add_right (ih.trans below) N).trans (le_max_left _ _)

#print axioms registered_fine_remaining_moments

/-- Turn the remaining moments into the missing powers, uniformly
over the position in the list of homogeneous stresses. -/
theorem registered_fine_far_compensation
    {a ρ β gain : ℝ} (hp : 0 < a) (small : a ≤ 1) (rp : 0 < ρ)
    (N L i : ℕ) (hi : i ≤ L) (buy : gain ≤ (N:ℝ)*β) :
    let p := (L-i)*N
    let R := ρ*a^(-β)
    (a^gain)^i ≤ (ρ^p)⁻¹*(a^gain)^L*R^p := by
  intro p R
  have pos : 0 < R := mul_pos rp (Real.rpow_pos_of_pos hp _)
  have norm : (ρ^p)⁻¹*a^((p:ℝ)*β)*R^p = 1 := by
    unfold R
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,
      show -β*(p:ℝ) = -((p:ℝ)*β) by ring,Real.rpow_neg hp.le]
    have pp := Real.rpow_pos_of_pos hp ((p:ℝ)*β)
    field_simp <;> ring
  have axes : gain*((L-i:ℕ):ℝ) ≤ (p:ℝ)*β := by
    unfold p
    rw [Nat.cast_mul,mul_assoc,mul_comm gain]
    exact mul_le_mul_of_nonneg_left buy (Nat.cast_nonneg _)
  have tail : a^((p:ℝ)*β) ≤ (a^gain)^(L-i) := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small axes
  have eq : (a^gain)^L = (a^gain)^i * (a^gain)^(L-i) := by
    rw [← pow_add,show i+(L-i) = L by omega]
  calc
    _ = (a^gain)^i * ((ρ^p)⁻¹*a^((p:ℝ)*β)*R^p) := by rw [norm,mul_one]
    _ ≤ (a^gain)^i * ((ρ^p)⁻¹*(a^gain)^(L-i)*R^p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left tail (inv_nonneg.mpr (pow_nonneg rp.le _)))
        (pow_nonneg pos.le _)) (pow_nonneg (Real.rpow_nonneg hp.le _) _)
    _ = _ := by rw [eq]; ring

#print axioms registered_fine_far_compensation

/-- Apply to f i x = hom i x (drift x). The physical jet width may
differ from the profile width used in the distance to the centre. -/
theorem registered_fine_far_drift_sum
    {a ρ β gain : ℝ} (hp : 0 < a) (small : a ≤ 1) (rp : 0 < ρ)
    (N L J : ℕ) (buy : gain ≤ (N:ℝ)*β)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    (c : X) (w : Pos) (f : ℕ → X → ℂ) (fee : ℕ → ℝ)
    (nn : ∀ i < L, 0 ≤ fee i) (sm : ∀ i < L, ContDiffOn ℝ ∞ (f i) U) :
    let p := fun i => (L-i)*N
    let profile := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (L-i)
    let R := ρ*a^(-β)
    let y := fun x : X => (w:ℝ)⁻¹ • (x-c)
    (∀ i < L, ∀ x ∈ Z, x ∈ tsupport (f i) → R ≤ ‖y x‖) →
    (∀ i < L, J+p i ≤ profile i → ∀ k ≤ J, ∀ x ∈ Z, x ∈ tsupport (f i) →
      ‖y x‖^(p i) * ((d:ℝ)^k * ‖iteratedFDeriv ℝ k (f i) x‖) ≤ fee i*(a^gain)^i) →
    ForcingJet J d U Z (fun x => ∑ i ∈ Finset.range L, f i x)
      ((∑ i ∈ Finset.range L, fee i*(ρ^(p i))⁻¹)*(a^gain)^L) := by
  intro p profile R y far charge
  have pos : 0 < R := mul_pos rp (Real.rpow_pos_of_pos hp _)
  let bill := fun i => fee i*(ρ^(p i))⁻¹*(a^gain)^L
  have each (i : ℕ) (hi : i ∈ Finset.range L) : ForcingJet J d U Z (f i) (bill i) := by
    have lt := Finset.mem_range.mp hi
    have reg := sm i lt
    have cap : 0 ≤ bill i := mul_nonneg
      (mul_nonneg (nn i lt) (inv_nonneg.mpr (pow_nonneg rp.le _)))
      (pow_nonneg (Real.rpow_nonneg hp.le _) _)
    refine ⟨reg,reg.of_le (by simp),cap,?_⟩
    intro k hk x hx
    by_cases live : x ∈ tsupport (f i)
    · have depth : J+p i ≤ profile i :=
        registered_fine_remaining_moments ids (registeredPrimarySectionSlots ids) N J (L-i)
      have total := charge i lt depth k hk x hx live
      have enough := registered_fine_far_compensation hp small rp N L i lt.le buy
      apply le_of_mul_le_mul_right _ (pow_pos pos (p i))
      rw [mul_comm _ (R^(p i))]
      apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le (far i lt x hx live) (p i))
        (mul_nonneg (pow_nonneg d.property.le k) (norm_nonneg _))).trans
      refine total.trans ((mul_le_mul_of_nonneg_left enough (nn i lt)).trans_eq ?_)
      change fee i * ((ρ^(p i))⁻¹*(a^gain)^L*R^(p i)) = bill i*R^(p i)
      unfold bill
      ring
    have off : f i =ᶠ[𝓝 x] (fun _ : X => (0:ℂ)) := notMem_tsupport_iff_eventuallyEq.mp live
    rw [(off.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using cap
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℂ),Pi.zero_apply,norm_zero,mul_zero]
      exact cap
  rw [Finset.sum_mul]
  apply ForcingJet.congr op sub (ForcingJet.sum op sub (Finset.range L) f bill each)
  intro x _
  first | rfl | simp only [Finset.sum_apply]

#print axioms registered_fine_far_drift_sum

/-- Read one of the purchased profiles on any set of exterior samples.
The physical derivative weight is cancelled exactly at every order. -/
theorem registered_fine_far_profile {D₁ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    {J p : ℕ} {U Z : Set X} (c : X) (d : Pos) {R value : ℝ} (rp : 0 < R)
    (far : ∀ x ∈ Z, R ≤ ‖(d:ℝ)⁻¹ • (x-c)‖)
    (h : SchwartzMap X D₁) (bound : ∀ l ≤ J, SchwartzMap.seminorm ℝ p l h ≤ value) :
    ForcingJet J d U Z (fun x => h ((d:ℝ)⁻¹ • (x-c))) (value/R^p) := by
  let f := fun x : X => h ((d:ℝ)⁻¹ • (x-c))
  have sm : ContDiff ℝ ∞ f := h.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have same : (fun y => f (c+(d:ℝ) • y)) = (h : X → D₁) := by
    funext y
    simp only [f,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ d.property.ne',one_smul]
  have nn : 0 ≤ value := (apply_nonneg _ _).trans (bound 0 (Nat.zero_le _))
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),div_nonneg nn (pow_nonneg rp.le p),?_⟩
  intro k hk x hx
  let y := (d:ℝ)⁻¹ • (x-c)
  have back : c+(d:ℝ) • y = x := by
    unfold y
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have cost : (d:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ = ‖iteratedFDeriv ℝ k (h : X → D₁) y‖ := by
    rw [← same,registered_affine_jet_norm,back]
  apply (le_div_iff₀ (pow_pos rp p)).mpr
  change (d:ℝ)^k * ‖iteratedFDeriv ℝ k f x‖ * R^p ≤ value
  rw [cost,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp.le (far x hx) p)
    (norm_nonneg _)).trans ((SchwartzMap.le_seminorm ℝ p k h y).trans (bound k hk))

#print axioms registered_fine_far_profile

end RegisteredTerminalProjection


/-- Preserve the full cubic factor during the induction. In particular
the constant chosen in the cut still uses only the unit vacuum price. -/
theorem registered_fine_vacuum_cubic {floor cap : ℝ} {d : Pos} {A B : SchwartzMap X ℂ}
    (zero : B = 0)
    (paid : ∀ k l, SchwartzMap.seminorm ℂ k l A ≤
      ‖registeredPrimaryScale d‖ * registeredVacuumPrice n floor cap k l)
    (rect : Finset (ℕ × ℕ)) :
    let initial := ∑ r ∈ rect, registeredVacuumPrice n floor cap r.1 r.2
    0 ≤ initial ∧ (rect.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ (d:ℝ)^3*initial := by
  intro initial
  have nn : 0 ≤ initial :=
    Finset.sum_nonneg fun r _ => registeredVacuumPrice_nonneg n floor cap r.1 r.2
  have bound : ‖registeredPrimaryScale d‖ ≤ (d:ℝ)^3 := by
    have four : ‖(4:ℂ)‖ = (4:ℝ) := by
      rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.norm_real,Real.norm_eq_abs]
      norm_num
    unfold registeredPrimaryScale
    rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos d.property,four]
    apply div_le_self (pow_nonneg d.property.le _)
    norm_num
  have first : (∑ i : Fin 2, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (![A,B] i)) ≤
      ‖registeredPrimaryScale d‖*initial :=
    registered_vacuum_rectangle (scale:=registeredPrimaryScale d) zero paid rect
  rw [Fin.sum_univ_two] at first
  change (rect.sup (schwartzSeminormFamily ℂ X ℂ)) A +
    (rect.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ ‖registeredPrimaryScale d‖*initial at first
  exact ⟨nn,(le_add_of_nonneg_right (apply_nonneg _ _)).trans
    (first.trans (mul_le_mul_of_nonneg_right bound nn))⟩

#print axioms registered_fine_vacuum_cubic

theorem registered_fine_values_succ {L : ℕ} (fee : Fin L → ℝ)
    (h η gain initial : ℝ) (i : Fin L) :
    registeredFineValues fee h η gain initial i.succ.val =
      fee i*h^(-η)*h^gain*registeredFineValues fee h η gain initial i.castSucc.val := by
  change registeredFineValues fee h η gain initial (i.val+1) = _
  rw [registeredFineValues,dif_pos i.isLt]

#print axioms registered_fine_values_succ

theorem RegisteredHermiteBudget.fine_path_scaled
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee : Fin (ℓ+1) → ℝ) (nn : ∀ i, 0 ≤ fee i)
    (old err : Pos) (initial : ℝ) (start : 0 ≤ initial) :
    let limit := registeredGainCut old err ((∏ i, fee i)*initial)
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    let slots := registeredFineSlots ids
    let N := registeredFineMoments par
    let grade := fun i => registeredPrimaryOrder slots (registeredPrimarySectionSlots slots) N J (ℓ+1-i)
    let rect := registeredPrimaryRectangles slots N J (ℓ+1)
    (limit:ℝ) ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
    ∀ (scale : ℝ), 0 ≤ scale → ∀ (tests : Fin 2 → V) (src : ℕ → SchwartzMap X (V →L[ℝ] ℂ)) (A B : ℕ → SchwartzMap X ℂ),
      src 0 = 0 → B 0 = 0 → ((rect 0).sup (schwartzSeminormFamily ℂ X ℂ)) (A 0) ≤ scale*initial →
      (∀ (i : Fin (ℓ+1)) (v : ℝ),
        RegisteredFineReading (rect i.castSucc) tests (src i.val) v →
        (i.val = 0 → B i.val = 0 ∧
          ((rect i.castSucc).sup (schwartzSeminormFamily ℂ X ℂ)) (A i.val) ≤ v) →
        (rect i.succ).sup Prod.fst+N ≤ grade i.val → (rect i.succ).sup Prod.snd ≤ grade i.val →
        let nextValue := fee i*h^(-par.η)*h^gain*v
        RegisteredFineReading (rect i.succ) tests (src (i.val+1)) nextValue ∧
        RegisteredFineRaw (rect i.succ) tests (src (i.val+1)) nextValue) →
      let vals := registeredFineValues fee h par.η gain initial
      (∀ i : Fin (ℓ+1+1),
        RegisteredFineReading (rect i) tests (src i.val) (scale*vals i.val) ∧
        RegisteredFineRaw (rect i) tests (src i.val) (scale*vals i.val)) ∧
      vals (ℓ+1)*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro limit C gain slots N grade rect
  have endPrice := paid.fine_terminal schedule fee nn old err initial
  refine ⟨endPrice.1,?_⟩
  intro h hp small entered scale ns tests src A B first zero seed step vals
  have head : vals 0 = initial := rfl
  have move (i : Fin (ℓ+1)) :
      vals i.succ.val = fee i*h^(-par.η)*h^gain*vals i.castSucc.val := by
    change registeredFineValues fee h par.η gain initial (i.val+1) = _
    rw [registeredFineValues,dif_pos i.isLt]
  have span := registered_primary_profile_orders slots N J (ℓ+1)
  refine ⟨?_,endPrice.2 h hp small entered (fun i => vals i.val) start le_rfl
    (fun i => (move i).le)⟩
  have base := mul_nonneg ns start
  intro i
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.val_zero,head,first,RegisteredFineReading,RegisteredFineRaw,map_zero]
    exact ⟨⟨base,fun _ => mul_nonneg (norm_nonneg _) base,mul_nonneg (norm_nonneg _) base,
      mul_nonneg (norm_nonneg _) base⟩,fun _ => base,base,base⟩
  | succ i ih =>
    have nextCharge : scale*vals i.succ.val =
        fee i*h^(-par.η)*h^gain*(scale*vals i.castSucc.val) := by
      rw [move i,mul_left_comm scale]
    rw [nextCharge]
    have fit := span.2.2 i.val i.isLt
    refine step i (scale*vals i.castSucc.val) ih.1 ?_ fit.1 fit.2
    intro hi
    have iz : i = 0 := Fin.ext hi
    subst i
    exact ⟨zero,seed⟩

#print axioms RegisteredHermiteBudget.fine_path_scaled


/-- The amplitude dependence factors out of each prefix. -/
theorem registered_fine_prefix {L : ℕ} (fee : Fin L → ℝ)
    (nn : ∀ p, 0 ≤ fee p) (h η gain initial : ℝ) (start : 0 ≤ initial) :
    let unit := registeredFineValues fee 1 η gain initial
    let vals := registeredFineValues fee h η gain initial
    ∀ i ≤ L, 0 ≤ unit i ∧ vals i = unit i*(h^(-η)*h^gain)^i := by
  intro unit vals i
  induction i with
  | zero =>
    intro _
    rw [pow_zero,mul_one]
    exact ⟨start,rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨nu,eq⟩ := ih (Nat.le_of_succ_le hi)
    let p : Fin L := ⟨i,hi⟩
    have move : vals (i+1) = fee p*h^(-η)*h^gain*vals i :=
      registered_fine_values_succ fee h η gain initial p
    have advance : unit (i+1) = fee p*unit i := by
      have step := registered_fine_values_succ fee 1 η gain initial p
      simp only [Real.one_rpow,mul_one] at step
      exact step
    rw [move,advance,eq,pow_succ]
    exact ⟨mul_nonneg (nn p) nu,by ring⟩

#print axioms registered_fine_prefix

/-- At step i there are i earlier inverse losses and one present loss.
A distant support needs only the remaining L-i increments. -/
theorem registered_fine_prefix_sum {L : ℕ} (fee charge : Fin L → ℝ)
    (nf : ∀ p, 0 ≤ fee p) (nc : ∀ p, 0 ≤ charge p)
    (h η gain initial : ℝ) (hp : 0 < h) (small : h ≤ 1)
    (he : 0 ≤ η) (hg : 0 ≤ gain) (start : 0 ≤ initial) :
    let unit := registeredFineValues fee 1 η gain initial
    let vals := registeredFineValues fee h η gain initial
    let B := ∑ i : Fin L, charge i*unit i.val
    let term := fun i : Fin L => charge i*h^(-η)*vals i.val
    let far := ∑ i : Fin L, term i*(h^gain)^(L-i.val)
    0 ≤ B ∧
    (∑ i : Fin L, term i)*(h^gain)^L ≤ far ∧
    far ≤ B*(h^(-η)*h^gain)^L := by
  intro unit vals B term far
  have pre := registered_fine_prefix fee nf h η gain initial start
  have loss : 1 ≤ h^(-η) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hp small (neg_nonpos.mpr he)
  have np : 0 ≤ h^gain := Real.rpow_nonneg hp.le _
  have low : h^gain ≤ 1 := Real.rpow_le_one hp.le small hg
  have fixed (i : Fin L) : 0 ≤ charge i*unit i.val :=
    mul_nonneg (nc i) (pre _ i.isLt.le).1
  refine ⟨Finset.sum_nonneg fun i _ => fixed i,?_,?_⟩
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have nt : 0 ≤ term i := by
      unfold term
      rw [(pre i.val i.isLt.le).2]
      exact mul_nonneg (mul_nonneg (nc i) (zero_le_one.trans loss))
        (mul_nonneg (pre _ i.isLt.le).1 (pow_nonneg (mul_nonneg (zero_le_one.trans loss) np) _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one np low (Nat.sub_le L i.val)) nt
  · unfold B
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have enough : i.val+1 ≤ L := i.isLt
    calc
      term i*(h^gain)^(L-i.val) =
          charge i*unit i.val*((h^(-η))^(i.val+1)*(h^gain)^L) := by
        unfold term
        rw [(pre i.val i.isLt.le).2,mul_pow,pow_succ,
          show (h^gain)^L = (h^gain)^i.val*(h^gain)^(L-i.val) by
            rw [← pow_add,show i.val+(L-i.val) = L by omega]]
        ring
      _ ≤ charge i*unit i.val*((h^(-η))^L*(h^gain)^L) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ loss enough) (pow_nonneg np _)) (fixed i)
      _ = _ := by rw [mul_pow]

#print axioms registered_fine_prefix_sum

/-- The late constants for the terminal projection and for all
homogeneous terms can be paid together before the amplitude is seen.
This uses the original count loss once for the entire sum. -/
theorem RegisteredHermiteBudget.fine_sum
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee charge : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (nc : ∀ p, 0 ≤ charge p)
    (old err : Pos) (initial terminal : ℝ) (start : 0 ≤ initial) (nt : 0 ≤ terminal) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let fixed := terminal*unit (ℓ+1) + ∑ p : Fin (ℓ+1), charge p*unit p.val
    let limit := registeredGainCut old err fixed
    (limit:ℝ) ≤ old ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ limit →
      let vals := registeredFineValues fee h par.η gain initial
      let term := fun p => charge p*h^(-par.η)*vals p.val
      let near := (∑ p, term p)*(h^gain)^(ℓ+1)
      let far := ∑ p, term p*(h^gain)^(ℓ+1-p.val)
      near ≤ far ∧
      (terminal*vals (ℓ+1) + far)*h^(-(4*C*(par.β+par.η))) ≤ h^(2:ℝ)*(err:ℝ) := by
  intro C gain unit fixed limit
  refine ⟨registered_gain_cut_le old err fixed,?_⟩
  intro h hp small entered vals term near far
  have positive : 0 ≤ gain := by
    have e := blockExponent_pos k
    unfold gain
    positivity
  obtain ⟨ns,below,high⟩ := registered_fine_prefix_sum fee charge nf nc h par.η gain
    initial hp small par.eta_pos.le positive start
  have endValue := registered_fine_prefix fee nf h par.η gain initial start (ℓ+1) le_rfl
  have nf₀ : 0 ≤ fixed := add_nonneg (mul_nonneg nt endValue.1) ns
  let step := h^(-par.η)*h^gain
  have total : terminal*vals (ℓ+1) + far ≤ fixed*step^(ℓ+1) := by
    unfold fixed
    rw [add_mul,mul_assoc terminal]
    exact add_le_add (mul_le_mul_of_nonneg_left endValue.2.le nt) high
  let x := fun i : Fin (ℓ+1+1) => fixed*step^i.val
  have first : x 0 = fixed := by simp only [x,Fin.val_zero,pow_zero,mul_one]
  have one := paid.fine_terminal schedule (fun _ => 1) (fun _ => zero_le_one) old err fixed
  have fits : h ≤ (registeredGainCut old err ((∏ _ : Fin (ℓ+1), (1:ℝ))*fixed) : ℝ) := by
    simpa only [Finset.prod_const_one,one_mul] using
      (show h ≤ (registeredGainCut old err fixed : ℝ) from entered)
  refine ⟨below,(mul_le_mul_of_nonneg_right total (Real.rpow_nonneg hp.le _)).trans ?_⟩
  apply one.2 h hp small fits x (nf₀.trans first.ge) first.le
  intro i
  change fixed*step^(i.val+1) ≤ 1*h^(-par.η)*h^gain*(fixed*step^i.val)
  rw [one_mul,pow_succ]
  unfold step
  exact le_of_eq (by ring)

#print axioms RegisteredHermiteBudget.fine_sum

end RegisteredFineReadings
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
