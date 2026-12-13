import CriticalEmbedding.Feedback.ActualTableFailure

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
    unfold registeredPrimaryScale
    rw [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos d.property]
    norm_num <;> linarith only [cube]
  have first := registered_vacuum_rectangle zero paid rect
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
    rw [move]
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

end RegisteredFineReadings

section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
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

section RegisteredReadPaid
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

/-- Pass the step record of RegisteredPrimaryFieldsPriceAt directly.
The unused clauses of that record can be arbitrary propositions.
The same fixed price controls iteration and the four final readings. -/
theorem OriginalTerminalTemplates.originalOuterShell.registered_read_paid
    (shell : cbk.originalOuterShell) (J N : ℕ) (rect : Finset (ℕ × ℕ))
    (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (fee₀ : ℕ → ℕ → ℝ)
    (K Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice : ℝ) :
    ∃ cap : ℝ, 0 ≤ cap ∧
    ∀ {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ r} (bank : cbk.Anchors δ₀ positive tiny)
      {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
      (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
        (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
      (part : ReachedGaussianPartition rooms),
      (∀ p, OriginalRadialRoomTrace (δ₁:=δ₀) bank (rooms p) true) →
      ∀ rate : ℝ, (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius rate freq) →
      ∀ (i : ↥part.labels) (j : Fin (rooms i.val).packet.count)
        (c : X) (hc : c ∈ closedBall (rooms i.val).center (part.width i.val))
        (t : nativeRadialBodies (ordinaryBody (owner i.val))
          ((rooms i.val).packet.sheet j) ((rooms i.val).packet.arity j)),
      let P := (rooms i.val).packet
      let N₁ := (rooms i.val).normal
      let ob := site.chart (owner i.val)
      let room : c ∈ P.window := (rooms i.val).subset ((part.buffer i.val).2 hc).1
      ∀ {J₀ : ℕ} {τ R₁ : ℝ}, PurchasedNormalRowBounds N₁ met J₀ P.window τ R₁ invoice →
      ∀ {ord : ℕ} {Z : Set X} {ℓ Δ R₀ F₀ E₀ : ℝ},
      PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ (ob.symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)) (P.window ∩ ob.target)
        Z ℓ Δ ord cG G₀ R₀ inverse F₀ E₀ →
      R₀*Δ ≤ upper → J+1 ≤ ord → ∀ lp : 0 < ℓ, ℓ ≤ 1 → 0 < cG →
      let width : {s : ℝ // 0<s} := ⟨ℓ,lp⟩
      ∀ {d₀ mesh : {s : ℝ // 0<s}} {r₁ : ℝ} {z : X},
      (d₀:ℝ) ≤ mesh → (mesh:ℝ) ≤ r₁ → (d₀:ℝ) ≤ ℓ →
      let U := ball z (2*r₁)
      U ⊆ P.window → U ⊆ Z →
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      let physical := field.angular.physical addr (field.inside c room t)
      let ξ := field.frequency addr
      let β := field.angular.right addr
      let V := (N₁.row c).ker
      let tests := fun i : Fin 2 => (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : V)
      let basis := (P.registered_visit_basis c room).toBasis
      let evaluate := fun i => ContinuousLinearMap.apply ℝ ℂ (tests i)
      let re := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM
      let im := (ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM
      let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c)
        (fderiv ℝ N₁.row c) ξ β (field.angular.left addr)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
      let u := 1+ordinaryPrimitiveGramPrice 2 W
      let v := (1+ordinaryPhysicalRowPrice 2 W)^2
      ∀ {stage : ℕ} (par : PhysicalFeedbackParameters n stage) (h₀ gain : ℝ),
      0 < h₀ → h₀ ≤ 1 → 0 < ρ₀ → gain ≤ (N:ℝ)*par.β → 4*(ρ₀^N)⁻¹ ≤ B₀ →
      r₁ ≤ 4*ℓ → r₁ ≤ B₀*ℓ*h₀^gain →
      ∀ χ : X → ℝ, ForcingJet (J+1) mesh U U χ Cχ → 0 ≤ K →
      (∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) 1)) →
      (∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) (-1))) →
      (c ∉ U → ∀ y : X, c+(d₀:ℝ) • y ∈ tsupport χ → ρ₀*h₀^(-par.β) ≤ ‖y‖) →
      (∀ y : X, c+(d₀:ℝ) • y ∈ tsupport χ → ‖y‖ < ρ₀*h₀^(-par.β) →
        χ =ᶠ[𝓝 (c+(d₀:ℝ) • y)] fun _ => 1) →
      tsupport χ ⊆ U → HasCompactSupport χ →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * h₀^par.η)
      let ids := registeredFineSlots ids₀
      let request := registeredPrimaryRequest ids (registeredPrimarySectionSlots ids) J
      ∀ (p : ℕ) (src dst : SchwartzMap X (V →L[ℝ] ℂ))
        (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)),
      let input : Fin 2 → SchwartzMap X ℂ := if p = 0 then ![A,B] else
        fun l => SchwartzMap.postcompCLM (evaluate l) src
      let slots := if p = 0 then fun k l => ({(k,l)} : Finset (ℕ × ℕ)) else ids₀
      let fee := if p = 0 then fun _ _ => (1:ℝ) else fee₀
      let r₀ := SchwartzMap.postcompCLM re src
      let s₀ := SchwartzMap.postcompCLM im src
      let L₀ := mixedStressRangeSection N₁.stress (N₁.row c) ξ
      let H := P.ordinaryKernelAction j c t 2 A B
      let er := r₀-SchwartzMap.postcompCLM re H
      let ei := s₀-SchwartzMap.postcompCLM im H
      let invFee := ContinuousLinearMap.opNorm (E := StrongDual ℝ V)
        (F := StrongDual ℝ X) (σ₁₂ := RingHom.id ℝ) L₀
      ∀ {proj drift ground solve realEq imagEq sectionEq basisJet support rest : Prop},
      (proj ∧ drift ∧ ground ∧ solve ∧
        (∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(if p = 0 then 1 else u)*(if p = 0 then 1 else v)*
            (1+(if p = 0 then 1 else gap)⁻¹)*
            ∑ i : Fin 2, ((slots k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) ∧
        realEq ∧ imagEq ∧ sectionEq ∧
        (∀ k l : ℕ,
          SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
          SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er) ∧
        basisJet ∧ support ∧
        (∀ y q, dst y q = -P.ordinaryDoubleKernelRemainder j c y t q d₀ A B a b χ) ∧ rest) →
      ∀ {value : ℝ}, RegisteredFineReading request tests src value →
      (p = 0 → B = 0 ∧ (request.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ value) →
      rect.sup Prod.fst+N ≤ J → rect.sup Prod.snd ≤ J →
      let outgoing := cap*h₀^(-par.η)*h₀^gain*value
      let test := fun i => (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) dst)
      let realPart := (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM re dst)
      let imagPart := (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ V))) (SchwartzMap.postcompCLM im dst)
      RegisteredFineReading rect tests dst outgoing ∧
      (∀ i, test i ≤ outgoing) ∧ realPart ≤ outgoing ∧ imagPart ≤ outgoing := by
  classical
  obtain ⟨cap,nn,pay⟩ := OriginalTerminalTemplates.originalOuterShell.registered_paid_visit
    (parameter:=parameter) (cbk:=cbk) shell J N rect (registeredFineSlots ids₀) (registeredFineFee fee₀)
    (registered_fine_fee_nonneg fee₀) K Cχ cG G₀ upper inverse B₀ ρ₀ freq invoice
  refine ⟨cap,nn,?_⟩
  intro δ₀ positive tiny bank radius site owner rooms part trace rate early i j c hc t
    P N₁ ob room J₀ τ R₁ purchased ord Z ℓ Δ R₀ F₀ E₀ geo rows order lp small cg width
    d₀ mesh r₁ z fits within narrow U inside sample field addr physical ξ β V tests basis
    evaluate re im pair W u v stage par h₀ gain hp ha np buy price short fine χ cut hk
    pos neg far flat held compact gap ids request p src dst A B a b input slots fee r₀ s₀
    L₀ H er ei invFee proj drift ground solve realEq imagEq sectionEq basisJet support rest
    record value read seed moments orders outgoing test realPart imagPart
  obtain ⟨_,_,_,_,cost,_,_,_,paid,_,_,nextRead,_⟩ := record
  have gram : twoColumnGram W = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian addr) pair.1 pair.2
      physical.2.2.1 physical.2.2.2.1 physical.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram W).PosDef := gram.symm ▸ physical.2.2.2.2.2.2.1
  have pg : 0 < gap := mul_pos (by norm_num : (0:ℝ) < 2)
    (mul_pos (abs_pos.mpr (spectralMinus_neg (gramDet_pos_of_posDef W definite)).ne)
      (Real.rpow_pos_of_pos hp _))

  have tariff := (registered_fine_series_cost ids₀ fee₀ p A B input W pg cost).2.2
  have inputs := registered_fine_first_input request tests src A B p read seed
  obtain ⟨no,scalar,realPaid,imagPaid,rawScalar,rawReal,rawImag⟩ :=
    pay bank rooms part trace rate early i j c hc t purchased geo rows order lp small cg
      (d₀:=d₀) (mesh:=mesh) (r₁:=r₁) (z:=z) fits within narrow inside sample
      par h₀ gain hp ha np buy price short fine χ cut hk pos neg far flat held compact
      A B input L₀ r₀ s₀ a b tariff rfl paid value read.1 dst nextRead
      inputs read.2.2.1 read.2.2.2 moments orders
  exact ⟨⟨no,scalar,realPaid,imagPaid⟩,rawScalar,rawReal,rawImag⟩

#print axioms OriginalTerminalTemplates.originalOuterShell.registered_read_paid
end RegisteredReadPaid

end RegisteredFineShell

/-- Preserve every clause of the ordinary payment when extra numerical
bounds are recorded on its witnesses. -/
abbrev registeredKeptDegree
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop))
    (k : ℕ) (par : PhysicalFeedbackParameters n k) (d : ℕ) (power : Pos)
    (a material degree : ℕ) (paid : Prop) : Prop :=
  match record with
  | none => paid
  | some read => paid ∧ read k par d power a material degree

set_option maxHeartbeats 42000000 in
/-- Take the degree receipt and the tail receipt of one and the same
table. No bound on the material order is inferred from angular degree. -/
theorem registered_guarded_stage
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    (geometry : MixedPriceGeometry atlas)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model))
    (basis : Module.Basis (Fin n) ℝ Model)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (N J ℓ : ℕ → ℕ)
    (k m : ℕ) (early : Fin 3 → MixedInverseRates) (det : Fin 3 → Pos)
    (d : ℕ) (power : Pos) (a trunc extra material degree : ℕ) (required : ℝ) :
    let reserve := registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun i => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N i) (J i) (ℓ i+1+1)
    let par := registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k m early (registeredReservedSeed det reserve) d power
    (9/8:ℝ) < par.β*((a:ℝ)+1) →
    registeredIntegralDepth n a (extra+a+5) trunc + 1 ≤ material →
    registeredStageDemand (some top) k required < ((degree+1:ℕ):ℝ)*par.β →
    RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree := by
  intro reserve top par large depth gap
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) (N k) (J k) (ℓ k+1)
  have angular := registered_elected_degree_covers ids N J (fun i => ℓ i+1) k par degree required gap
  have mem : (need,need+1) ∈ registeredPrimaryRectangles ids (N k) (J k) (ℓ k+1) 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have degreeOK : need+1 ≤ degree := (angular.2.2 0 _ mem).2
  -- The count loss is definitionally independent of the late coefficients.
  have pay := registered_guarded_table_loss (q:=criticalDim n-n)
    (registeredMaterialTensor n) dual basis geometry ids (N k) (J k) (ℓ k) k m
    early early det d power 1 1 0 1 1 1 1
  have order : need ≤ a := pay.2.1 a large
  have low : registeredIntegralDepth n a (extra+a+5) (trunc-trunc) ≤
      registeredIntegralDepth n a (extra+a+5) trunc :=
    (registered_integral_depth_schedule n a (extra+a+5) trunc).2.2 trunc le_rfl
  rw [Nat.sub_self,registeredIntegralDepth] at low
  have fits : need+1 ≤ material := (Nat.succ_le_succ
    ((order.trans ((Nat.le_add_left a extra).trans (Nat.le_add_right _ 5))).trans low)).trans depth
  refine ⟨order,degreeOK,fits,?_,pay.1,pay.2.2⟩
  intro i
  have fit := (registered_primary_rectangles_fit ids (N k) (J k) (ℓ k)).2 i
  exact ⟨fit.2.2.1.trans fit.1,fit.2.2.2.1.trans fit.1⟩

#print axioms registered_guarded_stage

/-- Observing the actual primary at its own width uses the same four
count payments at every jet order. Only its finite coefficient changes. -/
theorem RegisteredHermiteBudget.primary_width
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (r s : ℕ) (hs : s ≤ ℓ+1) :
    let rate := registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
      sample shape freq chart r 0
    (registeredPrimaryReserve ids N J ℓ:ℝ)*par.β + (s:ℝ)*par.η +
      4*(rate.loss:ℝ)*(par.β+par.η) ≤ 1/160 := by
  intro rate
  let C := (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
  have le : rate.loss ≤ C := by
    dsimp only [rate]
    rw [registered_primary_width_loss]
    change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
    exact le_add_of_nonneg_right (zero_le _)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr le) (by norm_num : (0:ℝ) ≤ 4))
    (add_nonneg par.beta_pos.le par.eta_pos.le))).trans (paid.2.2.2.2.2 s hs)

#print axioms RegisteredHermiteBudget.primary_width

/-- At either receiving width the full velocity coefficient stays in
the constant, while all four velocity powers, moments and spectral
losses fit within the same purchased exponent. -/
theorem RegisteredHermiteBudget.velocity_product
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (tags : ℕ) (sample shape freq chart : ℝ≥0) (r s : ℕ) (hs : s ≤ ℓ+1)
    (R : Fin (ℓ+1) → ℝ) (p : Fin (ℓ+1) → ℕ) (h H δ : ℝ)
    (hp : 0 < h) (small : h ≤ 1) (hn : 0 ≤ H) (one : ∀ i, 1 ≤ R i)
    (orders : ∀ i, p i ≤ (registeredPrimaryRectangles ids N J ℓ i).sup Prod.fst)
    (step : ∀ i, ∀ b : ℕ, (R i)^b ≤ H^b*h^(-((b:ℝ)*par.β))) :
    let rate := registeredPrimaryWidthRate (primaryGridCountRate n tags 2 2)
      sample shape freq chart r 0
    (∏ i, (R i)^(p i))*(h^(-par.η))^s*(rate.value h δ (par.β+par.η) 0)^4 ≤
      H^(registeredPrimaryReserve ids N J ℓ)*h^(-(1:ℝ)/160)*(rate.coefficient:ℝ)^4 := by
  intro rate
  have moments := registered_slot_product_joint (registeredPrimaryRectangles ids N J ℓ) R p h H
    par.β par.η (rate.loss:ℝ) s hp small hn one orders step
    (paid.primary_width tags sample shape freq chart r s hs)
  have vel : (rate.value h δ (par.β+par.η) 0)^4 =
      (rate.coefficient:ℝ)^4*h^(-(4*(rate.loss:ℝ)*(par.β+par.η))) := by
    simp only [ForcingSeedRate.value,Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    rw [mul_pow,← Real.rpow_mul_natCast hp.le]
    rw [show -(rate.loss:ℝ)*(par.β+par.η)*((4:ℕ):ℝ) =
      -(4*(rate.loss:ℝ)*(par.β+par.η)) by push_cast; ring]
  rw [vel,mul_comm ((rate.coefficient:ℝ)^4),← mul_assoc]
  exact mul_le_mul_of_nonneg_right moments (pow_nonneg rate.coefficient.property 4)

#print axioms RegisteredHermiteBudget.velocity_product

/-- The integral observation for the auxiliary block covers the Hermite
request and the spare derivative, with the whole original margin. -/
theorem RegisteredHermiteBudget.integral_observation
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    {L : Type*} [Fintype L] {atlas : BufferedScalarAtlas L n M} {B : TransferBlock} {m : ℕ}
    (obs : CorrectionSourceObservation atlas B (max m (max 1 material+514))) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    ∀ j ≤ need+1+514, CorrectionSourceObservation atlas B j := by
  intro need j hj
  have fits : need+1 ≤ material := paid.2.2.1
  exact registered_integral_observation_lower obs
    (hj.trans ((Nat.add_le_add_right (fits.trans (le_max_right 1 material)) 514).trans
      (le_max_right _ _)))

#print axioms RegisteredHermiteBudget.integral_observation

/-- The elected Hermite budget pays for the additional projection
derivative, including the annular order N, on the same cell. -/
theorem RegisteredHermiteBudget.purchased_rows
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {N J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    (budget : RegisteredHermiteBudget ids N J ℓ par d power a material degree)
    (paid : RegisteredMaterialWindow true D₁ Z y t t material B I)
    {w : Pos} (width : (w:ℝ) = t/128) :
    let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
    let K := registeredMaterialInversePrice n material B I
    PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (N+1) Z
      (128*(w:ℝ)) (B+1) K ∧
    ∀ j ≤ need, PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (j+1) Z
      (128*(w:ℝ)) (B+1) K := by
  intro need K
  have enough : need+1 ≤ material := budget.2.2.1
  have lower : N ≤ need := (Nat.le_add_left _ _).trans (budget.2.2.2.1 0).1
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact ⟨paid.2.2.2 (N+1) ((Nat.succ_le_succ lower).trans enough),
    fun j hj => paid.2.2.2 (j+1) ((Nat.succ_le_succ hj).trans enough)⟩

#print axioms RegisteredHermiteBudget.purchased_rows

/-- Read all late projection jets on the installed material window. -/
theorem registered_fine_purchased_rows
    {k : ℕ} {P : PhysicalFeedbackParameters n k} {material : ℕ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
    {D₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n) F e σ}
    {Z : Set (CriticalEmbedding.E n)} {y : CriticalEmbedding.E n} {t B I : ℝ}
    (enough : registeredFineNeed (M:=M) P + 1 ≤ material)
    (paid : RegisteredMaterialWindow true D₁ Z y t t material B I)
    {w : Pos} (width : (w:ℝ) = t/128) :
    let need := registeredFineNeed (M:=M) P
    let K := registeredMaterialInversePrice n material B I
    ∀ j ≤ need, PurchasedNormalRowBounds D₁ (registeredStressCoordinateMetric n) (j+1) Z
      (128*(w:ℝ)) (B+1) K := by
  intro need K j hj
  rw [show 128*(w:ℝ) = t by rw [width]; ring]
  exact paid.2.2.2 (j+1) ((Nat.succ_le_succ hj).trans enough)

#print axioms registered_fine_purchased_rows

set_option maxHeartbeats 210000000 in
/-- The selected one-band grid pays for all mixed supports. The inverse
rates, kernels and angular threshold are fixed before the failed stage. -/
abbrev RegisteredRadialData.KeptPaletteRoomObstructionRows
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop)) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ Kright : ℝ, 0 < Kright ∧
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ:ℝ, ∃ hγ:0<γ, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∃ δ₀ : ℝ, ∃ hδ₀ : 0 < δ₀, ∃ A : ℝ, ∃ hA : 1 ≤ A, ChargedAtlasComparisonNear atlas geometry δ₀ A ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (required : ℕ → ℝ),
    let det := fun (_ : ℕ) (_ : Fin 3) => (⟨1,one_pos⟩ : Pos)
    ∃ d : ℕ, ∃ power : {x:ℝ // 0<x},
    let p := fun k => nativeGridFeedbackDepth n k - 520
    let N := fun k => quarticFeedbackOrder (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k)
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧
      RegisteredSourceFields retainRows (0 < trunc k)
        (registeredFineNeed (M:=M) (parAt k) + 1 ≤ q k) ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + p k ≤ material k ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + 1 ≤ material k) ∧
    let wanted := fun k => max 1 (material k)+514
    ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ aux : ℕ → TransferBlock,
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    RegisteredSourceFields retainRows (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power) ∧
    ∃ degrees : ℕ → ℕ, (∀ k, registeredKeptDegree record k (parAt k) d power (q k) (material k) (degrees k)
      (0 < degrees k ∧
      registeredStageDemand minimum k (required k) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      registeredIterateDegree (parAt k) (material k) 0 ≤ degrees k ∧
      (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1) ≤
        (parAt k).β*((degrees k:ℝ)+1))) ∧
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

    ∃ bigCoord : ℝ, ∃ bigAngular : ℕ → ℝ, bank.RadialAngularInventory degrees material bigCoord bigAngular ∧
    let demandFee := fun k => (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent k)) (material k)).choose

    let count₀ := ∑ o : (↥data.indices), Fintype.card (bank.Label o true)
    let M₀ : ℝ≥0 := ⟨bank.productMassFee,zero_le_one.trans bank.productMassFee_one⟩
    let value := radialMaterialValueFee n r quote.gaussianValue
    let rp : 0<quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
    let rawBound := max quote.M₀ (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1

    ∃ rightFee : ℕ→ℝ→ℝ, ∃ base gridLimit : ℕ→ℝ→ℕ→ℝ, ∃ nn : ∀ k z J, 0 ≤ gridLimit k z J,
    ∃ higher : ∀ k, 9/8 < (parAt k).β*((q k:ℝ)+1),
    let table := fun k B I z => registeredTableFee geometry (parAt k) (p k) (q k) (N k) (trunc k)
      (degrees k) count₀ r α z quote.«λ» value (bigAngular k) bigCoord rp M₀ scalar rawBound (γ/2)
      (highSlow k B I) (demandFee k) (half_pos hγ) (rightFee k z) (base k z) (gridLimit k z) (nn k z)
    let bills := fun (k:ℕ) (B I _s _j z:ℝ) => (table k B I z).charges
    let cutoff := fun k B I z => (registered_return_threshold (higher k) (table k B I z).remainder).choose
    let normalFee := fun k B I z => registeredNormalMotionPrice geometry count₀ (N k+q k+5) (q k)
      (observer k+2) quote.«λ» value M₀ z rawBound (γ/2) (highSlow k B I) (table k B I z).total B I rp (half_pos hγ)

    let tags := registeredCoarseCount n (3 * registeredAtlasMeshPrice atlas geometry) M (↥data.indices) count₀
    let massCap : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity := fun k s j =>
      (⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee (p k) 0
        (quote.radialStageSourceFees geometry k (orders k) s j)),Real.sqrt_nonneg _⟩:ℝ≥0)
    let signal := fun k : ℕ => (2:ℝ)^k * materialNativeAmplitudePrice atlas geometry k *
      ((groundParameterMenu n quote.«λ» value rp).positionPrice k:ℝ)
    let tariffAt := fun k => registeredReturnTariff
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))
      (signal (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k)+1)) value (Kright/α)
    let firstFee := fun k B I s j => registeredFirstSourcePrice (criticalDim n-n)
      (registeredMaterialTensor n) atlas geometry (p k) (observer k) count₀ quote.«λ» value M₀
      (radialMaterialJointFee n (orders k) r quote.gaussianValue j) rp B I
      (quote.radialStageSourceFees geometry k (orders k) s j)
    let pre := fun k B I s j z =>
      ((firstFee k B I s j).toNNReal:ℝ) + ((normalFee k B I z).toNNReal:ℝ)
    ∃ inverse : ℕ → ℝ → ℝ → Fin 3 → MixedInverseRates,
    ∃ kernel : ℕ → ℝ → ℝ → Fin 3 → MaterialGridKernelCosts,
    ∃ gain : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 0 ≤ gain k B I) ∧
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges)
      (requests : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote),
    let count := fun _ : ℕ => tags
    let quoteAt := fun k B I s j z =>
      { requests k B I s j z with
        inverse := inverse k B I
        kernel := kernel k B I
        pre := pre k B I s j z
        mass := massCap
        intensity := intensity k s j
        shape := (tariffAt k).toNNReal
        frequency := value.toNNReal
        tags := tags*slots k
        halo := 2
        radius := massCap * intensity k s j }
    ∀ (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    (∀ k B K slow joint higher, (limit k B K slow joint higher:ℝ) ≤ (fourthCap k B K slow joint higher:ℝ)) ∧
    (∀ k B I s j h, |budgetAt k B I s j h| ≤ |W k B I s j h|) ∧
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
    ∃ integralPrice : ℕ → ℝ, integralPrice 0=initialFee ∧
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
        ((e:ℝ)*slope) fourthExitSlope h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude

    h ≤ (fourthCap k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) ∧

    h ≤ (cutoff k (rowCost k) (inverseCost k) (integralPrice k):ℝ) ∧
    RegisteredTailCharges.Paid (parAt k) (p k) (N k+q k+5) (trunc k) (material k) (degrees k)
      (hδ.le.trans small) (bills k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state (spatialLoss k) ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) metric Fout
        slope weightL α room stage (max (chosen.block (stage+1)).grade (wanted stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)

      let baseWidth : {s:ℝ // 0<s} := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      (∀ o, ForcingJet (material stage) baseWidth (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) site.demand.val) (demandFee stage)) ∧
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

        (∀ xm : M, let A := R xm
          (∀ l ≤ material stage, A.packet.FrozenAngularJets (degrees stage+1+l) (bigAngular stage)) ∧
          ∃ a : Fin A.packet.count → ℕ, A.packet.arity = (fun j ↦ a j+1) ∧
            (‖(nativeMomentEuclidean (fun j ↦ a j+1)).toContinuousLinearMap‖ ≤ bigCoord ∧
             ‖(nativeMomentEuclidean (fun j ↦ a j+1)).symm.toContinuousLinearMap‖ ≤ bigCoord) ∧
            RadialMomentStrata a (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket a (degrees stage) (slots stage))) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          RegisteredMaterialWindow retainRows (R xm).normal (R xm).packet.window (R xm).center
            t t (material stage) (rowCost stage) (inverseCost stage) ∧
          (∀ hw:0<t/128,∀ Z⊆(R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) ⟨t/128,hw⟩ Z (integralPrice stage)) ∧
          ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ (R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : (↥data.indices), Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage) ∧
            A.packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
            WeightedJetBound (material stage) w A.active (A.packet.templateRaw f)
              (highSlow stage (rowCost stage) (inverseCost stage))) ∧
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧

        (∀order:ℕ,
          let picked := table stage (rowCost stage) (inverseCost stage) (integralPrice stage)
          let x := blockExponent stage+2*par.β
          let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
          let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let τ := site.amplitude^par.β
          let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
          ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
          ∃ selected : ∀ i, (R i.val).packet.arity = fun j => arity i j+1,
          (∀ i, RadialMomentStrata (arity i) (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket (arity i) (degrees stage) (slots stage))) ∧
          ∃ traces : ∀ a : M, OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true,
          let xAt := fun _ : Fin 2 => x
          let stepAt := fun _ : Fin 2 => step
          let price := chargedReferenceJacobianPrice atlas geometry
          let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
          let C₁ := A*factor
          let e := blockExponent stage
          let h₀ := site.amplitude
          let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
          let halo := span*h₀^(e/2-par.β)
          let big := factor*Real.sqrt (h₀^e)
          let dAt:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(xAt t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
          let Sites:=fun t:Fin 2=>Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)
          let Key:=Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)×Fin (slots stage)
          let center:=fun a:Key=>physicalLatticeSite (stepAt a.1:ℝ) a.2.2.1.2.val
          let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>own a.2.1.val) center
            (fun a:Key=>(R a.2.1.val).packet.window) halo
          let ownNode := fun a : Key => own a.2.1.val
          let ref := fun (a k : Key) => site.chart (ownNode k) ((site.chart (ownNode a)).symm (center a))
          let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
          let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
          0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
          (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
          2*materialGridRadius n b ≤ site.atlas.radius ∧
          (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
          ∃ coords : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
          let chartRead := fun a k => if a=k then idv else
            if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ price then coords a k else idv
          let rf := fun a k => if ref a k ∈ (R k.2.1.val).packet.window then
            fun t : radialMomentBody (arity k.2.1) =>
              chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
            else fun _ => 0
          let ticket := fun a : Key => a.2.2.1.1
          let ratio := fun a : Key => (R a.2.1.val).packet.fieldRatio (ticket a) (center a) ∘
            (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
              (R a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
          let fine := fun _ : Key => true
          let waveAt := fun t : Bool => if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
          ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degrees stage) (slots stage),
            let draw := fun a : Key ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
            (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
              (some sg,letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              let fast := decide (∃ l∈word.support,fine l=true)
              ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
                let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
                (gain stage (rowCost stage) (inverseCost stage))*h₀^par.detLoss < |(materialGridCenterMatrix (registeredMaterialTensor n) dual basis ((R a.2.1.val).normal.row (ref a a))
                  frame (∑ k∈word.support,((word k:ℝ)*(waveAt fast/waveAt (fine k))) • rf a k (draw k))).det| ) ∧
            let rules := fun (i:↥E₀.labels) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step))) =>
              packets 0 ⟨i,(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩
            let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (selected i) (rules i l)
            let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
              GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
            let grid := fun (prim : Family) (F : ℕ → ℝ) =>
              E₀.RegisteredMaskedGrid R order (p stage) scalar step atoms par band prim F
            let output := fun j:ℕ => if j = trunc stage then N stage+q stage+5
              else registeredIntegralDepth n (q stage) (N stage+q stage+5) (trunc stage-(j+1)) + q stage
            let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
            let η := h^(blockExponent failed.stage/2)
            let F := fun k => registeredGaugeNodePrice k τ
              (registeredNodeSignalPrice site quote.«λ» value rp (k+1)) value (rightFee stage (integralPrice stage)/α)
            ∃ prim : Family, grid prim F ∧
            let seed := fun j : E₀.registeredSheetIndex R step =>
              E₀.registeredNormalizedColumn R d₀ (atoms j.1 j.2)
                (E₀.chargedGridPrimary R order (p stage) scalar par band j.1 d₀ step j.2) (prim j.1 j.2)
            let I₀ := E₀.registeredSheetIndex R step
            let loc := fun j : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
            let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
            let strength := fun j : I₀ => E₀.actualStrength R order (p stage) scalar j.1 (loc j).1 d₀ (c j)
            let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
              ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
            let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
            let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse (q stage) d₀ den i j
            let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

            let bill := fun k => (((d₀:ℝ)^2)^k * picked.ticket k) * picked.charge k
            (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ picked.entry) ∧
            0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
            (∀ k ≤ (trunc stage), ∀ i, WeightedJetBound (output k) baseWidth (O i)
              (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
            ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
              (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧

              let T := E₀.registeredAggregateTarget R seed u
              let W := fun m => T.registeredWeightedStage R E₀ order d₀ m
              let δ : {s : ℝ // 0<s} := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
              (∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i) (T.chartRead i) picked.total) ∧
              ∃ fields : Fin ((q stage)+1) → ↥E₀.labels → QuarticMeanField n M,
                (∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
                (∀ j, E₀.PlacedMaterialGerms R order 1 0
                  (T.registeredSignedStage R E₀ order j.val).tensorField (fields j)) ∧
                let normal := finiteNormalMean Finset.univ (fun j : Fin ((q stage)+1) =>
                  registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
                let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
                let frozen := fun i => E₀.chargedGridPrimary R order (p stage) scalar par band i d₀ step
                (∀ i, u i ≤ 2) ∧
                (∀ o : ↥data.indices, ∀ z ∈ site.obs o, ∀ j ≤ observer stage+2,
                  (baseWidth:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((registeredSignedMeanScale ((d₀:ℝ)^2) normal).field ∘
                    ((site.chart o).symm : CriticalEmbedding.E n → M)) z‖ ≤ h^(blockExponent stage/4)) ∧
                (∀ (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ),
                  let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms fresh (fun _=>(d₀:ℝ)^2),sampledPrimaryLabel⟩
                  let wave := chargedWaveRegister U.weight.count d₀ later
                  ∃src:Fin U.weight.count→FixedGaussianMaterial site,
                    let phase:=chargedPhaseRegister src other
                    let observed:=site.withMaterialPhases phase wave

                    let grade := (chosen.block (stage+1)).grade
                    let depth := nativeGridFeedbackDepth n stage
                    let reply := quoteAt stage (rowCost stage) (inverseCost stage)
                      (slow stage) (joint stage) (integralPrice stage)
                    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade tags
                      (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
                    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
                    let geo := E₀.chargedGridPhaseData R order step d₀ atoms
                    let groups := E₀.chargedGridRoom R order step atoms
                    Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                      dual basis site phase wave stage grade rates cost U U U (0:Fin 2).castSucc) ∧
                      RegisteredSourceFields retainRows
                      (∀ j : Fin 3,
                      ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
                        let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                        observed.observedVelocityWindow U o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z)
                      (∀ a transit : ℕ, ∀ y : ℝ,
                        (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
                        (a ≤ transit + spatialLoss stage ∨ (transit = 0 ∧ y = x)) →
                        let chartFee := returnedVelocityChartPrice
                          (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside a) a
                        let tariff := registeredReturnTariff a (signal (a+1)) value (Kright/α)
                        let rawCost := registeredPrimaryWidthRate
                          (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2)
                          (reply.mass*reply.intensity) tariff.toNNReal value.toNNReal chartFee a transit
                        ∀ o : ↥data.indices, ∀ z ∈ site.obs o,
                          let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                          observed.observedVelocityWindow U o a v rawCost (par.β+par.η) 0 z) ∧
                      ∃ cover : MixedPrimaryCover observed U,
                        E₀.ChargedBufferedLayout R cover src geo groups ∧
                      (∀ a,cover.body a ⊆ Metric.closedBall (E₀.chargedGridPhaseData R order step d₀ atoms a).2.1
                        (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))) ∧
                      (let Node := Σ i:↥E₀.labels,E₀.chargedGridIndex R i (step) × Fin (slots stage)
                      let emb : Node → Key := fun a => ⟨0,a⟩
                      let number : Node ≃ Fin U.weight.count :=
                        registered_actual_ticket (fun i => E₀.chargedGridIndex R i (step)) (slots stage)
                      let room := E₀.chargedGridRoom R order (step) (atoms)
                      let geometry := E₀.chargedGridPhaseData R order (step) (d₀) (atoms)
                      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
                      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h₀^par.β))
                      ((∀ a : Node,
                        room (number a) = a.1 ∧ (src (number a)).center = center (emb a) ∧
                        cover.body (number a) ⊆ Metric.closedBall (center (emb a)) reach ∧
                        center (emb a) ∈ Metric.closedBall (R a.1.val).center (E₀.width a.1.val) ∧
                        (geometry (number a)).1 = ownNode (emb a) ∧ ‖(geometry (number a)).2.2‖ ≤ value) ∧
                      ∀ (origins:(↥data.indices)→Model) (o:(↥data.indices)) (idx:Fin n→ℤ),
                        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
                        let z₀ := nativeGridCenter (origins o) b idx
                        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
                          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
                        let J := fun a : Node => fderiv ℝ ((site.chart (ownNode (emb a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
                        ∀ a k, hit a → hit k →
                          emb k ∈ zone (emb a) ∧ ref (emb a) (emb a) = center (emb a) ∧
                          ‖(geometry (number k)).2.2.comp (J k) - (rf (emb a) (emb k) (draw (emb k))).comp (J a)‖ ≤ h₀^par.detLoss/4)) ∧
                        (∀ l,tsupport (U.weight.realField l) ∪ tsupport (U.weight.imagField l) ⊆
                          tsupport (E₀.amplitude R (groups l))) ∧
                        cover.countRate = cost.primaryCount.coefficient ∧
                        (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
                        (baseWidth:ℝ) ≤ 1 ∧
                        (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                          Real.sqrt (site.amplitude^y) ≤ baseWidth) ∧
                        ∀ o : (↥data.indices) → X, ∃ box : Finset (Fin n → ℤ),
                        ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
                          gridCardinalStencil (nativeChart (site.chart a) (o a) baseWidth x) ⊆ box,
                        let cuts := (Finset.univ ×ˢ box : Finset ((↥data.indices) × (Fin n → ℤ)))
                        let part := physicalGridPartition site.atlas site.center site.scale o baseWidth box enough
                        let origin := fun c : ↥cuts ↦ c.val.1
                        let idx := fun c : ↥cuts ↦ c.val.2
                        let room := fun c : ↥cuts ↦ tsupport (part c)
                        let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
                          (nativeGridPaletteWindow site o baseWidth (origin c) (idx c) ∪
                            Metric.closedBall (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth))
                        ∃ inside : ∀ c, tsupport (part c) ⊆ (observed.chart (origin c)).source,
                          (∀ c, room c ⊆ window c) ∧
                          ∀ (V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
                            (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
                            let G := RegisteredGridSpectrum.on_rooms observed U V Z i cover.hasLetterOrder two three origin part inside
                            (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card (↥data.indices) * 2^n) ∧
                            (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) ∧
                            (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                                (modes : Fin G.count → QuarticModeField n M),
                              (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                                let c := mixedGridCell G.labels a
                                RegisteredCutoffMode (observed.chart (origin c))
                                  (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth) (modes a)) →
                              (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                                tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                                  room (mixedGridCell G.labels a)) →
                              let out : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                              out.hasLetterOrder (i.val+2) ∧
                              out.carriedByRooms window (fun c => occupiedFeedbackPalette U V Z i (room c))) ∧
                            ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) →
                             (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
                             RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
                             ∀ reserve : Fin 2 → ForcingSeedRate,
                              let book : NativeGridSeedCosts := {cost with mean := reserve}
                              let label := mixedGridLabel G.labels
                              let cell := mixedGridCell G.labels
                              let many := fun a : Fin G.count => 2 ≤ (label a).support.card
                              let ownerAt := fun a => G.origin (cell a)
                              let N := quarticFeedbackSourceOrder grade depth i
                              let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
                              let prices := book.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside
                                stage grade
                              let amounts := prepaidGridBook (κ:=(ℕ⊕ℕ)) («ι»:=(↥data.indices)) (q:=(criticalDim n-n)) (M:=M) (registeredMaterialTensor n) dual basis
                                grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate (↥data.indices) n)
                              let τ := par.β+par.η
                              let velocity := fun (Y : MixedPhysicalWeight (ℕ⊕ℕ) n M) (rate : ForcingSeedRate) (prior : ℕ) =>
                                ∀ y : ℝ, y = (blockExponent stage) ∨ y = (blockExponent stage)+2*par.β → ∀ o z, z ∈ observed.obs o →
                                  let v : Pos := ⟨Real.sqrt (observed.amplitude^y), Real.sqrt_pos.mpr
                                    (Real.rpow_pos_of_pos observed.positive _)⟩
                                  observed.observedVelocityWindow Y o N v rate τ prior z
                              (1 ≤ i.val → velocity V (amounts.2 1) 1) →
                              (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
                              ∃ shape : (↥cuts) → ((ℕ⊕ℕ) →₀ ℤ) → MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n),
                                let base := mixedGridWord observed G.labels G.origin shape
                                let maskAt := fun (a : Fin G.count) (y : Model) =>
                                  G.partition (cell a) ((observed.chart (ownerAt a)).symm y)
                                (∀ a, many a →
                                  (rates i).buffered.words (registeredMaterialTensor n) dual basis
                                    ({(base a).blank with seed := 1} : MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n))
                                    (observed.chart (ownerAt a)) observed.G observed.slope observed.amplitude rows) ∧
                                (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
                                (∀ a, many a → (base a).samples = G.body (cell a)) ∧
                                (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
                                (∀ a, many a → (observed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ observed.window (ownerAt a)) ∧
                                (∀ a, many a → (base a).exponent = (blockExponent stage) ∨ (base a).exponent = (blockExponent stage)+2*par.β) ∧
                                (∀ a, many a → observed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
                                 ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
                                   Nonempty (MixedCellPointTables (base a) observed U V Z i N (maskAt a)
                                     (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z))) ∧
                ∀ o : (↥data.indices),
                  let ob := site.chart o
                  let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
                  let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
                  let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                    (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
                  let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
                    (W m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
                      par band step i (atoms i) ob z
                  let leading := chartTensorField ob site.demand.val - chartTensorField ob
                    (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
                  (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
                    Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
                      z j (h^x) ((3*h^(9/8:ℝ))*(‖a‖*‖b‖)))) ∧
                  ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
                    (h^(9/8:ℝ)) ∧
                  EqOn (changed - original + strain) residual ob.target ∧
                  ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
                    (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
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

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
