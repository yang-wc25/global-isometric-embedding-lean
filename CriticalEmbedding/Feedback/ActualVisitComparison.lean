import CriticalEmbedding.Feedback.ActualBilledLattice
import CriticalEmbedding.Feedback.ActualAngularChoice
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing
open scoped Classical BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
section FirstVisit
variable {n k ℓ : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}
local notation "X" => CriticalEmbedding.E n

/-- The inverse loss is paid twice at the first revisit. The last
inequality in the Hermite budget, taken over the full actual depth,
leaves a strictly positive margin after both losses. -/
theorem RegisteredHermiteBudget.fine_revisit_gap
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1) :
    par.η < blockExponent k/400000 ∧
    blockExponent k/1024 < 7*(blockExponent k/5120)-2*par.η := by
  have cap : ((ℓ+1:ℕ):ℝ)*par.η ≤ 1/160 := by
    let K := registeredPrimaryReserve ids 7 J ℓ
    let C := (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
    have full : (K:ℝ)*par.β + ((ℓ+1:ℕ):ℝ)*par.η + 4*(C:ℝ)*(par.β+par.η) ≤ 1/160 :=
      paid.2.2.2.2.2 (ℓ+1) le_rfl
    have reserve : 0 ≤ (K:ℝ)*par.β := mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le
    have count : 0 ≤ 4*(C:ℝ)*(par.β+par.η) :=
      mul_nonneg (mul_nonneg (by norm_num) C.property) (add_nonneg par.beta_pos.le par.eta_pos.le)
    linarith only [full,reserve,count]
  have length : 2500 < ((ℓ+1:ℕ):ℝ)*blockExponent k := by
    have slope := (nativeGridFeedbackDepth_spec n k).1
    unfold physicalFeedbackMargin at slope
    rw [schedule]
    push_cast at slope ⊢
    linarith only [slope]
  have tiny : par.η < blockExponent k/400000 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) (ℓ+1))
    linarith only [length,cap]
  exact ⟨tiny,by linarith only [tiny,blockExponent_pos k]⟩

#print axioms RegisteredHermiteBudget.fine_revisit_gap

/-- The entire post-initial sum has just one net factor of
h^(gain-2η) in the worst case. The unweighted first visit stays out
of that sum. Its complementary covectors carry one extra d₀. -/
theorem RegisteredHermiteBudget.fine_revisit_price
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial : ℝ) (start : 0 ≤ initial) :
    let e := blockExponent k
    let gain := 7*(e/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ p, solution p*unit p.val
    let ρ := gain-2*par.η
    0 ≤ base ∧ e/1024 < ρ ∧
    ∀ h : ℝ, ∀ hp : 0 < h, h ≤ 1 →
      let vals := registeredFineValues fee h par.η gain initial
      let term := fun p => solution p*h^(-par.η)*vals p.val
      let fineWidth : Pos := ⟨Real.sqrt (h^(e+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let d₀ := registeredPrimaryWidth fineWidth
      let later := ∑ p : Fin (ℓ+1) with 0 < p.val, term p
      (∀ p, 0 ≤ term p) ∧
      later ≤ base*h^ρ ∧
      (d₀:ℝ)*term 0 ≤ 2*base*h^(e/2+par.β-par.η) ∧
      (d₀:ℝ)*term 0 + later ≤ 3*base*h^ρ := by
  intro e gain unit base ρ
  have sharp : e/1024 < ρ := (paid.fine_revisit_gap schedule).2
  have baseNN : 0 ≤ base :=
    (registered_fine_values_sharp par fee solution nf ns 1 initial one_pos le_rfl start).2.1
  refine ⟨baseNN,sharp,?_⟩
  intro h hp small vals term fineWidth d₀ later
  have ep : 0 < e := blockExponent_pos k
  have η := par.eta_pos
  have β := par.beta_pos
  have pre := registered_fine_prefix fee nf h par.η gain initial start
  obtain ⟨nonneg,_,all⟩ := registered_fine_values_sharp par fee solution nf ns h initial hp small start
  have nn (p : Fin (ℓ+1)) : 0 ≤ term p :=
    mul_nonneg (mul_nonneg (ns p) (Real.rpow_nonneg hp.le _)) (nonneg _).1
  let step := h^(-par.η)*h^gain
  have s0 : 0 ≤ step := mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have s1 : step ≤ 1 := by
    unfold step
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_one hp.le small
    unfold ρ at sharp
    linarith only [sharp,ep,η]
  have factor : h^(-par.η)*step = h^ρ := by
    unfold step ρ
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    congr 1
    ring
  have tail : later ≤ base*h^ρ := by
    unfold later base
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ p : Fin (ℓ+1) with 0 < p.val, solution p*unit p.val*h^ρ := by
        refine Finset.sum_le_sum fun p hmem ↦ ?_
        have pos : 0 < p.val := (Finset.mem_filter.mp hmem).2
        have shrink : step^p.val ≤ step := pow_le_of_le_one s0 s1 pos.ne'
        have exactValue : vals p.val = unit p.val*step^p.val := (pre _ p.isLt.le).2
        unfold term
        rw [exactValue,← factor]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left shrink (pre _ p.isLt.le).1)
          (mul_nonneg (ns p) (Real.rpow_nonneg hp.le _))).trans_eq (by ring)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ ↦ mul_nonneg (mul_nonneg (ns p) (pre _ p.isLt.le).1) (Real.rpow_nonneg hp.le _)
  have dpos : 0 < (d₀:ℝ) := d₀.property
  have bound : (d₀:ℝ) ≤ 2*h^(e/2+par.β) := by
    have square : (d₀:ℝ)^2 = 2*h^(e+2*par.β) := by
      rw [show (d₀:ℝ)^2 = 2*(fineWidth:ℝ)^2 from registeredPrimaryWidth_sq fineWidth]
      exact congrArg (fun x : ℝ ↦ 2*x) (Real.sq_sqrt (Real.rpow_nonneg hp.le (e+2*par.β)))
    have f : (h^(e/2+par.β))^2 = h^(e+2*par.β) := by
      rw [← Real.rpow_mul_natCast hp.le,show (e/2+par.β)*(↑(2:ℕ):ℝ) = e+2*par.β by push_cast; ring]
    have pos := Real.rpow_pos_of_pos hp (e/2+par.β)
    nlinarith only [square,f,pos,dpos,sq_nonneg (h^(e/2+par.β))]
  have first : term 0 ≤ base*h^(-par.η) :=
    (Finset.single_le_sum (f:=term) (fun p _ ↦ nn p) (Finset.mem_univ 0)).trans all
  have head : (d₀:ℝ)*term 0 ≤ 2*base*h^(e/2+par.β-par.η) := by
    apply (mul_le_mul bound first (nn _) (by positivity)).trans_eq
    rw [show h^(e/2+par.β-par.η) = h^(e/2+par.β)*h^(-par.η) by rw [sub_eq_add_neg,Real.rpow_add hp]]
    ring
  have le : ρ ≤ e/2+par.β-par.η := by
    unfold ρ gain
    linarith only [η,β,ep]
  have h₀ : (d₀:ℝ)*term 0 ≤ 2*base*h^ρ := head.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small le) (mul_nonneg (by norm_num) baseNN))
  exact ⟨nn,tail,head,(add_le_add h₀ tail).trans_eq (by ring)⟩

#print axioms RegisteredHermiteBudget.fine_revisit_price

/-- One threshold before the amplitude, bank, draw or point is chosen.
Both formulas use the precise solver invoice, including its current
inverse factor. The second formula has exactly the original parentheses
from the field table. -/
theorem RegisteredHermiteBudget.fine_revisit_cut
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial : ℝ) (start : 0 ≤ initial) (old err : Pos) :
    let e := blockExponent k
    let gain := 7*(e/5120)
    ∃ limit : Pos, (limit:ℝ) ≤ old ∧
    ∀ h : ℝ, ∀ hp : 0 < h, h ≤ limit →
      let vals := registeredFineValues fee h par.η gain initial
      let term := fun p => solution p*h^(-par.η)*vals p.val
      let fineWidth : Pos := ⟨Real.sqrt (h^(e+2*par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
      let d₀ := registeredPrimaryWidth fineWidth
      let bill := fun p => solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val)
      (∀ p, 0 ≤ term p) ∧
      (d₀:ℝ)*term 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, term p) ≤
        (err:ℝ)*h^(e/1024) ∧
      (d₀:ℝ)*bill 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤
        (d₀:ℝ)^3*((err:ℝ)*h^(e/1024)) := by
  intro e gain
  let unit := registeredFineValues fee 1 par.η gain initial
  let base := ∑ p, solution p*unit p.val
  let ρ := gain-2*par.η
  obtain ⟨baseNN,margin,estimate⟩ := paid.fine_revisit_price schedule fee solution nf ns initial start
  have nB : 0 ≤ 3*base := mul_nonneg (by norm_num) baseNN
  have gap : 0 < ρ-e/1024 := sub_pos.mpr margin
  let cap := fixedSourceThreshold (3*base) (ρ-e/1024) err
  have cut := fixedSourceThreshold_spec nB gap err.property
  let limit : Pos := ⟨min (old:ℝ) cap,lt_min old.property cut.1⟩
  refine ⟨limit,min_le_left _ _,?_⟩
  intro h hp entered vals term fineWidth d₀ bill
  have inside : h ≤ cap := entered.trans (min_le_right _ _)
  have small : h ≤ 1 := inside.trans cut.2.1.le
  have discount : (3*base)*h^(ρ-e/1024) ≤ (err:ℝ) := by
    simpa only [one_mul,pow_one,mul_comm] using
      cut.2.2 h 1 hp inside one_pos le_rfl 1 le_rfl (3*base) nB le_rfl
  have paid₀ : (3*base)*h^ρ ≤ (err:ℝ)*h^(e/1024) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right discount (Real.rpow_nonneg hp.le (e/1024)))
    rw [mul_assoc (3*base),← Real.rpow_add hp,sub_add_cancel]
  obtain ⟨nn,_,_,total⟩ := estimate h hp small
  have bound : (d₀:ℝ)*term 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, term p) ≤
      (err:ℝ)*h^(e/1024) := total.trans paid₀
  refine ⟨nn,bound,?_⟩
  have exactBill (p : Fin (ℓ+1)) : bill p = (d₀:ℝ)^3*term p := by
    dsimp only [bill,term]
    ring
  simp only [exactBill,← Finset.mul_sum]
  rw [mul_left_comm (d₀:ℝ) ((d₀:ℝ)^3),← mul_add]
  exact mul_le_mul_of_nonneg_left bound (pow_nonneg d₀.property.le _)

#print axioms RegisteredHermiteBudget.fine_revisit_cut


/-- Same rectangle, physical width and invoice as the measured Hermite
table. The first covector term pays one power of the physical width.
The first scalar term is deliberately left in the leading signal. -/
def RegisteredFineRevisitPaid (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ))
    (J : ℕ) (par : PhysicalFeedbackParameters n k) (floor freq : ℝ)
    (fee solution : Fin (ℓ+1) → ℝ) (h : ℝ) (hp : 0 < h) : Prop :=
  let rect := registeredPrimaryRectangles (registeredFineSlots ids₀) (registeredFineMoments par) J (ℓ+1)
  let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
  let e := blockExponent k
  let vals := registeredFineValues fee h par.η (7*(e/5120)) initial
  let fineWidth : Pos := ⟨Real.sqrt (h^(e+2*par.β)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
  let d₀ := registeredPrimaryWidth fineWidth
  let bill := fun p => solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val)
  (d₀:ℝ)*bill 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤
    (d₀:ℝ)^3*h^(e/1024)

/-- The depth budget supplies the gap. The vacuum price is computed
with the actual solver's indices, even if a different cover witnessed
the depth budget. Shrink the entry request after the fee table and
before the failed state. -/
theorem RegisteredHermiteBudget.fine_revisit_entry
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (schedule : ℓ = 2*nativeGridFeedbackDepth n k+1)
    (ids₀ : ℕ → ℕ → Finset (ℕ × ℕ)) (floor freq : ℝ)
    (fee solution : Fin (ℓ+1) → ℝ) (nn : ∀ p, 0 ≤ fee p ∧ 0 ≤ solution p)
    (old : Pos) :
    ∃ cut : Pos, (cut:ℝ) ≤ old ∧
      ∀ (h : ℝ) (hp : 0 < h), h ≤ cut →
        RegisteredFineRevisitPaid ids₀ J par floor freq fee solution h hp := by
  let rect := registeredPrimaryRectangles (registeredFineSlots ids₀) (registeredFineMoments par) J (ℓ+1)
  let initial := ∑ q ∈ rect 0, registeredVacuumPrice n floor freq q.1 q.2
  have start : 0 ≤ initial :=
    Finset.sum_nonneg fun q _ => registeredVacuumPrice_nonneg n floor freq q.1 q.2
  obtain ⟨cut,below,bought⟩ := paid.fine_revisit_cut schedule fee solution
    (fun p => (nn p).1) (fun p => (nn p).2) initial start old ⟨1,one_pos⟩
  refine ⟨cut,below,?_⟩
  intro h hp entered
  have invoice := (bought h hp entered).2.2
  change (let vals := registeredFineValues fee h par.η (7*(blockExponent k/5120)) initial
          let w : Pos := ⟨Real.sqrt (h^(blockExponent k+2*par.β)),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
          let d₀ := registeredPrimaryWidth w
          let bill := fun p => solution p*h^(-par.η)*((d₀:ℝ)^3*vals p.val)
          (d₀:ℝ)*bill 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤
            (d₀:ℝ)^3*((1:ℝ)*h^(blockExponent k/1024))) at invoice
  simp only [one_mul] at invoice
  exact invoice

#print axioms RegisteredHermiteBudget.fine_revisit_entry
end FirstVisit
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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
section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredJointCharges

variable {L : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "JointSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "JointWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "JointLetter" => (ℕ ⊕ ℕ)

variable {site : JointSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

section RegisteredActualCovectors
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 46000000

theorem RegisteredProfileCosts.values {J : ℕ}
    {A B : SchwartzMap X ℂ} {a b : SchwartzMap X (StrongDual ℝ X)} {fee : ℝ}
    (book : RegisteredProfileCosts J 0 A B a b fee) (y : X) :
    ‖A y‖ + ‖B y‖ + (‖a y‖ + ‖b y‖) ≤ fee := by
  have one (F : SchwartzMap X ℂ) :
      ‖F y‖ ≤ SchwartzMap.seminorm ℂ 0 0 F := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 F y
  have two (F : SchwartzMap X (StrongDual ℝ X)) :
      ‖F y‖ ≤ SchwartzMap.seminorm ℝ 0 0 F := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 F y
  exact (add_le_add (add_le_add (one A) (one B)) (add_le_add (two a) (two b))).trans
    (book.2 0 (Nat.zero_le _)).1

#print axioms RegisteredProfileCosts.values

private theorem registered_complement_norm (t : ℂ) (unit : ‖t‖ = 1)
    (a b : StrongDual ℝ X) :
    ‖t.re • a - t.im • b‖ ≤ ‖a‖ + ‖b‖ ∧
      ‖t.re • b + t.im • a‖ ≤ ‖a‖ + ‖b‖ := by
  have bound {s : ℝ} (h : |s| ≤ ‖t‖) (F : StrongDual ℝ X) :
      ‖s • F‖ ≤ ‖F‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.trans_eq unit)
  refine ⟨(norm_sub_le _ _).trans (add_le_add (bound (Complex.abs_re_le_norm t) a)
    (bound (Complex.abs_im_le_norm t) b)),?_⟩
  rw [add_comm ‖a‖]
  exact (norm_add_le _ _).trans (add_le_add (bound (Complex.abs_re_le_norm t) b)
    (bound (Complex.abs_im_le_norm t) a))

/-- The price of the complementary part is smaller by a whole power
of the registered width. Both quadratures use the very same profiles. -/
theorem registered_actual_covector_price {J : ℕ}
    (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    {A B : SchwartzMap X ℂ} {a b : SchwartzMap X (StrongDual ℝ X)} {fee : ℝ}
    (book : RegisteredProfileCosts J 0 A B a b fee) (x : X) (unit : ‖carrier x‖ = 1) :
    let cov := ordinaryReturnCovectors c d β carrier A B a b x
    let tail := ordinaryReturnCovectors c d β carrier 0 0 a b x
    ‖tail‖ ≤ (d:ℝ)^2*fee ∧
      ‖cov‖ ≤ (d:ℝ)*(‖β 0‖+‖β 1‖+(d:ℝ))*fee := by
  intro cov tail
  let y := (d:ℝ)⁻¹ • (x-c)
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  let t := carrier x
  let r := t.re • a y - t.im • b y
  let s := t.re • b y + t.im • a y
  let z := t * (A y + B y)
  let z' := t * Complex.I * (A y - B y)
  have mag := book.values y
  have small : ‖a y‖+‖b y‖ ≤ fee :=
    (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans mag
  have big : ‖A y‖+‖B y‖ ≤ fee :=
    (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans mag
  have zz : ‖z‖ ≤ fee := by
    unfold z
    rw [norm_mul,show ‖t‖ = 1 from unit,one_mul]
    exact (norm_add_le _ _).trans big
  have zz' : ‖z'‖ ≤ fee := by
    unfold z'
    rw [norm_mul,norm_mul,show ‖t‖ = 1 from unit,Complex.norm_I,one_mul,one_mul]
    exact (norm_sub_le _ _).trans big
  have rem (C : StrongDual ℝ X) (h : ‖C‖ ≤ ‖a y‖+‖b y‖) :
      ‖(d:ℝ)^2 • sharp C‖ ≤ (d:ℝ)^2*fee := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sharp.norm_map]
    exact mul_le_mul_of_nonneg_left (h.trans small) (sq_nonneg _)
  obtain ⟨hr,hs⟩ := registered_complement_norm t unit (a y) (b y)
  have endR := rem r hr
  have endI := rem s hs
  have split : tail = ((d:ℝ)^2 • sharp r,(d:ℝ)^2 • sharp s) := by
    simp [tail,ordinaryReturnCovectors,r,s,sharp,t,y]
  refine ⟨?_,?_⟩
  · rw [split,Prod.norm_def]
    exact max_le endR endI
  have pair {u v : ℝ} (hu : |u| ≤ fee) (hv : |v| ≤ fee) {e : X}
      (he : ‖e‖ ≤ (d:ℝ)^2*fee) :
      ‖(d:ℝ) • (u • sharp (β 0) + v • sharp (β 1)) + e‖ ≤
        (d:ℝ)*(‖β 0‖+‖β 1‖+(d:ℝ))*fee := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg d.property.le]
    refine (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) d.property.le) he).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,sharp.norm_map,sharp.norm_map]
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) d.property.le)
        (le_refl ((d:ℝ)^2*fee))).trans_eq ?_
    ring
  rw [Prod.norm_def]
  exact max_le
    (pair ((Complex.abs_re_le_norm z).trans zz) ((Complex.abs_re_le_norm z').trans zz') endR)
    (pair ((Complex.abs_im_le_norm z).trans zz) ((Complex.abs_im_le_norm z').trans zz') endI)

#print axioms registered_actual_covector_price

/-- Price one actual visit list, including the cut of the zeroth visit.
No matching of the different returns by separate existential choices
is used. The full charge is linear in the sum of the later profile costs. -/
theorem registered_visit_covector_price {ℓ : ℕ}
    (c : X) (d : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (grade : ℕ → ℕ) (bill : Fin (ℓ+1) → ℝ)
    (book : ∀ p : Fin (ℓ+1), RegisteredProfileCosts (grade p.val) 0
      (A p.val) (B p.val) (a p.val) (b p.val) (bill p))
    (x : X) (unit : ‖carrier x‖ = 1) :
    let C := fun k => ordinaryReturnCovectors c d β carrier (A k) (B k) (a k) (b k) x
    let W := ordinaryReturnCovectors c d β carrier 0 0 (a 0) (b 0) x
    let later := ∑ p : Fin (ℓ+1) with 0 < p.val, bill p
    let K := ‖β 0‖+‖β 1‖+(d:ℝ)
    ‖(∑ k ∈ Finset.range (ℓ+1), C k) - (C 0 - W)‖ ≤
      (d:ℝ)*(max 1 K)*((d:ℝ)*bill 0 + later) := by
  intro C W later K
  have bounds (p : Fin (ℓ+1)) :=
    registered_actual_covector_price c d β carrier (book p) x unit
  have nn (p : Fin (ℓ+1)) : 0 ≤ bill p := by
    have h := (book p).values 0
    exact le_trans (by positivity) h
  let I := Finset.univ.filter (fun p : Fin (ℓ+1) => 0 < p.val)
  have parts : (∑ k ∈ Finset.range (ℓ+1), C k) = C 0 + ∑ p ∈ I, C p.val := by
    have eq : I = Finset.univ.erase (0 : Fin (ℓ+1)) := by
      ext p
      simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
      exact Nat.pos_iff_ne_zero.trans (not_congr Fin.ext_iff.symm)
    rw [← Fin.sum_univ_eq_sum_range C (ℓ+1),eq]
    exact (Finset.add_sum_erase _ (fun p : Fin (ℓ+1) => C p.val) (Finset.mem_univ 0)).symm
  have paid : ‖∑ p ∈ I, C p.val‖ ≤ (d:ℝ)*max 1 K*later := by
    unfold later
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro p _
    exact (bounds p).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) d.property.le) (nn p))
  have firstPay : ‖W‖ ≤ (d:ℝ)*max 1 K*((d:ℝ)*bill 0) := by
    refine (bounds 0).1.trans ?_
    calc
      _ = (d:ℝ)*1*((d:ℝ)*bill 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) d.property.le)
        (mul_nonneg d.property.le (nn 0))
  rw [parts,show C 0 + (∑ p ∈ I, C p.val) - (C 0 - W) = W + ∑ p ∈ I, C p.val by abel,
    mul_add]
  exact (norm_add_le _ _).trans (add_le_add firstPay paid)

#print axioms registered_visit_covector_price

/-- The adjoint derivative of the reference reads the cut covector
of the very same physical representative, including its sign. -/
theorem registered_slot_tangential_read
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (tensor : V ≃ₗ[ℝ] SymmetricSquare X) (metric : V ≃L[ℝ] StrongDual ℝ V) (μ : ℝ)
    (G : X → Y) (frame : X → CriticalEmbedding.E h →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E h →L[ℝ] CriticalEmbedding.E h)
    (cut : X → X) (T : X → StrongDual ℝ V)
    (x : X) (imm : Injective (fderiv ℝ G x))
    (normal : ∀ v, (fderiv ℝ G x).adjoint (frame x v) = 0) :
    (fderiv ℝ G x).adjoint (registeredSlotVector tensor metric μ G frame strength cut T x) =
      μ • cut x := by
  simp only [registeredSlotVector,map_add,normal,add_zero]
  exact (frame_gram_positive_invertible (fderiv ℝ G x) imm).2.2.self_apply_inverse (μ • cut x)

#print axioms registered_slot_tangential_read

def registeredTangentialPair (G : X → Y) (μ : ℝ) (ob : OpenPartialHomeomorph M X)
    (U V : M → Y) (x : X) : X × X :=
  (μ⁻¹ • ((fderiv ℝ G x).adjoint (U (ob.symm x))),
   μ⁻¹ • ((fderiv ℝ G x).adjoint (V (ob.symm x))))

/-- The physical read is taken after summation. The plateaux are
required only at the point being observed. -/
theorem registered_actual_pair_sum
    {Vg : Type*} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
    (tensor : Vg ≃ₗ[ℝ] SymmetricSquare X) (metric : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (μ : ℝ) (nz : μ ≠ 0) (G : X → Y) (frame : X → CriticalEmbedding.E h →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E h →L[ℝ] CriticalEmbedding.E h)
    (ob : OpenPartialHomeomorph M X) (Ω : Set X) (χ : ℕ → X → ℝ) (cov : ℕ → X → X × X)
    (carrier : X → ℂ) (U V : ℕ → M → Y) (visits : ∀ p,
      RegisteredSlotRepresentatives tensor metric μ G frame strength ob Ω (χ p) (cov p) carrier 0 0
        (U p) (V p)) (x : X) (hx : x ∈ Ω)
    (imm : Injective (fderiv ℝ G x))
    (normal : ∀ v, (fderiv ℝ G x).adjoint (frame x v) = 0)
    (flat : ∀ p, χ p x = 1) (ℓ : ℕ) :
    registeredTangentialPair G μ ob (∑ p ∈ Finset.range (ℓ+1), U p)
      (∑ p ∈ Finset.range (ℓ+1), V p) x = ∑ p ∈ Finset.range (ℓ+1), cov p x := by
  have lift (cut : X → X) (T : X → StrongDual ℝ Vg) :=
    registered_slot_tangential_read tensor metric μ G frame strength cut T x imm normal
  refine Prod.ext ?_ ?_
  · simp only [registeredTangentialPair,Finset.sum_apply,map_sum,Finset.smul_sum,Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro p _
    have eq := (visits p).1 hx
    rw [Function.comp_apply] at eq
    rw [eq,lift,flat p,one_smul,inv_smul_smul₀ nz]
  · simp only [registeredTangentialPair,Finset.sum_apply,map_sum,Finset.smul_sum,Prod.snd_sum]
    apply Finset.sum_congr rfl
    intro p _
    have eq := (visits p).2 hx
    rw [Function.comp_apply] at eq
    rw [eq,lift,flat p,one_smul,inv_smul_smul₀ nz]

#print axioms registered_actual_pair_sum

private theorem registered_lift_pair_bound (lift : X →L[ℝ] Y) (q r : ℝ)
    (observed main : X × X) (U V : Y)
    (re : U = q • lift (r • main.1)) (im : V = q • lift (r • main.2))
    {bill : ℝ} (bound : ‖observed-main‖ ≤ bill) :
    max ‖U - q • lift (r • observed.1)‖ ‖V - q • lift (r • observed.2)‖ ≤
      |q| * (‖lift‖ * (|r| * bill)) := by
  have price (s t : X) (low : ‖s-t‖ ≤ bill) :
      ‖q • lift (r • t) - q • lift (r • s)‖ ≤ |q| * (‖lift‖ * (|r| * bill)) := by
    rw [norm_sub_rev,← smul_sub,← map_sub,← smul_sub,norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (lift.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left low (abs_nonneg _)
  rw [re,im]
  rw [Prod.norm_def,max_le_iff] at bound
  exact max_le (price _ _ bound.1) (price _ _ bound.2)

end RegisteredActualCovectors

section RegisteredHermiteLeading

open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.FirstJetClass Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 78000000

/-- Freeze the actual tangent lift at the centre of the old sampled sheet. -/
def registeredLeadingLift (site : JointSite) (o : L) (c : X) : X →L[ℝ] Y :=
  let G := site.reference ∘ ((site.chart o).symm : X → M)
  site.slope • freeGramRightInverse ((site.scale:ℝ)⁻¹ • fderiv ℝ G c)

theorem registered_leading_lift (site : JointSite) (o : L) (c : X) (b : StrongDual ℝ X) :
    registeredLeadingLift site o c ((InnerProductSpace.toDual ℝ X).symm b) =
      registeredSlowColumn (site:=site) o c b := rfl

#print axioms registered_leading_lift

/-- The two restricted gauge columns are exactly the leading terms in
the first draw. The comparison keeps the common mask, both affine slopes
and both ground vectors. The zero-gauge baseline still has its slopes. -/
theorem registered_leading_gauge
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (ξ : StrongDual ℝ X)
    (c : X) (w : Pos) (χ : X → ℝ) (β : Fin 2 → StrongDual ℝ X)
    (A : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (draw : RegisteredFineDraw m ξ c w χ β A a b)
    (part : X → ℝ) (ρ : ℝ) (lift : X →L[ℝ] Y)
    (N₀ N₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (x : X) :
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)
    let cov := ordinaryReturnCovectors c d₀ β carrier A 0 a b
    let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 a b
    let cut := fun y => part y * χ (ρ • y)
    let y := GaussianPrimary.offset c w x
    let cr := registeredGroundCarrier m cut 1 w c false
    let si := registeredGroundCarrier m cut 1 w c true
    let C := fun k => lift ((InnerProductSpace.toDual ℝ X).symm (β k))
    let V := fun (δ : ℝ) r s => registeredGaugeField r s c δ N₀ N₁ (C 0) (C 1) L₀ L₁
    V ((w:ℝ)^2) cr si x - V 0 cr si x = lift (cut y • ((cov x).1 - (tail x).1)) ∧
    V ((w:ℝ)^2) si (-cr) x - V 0 si (-cr) x = lift (cut y • ((cov x).2 - (tail x).2)) := by
  intro d₀ carrier cov tail cut y cr si C V
  let g := χ (ρ • y)
  let re := registeredGroundCarrier m χ ρ w c false
  let im := registeredGroundCarrier m χ ρ w c true
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  let z := GaussianPrimary.offset c d₀ x
  let r := (carrier x).re • a z - (carrier x).im • b z
  let s := (carrier x).re • b z + (carrier x).im • a z
  have tr : (tail x).1 = (d₀:ℝ)^2 • sharp r := by
    simp [tail,ordinaryReturnCovectors,sharp,r,z,GaussianPrimary.offset]
  have ti : (tail x).2 = (d₀:ℝ)^2 • sharp s := by
    simp [tail,ordinaryReturnCovectors,sharp,s,z,GaussianPrimary.offset]
  have hr : g • (cov x).1 =
      (w:ℝ)^2 • (im x • sharp (β 0) + re x • sharp (β 1)) +
        (d₀:ℝ)^2 • (g • sharp r) := ((draw.2 ρ).2.2.2.2 x).2.1
  have hi : g • (cov x).2 =
      (w:ℝ)^2 • (-(re x • sharp (β 0)) + im x • sharp (β 1)) +
        (d₀:ℝ)^2 • (g • sharp s) := ((draw.2 ρ).2.2.2.2 x).2.2
  have real : cr x = part y * re x := by
    simp only [cr,re,registeredGroundCarrier,cut,y,one_smul]
    ring
  have imag : si x = part y * im x := by
    simp only [si,im,registeredGroundCarrier,cut,y,one_smul]
    ring
  constructor
  · change _ = lift ((part y * g) • ((cov x).1 - (tail x).1))
    rw [mul_smul,smul_sub,hr,tr,smul_comm g ((d₀:ℝ)^2),add_sub_cancel_right]
    simp only [V,registeredGaugeField,real,imag,C,sharp,map_smul,map_add]
    module
  · change _ = lift ((part y * g) • ((cov x).2 - (tail x).2))
    rw [mul_smul,smul_sub,hi,ti,smul_comm g ((d₀:ℝ)^2),add_sub_cancel_right]
    simp only [V,registeredGaugeField,Pi.neg_apply,real,imag,C,sharp,map_smul,map_add,map_neg]
    module

#print axioms registered_leading_gauge

/-- Old sampled positions and the first visit, with the same sheet,
Jacobian, strength and angular mass. This works for *every* first draw,
so later estimates can use the profiles in their original receipt. -/
theorem ReachedGaussianPartition.registered_leading_slot [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count) :
    let Q := atoms i l
    let θ := Q.point j
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let k := loc.1
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := ((step:ℝ)/(w:ℝ))^n
    let room := R i.val
    let P := room.packet
    let strength := (P.density k:ℝ)*max 0 (E₀.actualStrength R order p scalar i k w c)
    let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
    let field := P.original k
    let addr := (c,field.offset c+P.samplingRadius • (P.key k θ).val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let N := fun t => field.angular.realGround t addr
    let m := ((E₀.gaussian R order i).menu k).mark θ ((w:ℝ),c)
    let o := owner i.val
    let ob := site.chart o
    let part := fun y : X => materialChartPart ob (E₀.amplitude R i) (c+(w:ℝ) • y)
    let ρ := site.amplitude^par.β
    let cut := fun y => part y * room.ground.cut (ρ • y)
    let cr := registeredGroundCarrier m cut 1 w c false
    let si := registeredGroundCarrier m cut 1 w c true
    let slow := registeredSlowColumn (site:=site) o c
    let C := fun t => slow (β t)
    let L₀ := registeredGaugeSlope m.frequency (β 0) (C 0) (slow m.frequency)
    let L₁ := registeredGaugeSlope m.frequency (β 1) (C 1) (slow m.frequency)
    let V := fun (δ : ℝ) r s => registeredGaugeField r s c δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)
    ∀ (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)),
      B = 0 → RegisteredFineDraw m ξ c w room.ground.cut β A a b →
      let cov := ordinaryReturnCovectors c d₀ β carrier A B a b
      let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 a b
      ∀ x ∈ ob.target,
        let y := GaussianPrimary.offset c w x
        (Q.positions (prim i l)).realPosition j (ob.symm x) - amp • V 0 cr si x =
          amp • registeredLeadingLift site o c (cut y • ((cov x).1 - (tail x).1)) ∧
        (Q.positions (prim i l)).imagPosition j (ob.symm x) - amp • V 0 si (-cr) x =
          amp • registeredLeadingLift site o c (cut y • ((cov x).2 - (tail x).2)) := by
  intro Q θ loc k c w jac room P strength amp field addr ξ β N m o ob part ρ cut
    cr si slow C L₀ L₁ V d₀ carrier A B a b zero draw
  subst B
  intro cov tail x hx y
  obtain ⟨T,U,cuts,_,positions,strains⟩ := grid i l
  obtain ⟨us,_,ts,_,_,_,_,re,im,_⟩ := positions j
  obtain ⟨_,_,_,_,_,_,real,imag,_⟩ := strains j
  have mask : (T j).cutoff = cut := cuts j
  have repr :
      (U j).nativeReal = V ((w:ℝ)^2)
        (registeredGroundCarrier m (T j).cutoff 1 w c false)
        (registeredGroundCarrier m (T j).cutoff 1 w c true) ∧
      (U j).nativeImag = V ((w:ℝ)^2)
        (registeredGroundCarrier m (T j).cutoff 1 w c true)
        (-(registeredGroundCarrier m (T j).cutoff 1 w c false)) := ⟨real,imag⟩
  rw [mask] at repr
  have chart : (U j).chart = ob := congrArg site.chart (us.trans ts)
  have here : x ∈ (U j).chart.target := by rw [chart]; exact hx
  have ur : (U j).onManifold (U j).nativeReal ((U j).chart.symm x) =
      (U j).nativeReal x := ((U j).real_spec.2.2 x here).eq_of_nhds
  have ui : (U j).onManifold (U j).nativeImag ((U j).chart.symm x) =
      (U j).nativeImag x := ((U j).imag_spec.2.2 x here).eq_of_nhds
  rw [chart] at ur ui
  have r : (Q.positions (prim i l)).realPosition j =
      amp • (U j).onManifold (U j).nativeReal := re
  have t : (Q.positions (prim i l)).imagPosition j =
      amp • (U j).onManifold (U j).nativeImag := im
  have lead := registered_leading_gauge m ξ c w room.ground.cut β A a b draw part ρ
    (registeredLeadingLift site o c) (N 0) (N 1) L₀ L₁ x
  constructor
  · rw [r,Pi.smul_apply,ur,repr.1,← smul_sub]
    exact congrArg (fun v : Y => amp • v) lead.1
  · rw [t,Pi.smul_apply,ui,repr.2,← smul_sub]
    exact congrArg (fun v : Y => amp • v) lead.2

#print axioms ReachedGaussianPartition.registered_leading_slot

def ReachedGaussianPartition.RegisteredTangentialComparison [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (source : X → ℝ) (U V₁ : M → Y) : Prop :=
    let Q := atoms i l
    let θ := Q.point j
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let k := loc.1
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := ((step:ℝ)/(w:ℝ))^n
    let room := R i.val
    let P := room.packet
    let strength := (P.density k:ℝ)*max 0 (E₀.actualStrength R order p scalar i k w c)
    let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
    let field := P.original k
    let addr := (c,field.offset c+P.samplingRadius • (P.key k θ).val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let N := fun t => field.angular.realGround t addr
    let m := ((E₀.gaussian R order i).menu k).mark θ ((w:ℝ),c)
    let o := owner i.val
    let ob := site.chart o
    let part := fun y : X => materialChartPart ob (E₀.amplitude R i) (c+(w:ℝ) • y)
    let ρ := site.amplitude^par.β
    let cut := fun y => part y * room.ground.cut (ρ • y)
    let cr := registeredGroundCarrier m cut 1 w c false
    let si := registeredGroundCarrier m cut 1 w c true
    let slow := registeredSlowColumn (site:=site) o c
    let C := fun t => slow (β t)
    let L₀ := registeredGaugeSlope m.frequency (β 0) (C 0) (slow m.frequency)
    let L₁ := registeredGaugeSlope m.frequency (β 1) (C 1) (slow m.frequency)
    let V := fun (δ : ℝ) r s => registeredGaugeField r s c δ (N 0) (N 1) (C 0) (C 1) L₀ L₁
    let d₀ := registeredPrimaryWidth w
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2)

    let G := site.reference ∘ (ob.symm : X → M)
    let weight := (d₀:ℝ)^3*site.amplitude^(blockExponent stage/1024)
    let K := max 1 (‖β 0‖+‖β 1‖+(d₀:ℝ))
    let lift := registeredLeadingLift site o c
    ∀ x ∈ P.window ∩ ob.target, x ∈ tsupport source →
      let y := GaussianPrimary.offset c w x
      let pair := registeredTangentialPair G site.σ ob U V₁ x
      let re := (Q.positions (prim i l)).realPosition j (ob.symm x) - amp • V 0 cr si x
      let im := (Q.positions (prim i l)).imagPosition j (ob.symm x) - amp • V 0 si (-cr) x
      max ‖re - amp • lift (cut y • pair.1)‖ ‖im - amp • lift (cut y • pair.2)‖ ≤
        |amp| * (‖lift‖ * (|cut y| * ((d₀:ℝ)*K*weight)))

theorem ReachedGaussianPartition.registered_tangential_comparison [DecidableEq L]
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {e : ℝ}
    (band : e = blockExponent stage ∨ e = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (j : Fin (atoms i l).count)
    (ℓ : ℕ) (grade : ℕ → ℕ) (bill : Fin (ℓ+1) → ℝ)
    (source : X → ℝ) (U V₁ : M → Y)
    {J : ℕ} {positionPrice : ℝ}
    (guard : Set X) (imm : ∀ z ∈ (R i.val).normal.domain,
      Injective (fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M)) z)) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let w : Pos := ⟨Real.sqrt (site.amplitude^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    ((registeredPrimaryWidth w:ℝ)*bill 0 + (∑ p : Fin (ℓ+1) with 0 < p.val, bill p) ≤
      (registeredPrimaryWidth w:ℝ)^3*site.amplitude^(blockExponent stage/1024)) →
    (R i.val).RegisteredBilledVisits loc.1 ((atoms i l).point j) c w ℓ source guard U V₁ grade bill J positionPrice →
    E₀.RegisteredTangentialComparison R order p scalar step atoms par band prim i l j source U V₁ := by
  intro loc₀ c₀ w₀ billed bought
  obtain ⟨χ,A,B,a,b,F₁,H₁,eu,ev,zero,draw,_,_,_,plateau,_,prices,positions,_,reps⟩ := bought
  subst U
  subst V₁
  unfold ReachedGaussianPartition.RegisteredTangentialComparison
  intro Q θ loc k c w jac room P strength amp field addr ξ β N m o ob part ρ cut
    cr si slow C L₀ L₁ V d₀ carrier G weight K lift x hx hit y pair re im
  let cov := fun p => ordinaryReturnCovectors c d₀ β carrier (A p) (B p) (a p) (b p)
  let tail := ordinaryReturnCovectors c d₀ β carrier 0 0 (a 0) (b 0)
  let main := cov 0 x - tail x
  have flat (r : ℕ) : χ r x = 1 := (plateau r x hit).eq_of_nhds
  have unit : ‖carrier x‖ = 1 :=
    materialIntegerPhase_unit (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun u => ξ (u-c)) (fun _ : Unit => (d₀:ℝ)^2) x
  have inside : x ∈ room.normal.domain := P.inDomain hx.1
  have normal (v : CriticalEmbedding.E h) : (fderiv ℝ G x).adjoint (room.normal.frame x v) = 0 := by
    have ht := room.normal.normal x inside v
    rw [ContinuousLinearMap.orthogonal_range] at ht
    exact ht
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have measured : pair = ∑ p ∈ Finset.range (ℓ+1), cov p x :=
    registered_actual_pair_sum room.normal.stress (room.normal.metric c) site.σ nz G
      room.normal.frame (fun _ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      ob (P.window ∩ ob.target) χ cov carrier F₁ H₁ reps x hx (imm x inside) normal flat ℓ
  have bound : ‖pair - main‖ ≤ (d₀:ℝ)*K*weight := by
    rw [measured]
    refine (registered_visit_covector_price c d₀ β carrier A B a b grade bill
      (fun t => prices t 0 (Nat.zero_le _)) x unit).trans ?_
    exact mul_le_mul_of_nonneg_left billed
      (mul_nonneg d₀.property.le (zero_le_one.trans (le_max_left _ _)))
  have lead := E₀.registered_leading_slot R order p scalar step atoms par band prim F grid i l j
    (A 0) (B 0) (a 0) (b 0) zero draw x hx.2
  exact registered_lift_pair_bound lift amp (cut y) pair main re im lead.1 lead.2 bound

#print axioms ReachedGaussianPartition.registered_tangential_comparison

end RegisteredHermiteLeading

end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
