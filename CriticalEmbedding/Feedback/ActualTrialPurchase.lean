import CriticalEmbedding.Feedback.ResponseReserve
import CriticalEmbedding.Feedback.ActualDensityTests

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

section RegisteredJointTest
open Set

variable {I : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two independent real coordinates per physical sheet. The first
scales the frozen sheet in the signed history, the second is the
actual gain on the installed sheet. -/
def registeredTrialBase (r : I × Bool → ℝ) (j : I) : ℝ :=
  1/4 + (7/4)*r (j,false)

def registeredTrialLive (r : I × Bool → ℝ) (j : I) : ℝ :=
  2*r (j,true)

theorem registered_trial_range (r : I × Bool → ℝ) (good : r ∈ Set.Icc 0 1) (i : I) :
    (1/4:ℝ) ≤ registeredTrialBase r i ∧ registeredTrialBase r i ≤ 2 ∧
      0 ≤ registeredTrialLive r i ∧ registeredTrialLive r i ≤ 2 := by
  have hf : 0 ≤ r (i,false) := good.1 _
  have ht : 0 ≤ r (i,true) := good.1 _
  have uf : r (i,false) ≤ 1 := good.2 _
  have ut : r (i,true) ≤ 1 := good.2 _
  unfold registeredTrialBase registeredTrialLive
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

def registeredTrialRead (A B : I → V) (r : I × Bool → ℝ) : V :=
  ∑ j, ((registeredTrialBase r j - registeredTrialLive r j) • A j +
    registeredTrialLive r j • B j)

theorem registered_trial_probe (A B : I → V) (c : V) (d fee : ℝ) (nn : 0 ≤ d) :
    let val := fun r => d * ‖registeredTrialRead A B r - c‖ - fee
    Continuous val ∧ ConvexOn ℝ (Set.Icc (0 : I × Bool → ℝ) 1) val := by
  intro val
  constructor
  · dsimp only [val,registeredTrialRead,registeredTrialBase,registeredTrialLive]
    fun_prop
  refine ⟨convex_Icc _ _,?_⟩
  intro r _ s _ a b ha hb hab
  let g := fun t => registeredTrialRead A B t - c
  have mix : g (a • r + b • s) = a • g r + b • g s := by
    dsimp only [g,registeredTrialRead,registeredTrialBase,registeredTrialLive,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul,
      Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    apply congrArg (· - c)
    apply Finset.sum_congr rfl
    intro i _
    rw [show b = 1-a by linarith only [hab]]
    module
  change d * ‖g (a • r + b • s)‖ - fee ≤
    a * (d * ‖g r‖ - fee) + b * (d * ‖g s‖ - fee)
  rw [mix]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (norm_add_le _ _) nn) le_rfl) ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact le_of_eq (by rw [show b = 1-a by linarith only [hab]]; ring)

#print axioms registered_trial_probe

theorem registered_trial_balance [DecidableEq I] (i : I) (P : I → ℝ)
    (R Z : I → I → ℝ) (r : I × Bool → ℝ) :
    let lift := fun (F : I → I → ℝ) j => F i j + if i = j then P i else 0
    registeredTrialRead (lift R) (lift Z) r =
      registeredTrialBase r i * P i + registeredTrialRead (R i) (Z i) r := by
  intro lift
  have eq : registeredTrialRead (lift R) (lift Z) r =
      registeredTrialRead (R i) (Z i) r + registeredTrialBase r i * P i := by
    let f := fun j => if i = j then registeredTrialBase r j * P i else 0
    have total : (∑ j, f j) = registeredTrialBase r i * P i := by simp [f]
    rw [← total]
    unfold registeredTrialRead
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [lift,f,h,smul_eq_mul] <;> ring
  exact eq.trans (add_comm _ _)

#print axioms registered_trial_balance

/-- Different derivative orders have different normed targets. In each
case evaluate the linear combination before testing its norm. -/
theorem registered_trial_jet (A B : I → X → V) (r : I × Bool → ℝ)
    (z : X) (k : ℕ) (sa : ∀ i, ContDiffAt ℝ k (A i) z)
    (sb : ∀ i, ContDiffAt ℝ k (B i) z) :
    iteratedFDeriv ℝ k (fun y => registeredTrialRead (fun j => A j y) (fun j => B j y) r) z =
      registeredTrialRead (fun j => iteratedFDeriv ℝ k (A j) z)
        (fun j => iteratedFDeriv ℝ k (B j) z) r := by
  let u := registeredTrialBase r
  let v := registeredTrialLive r
  let g := fun i => (u i - v i) • A i + v i • B i
  have reg (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      ContDiffAt ℝ k (g i) z :=
    ((sa i).const_smul (u i-v i)).add ((sb i).const_smul (v i))
  change iteratedFDeriv ℝ k (fun y => ∑ i, g i y) z = _
  rw [iteratedFDeriv_fun_sum_apply reg]
  unfold registeredTrialRead
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [g]
  rw [iteratedFDeriv_add_apply ((sa i).const_smul (u i-v i)) ((sb i).const_smul (v i)),
    iteratedFDeriv_const_smul_apply' (sa i),iteratedFDeriv_const_smul_apply' (sb i)]

#print axioms registered_trial_jet

variable {K : Type*}

abbrev RegisteredTrialProbe (I : Type*) (O : K → Set X) (N : ℕ) :=
  I ⊕ (Σ i, Fin (N+1) × ↥(O i))

def registeredTrialExcess (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) :
    RegisteredTrialProbe I O N → (I × Bool → ℝ) → ℝ
  | .inl i, r => |registeredTrialBase r i * P i + registeredTrialRead (R i) (Z i) r - P i|
  | .inr ⟨i,k,z⟩, r => (w:ℝ)^k.val *
      ‖registeredTrialRead (fun j => iteratedFDeriv ℝ k.val (A i j) z.val)
        (fun j => iteratedFDeriv ℝ k.val (B i j) z.val) r‖ - total

def RegisteredTrialBarrier {D : Type*} (g : D → (I × Bool → ℝ) → ℝ) : Prop :=
  ∃ (T : Finset D) (ε : ℝ), T.card ≤ Fintype.card (I × Bool) + 1 ∧ 0 < ε ∧
    (∀ r ∈ Set.Icc (0 : I × Bool → ℝ) 1, ∃ p ∈ T, ε < g p r) ∧
    ∃ w : ↥T → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ r ∈ Set.Icc (0 : I × Bool → ℝ) 1, ε < ∑ i, w i * g i.val r

theorem registered_trial_alternative (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (nn : ∀ _ : K, 0 ≤ total)
    (regA : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (A i j) z)
    (regB : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (B i j) z) :
    (∃ r ∈ Set.Icc (0 : I × Bool → ℝ) 1,
      (∀ i, registeredTrialBase r i * P i = P i - registeredTrialRead (R i) (Z i) r) ∧
      ∀ i, WeightedJetBound N w (O i)
        (fun z => registeredTrialRead (fun j => A i j z) (fun j => B i j z) r) total) ∨
    RegisteredTrialBarrier (registeredTrialExcess P R Z O A B N w total) := by
  classical
  let g := registeredTrialExcess P R Z O A B N w total
  have regular (p) : Continuous (g p) ∧ ConvexOn ℝ (Set.Icc (0 : I × Bool → ℝ) 1) (g p) := by
    rcases p with i | ⟨i,k,z⟩
    · let lift := fun (F : I → I → ℝ) j => F i j + if i = j then P i else 0
      have eq : g (Sum.inl i) =
          fun r => (1:ℝ) * ‖registeredTrialRead (lift R) (lift Z) r - P i‖ - 0 := by
        funext r
        rw [show registeredTrialRead (lift R) (lift Z) r = _ from
          registered_trial_balance i P R Z r,one_mul,sub_zero,Real.norm_eq_abs] <;> rfl
      rw [eq]
      exact registered_trial_probe (lift R) (lift Z) (P i) 1 0 zero_le_one
    let AJ := fun j => iteratedFDeriv ℝ k.val (A i j) z.val
    let BJ := fun j => iteratedFDeriv ℝ k.val (B i j) z.val
    have eq : g (Sum.inr ⟨i,k,z⟩) =
        fun r => (w:ℝ)^k.val * ‖registeredTrialRead AJ BJ r - 0‖ - total := by
      funext r
      rw [sub_zero] <;> rfl
    rw [eq]
    exact registered_trial_probe AJ BJ 0 _ _ (pow_nonneg w.property.le _)
  rcases registered_box_dual g (fun p => (regular p).1) (fun p => (regular p).2)
    with ⟨r,good,pay⟩ | miss
  · refine Or.inl ⟨r,good,?_,?_⟩
    · intro i
      have h : |registeredTrialBase r i * P i + registeredTrialRead (R i) (Z i) r - P i| ≤ 0 :=
        pay (Sum.inl i)
      exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp
        (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))))
    intro i
    refine ⟨nn i,?_⟩
    intro k hk z hz
    rw [registered_trial_jet (A i) (B i) r z k
      (fun j => (regA i j z hz).of_le (by simp)) (fun j => (regB i j z hz).of_le (by simp))]
    exact sub_nonpos.mp (pay (.inr ⟨i,⟨k,Nat.lt_succ_of_le hk⟩,⟨z,hz⟩⟩))
  exact Or.inr miss

#print axioms registered_trial_alternative

end RegisteredJointTest

section RegisteredTrialResponse

open Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 58000000
set_option backward.isDefEq.respectTransparency false

/-- Hold the frozen column fixed and vary the density of the realized
column. The factor on the diagonal is the density itself. -/
private theorem ReachedGaussianPartition.registered_trial_column
    [DecidableEq L] {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (d : Pos)
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (t : ℝ) (nn : 0 ≤ t)
    (i : ↥E₀.labels) (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let A := fun s : ℝ => E₀.registeredNormalizedColumn R d Q F (G.reweight (fun _ => s))
    (A t).chartRead i z =
      (1-t) • (A 0).chartRead i z + t • (A 1).chartRead i z := by
  intro A
  rw [(A t).same i hz,(A 0).same i hz,(A 1).same i hz]
  simp only [A,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,
    E₀.registered_normalized_read R,Pi.smul_apply,Pi.sub_apply,
    Q.registered_gain G t nn,Q.registered_gain G 0 le_rfl,Q.registered_gain G 1 zero_le_one,
    map_smul,map_sub,zero_smul,one_smul,sub_zero]
  module

/-- The same two endpoint columns give the actual normalized chart read
and the entire signed response at every lattice site. Densities need
only be nonnegative and may exceed one. -/
theorem ReachedGaussianPartition.registered_trial_response
    [DecidableEq L] (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (ρ : E₀.registeredSheetIndex R step → ℝ) (nonneg : ∀ j, 0 ≤ ρ j) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let P := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    let K := fun r j => seed frozen (P r) j
    let D := fun r i j => response frozen (P r) i j
    (∀ (j : I₀) (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (K ρ j).chartRead i z =
        (1-ρ j) • (K 0 j).chartRead i z + ρ j • (K 1 j).chartRead i z) ∧
    ∀ i j : I₀, D ρ i j = (1-ρ j)*D 0 i j + ρ j*D 1 i j := by
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K D
  have column (j : I₀) (i : ↥E₀.labels) (z : X) (hz : z ∈ (E₀.equation R i).domain) :
      (K ρ j).chartRead i z =
        (1-ρ j) • (K 0 j).chartRead i z + ρ j • (K 1 j).chartRead i z :=
    E₀.registered_trial_column R width (atoms j.1 j.2) (frozen j.1 j.2)
      (nextGrid j.1 j.2) (ρ j) (nonneg j) i z hz
  refine ⟨column,?_⟩
  intro i j
  have hc : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  let pair : Bool → ReachedGaussianTarget R E₀ := fun b => if b then K 0 j else K 1 j
  let coeff : Bool → ℝ := fun b => if b then 1-ρ j else ρ j
  have init (l : ↥E₀.labels) (y : X) (hy : y ∈ (E₀.equation R l).domain) :
      (K ρ j).chartRead l y = ∑ b, coeff b • (pair b).chartRead l y := by
    rw [Fintype.sum_bool]
    first
    | exact column j l y hy
    | exact (column j l y hy).trans (add_comm _ _)
  have per (m : ℕ) : density frozen (P ρ) j m i =
      (1-ρ j)*density frozen (P 0) j m i + ρ j*density frozen (P 1) j m i := by
    have row :
        ((K ρ j).registeredSignedStage R E₀ order m).chartRead i.1 (c i) =
          (1-ρ j) • ((K 0 j).registeredSignedStage R E₀ order m).chartRead i.1 (c i) +
          ρ j • ((K 1 j).registeredSignedStage R E₀ order m).chartRead i.1 (c i) := by
      have lin := E₀.registered_history_linear R pair coeff order (K ρ j) init m i.1 (c i) hc
      rw [Fintype.sum_bool] at lin
      first
      | exact lin
      | exact lin.trans (add_comm _ _)
    dsimp only [K] at row
    simp [density,Hⱼ,ReachedGaussianTarget.densityRead,
      SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,row,map_add,map_smul,smul_eq_mul]
  simp only [D,response,registeredSignedResponse,per,mul_neg,Finset.mul_sum]
  rw [← neg_add,← Finset.sum_add_distrib]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms ReachedGaussianPartition.registered_trial_response

end RegisteredTrialResponse
section RegisteredTrialRecovery

open Set
set_option maxHeartbeats 62000000
set_option synthInstance.maxHeartbeats 420000

variable {I : Type*} [Fintype I]

theorem registered_trial_recover {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u ρ x : I → ℝ) (identity : ∀ i, ρ i * u i = x i)
    (A B C : I → V) (mix : ∀ i, C i = (1-ρ i) • A i + ρ i • B i) :
    (∑ i, u i • C i) = ∑ i, ((u i - x i) • A i + x i • B i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mix,smul_add,smul_smul,smul_smul,mul_sub,mul_one,mul_comm (u i) (ρ i),identity]

#print axioms registered_trial_recover

theorem registered_trial_weighted {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {w : Pos} {O : Set X} {C : ℝ} {F G : X → V} (op : IsOpen O)
    (same : Set.EqOn F G O) (paid : WeightedJetBound N w O G C) :
    WeightedJetBound N w O F C := by
  refine ⟨paid.1,?_⟩
  intro k hk z hz
  have eq := same.iteratedFDerivWithin (𝕜:=ℝ) k hz
  rw [iteratedFDerivWithin_of_isOpen k op hz,iteratedFDerivWithin_of_isOpen k op hz] at eq
  rw [eq]
  exact paid.2 k hk z hz

#print axioms registered_trial_weighted


/-- The two measurements are made at gains zero and one. No bound
on an individual column, absolute row sum, or gain perturbation enters
the following joint selection. -/
abbrev ReachedGaussianPartition.RegisteredTrialOutcome
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (N : ℕ) (total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) : Prop :=
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let P := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    let K := fun r j => seed frozen (P r) j
    let D := fun r i j => response frozen (P r) i j

    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun b i j => (K b j).chartRead i
    let installed := site.withMaterialPhases phase wave
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (P gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (site.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∃ u ρ g : I₀ → ℝ, (∀ j, 1/4 ≤ u j ∧ u j ≤ 2) ∧ (∀ j, 0 ≤ ρ j) ∧
      (∀ j, 0 ≤ g j ∧ g j ≤ 2) ∧ (∀ j, ρ j * u j = g j) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * D ρ i j) ∧
      (∀ i, WeightedJetBound last v (O i)
        ((E₀.registeredAggregateTarget R (K ρ) u).chartRead i) total) ∧
      let W := selected g
      data W ∧
      ∀ (φ : JointLetter → M → ℝ) (ω : JointLetter → ℝ),
        Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω stage grade rates
          (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
        ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω
          stage grade rates cost W V Z (0:Fin 2).castSucc)) ∨
    RegisteredTrialBarrier (registeredTrialExcess B (D 0) (D 1) O (A 0) (A 1) last v total)

set_option maxHeartbeats 110000000 in
theorem ReachedGaussianPartition.registered_trial_purchase
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (N : ℕ) (total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let P := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    let K := fun r j => seed frozen (P r) j
    let D := fun r i j => response frozen (P r) i j

    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun b i j => (K b j).chartRead i
    let installed := site.withMaterialPhases phase wave
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (P gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (site.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∀ i, 0 < B i) →
    (∀ _ : ↥E₀.labels, 0 ≤ total) →
    E₀.RegisteredRenewedFirst (codim:=codim) R dual basis order step atoms p q N C par total grade rates cost →
    (∀ g : I₀ → ℝ, (∀ i, g i ≤ 2) → data (selected g)) →
    E₀.RegisteredTrialOutcome (codim:=codim) R dual basis order step atoms p q C par nextGrid
      N total grade rates cost phase wave := by
  classical
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K D
    B v last O A installed selected data floor nn renew lattice
  have regular (b : I₀ → ℝ) (i : ↥E₀.labels) (j : I₀) (z : X) (_ : z ∈ O i) :
      ContDiffAt ℝ ∞ (A b i j) z :=
    ((K b j).smooth i).contDiffAt
  rcases registered_trial_alternative B (D 0) (D 1) O (A 0) (A 1) last v total nn
    (regular 0) (regular 1) with ⟨r,good,solve,paid⟩ | obstruction
  case inr => exact Or.inr obstruction

  let u := registeredTrialBase r
  let g := registeredTrialLive r
  let ρ := fun j => g j / u j
  have price (j : I₀) := registered_trial_range r good j
  have up (j : I₀) : 0 < u j := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (price j).1
  have gn (j : I₀) : 0 ≤ g j := (price j).2.2.1
  have rn (j : I₀) : 0 ≤ ρ j := div_nonneg (gn j) (up j).le
  have linked (j : I₀) : ρ j * u j = g j := div_mul_cancel₀ _ (up j).ne'
  obtain ⟨column,rows⟩ :=
    E₀.registered_trial_response R order step atoms p q C par nextGrid ρ rn
  have bal (i : I₀) : u i * B i = B i - ∑ j, u j * D ρ i j := by
    refine (solve i).trans (congrArg (B i - ·) ?_)
    exact (registered_trial_recover u ρ g linked (D 0 i) (D 1 i) (D ρ i) (rows i)).symm
  let T := E₀.registeredAggregateTarget R (K ρ) u
  have booked (i : ↥E₀.labels) : WeightedJetBound last v (O i) (T.chartRead i) total := by
    refine registered_trial_weighted (E₀.equation R i).openDomain ?_ (paid i)
    intro z hz
    exact registered_trial_recover u ρ g linked (fun j => A 0 i j z)
      (fun j => A 1 i j z) (fun j => A ρ i j z) (fun j => column j i z hz)
  obtain ⟨fields,support,germs,identity⟩ :=
    E₀.registered_aggregate_correction R order step atoms (P ρ) p q C par band u floor up bal
  have reweight :
      (fun i l => ((P ρ) i l).reweight (fun _ => u ⟨i,l⟩)) = P g := by
    funext i l
    exact (registered_primary_two_factors (nextGrid i l) (ρ ⟨i,l⟩) (u ⟨i,l⟩) (rn ⟨i,l⟩)).trans
      (congrArg (fun s => (nextGrid i l).reweight (fun _ => s)) (linked ⟨i,l⟩))
  have first := renew T booked fields support germs
    (fun i l => ((P ρ) i l).reweight (fun _ => u ⟨i,l⟩)) (fun o => (identity o).1)
  rw [reweight] at first
  refine Or.inl ⟨u,ρ,g,fun j => ⟨(price j).1,(price j).2.1⟩,rn,fun j => (price j).2.2,
    linked,bal,booked,lattice g (fun j => (price j).2.2.2),first⟩

#print axioms ReachedGaussianPartition.registered_trial_purchase

set_option maxHeartbeats 110000000 in
/-- Close the gain selection directly on the actual target and its first mean.
The signed powers are tested on the sampled columns before an operator
norm is taken. Every later phase reads the same reweighted family. -/
theorem ReachedGaussianPartition.registered_trial_of_signed_block
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (N : ℕ) (total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let P := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    let K := fun r j => seed frozen (P r) j
    let «D» := fun r i j => response frozen (P r) i j

    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun b i j => (K b j).chartRead i
    let installed := site.withMaterialPhases phase wave
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (P gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (site.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∀ i, 0 < B i) →
    (∀ _ : ↥E₀.labels, 0 ≤ total) →
    E₀.RegisteredRenewedFirst (codim:=codim) R dual basis order step atoms p q N C par total grade rates cost →
    (∀ g : I₀ → ℝ, (∀ i, g i ≤ 2) → data (selected g)) →
    ∀ ρ : I₀ → ℝ, (∀ i, ρ i ∈ Icc (0:ℝ) 1) →
    ∀ depth : ℕ,
      let drift := -CriticalEmbedding.Feedback.signedResponse B («D» ρ)
      let update := fun u => (1 : I₀ → ℝ) + drift u
      let head := update^[depth] 0
      let block := drift^depth
      ‖head-1‖ + 2*‖block‖ ≤ 1/2 →
      (∀ i k, k ≤ last → ∀ z ∈ O i,
        let test := CriticalEmbedding.Feedback.signedColumnJet (A ρ i) v k z
        ‖test head‖ + 2 * ‖test.comp block‖ ≤ total) →
      ∃ u g : I₀ → ℝ,
        (∀ j, 1/2 ≤ u j ∧ u j ≤ 3/2) ∧
        (∀ j, 0 ≤ g j ∧ g j ≤ 2) ∧
        (∀ j, ρ j * u j = g j) ∧
        (∀ i, u i * B i = B i - ∑ j, u j * «D» ρ i j) ∧
        (∀ i, WeightedJetBound last v (O i)
          ((E₀.registeredAggregateTarget R (K ρ) u).chartRead i) total) ∧
        let W := selected g
        data W ∧
        ∀ (φ : JointLetter → M → ℝ) (ω : JointLetter → ℝ),
          Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω stage grade rates
            (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
          ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω
            stage grade rates cost W V Z (0:Fin 2).castSucc) := by
  classical
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K «D»
    B v last O A installed selected data floor nn renew lattice ρ stageGain depth drift update head block size tests
  have regular (i : ↥E₀.labels) (j : I₀) (z : X) (_ : z ∈ O i) :
      ContDiffAt ℝ ∞ (A ρ i j) z := ((K ρ j).smooth i).contDiffAt
  obtain ⟨u,price,bal,booked⟩ :=
    CriticalEmbedding.Feedback.finite_signed_jet_balance B («D» ρ) floor (A ρ) O regular
      v last depth total nn size tests
  let g := fun i => ρ i * u i
  let T := E₀.registeredAggregateTarget R (K ρ) u
  have up (i : I₀) : 0 < u i := lt_of_lt_of_le (by norm_num) (price i).1
  have rn (i : I₀) := (stageGain i).1
  have linked (i : I₀) : ρ i * u i = g i := rfl
  have liveBound (i : I₀) : 0 ≤ g i ∧ g i ≤ 2 :=
    ⟨mul_nonneg (rn i) (up i).le, (mul_le_of_le_one_left (up i).le (stageGain i).2).trans
      ((price i).2.trans (by norm_num))⟩
  obtain ⟨fields,support,germs,identity⟩ :=
    E₀.registered_aggregate_correction R order step atoms (P ρ) p q C par band u floor up bal
  have reweight :
      (fun i l => ((P ρ) i l).reweight (fun _ => u ⟨i,l⟩)) = P g := by
    funext i l
    exact (registered_primary_two_factors (nextGrid i l) (ρ ⟨i,l⟩) (u ⟨i,l⟩) (rn ⟨i,l⟩)).trans
      (congrArg (fun s => (nextGrid i l).reweight (fun _ => s)) (linked ⟨i,l⟩))
  have first := renew T booked fields support germs
    (fun i l => ((P ρ) i l).reweight (fun _ => u ⟨i,l⟩)) (fun o => (identity o).1)
  rw [reweight] at first
  exact ⟨u,g,price,liveBound,linked,bal,booked,lattice g (fun i => (liveBound i).2),first⟩

#print axioms ReachedGaussianPartition.registered_trial_of_signed_block

set_option maxHeartbeats 110000000 in
/-- Retained finite iterates suffice for the same sampled trial. No norm
of the unknown output gain is presupposed. -/
theorem ReachedGaussianPartition.registered_trial_of_finite_prices
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (N : ℕ) (total : ℝ) (grade : ℕ)
    (rates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ) :
    let x := blockExponent stage+2*par.β
    let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let seed := fun (U V : Family) => fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (U j.1 j.2) (V j.1 j.2)
    let Hⱼ := fun U V j => (seed U V j).registeredSignedStage R E₀ order
    let density := fun U V j m (i : I₀) => (Hⱼ U V j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun U V i j => a * registeredSignedResponse q d (density U V) i j
    let P := fun r : I₀ → ℝ => fun i l => (nextGrid i l).reweight (fun _ => r ⟨i,l⟩)
    let K := fun r j => seed frozen (P r) j
    let «D» := fun r i j => response frozen (P r) i j

    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun b i j => (K b j).chartRead i
    let installed := site.withMaterialPhases phase wave
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (P gain) (fun _ => a),sampledPrimaryLabel⟩ : JointWeight)
    let data := fun W : JointWeight =>
      (∃ P : PrimaryFeedbackComponents installed grade 1 1, P.selected = W ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable installed P.selected o).phase) ∧
      ∀ j : Fin 3,
        let k := quarticFeedbackSourceOrder grade (nativeGridFeedbackDepth n stage) j
        ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
        let edge : Pos := ⟨Real.sqrt (site.amplitude^y),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow W o k edge cost.primary (par.β+par.η) 0 z
    (∀ i, 0 < B i) →
    (∀ _ : ↥E₀.labels, 0 ≤ total) →
    E₀.RegisteredRenewedFirst (codim:=codim) R dual basis order step atoms p q N C par total grade rates cost →
    (∀ g : I₀ → ℝ, (∀ i, g i ≤ 2) → data (selected g)) →
    ∀ ρ : I₀ → ℝ, (∀ i, ρ i ∈ Icc (0:ℝ) 1) →
    ∀ depth : ℕ, 0 < depth → ∀ η : ℝ, 0 ≤ η → η ≤ 1/4 →
      (∀ i, ∑ j, |«D» ρ i j| ≤ η*B i) →
      let drift := -CriticalEmbedding.Feedback.signedResponse B («D» ρ)
      ∀ (bill : ℕ → ℝ) (tail : ℝ), (∑ j ∈ Finset.range depth, bill j) + tail ≤ total →
      (∀ j < depth, ∀ i, WeightedJetBound last v (O i)
        (fun z => ∑ l, (drift^j) (1 : I₀ → ℝ) l • A ρ i l z) (bill j)) →
      (∀ i k, k ≤ last → ∀ z ∈ O i,
        2*((∑ l, (v:ℝ)^k * ‖iteratedFDeriv ℝ k (A ρ i l) z‖) * η^depth) ≤ tail) →
      ∃ u g : I₀ → ℝ,
        (∀ j, 1/2 ≤ u j ∧ u j ≤ 3/2) ∧
        (∀ j, 0 ≤ g j ∧ g j ≤ 2) ∧
        (∀ j, ρ j * u j = g j) ∧
        (∀ i, u i * B i = B i - ∑ j, u j * «D» ρ i j) ∧
        (∀ i, WeightedJetBound last v (O i)
          ((E₀.registeredAggregateTarget R (K ρ) u).chartRead i) total) ∧
        let W := selected g
        data W ∧
        ∀ (φ : JointLetter → M → ℝ) (ω : JointLetter → ℝ),
          Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω stage grade rates
            (registeredFirstMeanShare cost 2) W W W (0:Fin 2).castSucc) ∧
          ∀ V Z : JointWeight, Nonempty (MaterialGridMeanData (q:=codim) tensor dual basis site φ ω
            stage grade rates cost W V Z (0:Fin 2).castSucc) := by
  classical
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K «D»
    B v last O A installed selected data floor nn renew lattice ρ stageGain depth positive η
    nonneg small rows drift bill tail budget head final
  have regular (i : ↥E₀.labels) (j : I₀) (z : X) (_ : z ∈ O i) :
      ContDiffAt ℝ ∞ (A ρ i j) z := ((K ρ j).smooth i).contDiffAt
  have legal := CriticalEmbedding.Feedback.signed_response_norm B («D» ρ) floor nonneg rows
  apply E₀.registered_trial_of_signed_block R dual basis order step atoms p q C par nextGrid
    N total grade rates cost phase wave floor nn renew lattice ρ stageGain depth
    (CriticalEmbedding.Feedback.signed_head_guard _ (legal.trans small) depth positive)
  intro i k hk z hz
  apply le_trans _ budget
  apply CriticalEmbedding.Feedback.signed_block_price _ depth _ bill legal
  · intro j hj
    rw [CriticalEmbedding.Feedback.signedColumnJet_norm (A ρ i) v k z
      (fun t => regular i t z hz)]
    exact (head j hj i).2 k hk z hz
  · apply le_trans _ (final i k hk z hz)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (CriticalEmbedding.Feedback.signedColumnJet_price (A ρ i) v k z)
      (pow_nonneg nonneg depth)) (by norm_num)

#print axioms ReachedGaussianPartition.registered_trial_of_finite_prices

end RegisteredTrialRecovery

end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
