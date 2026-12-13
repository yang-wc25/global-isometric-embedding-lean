import CriticalEmbedding.Feedback.ActualPointPurchase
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

section RegisteredAngularChoice
variable {I D : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

/-- The sheet coordinate controls the historical balance. Each distinct
angular point on a sheet has its own independent live coordinate. -/
abbrev RegisteredAngularAxis (J : I → Type*) := I ⊕ (Σ i, J i)

def registeredAngularSlice (k : ℝ × (RegisteredAngularAxis J → ℝ))
    (a : (Σ i, J i) → ℝ) : ℝ × (I × Bool → ℝ) :=
  (k.1,fun p => if p.2 then ∑ t : J p.1, k.2 (.inr ⟨p.1,t⟩) * a ⟨p.1,t⟩ else k.2 (.inl p.1))

theorem registered_angular_slice_eval (k : ℝ × (RegisteredAngularAxis J → ℝ))
    (r : RegisteredAngularAxis J → ℝ) :
    registeredScalarEval (registeredAngularSlice k (fun p => r (.inr p)))
      (fun p => if p.2 then 1 else r (.inl p.1)) = registeredScalarEval k r := by
  unfold registeredScalarEval registeredAngularSlice
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Fintype.sum_bool,if_pos (rfl : true = true),Bool.false_eq_true,if_false,
    mul_one,Finset.sum_add_distrib] <;> ac_rfl

#print axioms registered_angular_slice_eval

theorem registered_angular_slice_mix
    (row : D → ℝ × (RegisteredAngularAxis J → ℝ))
    (a : (Σ i, J i) → ℝ) (T : Finset D) (α : ↥T → ℝ) :
    registeredScalarMix (fun p => registeredAngularSlice (row p) a) T α =
      registeredAngularSlice (registeredScalarMix row T α) a := by
  refine Prod.ext rfl ?_
  funext p
  rcases p with ⟨i,b⟩
  cases b
  · rfl
  change (∑ d, α d * ∑ t : J i, (row d.val).2 (.inr ⟨i,t⟩) * a ⟨i,t⟩) =
    ∑ t : J i, (∑ d, α d * (row d.val).2 (.inr ⟨i,t⟩)) * a ⟨i,t⟩
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

#print axioms registered_angular_slice_mix

/-- Even when each angular choice comes with its own separating family,
one finite family separates all of them. The complementary alternative
has an actual feasible angular choice and actual sheet coordinates. -/
theorem registered_angular_common
    (row : D → ℝ × (RegisteredAngularAxis J → ℝ)) :
    (∃ a ∈ Set.Icc (0 : (Σ i, J i) → ℝ) 1,
        ¬ RegisteredPositiveRows (fun p => registeredAngularSlice (row p) a)) ∨
      RegisteredPositiveRows row := by
  classical
  rcases registered_box_dual (fun p => registeredScalarEval (row p))
      (fun p => (registered_scalar_regular (row p)).1)
      (fun p => (registered_scalar_regular (row p)).2)
    with ⟨r,hr,paid⟩ | ⟨T,ε,card,pe,_,α,nn,unit,lower⟩
  · let a : (Σ i, J i) → ℝ := fun p => r (.inr p)
    let lift : I × Bool → ℝ := fun p => if p.2 then 1 else r (.inl p.1)
    have box : lift ∈ Set.Icc (0 : I × Bool → ℝ) 1 := by
      constructor
      · intro p
        change 0 ≤ if p.2 then (1:ℝ) else r (.inl p.1)
        split
        · exact zero_le_one
        exact hr.1 _
      · intro p
        change (if p.2 then (1:ℝ) else r (.inl p.1)) ≤ 1
        split
        · exact le_rfl
        exact hr.2 _
    refine Or.inl ⟨a,⟨fun p => hr.1 (.inr p),fun p => hr.2 (.inr p)⟩,?_⟩
    rintro ⟨T,α,_,nn,_,pos⟩
    let part := fun p => registeredAngularSlice (row p) a
    have high := pos.trans_le ((registered_scalar_minimum (registeredScalarMix part T α)).2.2 lift box)
    rw [registered_scalar_mix] at high
    refine (not_le.mpr high) (Finset.sum_nonpos ?_)
    intro t _
    apply mul_nonpos_of_nonneg_of_nonpos (nn t)
    exact (registered_angular_slice_eval (row t.val) r).trans_le (paid t.val)
  refine Or.inr ⟨T,α,card,nn,unit,?_⟩
  obtain ⟨corner,eq,_⟩ := registered_scalar_minimum (registeredScalarMix row T α)
  rw [← eq,registered_scalar_mix]
  exact pe.trans (lower _ corner)

#print axioms registered_angular_common

def registeredAngularCut (k : ℝ × (RegisteredAngularAxis J → ℝ)) (p : Σ i, J i) : ℝ :=
  if k.2 (.inr p) < 0 then 1 else 0

theorem registered_angular_cut (k : ℝ × (RegisteredAngularAxis J → ℝ)) :
    registeredAngularCut k ∈ Set.Icc (0 : (Σ i, J i) → ℝ) 1 ∧
    (∀ i, (registeredAngularSlice k (registeredAngularCut k)).2 (i,true) =
      ∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩))) ∧
    registeredScalarMinimum (registeredAngularSlice k (registeredAngularCut k)) =
      registeredScalarMinimum k := by
  have value (i : I) : (registeredAngularSlice k (registeredAngularCut k)).2 (i,true) =
      ∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩)) := by
    change (∑ t : J i, k.2 (.inr ⟨i,t⟩) * registeredAngularCut k ⟨i,t⟩) = _
    apply Finset.sum_congr rfl
    intro t _
    unfold registeredAngularCut
    split
    next h => rw [mul_one,min_eq_right h.le]
    next h => rw [mul_zero,min_eq_left (le_of_not_gt h)]
  refine ⟨⟨?_,?_⟩,value,?_⟩
  · intro t
    change 0 ≤ registeredAngularCut k t
    unfold registeredAngularCut
    split <;> norm_num
  · intro t
    change registeredAngularCut k t ≤ 1
    unfold registeredAngularCut
    split <;> norm_num
  unfold registeredScalarMinimum
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  have each (i : I) :
      min 0 ((registeredAngularSlice k (registeredAngularCut k)).2 (i,true)) =
        ∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩)) := by
    have nonpos : (∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩))) ≤ 0 :=
      Finset.sum_nonpos fun _ _ => min_le_left _ _
    rw [value i,min_eq_right nonpos]
  simp only [Fintype.sum_bool,each,Finset.sum_add_distrib]
  first
  | rfl
  | change k.1 + ((∑ i : I, ∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩))) +
        ∑ i : I, min 0 (k.2 (.inl i))) = _
    rw [add_comm (∑ i : I, ∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩)))]

#print axioms registered_angular_cut

/-- The signed certificate compares the old paid column to the sum of
all favourable angular choices. One and the same direction and one
simplex serve for all sheets and all angular choices. -/
def RegisteredAngularLoss (u : I → ℝ) (fee : D → ℝ)
    (old : D → ℝ × (I × Bool → ℝ)) (row : D → ℝ × (RegisteredAngularAxis J → ℝ)) : Prop :=
  ∃ (T : Finset D) (α : ↥T → ℝ), T.card ≤ Fintype.card (RegisteredAngularAxis J) + 1 ∧
    (∀ p, 0 ≤ α p) ∧ (∑ p, α p) = 1 ∧
    let h := registeredScalarMix old T α
    let k := registeredScalarMix row T α
    0 < registeredScalarMinimum k ∧
    RegisteredTrialLoss u (∑ p, α p * fee p.val) h
      (registeredAngularSlice k (registeredAngularCut k)) ∧
    ∃ i, h.2 (i,true) < 0 ∧
      (2/3) * h.2 (i,true) < ∑ t : J i, min 0 (k.2 (.inr ⟨i,t⟩))

theorem registered_angular_loss (u : I → ℝ) (fee : D → ℝ)
    (old : D → ℝ × (I × Bool → ℝ)) (row : D → ℝ × (RegisteredAngularAxis J → ℝ))
    (room : ∀ i, 2/3 ≤ u i ∧ u i ≤ 4/3)
    (nn : ∀ t, 0 ≤ fee t)
    (reserve : ∀ (T : Finset D) (α : ↥T → ℝ), (∀ p, 0 ≤ α p) → (∑ p, α p) = 1 →
      registeredScalarEval (registeredScalarMix old T α) (registeredTrialOld u) ≤
        -(∑ p, α p * fee p.val))
    (base : ∀ p, (old p).1 = (row p).1)
    (slope : ∀ p i, (old p).2 (i,false) = (row p).2 (.inl i))
    (pos : RegisteredPositiveRows row) :
    RegisteredAngularLoss u fee old row := by
  obtain ⟨T,α,size,na,one,bad⟩ := pos
  refine ⟨T,α,size,na,one,?_⟩
  intro h k
  have cut := registered_angular_cut k
  have deficit : RegisteredTrialLoss u (∑ p, α p * fee p.val) h
      (registeredAngularSlice k (registeredAngularCut k)) := by
    refine registered_trial_loss u room _ (Finset.sum_nonneg fun p _ =>
      mul_nonneg (na p) (nn p.val)) _ _ ?_ ?_ (reserve T α na one) ?_
    · change (∑ p, α p * (old p.val).1) = ∑ p, α p * (row p.val).1
      exact Finset.sum_congr rfl fun p _ => congrArg (α p * ·) (base p.val)
    · intro i
      change (∑ p, α p * (old p.val).2 (i,false)) =
        ∑ p, α p * (row p.val).2 (.inl i)
      exact Finset.sum_congr rfl fun p _ => congrArg (α p * ·) (slope p.val i)
    rw [cut.2.2]
    exact bad
  obtain ⟨i,neg,miss⟩ := deficit.2.2
  exact ⟨bad,deficit,i,neg,miss.trans_eq (cut.2.1 i)⟩

#print axioms registered_angular_loss
end RegisteredAngularChoice

section RegisteredAngularSplit

open Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 62000000
set_option backward.isDefEq.respectTransparency false

variable {Θ : Type*} [DecidableEq Θ]

/-- All occurrences of one sampled angle receive the same unit gain. -/
def registeredAngularUnit (θ : Θ) : Θ → ℝ := fun t => if t = θ then 1 else 0

theorem registered_angular_unit_nonneg (θ t : Θ) : 0 ≤ registeredAngularUnit θ t := by
  unfold registeredAngularUnit
  split <;> norm_num

variable [MeasurableSpace Θ] {ν : Measure Θ}

/-- A gain only needs to be measured once at each distinct sample.
All original masses are retained even when several indices coincide.
A negative input to the physical square root gives zero amplitude. -/
theorem OriginalAngularAtoms.registered_angular_diagonal_all
    (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M) (g : Θ → ℝ)
    (e : OpenPartialHomeomorph M X) (z : X) :
    Q.diagonal (G.reweight g) e z =
      ∑ θ ∈ Finset.univ.image Q.point, max 0 (g θ) •
        Q.diagonal (G.reweight (registeredAngularUnit θ)) e z := by
  have chart (θ : Θ) : (G.reweight g).chartMean e θ z =
      max 0 (g θ) • G.chartMean e θ z := by
    have root : Real.sqrt (g θ) = Real.sqrt (max 0 (g θ)) := by
      rcases le_total 0 (g θ) with pos | neg
      · rw [max_eq_right pos]
      rw [max_eq_left neg,Real.sqrt_eq_zero_of_nonpos neg,Real.sqrt_zero]
    rw [← G.chartMean_reweight (fun t => max 0 (g t)) (fun _ => le_max_left _ _) e θ z]
    simp only [GlobalSamplingPrimary.chartMean,GlobalSamplingPrimary.reweight,root]
  have unit (θ t : Θ) : (G.reweight (registeredAngularUnit θ)).chartMean e t z =
      registeredAngularUnit θ t • G.chartMean e t z :=
    G.chartMean_reweight _ (registered_angular_unit_nonneg θ) e t z
  simp only [Q.diagonal_eq_read,OriginalAngularAtoms.read,chart,unit,Finset.smul_sum]
  rw [Finset.sum_comm (s:=Finset.univ.image Q.point)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (Q.point i)]
  · rw [show registeredAngularUnit (Q.point i) (Q.point i) = 1 by simp [registeredAngularUnit],
      one_smul]
    exact smul_comm _ _ _
  · intro θ _ hθ
    simp only [registeredAngularUnit,if_neg (Ne.symm hθ),zero_smul,smul_zero]
  · intro off
    exact (off (Finset.mem_image_of_mem Q.point (Finset.mem_univ i))).elim

#print axioms OriginalAngularAtoms.registered_angular_diagonal_all

variable [DecidableEq L]

/-- The difference from the zero-gain column has no frozen term. -/
private theorem ReachedGaussianPartition.registered_angular_relative
    (d : Pos) (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (i : ↥E₀.labels) (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let D := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q (G.reweight 0) (G.reweight r)
    (D g).chartRead i z =
      ∑ θ ∈ Finset.univ.image Q.point, max 0 (g θ) •
        (D (registeredAngularUnit θ)).chartRead i z := by
  intro D
  let e := site.chart (owner i.val)
  let read := integerFeedbackStressRead (E₀.equation R i).stress
  have eq (r : Θ → ℝ) : (D r).chartRead i z =
      -(((d:ℝ)^2)⁻¹ • read (Q.diagonal (G.reweight r) e z)) := by
    have zero : Q.diagonal (G.reweight 0) e z = 0 := by
      change Q.diagonal (G.reweight (fun _ => 0)) e z = 0
      rw [Q.registered_gain G 0 le_rfl,zero_smul]
    rw [(D r).same i hz,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,
      Function.comp_apply]
    dsimp only [D]
    rw [E₀.registered_normalized_read R,Pi.smul_apply,Pi.sub_apply]
    change read (((d:ℝ)^2)⁻¹ • (Q.diagonal (G.reweight 0) e z -
        Q.diagonal (G.reweight r) e z)) = _
    rw [zero,zero_sub,map_smul,map_neg,smul_neg]
  rw [eq,Q.registered_angular_diagonal_all G g e z,map_sum,Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro θ _
  rw [eq,map_smul,smul_neg,smul_comm (((d:ℝ)^2)⁻¹)]

theorem ReachedGaussianPartition.registered_angular_column_all
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (i : ↥E₀.labels) (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let K := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q F (G.reweight r)
    (K g).chartRead i z = (K 0).chartRead i z +
      ∑ θ ∈ Finset.univ.image Q.point, max 0 (g θ) •
        ((K (registeredAngularUnit θ)).chartRead i z - (K 0).chartRead i z) := by
  intro K
  have rel (r : Θ → ℝ) : (K r).chartRead i z - (K 0).chartRead i z =
      (E₀.registeredNormalizedColumn R d Q (G.reweight 0) (G.reweight r)).chartRead i z :=
    E₀.registered_column_change R d Q F (G.reweight 0) (G.reweight r) i z hz
  rw [add_comm,← sub_eq_iff_eq_add]
  simp only [rel]
  exact E₀.registered_angular_relative R d Q G g i z hz

theorem ReachedGaussianPartition.registered_angular_column
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (nn : ∀ θ ∈ Finset.univ.image Q.point, 0 ≤ g θ)
    (i : ↥E₀.labels) (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let K := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q F (G.reweight r)
    (K g).chartRead i z = (K 0).chartRead i z +
      ∑ θ ∈ Finset.univ.image Q.point, g θ •
        ((K (registeredAngularUnit θ)).chartRead i z - (K 0).chartRead i z) := by
  intro K
  refine (E₀.registered_angular_column_all R d Q F G g i z hz).trans ?_
  apply congrArg ((K 0).chartRead i z + ·)
  apply Finset.sum_congr rfl
  intro θ hθ
  rw [max_eq_right (nn θ hθ)]

#print axioms ReachedGaussianPartition.registered_angular_column

/-- The same finite angular coefficients run through all signed stages.
No equality of the arbitrary chart extensions is used. -/
theorem ReachedGaussianPartition.registered_angular_density_all
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (order m : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let K := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q F (G.reweight r)
    let value := fun r => ((K r).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z
    value g = value 0 +
      ∑ θ ∈ Finset.univ.image Q.point, max 0 (g θ) * (value (registeredAngularUnit θ) - value 0) := by
  intro K value
  let S₀ := Finset.univ.image Q.point
  let D := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q (G.reweight 0) (G.reweight r)
  let T := fun θ : ↥S₀ => D (registeredAngularUnit θ.val)
  let b := fun θ : ↥S₀ => max 0 (g θ.val)
  have init (l : ↥E₀.labels) (y : X) (hy : y ∈ (E₀.equation R l).domain) :
      (D g).chartRead l y = ∑ θ, b θ • (T θ).chartRead l y := by
    dsimp only [b,T]
    rw [Finset.sum_coe_sort S₀ (fun θ => max 0 (g θ) •
      (D (registeredAngularUnit θ)).chartRead l y)]
    exact E₀.registered_angular_relative R d Q G g l y hy
  have row := E₀.registered_history_linear R T b order (D g) init m i z hz
  have rel (r : Θ → ℝ) : value r - value 0 =
      ((D r).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z :=
    E₀.registered_density_change R d Q F (G.reweight 0) (G.reweight r) order m i a z hz
  rw [add_comm,← sub_eq_iff_eq_add]
  simp only [rel]
  have per :
      ((D g).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z =
        ∑ θ, b θ * ((T θ).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z := by
    simp [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
      row,map_sum,map_smul,smul_eq_mul]
  dsimp only [b,T] at per
  rw [Finset.sum_coe_sort S₀ (fun θ => max 0 (g θ) *
    ((D (registeredAngularUnit θ)).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z)]
    at per
  exact per

theorem ReachedGaussianPartition.registered_angular_density
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (nn : ∀ θ ∈ Finset.univ.image Q.point, 0 ≤ g θ)
    (order m : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let K := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q F (G.reweight r)
    let value := fun r => ((K r).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z
    value g = value 0 +
      ∑ θ ∈ Finset.univ.image Q.point, g θ * (value (registeredAngularUnit θ) - value 0) := by
  intro K value
  refine (E₀.registered_angular_density_all R d Q F G g order m i a z hz).trans ?_
  apply congrArg (value 0 + ·)
  apply Finset.sum_congr rfl
  intro θ hθ
  rw [max_eq_right (nn θ hθ)]

#print axioms ReachedGaussianPartition.registered_angular_density

end RegisteredAngularSplit

section RegisteredAngularPrice

open Filter Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 92000000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L]

/-- The signed powers can be summed after the angular split.
The reference for this column is the physical zero-density sheet. -/
theorem ReachedGaussianPartition.registered_angular_direct_response
    {Θ : Type*} [DecidableEq Θ] [MeasurableSpace Θ] {ν : Measure Θ}
    (d : Pos) (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (nn : ∀ θ ∈ Finset.univ.image Q.point, 0 ≤ g θ)
    (order q : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain) :
    let D := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q (G.reweight 0) (G.reweight r)
    let value := fun r m => ((D r).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a z
    let row := fun r => (d:ℝ)^2 * -(∑ m : Fin (q+1), (d:ℝ)^m.val * value r m.val)
    row g = ∑ θ ∈ Finset.univ.image Q.point, g θ * row (registeredAngularUnit θ) := by
  intro D value row
  have zero (m : ℕ) : value 0 m = 0 :=
    (E₀.registered_density_change R d Q (G.reweight 0) (G.reweight 0) (G.reweight 0)
      order m i a z hz).symm.trans (sub_self _)
  have per (m : ℕ) : value g m =
      ∑ θ ∈ Finset.univ.image Q.point, g θ * value (registeredAngularUnit θ) m := by
    have eq : value g m = value 0 m + ∑ θ ∈ Finset.univ.image Q.point,
        g θ * (value (registeredAngularUnit θ) m - value 0 m) :=
      E₀.registered_angular_density R d Q (G.reweight 0) G g nn order m i a z hz
    simpa only [zero,sub_zero,zero_add] using eq
  simp only [row,per,mul_neg,Finset.mul_sum,Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Differentiate on the open observation room, before applying the
common norming functional. This includes the zeroth derivative. -/
theorem ReachedGaussianPartition.registered_angular_direct_jet
    {Θ : Type*} [DecidableEq Θ] [MeasurableSpace Θ] {ν : Measure Θ}
    (d : Pos) (Q : OriginalAngularAtoms ν) (G : GlobalSamplingPrimary Θ n M)
    (g : Θ → ℝ) (nn : ∀ θ ∈ Finset.univ.image Q.point, 0 ≤ g θ)
    (i : ↥E₀.labels) (z : X) (hz : z ∈ (E₀.equation R i).domain) (k : ℕ) :
    let D := fun r : Θ → ℝ => E₀.registeredNormalizedColumn R d Q (G.reweight 0) (G.reweight r)
    iteratedFDeriv ℝ k ((D g).chartRead i) z =
      ∑ θ ∈ Finset.univ.image Q.point, g θ •
        iteratedFDeriv ℝ k ((D (registeredAngularUnit θ)).chartRead i) z := by
  intro D
  let T := Finset.univ.image Q.point
  let term := fun θ => g θ • (D (registeredAngularUnit θ)).chartRead i
  have smooth (θ : Θ) : ContDiffAt ℝ k ((D (registeredAngularUnit θ)).chartRead i) z :=
    ((D (registeredAngularUnit θ)).smooth i).contDiffAt.of_le (by simp)
  have reg (θ : Θ) (_ : θ ∈ T) : ContDiffAt ℝ k (term θ) z :=
    (smooth θ).const_smul (g θ)
  have germ : (D g).chartRead i =ᶠ[𝓝 z] (fun y => ∑ θ ∈ T, term θ y) := by
    filter_upwards [(E₀.equation R i).openDomain.mem_nhds hz] with y hy
    have zero : (D 0).chartRead i y = 0 :=
      (E₀.registered_column_change R d Q (G.reweight 0) (G.reweight 0) (G.reweight 0)
        i y hy).symm.trans (sub_self _)
    have eq : (D g).chartRead i y = (D 0).chartRead i y +
        ∑ θ ∈ T, g θ • ((D (registeredAngularUnit θ)).chartRead i y - (D 0).chartRead i y) :=
      E₀.registered_angular_column R d Q (G.reweight 0) G g nn i y hy
    simpa only [term,Pi.smul_apply,zero,sub_zero,zero_add] using eq
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_sum_apply reg]
  apply Finset.sum_congr rfl
  intro θ _
  dsimp only [term]
  rw [iteratedFDeriv_const_smul_apply' (smooth θ)]

#print axioms ReachedGaussianPartition.registered_angular_direct_response
#print axioms ReachedGaussianPartition.registered_angular_direct_jet

/-- A single dual family tests every angular choice on the same sheet.
The spike changes just one sampled angle on one sheet, including all
its coincident occurrences. Neither the probe nor its weight changes. -/
theorem ReachedGaussianPartition.registered_angular_signed
    (order q : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (N : ℕ) (w : Pos)
    (g : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → ℝ)
    (j : E₀.registeredSheetIndex R step)
    (nn : ∀ θ ∈ Finset.univ.image (atoms j.1 j.2).point, 0 ≤ g j.1 j.2 θ) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let Shape := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → ℝ
    let spike := fun θ : (R j.1.val).packet.commonBody =>
      Function.update (0 : Shape) j.1 (Function.update (0 :
        Fin (Fintype.card (E₀.chargedGridIndex R j.1 step)) → (R j.1.val).packet.commonBody → ℝ)
        j.2 (registeredAngularUnit θ))
    let P := fun r : Shape => fun i l => (nextGrid i l).reweight (r i l)
    let seed := fun (r : Shape) (l : I₀) => E₀.registeredNormalizedColumn R d (atoms l.1 l.2)
      (P 0 l.1 l.2) (P r l.1 l.2)
    let density := fun r l m (i : I₀) => ((seed r l).registeredSignedStage R E₀ order m).densityRead
      R E₀ order 1 0 i.1 (loc i).1 (c i)
    let D := fun r i l => (d:ℝ)^2 * registeredSignedResponse q (d:ℝ) (density r) i l
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
    let A := fun r i l => (seed r l).chartRead i
    let test := fun r => registeredTrialSignedColumn 0 (D r) O (fun _ _ _ => 0) (A r) N w
    let price := fun r => registeredTrialColumnPrice 0 (D r) O (fun _ _ _ => 0) (A r) N w
    (∀ p, test g p j = ∑ θ ∈ Finset.univ.image (atoms j.1 j.2).point,
      g j.1 j.2 θ * test (spike θ) p j) ∧
    ∀ T α, price g T α j = ∑ θ ∈ Finset.univ.image (atoms j.1 j.2).point,
      g j.1 j.2 θ * price (spike θ) T α j := by
  intro I₀ loc c Shape spike P seed density D O A test price
  let Q := atoms j.1 j.2
  let G := nextGrid j.1 j.2
  let support := Finset.univ.image Q.point
  have atPoint (θ : (R j.1.val).packet.commonBody) :
      spike θ j.1 j.2 = registeredAngularUnit θ := by
    simp only [spike,Function.update_self]
  have resp (i : I₀) : D g i j = ∑ θ ∈ support, g j.1 j.2 θ * D (spike θ) i j := by
    have hc : c i ∈ (E₀.equation R i.1).domain :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    simp only [D,registeredSignedResponse,density,seed,P,atPoint]
    exact E₀.registered_angular_direct_response R d Q G (g j.1 j.2) nn order q
      i.1 (loc i).1 (c i) hc
  have jet (i : ↥E₀.labels) (k : ℕ) (z : X) (hz : z ∈ O i) :
      iteratedFDeriv ℝ k (A g i j) z =
        ∑ θ ∈ support, g j.1 j.2 θ • iteratedFDeriv ℝ k (A (spike θ) i j) z := by
    simp only [A,seed,P,atPoint]
    exact E₀.registered_angular_direct_jet R d Q G (g j.1 j.2) nn i z hz k
  have each (p : RegisteredTrialScalarProbe I₀ O N (StrongDual ℝ S)) :
      test g p j = ∑ θ ∈ support, g j.1 j.2 θ * test (spike θ) p j := by
    rcases p with ⟨i,l⟩ | ⟨i,k,z,l⟩
    · simp only [test,registeredTrialSignedColumn,Pi.zero_apply,sub_zero,resp,map_sum]
      apply Finset.sum_congr rfl
      intro θ _
      change l.val (g j.1 j.2 θ • D (spike θ) i j) =
        g j.1 j.2 θ • l.val (D (spike θ) i j)
      rw [map_smul]
    simp only [test,registeredTrialSignedColumn,iteratedFDeriv_fun_zero,Pi.zero_apply,sub_zero,
      jet i k.val z.val z.property,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine ⟨each,?_⟩
  intro T α
  change (∑ t, α t * test g t.val j) =
    ∑ θ ∈ support, g j.1 j.2 θ * ∑ t, α t * test (spike θ) t.val j
  simp only [each,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms ReachedGaussianPartition.registered_angular_signed

end RegisteredAngularPrice

set_option maxHeartbeats 125000000
set_option backward.isDefEq.respectTransparency false
abbrev ReachedGaussianPartition.RegisteredPointHit
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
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
    let Y := response frozen prim
    let original := fun i j => (seed frozen prim j).chartRead i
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
          stage grade rates cost W V Z (0:Fin 2).castSucc))

theorem ReachedGaussianPartition.registered_point_hit
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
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
    let Y := response frozen prim
    let original := fun i j => (seed frozen prim j).chartRead i

    E₀.RegisteredPointComparison (codim:=codim) R dual basis order step atoms p q C par nextGrid prim u
      N total grade rates cost phase wave →
    ¬ RegisteredPositiveRows (registeredTrialScalarRow B (D 0) (D 1) O (A 0) (A 1) last v total) →
    E₀.RegisteredPointHit (codim:=codim) R dual basis order step atoms p q C par nextGrid prim u
      N total grade rates cost phase wave := by
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K D
    B v last O A Y original cmp small
  rcases cmp with good | bad
  · exact good
  obtain ⟨T,α,size,nn,one,pos,_⟩ := bad
  exact (small ⟨T,α,size,nn,one,pos⟩).elim

#print axioms ReachedGaussianPartition.registered_point_hit
abbrev ReachedGaussianPartition.RegisteredCommonOutcome
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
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
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain

    let chart := fun U V i j => (seed U V j).chartRead i
    let Shape := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → ℝ
    let P := fun r : Shape => fun i l => (nextGrid i l).reweight (r i l)
    let J := fun j : I₀ => ↥(Finset.univ.image (atoms j.1 j.2).point)
    let spike := fun (j : I₀) (θ : J j) =>
      Function.update (0 : Shape) j.1 (Function.update (0 :
        Fin (Fintype.card (E₀.chargedGridIndex R j.1 step)) → (R j.1.val).packet.commonBody → ℝ)
        j.2 (registeredAngularUnit θ.val))
    let Test := RegisteredTrialScalarProbe I₀ O last (StrongDual ℝ S)
    let charge := fun p : Test => (3/4:ℝ)*registeredTrialJetFlag p
    let old := registeredTrialScalarRow B (response frozen (P 0)) (response frozen prim) O
      (chart frozen (P 0)) (chart frozen prim) last v total
    let value := fun r => registeredTrialSignedColumn 0 (response (P 0) (P r)) O
      (fun _ _ _ => 0) (chart (P 0) (P r)) last v
    let row := fun p : Test => ((old p).1,fun b : RegisteredAngularAxis J => Sum.elim
      (fun i => (old p).2 (i,false)) (fun t : Σ j, J j => 2*value (spike t.1 t.2) p t.1) b)
    (∃ r : Shape, (∀ i l θ, 0 ≤ r i l θ ∧ r i l θ ≤ 1) ∧
      E₀.RegisteredPointHit (codim:=codim) R dual basis order step atoms p q C par (P r) prim u N total
        grade rates cost phase wave) ∨ RegisteredAngularLoss u charge old row

theorem ReachedGaussianPartition.registered_angular_choice
    [DecidableEq L] {codim : ℕ}
    {Idx F₀ : Type*} [Fintype Idx] [DecidableEq Idx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (dual : Module.Basis Idx ℝ (StrongDual ℝ X)) (basis : Module.Basis Idx ℝ F₀)
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (nextGrid : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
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
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let last := N+q+5
    let O := fun i : ↥E₀.labels => (E₀.equation R i).domain

    let chart := fun U V i j => (seed U V j).chartRead i
    let Shape := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → ℝ
    let P := fun r : Shape => fun i l => (nextGrid i l).reweight (r i l)

    (∀ j, 2/3 ≤ u j ∧ u j ≤ 4/3) →
    (∀ i, u i * B i = B i - ∑ j, u j * response frozen prim i j) →
    (∀ i, WeightedJetBound last v (O i)
      ((E₀.registeredAggregateTarget R (seed frozen prim) u).chartRead i) (total-3/4)) →
    (∀ r : Shape, (∀ i l θ, 0 ≤ r i l θ ∧ r i l θ ≤ 1) →
      E₀.RegisteredPointComparison (codim:=codim) R dual basis order step atoms p q C par (P r) prim u
        N total grade rates cost phase wave) →
    E₀.RegisteredCommonOutcome (codim:=codim) R dual basis order step atoms p q C par nextGrid prim u
      N total grade rates cost phase wave := by
  classical
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response
    B v last O chart Shape P room solve tight compare
  unfold ReachedGaussianPartition.RegisteredCommonOutcome
  intro _u0 _u1 _u2 _u3 _u4 _u5 _u6 _u7 _u8 _u9 _u10 _u11 _u12 _u13 _u14 _u15 _u16 _u17 _u18 _u19 _u20
    J spike Test charge old value row
  rcases registered_angular_common row with ⟨m,box,no⟩ | bad
  swap
  ·
    apply Or.inr
    refine registered_angular_loss u charge old row room ?_ ?_ (fun _ => rfl) (fun _ _ => rfl) bad
    · intro t
      cases t <;> norm_num [charge,registeredTrialJetFlag]
    intro T α nn one
    have regular (i : ↥E₀.labels) (j : I₀) (z : X) (_ : z ∈ O i) :
        ContDiffAt ℝ ∞ (chart frozen prim i j) z :=
      ((seed frozen prim j).smooth i).contDiffAt
    have prev := registered_trial_old_reserve B (response frozen (P 0)) (response frozen prim)
      O (chart frozen (P 0)) (chart frozen prim) last v total u solve tight regular T α nn one
    refine prev.trans_eq ?_
    unfold charge
    rw [neg_mul,Finset.mul_sum]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  let r : Shape := fun i l θ =>
    if hθ : θ ∈ Finset.univ.image (atoms i l).point then m ⟨⟨i,l⟩,⟨θ,hθ⟩⟩ else 0
  have range₁ (i l θ) : 0 ≤ r i l θ ∧ r i l θ ≤ 1 := by
    unfold r
    split
    next hθ => exact ⟨box.1 ⟨⟨i,l⟩,⟨θ,hθ⟩⟩,box.2 ⟨⟨i,l⟩,⟨θ,hθ⟩⟩⟩
    next => exact ⟨le_rfl,zero_le_one⟩
  refine Or.inl ⟨r,range₁,?_⟩
  apply E₀.registered_point_hit (codim:=codim) R dual basis order step atoms p q C par (P r) prim u
    N total grade rates cost phase wave (compare r range₁)
  let after := registeredTrialScalarRow B (response frozen (P 0)) (response frozen (P r)) O
    (chart frozen (P 0)) (chart frozen (P r)) last v total
  have endpoints (z : ℝ) : (fun i l => (P r i l).reweight (fun _ => z)) =
      P (fun i l θ => z * r i l θ) := by
    funext i l
    exact registered_primary_point_product (nextGrid i l) (r i l) z (fun θ => (range₁ i l θ).1)
  have zero : (fun i l => (P r i l).reweight (fun _ => (0:ℝ))) = P 0 := by
    rw [endpoints]
    apply congrArg P
    funext i l θ
    exact zero_mul _
  have one : (fun i l => (P r i l).reweight (fun _ => (1:ℝ))) = P r := by
    rw [endpoints]
    apply congrArg P
    funext i l θ
    exact one_mul _
  change ¬ RegisteredPositiveRows (registeredTrialScalarRow B
    (response frozen (fun i l => (P r i l).reweight (fun _ => (0:ℝ))))
    (response frozen (fun i l => (P r i l).reweight (fun _ => (1:ℝ)))) O
    (chart frozen (fun i l => (P r i l).reweight (fun _ => (0:ℝ))))
    (chart frozen (fun i l => (P r i l).reweight (fun _ => (1:ℝ)))) last v total)
  rw [zero,one]
  change ¬ RegisteredPositiveRows after
  have live (t : Test) (j : I₀) : (after t).2 (j,true) = 2 * value r t j := by
    let T : Finset Test := {t}
    have eq := registered_trial_mix_price B (response frozen (P 0)) (response frozen (P r)) O
      (chart frozen (P 0)) (chart frozen (P r)) last v total T (fun _ => 1) j
    rw [E₀.registered_trial_physical_price R order q step width atoms frozen (P 0) (P r)
      last v T (fun _ => 1) j] at eq
    change (∑ b : ↥T, (1:ℝ) * (after b.val).2 (j,true)) =
      2 * ∑ b : ↥T, (1:ℝ) * value r b.val j at eq
    rw [Finset.sum_coe_sort T (fun b => (1:ℝ) * (after b).2 (j,true)),
      Finset.sum_coe_sort T (fun b => (1:ℝ) * value r b j)] at eq
    simpa only [T,Finset.sum_singleton,one_mul] using eq
  have sliced : after = fun t => registeredAngularSlice (row t) m := by
    funext t
    refine Prod.ext ?_ ?_
    · rcases t with ⟨i,l⟩ | ⟨i,k,z,l⟩ <;> rfl
    funext b
    rcases b with ⟨j,flag⟩
    cases flag
    · rcases t with ⟨i,l⟩ | ⟨i,k,z,l⟩ <;> rfl
    change (after t).2 (j,true) = ∑ θ : J j, (2 * value (spike j θ) t j) * m ⟨j,θ⟩
    let S₀ := Finset.univ.image (atoms j.1 j.2).point
    let unit := fun θ : (R j.1.val).packet.commonBody =>
      Function.update (0 : Shape) j.1 (Function.update (0 :
        Fin (Fintype.card (E₀.chargedGridIndex R j.1 step)) → (R j.1.val).packet.commonBody → ℝ)
        j.2 (registeredAngularUnit θ))
    have split : value r t j = ∑ θ ∈ S₀, r j.1 j.2 θ * value (unit θ) t j :=
      (E₀.registered_angular_signed R order q step width atoms nextGrid last v r j
        (fun θ _ => (range₁ j.1 j.2 θ).1)).1 t
    rw [live,split,Finset.mul_sum,← Finset.sum_coe_sort S₀
      (fun θ => 2 * (r j.1 j.2 θ * value (unit θ) t j))]
    apply Finset.sum_congr rfl
    intro θ _
    have lookup : r j.1 j.2 θ.val = m ⟨j,θ⟩ := by
      unfold r
      rw [dif_pos θ.property]
    rw [lookup]
    change 2 * (m ⟨j,θ⟩ * value (unit θ.val) t j) = 2 * value (unit θ.val) t j * m ⟨j,θ⟩
    ring
  rw [sliced]
  exact no

#print axioms ReachedGaussianPartition.registered_angular_choice


end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
