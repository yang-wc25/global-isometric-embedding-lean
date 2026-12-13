import CriticalEmbedding.Feedback.ActualTrialPurchase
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

section RegisteredScalarTest
open Set

set_option maxHeartbeats 52000000
set_option backward.isDefEq.respectTransparency false

variable {J D : Type*} [Fintype J]

/-- A real affine row, stored as its intercept and its actual coordinate slopes. -/
def registeredScalarEval (h : ℝ × (J → ℝ)) (r : J → ℝ) : ℝ :=
  h.1 + ∑ j, h.2 j * r j

def registeredScalarMinimum (h : ℝ × (J → ℝ)) : ℝ :=
  h.1 + ∑ j, min 0 (h.2 j)

/-- A minimizing corner and the exact lower bound, including tied coordinates. -/
theorem registered_scalar_minimum (h : ℝ × (J → ℝ)) :
    let corner := fun j => if h.2 j < 0 then (1:ℝ) else 0
    corner ∈ Set.Icc (0 : J → ℝ) 1 ∧
    registeredScalarEval h corner = registeredScalarMinimum h ∧
    ∀ r ∈ Set.Icc (0 : J → ℝ) 1, registeredScalarMinimum h ≤ registeredScalarEval h r := by
  intro corner
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j
    change 0 ≤ if h.2 j < 0 then (1:ℝ) else 0
    split <;> norm_num
  · intro j
    change (if h.2 j < 0 then (1:ℝ) else 0) ≤ 1
    split <;> norm_num
  · unfold registeredScalarEval registeredScalarMinimum
    apply congrArg (h.1 + ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases b : h.2 j < 0
    · rw [min_eq_right b.le]
      simp [corner,b]
    rw [min_eq_left (le_of_not_gt b)]
    simp [corner,b]
  · intro r hr
    unfold registeredScalarEval registeredScalarMinimum
    refine add_le_add le_rfl (Finset.sum_le_sum ?_)
    intro j _
    rcases le_total 0 (h.2 j) with b|b
    · rw [min_eq_left b]
      exact mul_nonneg b (hr.1 j)
    rw [min_eq_right b]
    have cap : r j ≤ 1 := hr.2 j
    exact (mul_one (h.2 j)).symm.le.trans (mul_le_mul_of_nonpos_left cap b)

#print axioms registered_scalar_minimum

def registeredScalarMix (row : D → ℝ × (J → ℝ)) (T : Finset D) (α : ↥T → ℝ) :
    ℝ × (J → ℝ) :=
  (∑ t, α t * (row t.val).1, fun j => ∑ t, α t * (row t.val).2 j)

theorem registered_scalar_mix (row : D → ℝ × (J → ℝ))
    (T : Finset D) (α : ↥T → ℝ) (r : J → ℝ) :
    registeredScalarEval (registeredScalarMix row T α) r =
      ∑ t, α t * registeredScalarEval (row t.val) r := by
  simp only [registeredScalarEval,registeredScalarMix,Finset.sum_mul,mul_assoc,mul_add,
    Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset J))]

theorem registered_scalar_regular (h : ℝ × (J → ℝ)) :
    Continuous (registeredScalarEval h) ∧
      ConvexOn ℝ (Set.Icc (0 : J → ℝ) 1) (registeredScalarEval h) := by
  constructor
  · unfold registeredScalarEval
    fun_prop
  refine ⟨convex_Icc _ _,?_⟩
  intro r _ s _ a b _ _ hab
  apply le_of_eq
  change h.1 + (∑ j, h.2 j * (a*r j + b*s j)) =
    a*(h.1 + ∑ j, h.2 j * r j) + b*(h.1 + ∑ j, h.2 j * s j)
  rw [mul_add a h.1,mul_add b h.1,add_add_add_comm (a*h.1),← add_mul a b,hab,one_mul,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply congrArg (h.1 + ·)
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Numerical certificate. There is no remaining minimization over the box. -/
def RegisteredPositiveRows (row : D → ℝ × (J → ℝ)) : Prop :=
  ∃ (T : Finset D) (α : ↥T → ℝ), T.card ≤ Fintype.card J + 1 ∧
    (∀ t, 0 ≤ α t) ∧ (∑ t, α t) = 1 ∧
    0 < registeredScalarMinimum (registeredScalarMix row T α)

variable {I : Type*} [Fintype I]

/-- Project the scalar certificate back to the original tests. Several
directions at the same point are combined by summing their weights. -/
private theorem registered_scalar_project {E : Type*}
    (g : E → (I × Bool → ℝ) → ℝ) (row : D → ℝ × (I × Bool → ℝ)) (orig : D → E)
    (bound : ∀ p r, registeredScalarEval (row p) r ≤ g (orig p) r)
    (positive : RegisteredPositiveRows row) : RegisteredTrialBarrier g := by
  classical
  obtain ⟨T,α,card,nn,unit,pos⟩ := positive
  let H := registeredScalarMix row T α
  let ε := registeredScalarMinimum H / 2
  let U := T.image orig
  let π : ↥T → ↥U := fun t => ⟨orig t.val,Finset.mem_image.mpr ⟨t.val,t.property,rfl⟩⟩
  let β := fun p : ↥U => ∑ t, if π t = p then α t else 0
  have push (f : ↥U → ℝ) : (∑ p, β p * f p) = ∑ t, α t * f (π t) := by
    simp only [β,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp
  have nonneg (p : ↥U) : 0 ≤ β p := by
    unfold β
    apply Finset.sum_nonneg
    intro t _
    split
    · exact nn t
    exact le_rfl
  have total : (∑ p, β p) = 1 := by
    simpa only [mul_one,unit] using push (fun _ => 1)
  have lower (r : I × Bool → ℝ) (hr : r ∈ Set.Icc 0 1) :
      ε < ∑ p, β p * g p.val r := by
    rw [push (fun p => g p.val r)]
    refine (half_lt_self pos).trans_le (((registered_scalar_minimum H).2.2 r hr).trans ?_)
    dsimp only [H]
    rw [registered_scalar_mix]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (bound t.val r) (nn t)
  have size : U.card ≤ T.card := Finset.card_image_le
  refine ⟨U,ε,size.trans card,half_pos pos,?_,β,nonneg,total,lower⟩
  intro r hr
  by_contra missing
  have cheap (p : ↥U) : g p.val r ≤ ε :=
    le_of_not_gt fun larger => missing ⟨p.val,p.property,larger⟩
  apply (not_le.mpr (lower r hr))
  calc
    _ ≤ ∑ p, β p * ε := Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (cheap p) (nonneg p)
    _ = ε := by rw [← Finset.sum_mul,total,one_mul]

/-- A family of affine minorants suffices provided each observation at
each trial has a norming direction. -/
theorem registered_scalar_box_dual {E : Type*}
    (g : E → (I × Bool → ℝ) → ℝ) (row : D → ℝ × (I × Bool → ℝ)) (orig : D → E)
    (bound : ∀ p r, registeredScalarEval (row p) r ≤ g (orig p) r)
    (attain : ∀ t r, ∃ p, registeredScalarEval (row p) r = g t r) :
    RegisteredTrialBarrier g ↔ RegisteredPositiveRows row := by
  refine ⟨?_,registered_scalar_project g row orig bound⟩
  rintro ⟨S,δ,_,pd,hit,_⟩
  rcases registered_box_dual (fun p => registeredScalarEval (row p))
      (fun p => (registered_scalar_regular (row p)).1)
      (fun p => (registered_scalar_regular (row p)).2)
    with ⟨r,hr,paid⟩ | ⟨T,ε,card,pe,_,α,nn,unit,lower⟩
  · obtain ⟨t,_,bad⟩ := hit r hr
    obtain ⟨p,eq⟩ := attain t r
    have upper := paid p
    rw [eq] at upper
    exact (not_le.mpr (pd.trans bad) upper).elim
  refine ⟨T,α,card,nn,unit,?_⟩
  obtain ⟨corner,eq,_⟩ := registered_scalar_minimum (registeredScalarMix row T α)
  rw [← eq,registered_scalar_mix]
  exact pe.trans (lower _ corner)

#print axioms registered_scalar_box_dual

variable {K : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A scalar direction for the balance error or a contractive real
functional on the exact derivative space of an observed component. -/
abbrev RegisteredTrialScalarProbe (I : Type*) (O : K → Set X) (N : ℕ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (I × {l : StrongDual ℝ ℝ // ‖l‖ ≤ 1}) ⊕
    (Σ i : K, Σ k : Fin (N+1), ↥(O i) × {l : StrongDual ℝ (X [×k.val]→L[ℝ] V) // ‖l‖ ≤ 1})

def registeredTrialForgetDirection {O : K → Set X} {N : ℕ} :
    RegisteredTrialScalarProbe I O N V → RegisteredTrialProbe I O N
  | .inl (i,_) => .inl i
  | .inr ⟨i,k,z,_⟩ => .inr ⟨i,k,z⟩

/-- In each sheet the first slope is 7/4 times the frozen endpoint,
and the second is twice the difference of the two endpoints. -/
def registeredTrialScalarLine (A B : I → V) (c : V) (d fee : ℝ) (l : StrongDual ℝ V) :
    ℝ × (I × Bool → ℝ) :=
  (d*((∑ j, (1/4:ℝ) * l (A j)) - l c) - fee,
    fun p => d * (if p.2 then 2 * (l (B p.1) - l (A p.1)) else (7/4) * l (A p.1)))

theorem registered_trial_scalar_line (A B : I → V) (c : V) (d fee : ℝ) (l : StrongDual ℝ V)
    (r : I × Bool → ℝ) :
    registeredScalarEval (registeredTrialScalarLine A B c d fee l) r =
      d*l (registeredTrialRead A B r - c) - fee := by
  let slope := fun p : I × Bool =>
    if p.2 then 2*(l (B p.1)-l (A p.1)) else (7/4)*l (A p.1)
  have base : l (registeredTrialRead A B r) =
      (∑ j, (1/4:ℝ)*l (A j)) + ∑ p, slope p * r p := by
    unfold registeredTrialRead
    rw [map_sum,Fintype.sum_prod_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Fintype.sum_bool,slope,registeredTrialBase,registeredTrialLive,map_add,map_smul,
      smul_eq_mul]
    <;> ring
  rw [map_sub,base]
  simp only [registeredScalarEval,registeredTrialScalarLine,slope,mul_sub,mul_add,
    Finset.mul_sum,mul_assoc]
  ring

#print axioms registered_trial_scalar_line

def registeredTrialScalarRow (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) :
    RegisteredTrialScalarProbe I O N V → ℝ × (I × Bool → ℝ)
  | .inl (i,l) => registeredTrialScalarLine
      (fun j => R i j + if i = j then P i else 0)
      (fun j => Z i j + if i = j then P i else 0) (P i) 1 0 l.val
  | .inr ⟨i,k,z,l⟩ => registeredTrialScalarLine
      (fun j => iteratedFDeriv ℝ k.val (A i j) z.val)
      (fun j => iteratedFDeriv ℝ k.val (B i j) z.val) 0 ((w:ℝ)^k.val) total l.val

def RegisteredTrialScalarBarrier (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) : Prop :=
  RegisteredPositiveRows (registeredTrialScalarRow P R Z O A B N w total)

theorem registered_trial_scalar_balance (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (r : I × Bool → ℝ)
    (i : I) (l : {u : StrongDual ℝ ℝ // ‖u‖ ≤ 1}) :
    registeredScalarEval (registeredTrialScalarRow P R Z O A B N w total (.inl (i,l))) r =
      l.val (registeredTrialBase r i * P i + registeredTrialRead (R i) (Z i) r - P i) := by
  classical
  let lift := fun (F : I → I → ℝ) j => F i j + if i = j then P i else 0
  rw [registeredTrialScalarRow,registered_trial_scalar_line,one_mul,sub_zero,
    show registeredTrialRead (lift R) (lift Z) r = _ from registered_trial_balance i P R Z r]

theorem registered_trial_dual_le (l : {u : StrongDual ℝ V // ‖u‖ ≤ 1}) (x : V) :
    l.val x ≤ ‖x‖ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (l.val.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) l.property)

/-- Replace the old norm barrier by a finite scalar certificate. The
number of directed tests is bounded by twice the number of sheets plus
one, irrespective of the dimensions of the individual derivative spaces. -/
theorem registered_trial_scalar_dual (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) :
    RegisteredTrialBarrier (registeredTrialExcess P R Z O A B N w total) ↔
      RegisteredTrialScalarBarrier P R Z O A B N w total := by
  classical
  refine registered_scalar_box_dual (registeredTrialExcess P R Z O A B N w total)
    (registeredTrialScalarRow P R Z O A B N w total)
    (registeredTrialForgetDirection (I:=I) (O:=O) (N:=N) (V:=V)) ?_ ?_
  · rintro (⟨i,l⟩ | ⟨i,k,z,l⟩) r
    · rw [registered_trial_scalar_balance,registeredTrialForgetDirection,
        registeredTrialExcess,← Real.norm_eq_abs]
      exact registered_trial_dual_le l _
    rw [registeredTrialScalarRow,registered_trial_scalar_line,sub_zero,
      registeredTrialForgetDirection,registeredTrialExcess]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (registered_trial_dual_le l _)
      (pow_nonneg w.property.le _)) le_rfl
  rintro (i | ⟨i,k,z⟩) r
  · let x := registeredTrialBase r i * P i + registeredTrialRead (R i) (Z i) r - P i
    obtain ⟨l,hl,ev⟩ := exists_dual_vector'' ℝ x
    change l x = ‖x‖ at ev
    refine ⟨.inl (i,⟨l,hl⟩),?_⟩
    rw [registered_trial_scalar_balance,registeredTrialExcess,← Real.norm_eq_abs]
    exact ev
  let x := registeredTrialRead (fun j => iteratedFDeriv ℝ k.val (A i j) z.val)
    (fun j => iteratedFDeriv ℝ k.val (B i j) z.val) r
  obtain ⟨l,hl,ev⟩ := exists_dual_vector'' ℝ x
  change l x = ‖x‖ at ev
  refine ⟨.inr ⟨i,k,z,l,hl⟩,?_⟩
  rw [registeredTrialScalarRow,registered_trial_scalar_line,sub_zero,registeredTrialExcess]
  change (w:ℝ)^k.val * l x - total = (w:ℝ)^k.val * ‖x‖ - total
  rw [ev]

#print axioms registered_trial_scalar_dual

theorem registered_trial_scalar_alternative (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (nn : ∀ _ : K, 0 ≤ total)
    (regA : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (A i j) z)
    (regB : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (B i j) z) :
    (∃ r ∈ Set.Icc (0 : I × Bool → ℝ) 1,
      (∀ i, registeredTrialBase r i * P i = P i - registeredTrialRead (R i) (Z i) r) ∧
      ∀ i, WeightedJetBound N w (O i)
        (fun z => registeredTrialRead (fun j => A i j z) (fun j => B i j z) r) total) ∨
    RegisteredTrialScalarBarrier P R Z O A B N w total := by
  rw [← registered_trial_scalar_dual P R Z O A B N w total]
  exact registered_trial_alternative P R Z O A B N w total nn regA regB

#print axioms registered_trial_scalar_alternative

end RegisteredScalarTest

section RegisteredOldTrial
open Set

set_option maxHeartbeats 32000000
set_option backward.isDefEq.respectTransparency false

variable {I K : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Both physical coefficients at this box point are the same old gain. -/
def registeredTrialOld (u : I → ℝ) (p : I × Bool) : ℝ :=
  if p.2 then u p.1 / 2 else (4*u p.1-1)/7

theorem registered_trial_old_mem (u : I → ℝ) (bounds : ∀ i, 1/4 ≤ u i ∧ u i ≤ 2) :
    registeredTrialOld u ∈ Set.Icc (0 : I × Bool → ℝ) 1 := by
  constructor
  · rintro ⟨i,b⟩
    have lo := (bounds i).1
    cases b
    · change 0 ≤ (4*u i-1)/7
      linarith only [lo]
    · change 0 ≤ u i/2
      linarith only [lo]
  · rintro ⟨i,b⟩
    have hi := (bounds i).2
    cases b
    · change (4*u i-1)/7 ≤ 1
      linarith only [hi]
    · change u i/2 ≤ 1
      linarith only [hi]

theorem registered_trial_old_base (u : I → ℝ) (i : I) :
    registeredTrialBase (registeredTrialOld u) i = u i := by
  simp [registeredTrialBase,registeredTrialOld]
  <;> ring

theorem registered_trial_old_live (u : I → ℝ) (i : I) :
    registeredTrialLive (registeredTrialOld u) i = u i := by
  simp [registeredTrialLive,registeredTrialOld]
  <;> ring

theorem registered_trial_old_read (A B : I → V) (u : I → ℝ) :
    registeredTrialRead A B (registeredTrialOld u) = ∑ j, u j • B j := by
  simp only [registeredTrialRead,registered_trial_old_base,registered_trial_old_live,
    sub_self,zero_smul,zero_add]

def registeredTrialJetFlag {O : K → Set X} {N : ℕ} :
    RegisteredTrialScalarProbe I O N V → ℝ
  | .inl _ => 0
  | .inr _ => 1

/-- At the old point the zero-density endpoint cancels identically.
No derivatives of that endpoint are required, even in the highest test.
The balance functional sees exactly zero and each jet functional sees
the entire three-quarter reserve. -/
theorem registered_trial_old_point (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (u : I → ℝ)
    (solve : ∀ i, u i * P i = P i - ∑ j, u j * Z i j)
    (paid : ∀ i, WeightedJetBound N w (O i) (fun z => ∑ j, u j • B i j z) (total-3/4))
    (regB : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (B i j) z)
    (p : RegisteredTrialScalarProbe I O N V) :
    registeredScalarEval (registeredTrialScalarRow P R Z O A B N w total p)
      (registeredTrialOld u) ≤ -(3/4) * registeredTrialJetFlag p := by
  rcases p with ⟨i,l⟩ | ⟨i,k,z,l⟩
  · rw [registered_trial_scalar_balance,registered_trial_old_base,registered_trial_old_read]
    simp only [smul_eq_mul,registeredTrialJetFlag,mul_zero]
    rw [eq_sub_iff_add_eq.mp (solve i),sub_self,map_zero]
    <;> exact le_rfl
  rw [registeredTrialScalarRow,registered_trial_scalar_line,sub_zero,
    registered_trial_old_read,registeredTrialJetFlag,mul_one]
  have eq := registered_trial_jet (fun _ : I => fun _ : X => (0:V)) (B i)
    (registeredTrialOld u) z.val k.val (fun _ => contDiffAt_const)
    (fun j => (regB i j z.val z.property).of_le (by simp))
  simp only [registered_trial_old_read] at eq
  have cost := (paid i).2 k.val (Nat.le_of_lt_succ k.isLt) z.val z.property
  rw [eq] at cost
  have measured := mul_le_mul_of_nonneg_left
    (registered_trial_dual_le l (∑ j, u j • iteratedFDeriv ℝ k.val (B i j) z.val))
    (pow_nonneg w.property.le k.val)
  exact (sub_le_sub (measured.trans cost) (le_refl total)).trans_eq (by ring)

#print axioms registered_trial_old_point

/-- The old solution pays three quarters of the total weight of the jet
tests in the finite certificate. Balance tests consume no reserve. -/
theorem registered_trial_old_reserve (P : I → ℝ) (R Z : I → I → ℝ) (O : K → Set X)
    (A B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (u : I → ℝ)
    (solve : ∀ i, u i * P i = P i - ∑ j, u j * Z i j)
    (paid : ∀ i, WeightedJetBound N w (O i) (fun z => ∑ j, u j • B i j z) (total-3/4))
    (regB : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (B i j) z)
    (T : Finset (RegisteredTrialScalarProbe I O N V)) (α : ↥T → ℝ)
    (nn : ∀ t, 0 ≤ α t) (_unit : (∑ t, α t) = 1) :
    registeredScalarEval (registeredScalarMix (registeredTrialScalarRow P R Z O A B N w total) T α)
      (registeredTrialOld u) ≤ -(3/4) * (∑ t, α t * registeredTrialJetFlag t.val) := by
  rw [registered_scalar_mix,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  exact (mul_le_mul_of_nonneg_left
    (registered_trial_old_point P R Z O A B N w total u solve paid regB t.val)
    (nn t)).trans_eq (mul_left_comm _ _ _)

#print axioms registered_trial_old_mem
#print axioms registered_trial_old_read
#print axioms registered_trial_old_reserve

end RegisteredOldTrial

section RegisteredTrialLoss

open Set
set_option maxHeartbeats 44000000

def registeredTrialThreshold (k : ℕ) : Pos :=
  ⟨(1/4:ℝ)^((blockExponent k/2)⁻¹:ℝ),Real.rpow_pos_of_pos (by norm_num) _⟩

theorem registered_trial_margin (k : ℕ) {x : ℝ} (pos : 0 < x)
    (early : x ≤ registeredTrialThreshold k) (u : ℝ)
    (near : |u-1| ≤ x^(blockExponent k/2)/(1-x^(blockExponent k/2))) :
    2/3 ≤ u ∧ u ≤ 4/3 := by
  let t := blockExponent k/2
  have tp : 0 < t := half_pos (blockExponent_pos k)
  have room : x^t ≤ 1/4 := calc
    _ ≤ ((1/4:ℝ)^(t⁻¹))^t := Real.rpow_le_rpow pos.le early tp.le
    _ = (1/4:ℝ) := by
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/4:ℝ)),inv_mul_cancel₀ tp.ne',Real.rpow_one]
  have h : x^t/(1-x^t) ≤ 1/3 :=
    (div_le_iff₀ (by linarith only [room] : 0 < 1-x^t)).mpr (by linarith only [room])
  have both := abs_le.mp (near.trans h)
  constructor <;> linarith only [both.1,both.2]

#print axioms registered_trial_margin

variable {I K : Type*} [Fintype I] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem registered_trial_margin_price {s t : ℝ} (lower : t ≤ s) (upper : s ≤ 1-t)
    (x : ℝ) : min 0 x + t*|x| ≤ x*s := by
  rcases le_total 0 x with pos | neg
  · rw [min_eq_left pos,abs_of_nonneg pos,zero_add,mul_comm t]
    exact mul_le_mul_of_nonneg_left lower pos
  rw [min_eq_right neg,abs_of_nonpos neg]
  linarith only [mul_le_mul_of_nonpos_left upper neg]

def RegisteredTrialLoss (u : I → ℝ) (s : ℝ) (old live : ℝ × (I × Bool → ℝ)) : Prop :=
  let charge := registeredScalarMinimum live
  let debit := fun j => |live.2 (j,false)|/5
  let movement := fun j => (live.2 (j,true)-old.2 (j,true)) * (u j/2)
  0 < charge ∧
  charge + s + (∑ j, (debit j + |live.2 (j,true)|/3)) ≤ ∑ j, movement j ∧
  (∃ j, old.2 (j,true) < 0 ∧ (2/3) * old.2 (j,true) < live.2 (j,true))

/-- The old table is strictly inside both coordinate ranges. A separating
family for the replacement must spend the full reserve, including a
fixed fraction of both absolute slopes. At least one negative old price
loses strictly more than a third of its magnitude. -/
theorem registered_trial_loss (u : I → ℝ) (room : ∀ j, 2/3 ≤ u j ∧ u j ≤ 4/3)
    (s : ℝ) (ns : 0 ≤ s) (old live : ℝ × (I × Bool → ℝ))
    (c : old.1 = live.1) (same : ∀ j, old.2 (j,false) = live.2 (j,false))
    (paid : registeredScalarEval old (registeredTrialOld u) ≤ -s)
    (bad : 0 < registeredScalarMinimum live) : RegisteredTrialLoss u s old live := by
  unfold RegisteredTrialLoss
  intro charge debit movement
  let x := fun j => live.2 (j,false)
  let y := fun j => old.2 (j,true)
  let z := fun j => live.2 (j,true)
  let p := fun j => x j * ((4*u j-1)/7) + y j * (u j/2)
  let q := fun j => min 0 (x j) + min 0 (z j)
  have eq₀ : registeredScalarEval old (registeredTrialOld u) = live.1 + ∑ j, p j := by
    rw [registeredScalarEval,c,Fintype.sum_prod_type]
    apply congrArg (live.1 + ·)
    apply Finset.sum_congr rfl
    intro j _
    simp [Fintype.sum_bool,registeredTrialOld,p,x,y,same] <;> ring
  have eq₁ : registeredScalarMinimum live = live.1 + ∑ j, q j := by
    rw [registeredScalarMinimum,Fintype.sum_prod_type]
    apply congrArg (live.1 + ·)
    apply Finset.sum_congr rfl
    intro j _
    simp [Fintype.sum_bool,q,x,z] <;> ring
  rw [eq₀] at paid
  have first (j) : min 0 (x j) + (1/5)*|x j| ≤ x j * ((4*u j-1)/7) :=
    registered_trial_margin_price (by linarith only [(room j).1])
      (by linarith only [(room j).2]) _
  refine ⟨bad,?_,?_⟩
  · have sum : (∑ j, q j) + (∑ j, (debit j + |z j|/3)) ≤
        (∑ j, p j) + (∑ j, movement j) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      have next : min 0 (z j) + (1/3)*|z j| ≤ z j * (u j/2) :=
        registered_trial_margin_price (by linarith only [(room j).1])
          (by linarith only [(room j).2]) _
      change min 0 (x j) + min 0 (z j) + (|x j|/5 + |z j|/3) ≤
        x j * ((4*u j-1)/7) + y j * (u j/2) + (z j - y j) * (u j/2)
      linarith only [first j,next]
    change registeredScalarMinimum live + s + (∑ j, (debit j + |z j|/3)) ≤ _
    rw [eq₁]
    linarith only [paid,sum]
  by_contra miss
  have sum : (∑ j, q j) ≤ ∑ j, p j := by
    apply Finset.sum_le_sum
    intro j _
    have base : min 0 (x j) ≤ x j * ((4*u j-1)/7) := by
      linarith only [first j,abs_nonneg (x j)]
    apply add_le_add base
    rcases le_or_gt 0 (y j) with pos | neg
    · exact (min_le_left _ _).trans (mul_nonneg pos
        (by linarith only [(room j).1] : 0 ≤ u j/2))
    have un : z j ≤ (2/3)*y j := le_of_not_gt (fun more => miss ⟨j,neg,more⟩)
    refine (min_le_right _ _).trans (un.trans ?_)
    rw [mul_comm (2/3:ℝ)]
    exact mul_le_mul_of_nonpos_left (by linarith only [(room j).2]) neg.le
  rw [eq₁] at bad
  linarith only [bad,paid,ns,sum]

#print axioms registered_trial_loss

/-- Compare two installations against one and the same signed sample.
The shared zero endpoint gives equal offsets and frozen coefficients. -/
def RegisteredTrialDeficit (P : I → ℝ) (R Y Z : I → I → ℝ) (O : K → Set X)
    (A F B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (u : I → ℝ) : Prop :=
  let before := registeredTrialScalarRow P R Y O A F N w total
  let after := registeredTrialScalarRow P R Z O A B N w total
  ∃ (T : Finset (RegisteredTrialScalarProbe I O N V)) (α : ↥T → ℝ),
    T.card ≤ Fintype.card (I × Bool) + 1 ∧
    (∀ t, 0 ≤ α t) ∧ (∑ t, α t) = 1 ∧
    RegisteredTrialLoss u ((3/4)*(∑ t, α t * registeredTrialJetFlag t.val))
      (registeredScalarMix before T α) (registeredScalarMix after T α)

theorem registered_trial_deficit (P : I → ℝ) (R Y Z : I → I → ℝ) (O : K → Set X)
    (A F B : K → I → X → V) (N : ℕ) (w : Pos) (total : ℝ) (u : I → ℝ)
    (room : ∀ i, 2/3 ≤ u i ∧ u i ≤ 4/3)
    (solve : ∀ i, u i * P i = P i - ∑ j, u j * Y i j)
    (paid : ∀ i, WeightedJetBound N w (O i) (fun z => ∑ j, u j • F i j z) (total-3/4))
    (reg : ∀ i j z, z ∈ O i → ContDiffAt ℝ ∞ (F i j) z) :
    RegisteredTrialBarrier (registeredTrialExcess P R Z O A B N w total) →
    RegisteredTrialDeficit P R Y Z O A F B N w total u := by
  intro bad
  obtain ⟨T,α,size,nn,unit,sep⟩ := (registered_trial_scalar_dual P R Z O A B N w total).mp bad
  unfold RegisteredTrialDeficit
  intro before after
  refine ⟨T,α,size,nn,unit,registered_trial_loss u room _ ?_ _ _ ?_ ?_ ?_ sep⟩
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg ?_)
    intro t _
    refine mul_nonneg (nn t) ?_
    cases t.val <;> simp [registeredTrialJetFlag]
  · change (∑ t, α t * (before t.val).1) = ∑ t, α t * (after t.val).1
    apply Finset.sum_congr rfl
    intro t _
    rcases t.val with ⟨i,l⟩ | ⟨i,k,z,l⟩ <;> rfl
  · intro j
    change (∑ t, α t * (before t.val).2 (j,false)) =
      ∑ t, α t * (after t.val).2 (j,false)
    apply Finset.sum_congr rfl
    intro t _
    rcases t.val with ⟨i,l⟩ | ⟨i,k,z,l⟩ <;> rfl
  · simpa only [neg_mul] using
      registered_trial_old_reserve P R Y O A F N w total u solve paid reg T α nn unit

#print axioms registered_trial_deficit

end RegisteredTrialLoss


abbrev ReachedGaussianPartition.RegisteredTrialComparison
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
          stage grade rates cost W V Z (0:Fin 2).castSucc)) ∨
    RegisteredTrialDeficit B (D 0) Y (D 1) O (A 0) original (A 1) last v total u

theorem ReachedGaussianPartition.registered_trial_compare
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
    (∀ j, 2/3 ≤ u j ∧ u j ≤ 4/3) →
    (∀ i, u i * B i = B i - ∑ j, u j * Y i j) →
    (∀ i, WeightedJetBound last v (O i)
      ((E₀.registeredAggregateTarget R (seed frozen prim) u).chartRead i) (total-3/4)) →
    E₀.RegisteredTrialOutcome (codim:=codim) R dual basis order step atoms p q C par nextGrid
      N total grade rates cost phase wave →
    E₀.RegisteredTrialComparison (codim:=codim) R dual basis order step atoms p q C par nextGrid
      prim u N total grade rates cost phase wave := by
  intro x band width d a frozen I₀ loc c Family seed Hⱼ density response P K D
    B v last O A Y original room solve tight choice
  rcases choice with hit | bad
  · exact Or.inl hit
  refine Or.inr (registered_trial_deficit B (D 0) Y (D 1) O (A 0) original (A 1)
    last v total u room solve tight ?_ bad)
  intro i j z _
  exact ((seed frozen prim j).smooth i).contDiffAt

#print axioms ReachedGaussianPartition.registered_trial_compare

end RegisteredJointCharges
end ActualPaidPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
