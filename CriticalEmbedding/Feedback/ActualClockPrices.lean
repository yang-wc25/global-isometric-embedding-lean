import CriticalEmbedding.Feedback.ActualDensityTests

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

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredActualClockPricesRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M


local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)
local notation "Letter" => (ℕ⊕ℕ)

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

open GlobalEmbedding.Upgrade GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Metric Installation.NativeAccelerationJets GlobalEmbedding.Paper.SymmetricSquareNorms
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 31000
variable [DecidableEq L]

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

section RegisteredClockBase
set_option maxHeartbeats 22000000
abbrev RegisteredClockPair (r : ℕ) :=
  (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E (criticalDim r)) ×
  (CriticalEmbedding.E r →L[ℝ] CriticalEmbedding.E (criticalDim r))

/-- Ordered, before the symmetric stress read. -/
def registeredClockForm (a b : RegisteredClockPair n) : ChartForm X :=
  (1/2 : ℝ) • (CriticalEmbedding.NewBatch09.orderedGram a.1 b.1 +
    CriticalEmbedding.NewBatch09.orderedGram a.2 b.2)

/-- Demodulation acts on the full velocity. This identity does not
differentiate a clock, even if the chosen clock depends on position. -/
theorem registered_clock_real_gram {W : QuarticWeight n M} (T : WeightCarrierTable W)
    (ob : OpenPartialHomeomorph M X) (z : X) (l : Fin W.count) :
    let a := fullIntegerVelocityOperators T ob z (some l)
    chartTensorField ob (physicalHermitianMeanTensor (W.realField l) (W.imagField l)).val z =
      registeredClockForm a a := by
  intro a
  let c := (T.phase l z)⁻¹
  have unit : c.re*c.re + c.im*c.im = 1 := by
    have norm : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_inv,T.unit,inv_one]
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm,one_pow]
  have rotate (x y s t : Y) :
      (1/2 : ℝ)*(inner ℝ x s + inner ℝ y t) =
        (1/2 : ℝ)*(inner ℝ (c.re • x - c.im • y) (c.re • s - c.im • t) +
          inner ℝ ((-c.im) • x - c.re • y) ((-c.im) • s - c.re • t)) := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    linear_combination -((inner ℝ x s + inner ℝ y t)/2) * unit
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact rotate (weightChartVelocity ob (W.realField l) z u)
    (weightChartVelocity ob (W.imagField l) z u)
    (weightChartVelocity ob (W.realField l) z v)
    (weightChartVelocity ob (W.imagField l) z v)

#print axioms registered_clock_real_gram


end RegisteredClockBase

section RegisteredShiftClocks

set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

private theorem registered_clock_form_apply (a b : RegisteredClockPair n) (v w : X) :
    registeredClockForm a b v w =
      (1/2 : ℝ) * (inner ℝ (a.1 v) (b.1 w) + inner ℝ (a.2 v) (b.2 w)) := rfl

private theorem registered_clock_cross_apply (a b : RegisteredClockPair n) (u v : X) :
    registeredClockForm (a+b) (a-b) u v =
      (1/2 : ℝ)*(inner ℝ (a.1 u+b.1 u) (a.1 v-b.1 v) +
        inner ℝ (a.2 u+b.2 u) (a.2 v-b.2 v)) := rfl

/-- The single ordered product suffices after the stress read. Its
skew part is not discarded before the read. -/
theorem registered_clock_factor (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (a b : RegisteredClockPair n) :
    integerFeedbackStressRead j (registeredClockForm a a - registeredClockForm b b) =
      integerFeedbackStressRead j (registeredClockForm (a+b) (a-b)) := by
  apply mean_stress_read_ext j
  intro u v
  rw [integerFeedbackStressRead_product,integerFeedbackStressRead_product]
  rw [registered_clock_cross_apply,registered_clock_cross_apply]
  simp only [ContinuousLinearMap.sub_apply,registered_clock_form_apply,inner_add_left,inner_sub_right]
  rw [real_inner_comm (a.1 v) (b.1 u),real_inner_comm (b.1 v) (a.1 u),
    real_inner_comm (a.2 v) (b.2 u),real_inner_comm (b.2 v) (a.2 u)]
  ring

#print axioms registered_clock_factor

private theorem registered_clock_read_diag (j : S ≃ₗ[ℝ] SymmetricSquare X) (A : ChartForm X) :
    integerFeedbackStressRead j A = 0 ↔ ∀ v, A v v = 0 := by
  constructor
  · intro h v
    have hv := integerFeedbackStressRead_product j A v v
    rw [h,ContinuousLinearMap.zero_apply] at hv
    linarith
  · intro h
    apply mean_stress_read_ext j
    intro v w
    rw [integerFeedbackStressRead_product,ContinuousLinearMap.zero_apply]
    have pair := h (v+w)
    simp only [map_add,ContinuousLinearMap.add_apply,h v,h w] at pair
    linarith

def registeredClockEnergy (a : RegisteredClockPair n) (v : X) : ℝ :=
  ‖a.1 v‖^2 + ‖a.2 v‖^2

private theorem registered_clock_energy_diff (a b : RegisteredClockPair n) (v : X) :
    registeredClockForm (a+b) (a-b) v v =
      (registeredClockEnergy a v - registeredClockEnergy b v)/2 := by
  rw [registered_clock_cross_apply]
  simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq,registeredClockEnergy]
  rw [real_inner_comm (a.1 v) (b.1 v),real_inner_comm (a.2 v) (b.2 v)]
  ring

/-- An exact zero-order obstruction. All occurrences are summed
before testing, so this also allows cancellations between cells. -/
theorem registered_clock_energy_iff {I : Type*} [Fintype I]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (A B : I → RegisteredClockPair n) :
    integerFeedbackStressRead j (∑ l, registeredClockForm (A l+B l) (A l-B l)) = 0 ↔
      ∀ v, (∑ l, registeredClockEnergy (A l) v) = ∑ l, registeredClockEnergy (B l) v := by
  rw [registered_clock_read_diag]
  apply forall_congr'
  intro v
  simp only [ContinuousLinearMap.sum_apply,registered_clock_energy_diff,← Finset.sum_div,
    Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

#print axioms registered_clock_energy_iff

/-- Both real operators are measured on the receiving window. -/
abbrev RegisteredClockJet (m : ℕ) (δ : Pos) (O : Set X) (A : X → RegisteredClockPair n)
    (K : ℝ) : Prop :=
  ForcingJet m δ O O (fun y => (A y).1) K ∧ ForcingJet m δ O O (fun y => (A y).2) K

theorem registered_clock_form_jet (m : ℕ) (δ : Pos) (O : Set X) (op : IsOpen O)
    (A B : X → RegisteredClockPair n) (K J : ℝ)
    (a : RegisteredClockJet m δ O A K) (b : RegisteredClockJet m δ O B J) :
    ForcingJet m δ O O (fun y => registeredClockForm (A y) (B y)) (2^m*K*J) := by
  let gram := CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=Y)
  have one : ‖gram‖ ≤ 1 := CriticalEmbedding.NewBatch09.norm_orderedGram_le_one
  have h := ForcingJet.scale op Subset.rfl (1/2 : ℝ) (ForcingJet.add op Subset.rfl
    (ForcingJet.bilinear op Subset.rfl gram one a.1 b.1)
    (ForcingJet.bilinear op Subset.rfl gram one a.2 b.2))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    show (1/2:ℝ)*(2^m*K*J+2^m*K*J) = 2^m*K*J by ring] at h
  exact h

#print axioms registered_clock_form_jet

/-- The read is priced once after summation. The second factor is
a signed velocity difference and need not be bounded by a triangle
estimate on the two unaligned velocities. -/
theorem registered_clock_shift_price {I : Type*} [Fintype I]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (m : ℕ) (δ : Pos) (O : Set X) (op : IsOpen O)
    (A B : I → X → RegisteredClockPair n) (K J : I → ℝ)
    (plus : ∀ l, RegisteredClockJet m δ O (A l+B l) (K l))
    (minus : ∀ l, RegisteredClockJet m δ O (A l-B l) (J l)) :
    registeredWindowCost m δ O (fun y => integerFeedbackStressRead j
      (∑ l, registeredClockForm (A l y+B l y) (A l y-B l y))) ≤
      ‖integerFeedbackStressRead j‖ * ∑ l, 2^m*K l*J l := by
  have jet := ForcingJet.linear op Subset.rfl (integerFeedbackStressRead j)
    (ForcingJet.sum op Subset.rfl Finset.univ
      (fun l y => registeredClockForm (A l y+B l y) (A l y-B l y))
      (fun l => 2^m*K l*J l) (fun l _ =>
        registered_clock_form_jet m δ O op (A l+B l) (A l-B l) (K l) (J l)
          (plus l) (minus l)))
  unfold registeredWindowCost
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro c hc
  rcases hc with rfl | ⟨k,hk,z,hz,rfl⟩
  · exact jet.budget.2.1
  exact jet.budget.2.2 k hk z hz

#print axioms registered_clock_shift_price

set_option maxHeartbeats 38000000 in
/-- Compare the actual old-gain tables before changing any gains.
Use independent clocks on the two tables. Equality of the row forces
equality of the total directional energies in every clock, including
the unmodulated one. -/
theorem ReachedGaussianPartition.registered_shift_clocks
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (nn : ∀ j, 0 ≤ u j)
    (i : ↥E₀.labels) :
    let Family := ∀ j : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R j step)) →
      GlobalSamplingPrimary ((R j.val).packet.commonBody) n M
    let flat := fun U : Family => originalSiteLatticeWeight atoms
      (fun j l => (U j l).reweight (fun _ => u ⟨j,l⟩)) (fun _ => (d:ℝ)^2)
    let e := site.chart (owner i.val)
    ∀ (T : WeightCarrierTable (flat F)) (D : WeightCarrierTable (flat G)),
      let A := fun (l : Fin (flat F).count) (y : X) => fullIntegerVelocityOperators T e y (some l)
      let B := fun (l : Fin (flat F).count) (y : X) => fullIntegerVelocityOperators D e y (some l)
      let field := E₀.registeredShiftRead R order step atoms F G u i
      let O := (E₀.equation R i).domain
      let j := (E₀.equation R i).stress
      let same := fun y => ∀ v, (∑ l, registeredClockEnergy (A l y) v) =
        ∑ l, registeredClockEnergy (B l y) v
      field = (fun y => integerFeedbackStressRead j
        (∑ l, registeredClockForm (A l y+B l y) (A l y-B l y))) ∧
      (∀ y, field y = 0 ↔ same y) ∧
      ((∀ y ∈ O, same y) → ∀ (m : ℕ) (δ : Pos), registeredWindowCost m δ O field = 0) ∧
      ∀ (m : ℕ) (δ : Pos) (K J : Fin (flat F).count → ℝ),
        (∀ l, RegisteredClockJet m δ O (A l+B l) (K l)) →
        (∀ l, RegisteredClockJet m δ O (A l-B l) (J l)) →
        registeredWindowCost m δ O field ≤ ‖integerFeedbackStressRead j‖ * ∑ l, 2^m*K l*J l := by
  intro Family flat e T D A B field O j same
  have eq : field = fun y => integerFeedbackStressRead j
      (∑ l, registeredClockForm (A l y+B l y) (A l y-B l y)) := by
    have raw := E₀.registered_shift_flat_slots R order step d atoms F G u nn i
    refine raw.trans ?_
    funext y
    change integerFeedbackStressRead j (∑ l : Fin (flat F).count,
      (chartTensorField e (physicalHermitianMeanTensor
          ((flat F).realField l) ((flat F).imagField l)).val y -
       chartTensorField e (physicalHermitianMeanTensor
          ((flat G).realField l) ((flat G).imagField l)).val y)) = _
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [registered_clock_real_gram T e y l,registered_clock_real_gram D e y l]
    exact registered_clock_factor j (A l y) (B l y)
  have iff₀ (y : X) : field y = 0 ↔ same y := by
    rw [eq]
    exact registered_clock_energy_iff j (fun l => A l y) (fun l => B l y)
  have op : IsOpen O := (E₀.equation R i).openDomain
  refine ⟨eq,iff₀,?_,?_⟩
  · intro agree m δ
    have vanishes : EqOn field (0 : X → StrongDual ℝ S) O :=
      fun y hy => (iff₀ y).mpr (agree y hy)
    have free : ForcingJet m δ O O field 0 :=
      ForcingJet.congr op Subset.rfl ForcingJet.zero vanishes
    refine le_antisymm ?_ (registered_window_cost_nonneg _ _ _ _)
    unfold registeredWindowCost
    apply csSup_le ⟨0,Set.mem_insert _ _⟩
    intro c hc
    rcases hc with rfl | ⟨k,hk,z,hz,rfl⟩
    · exact le_rfl
    exact free.budget.2.2 k hk z hz
  · intro m δ K J p q
    rw [eq]
    exact registered_clock_shift_price j m δ O op A B K J p q

#print axioms ReachedGaussianPartition.registered_shift_clocks

end RegisteredShiftClocks

section RegisteredPaidClockPrices

set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 30000

/-- Select occurrences of the installed physical fields before reading their
Gram. The set need not distinguish equal angles. -/
def registeredClockSubGram {d : ℕ} (F H : Fin d → M → Y)
    (ob : OpenPartialHomeomorph M X) (A : Finset (Fin d)) (y : X) : ChartForm X :=
  ∑ l ∈ A, chartTensorField ob (physicalHermitianMeanTensor (F l) (H l)).val y

/-- Each occurrence contributes its own squared velocity fee.
No pairs of distinct occurrences are introduced. -/
theorem registered_clock_table_jet {W : QuarticWeight n M} {T : WeightCarrierTable W}
    {ob : OpenPartialHomeomorph M X} {m : ℕ} {w : Pos} {O Z : Set X}
    {fee : Option (Fin W.count) → ℝ} (op : IsOpen O) (inside : Z ⊆ O)
    (rows : FullVelocityJetTable T ob m w O Z fee) (A : Finset (Fin W.count)) :
    ForcingJet m w O Z (registeredClockSubGram W.realField W.imagField ob A)
      (∑ l ∈ A, 2^m * (fee (some l))^2) := by
  let gram := CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=Y)
  have one : ‖gram‖ ≤ 1 := CriticalEmbedding.NewBatch09.norm_orderedGram_le_one
  refine ForcingJet.sum op inside A (fun l =>
    chartTensorField ob (physicalHermitianMeanTensor (W.realField l) (W.imagField l)).val)
    (fun l => 2^m * (fee (some l))^2) ?_
  intro l _
  obtain ⟨a,b⟩ := rows (some l)
  have jet := ForcingJet.scale op inside (1/2:ℝ) (ForcingJet.add op inside
    (ForcingJet.bilinear op inside gram one a a) (ForcingJet.bilinear op inside gram one b b))
  have factor (p : ℝ) : |(1/2:ℝ)|*(2^m*p*p + 2^m*p*p) = 2^m*p^2 := by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring
  rw [factor] at jet
  apply ForcingJet.congr op inside jet
  intro y _
  exact registered_clock_real_gram T ob y l

#print axioms registered_clock_table_jet

variable {phase : Key → M → ℝ} {wave : Key → ℝ}

/-- Apply the installed replacement receipts to any subfamily of the
actual new table. The only count is the number of elements of that
subfamily meeting the physical point. The zero mean is kept free. -/
theorem registered_paid_clock_subgram (W : Weight) (zero : W.weight.mean = 0)
    (source : Fin W.weight.count → L) (F H : Fin W.weight.count → M → Y)
    (sf : ∀ l, ContMDiff IM 𝓘(ℝ,Y) ∞ (F l)) {J : ℕ} {v : Pos} {bill : ℝ}
    (rows : RegisteredFineReplacementRows site phase wave W source F H sf J v bill)
    (m : ℕ) (order : m+1 ≤ J) (w : Pos) (small : (w:ℝ) ≤ 1)
    (o : L) (z : X) (hz : z ∈ site.obs o) :
    let ob := site.chart o
    let value := registeredFineObserverFee site m v w bill
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ob.target ∧
      ∀ A : Finset (Fin W.weight.count),
        ForcingJet m w O {z} (registeredClockSubGram F H ob A)
          (((registeredFineReplaceActive A F H (ob.symm z)).card:ℝ) * (2^m*value^2)) := by
  intro ob value
  let x := ob.symm z
  let q := registeredFineReplaceFees Finset.univ F H x 0 value
  obtain ⟨_,O,op,hit,inside,paid⟩ := registered_fine_replace_all
    (site:=site) (phase:=phase) (wave:=wave) W zero source F H sf rows m order w small o z hz
  refine ⟨O,op,hit,inside,?_⟩
  intro A
  have jet := registered_clock_table_jet op (Set.singleton_subset_iff.mpr hit) paid A
  have fee (i : Fin W.weight.count) : q (some i) =
      if x ∈ tsupport (F i) ∪ tsupport (H i) then value else 0 := by
    simp [q,registeredFineReplaceFees,Option.elim']
  have pr : (∑ i ∈ A, 2^m*(q (some i))^2) =
      (((registeredFineReplaceActive A F H x).card:ℝ) * (2^m*value^2)) := by
    calc
      _ = ∑ _i ∈ registeredFineReplaceActive A F H x, (2^m*value^2 : ℝ) := by
        unfold registeredFineReplaceActive
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        rw [fee]
        split <;> simp
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  change ForcingJet m w O {z} (registeredClockSubGram F H ob A)
    (((registeredFineReplaceActive A F H x).card:ℝ) * (2^m*value^2))
  rw [← pr]
  refine ForcingJet.congr op (Set.singleton_subset_iff.mpr hit) jet ?_
  intro y _
  simp only [registeredClockSubGram,registeredFineReplace,Finset.mem_univ,if_true]

#print axioms registered_paid_clock_subgram

/-- The old and fresh tables are estimated on the same germ, with
one cost per occurrence on each side. The old paid sum is retained
for comparison with its original forcing rate. -/
theorem registered_paid_clock_change (W : Weight) (zero : W.weight.mean = 0)
    (source : Fin W.weight.count → L) (F H : Fin W.weight.count → M → Y)
    (sf : ∀ l, ContMDiff IM 𝓘(ℝ,Y) ∞ (F l)) {J : ℕ} {v : Pos} {bill : ℝ}
    (rows : RegisteredFineReplacementRows site phase wave W source F H sf J v bill)
    (m : ℕ) (order : m+1 ≤ J) (w : Pos) (small : (w:ℝ) ≤ 1)
    (o : L) (z : X) (hz : z ∈ site.obs o) {rate : ForcingSeedRate} {loss : ℝ}
    (old : (site.withMaterialPhases phase wave).observedVelocityWindow W o m w rate loss 0 z) :
    let ob := site.chart o
    let value := registeredFineObserverFee site m v w bill
    ∃ (O : Set X) (fee : Option (Fin W.weight.count) → ℝ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ ob.target ∧ (∀ t, 0 ≤ fee t) ∧
      rate.Pays site.amplitude site.δ loss 0 (∑ t, fee t) ∧
      ∀ A : Finset (Fin W.weight.count),
        ForcingJet m w O {z} (registeredClockSubGram W.weight.realField W.weight.imagField ob A -
          registeredClockSubGram F H ob A)
          ((∑ l ∈ A, 2^m*(fee (some l))^2) +
            ((registeredFineReplaceActive A F H (ob.symm z)).card:ℝ) * (2^m*value^2)) := by
  intro ob value
  obtain ⟨U,fee,opU,zu,tu,bank,rateOK⟩ := old
  obtain ⟨V,opV,zv,tv,fresh⟩ := registered_paid_clock_subgram
    W zero source F H sf rows m order w small o z hz
  refine ⟨U ∩ V,fee,opU.inter opV,⟨zu,zv⟩,inter_subset_right.trans tv,
    fun t => (bank t).1.budget.2.1,rateOK,?_⟩
  intro A
  have pre := registered_clock_table_jet opU (Set.singleton_subset_iff.mpr zu) bank A
  have now := fresh A
  exact ForcingJet.sub (opU.inter opV) (Set.singleton_subset_iff.mpr ⟨zu,zv⟩)
    (pre.restrict_domain inter_subset_left) (now.restrict_domain inter_subset_right)

#print axioms registered_paid_clock_change

set_option maxHeartbeats 86000000 in
/-- Same old gain on both primary families. The price follows from
the previously purchased old window and the whole-table certificate
of the realized replacement. No estimate on the difference is assumed. -/
theorem ReachedGaussianPartition.registered_paid_shift_point
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (nn : ∀ j, 0 ≤ u j)
    (i : ↥E₀.labels) :
    let Family := ∀ j : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R j step)) →
      GlobalSamplingPrimary ((R j.val).packet.commonBody) n M
    let flat := fun U : Family => originalSiteLatticeWeight atoms
      (fun j l => (U j l).reweight (fun _ => u ⟨j,l⟩)) (fun _ => (d:ℝ)^2)
    let e := site.chart (owner i.val)
    let W : Weight := ⟨flat F,sampledPrimaryLabel⟩
    let A := (flat G).realField
    let B := (flat G).imagField
    ∀ (source : Fin W.weight.count → L) (J : ℕ) (bill : ℝ),
      RegisteredFineReplacementRows site phase wave W source A B (flat G).realSmooth J d bill →
      ∀ (m : ℕ), m+1 ≤ J → ∀ (w : Pos), (w:ℝ) ≤ 1 →
      ∀ z ∈ site.obs (owner i.val), ∀ (rate : ForcingSeedRate) (loss : ℝ),
      (site.withMaterialPhases phase wave).observedVelocityWindow W (owner i.val) m w rate loss 0 z →
      let fresh := registeredFineObserverFee site m d w bill
      let active := registeredFineReplaceActive Finset.univ A B (e.symm z)
      let read := integerFeedbackStressRead (E₀.equation R i).stress
      ∃ fee : Option (Fin W.weight.count) → ℝ, (∀ t, 0 ≤ fee t) ∧
        rate.Pays site.amplitude site.δ loss 0 (∑ t, fee t) ∧
        ∀ k ≤ m, (w:ℝ)^k * ‖iteratedFDeriv ℝ k
          (E₀.registeredShiftRead R order step atoms F G u i) z‖ ≤
          ‖read‖ * ((∑ l : Fin W.weight.count, 2^m*(fee (some l))^2) +
            (active.card:ℝ) * (2^m*fresh^2)) := by
  intro Family flat e W A B source J bill rows m order₀ w small z hz rate loss prior fresh active read
  obtain ⟨O,fee,op,hit,_,nnfee,budget,measured⟩ := registered_paid_clock_change
    (site:=site) (phase:=phase) (wave:=wave) W rfl source A B (flat G).realSmooth rows
    m order₀ w small (owner i.val) z hz prior
  let before := registeredClockSubGram W.weight.realField W.weight.imagField e Finset.univ
  let after := registeredClockSubGram A B e Finset.univ
  have eq : E₀.registeredShiftRead R order step atoms F G u i = read ∘ (before - after) := by
    have raw := E₀.registered_shift_flat_slots R order step d atoms F G u nn i
    refine raw.trans ?_
    funext y
    change read (∑ l : Fin (flat F).count,
      (chartTensorField e (physicalHermitianMeanTensor
        ((flat F).realField l) ((flat F).imagField l)).val y -
       chartTensorField e (physicalHermitianMeanTensor
        ((flat G).realField l) ((flat G).imagField l)).val y)) = _
    rw [Finset.sum_sub_distrib]
    <;> rfl
  have jet := ForcingJet.linear op (Set.singleton_subset_iff.mpr hit) read
    (measured Finset.univ)
  refine ⟨fee,nnfee,budget,?_⟩
  intro k hk
  rw [eq]
  exact jet.budget.2.2 k hk z (Set.mem_singleton z)

#print axioms ReachedGaussianPartition.registered_paid_shift_point

private theorem registered_clock_paid_squares {d : ℕ} (fee : Option (Fin d) → ℝ)
    (nn : ∀ t, 0 ≤ fee t) (m : ℕ) {cap : ℝ} (paid : ∑ t, fee t ≤ cap) :
    ∑ l : Fin d, 2^m*(fee (some l))^2 ≤ 2^m*cap^2 := by
  have pos : 0 ≤ cap := (Finset.sum_nonneg (fun t _ => nn t)).trans paid
  have onlySome : ∑ l : Fin d, fee (some l) ≤ cap := by
    rw [Fintype.sum_option] at paid
    exact (le_add_of_nonneg_left (nn none)).trans paid
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ l : Fin d, fee (some l) * cap := by
      apply Finset.sum_le_sum
      intro l _
      have below := (Finset.single_le_sum (f:=fee) (fun i _ => nn i)
        (Finset.mem_univ (some l))).trans paid
      rw [sq]
      exact mul_le_mul_of_nonneg_left below (nn _)
    _ = (∑ l : Fin d, fee (some l))*cap := by rw [Finset.sum_mul]
    _ ≤ cap^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right onlySome pos

set_option maxHeartbeats 90000000 in
/-- Uniform old-gain shift price at any common paid order and width.
One factor of the actual observer fee is charged for the fresh
diagonal in addition to the original paid sum of active fees. -/
theorem ReachedGaussianPartition.registered_paid_shift_window
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (nn : ∀ j, 0 ≤ u j)
    (i : ↥E₀.labels) :
    let Family := ∀ j : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R j step)) →
      GlobalSamplingPrimary ((R j.val).packet.commonBody) n M
    let flat := fun U : Family => originalSiteLatticeWeight atoms
      (fun j l => (U j l).reweight (fun _ => u ⟨j,l⟩)) (fun _ => (d:ℝ)^2)
    let e := site.chart (owner i.val)
    let W : Weight := ⟨flat F,sampledPrimaryLabel⟩
    let A := (flat G).realField
    let B := (flat G).imagField
    ∀ (source : Fin W.weight.count → L) (J : ℕ) (bill : ℝ),
      RegisteredFineReplacementRows site phase wave W source A B (flat G).realSmooth J d bill →
      ∀ (m : ℕ), m+1 ≤ J → ∀ (w : Pos), (w:ℝ) ≤ 1 →
      ∀ (old fresh : ForcingSeedRate) (loss : ℝ),
      let R₀ := (E₀.equation R i).domain
      let unitPrice := registeredFineObserverFee site m d w bill
      let active := fun z => registeredFineReplaceActive Finset.univ A B (e.symm z)
      let read := integerFeedbackStressRead (E₀.equation R i).stress
      R₀ ⊆ site.obs (owner i.val) →
      (∀ z ∈ site.obs (owner i.val),
        (site.withMaterialPhases phase wave).observedVelocityWindow W (owner i.val) m w old loss 0 z) →
      (∀ z ∈ site.obs (owner i.val), fresh.Pays site.amplitude site.δ loss 0
        (((active z).card:ℝ) * unitPrice)) →
      registeredWindowCost m w R₀ (E₀.registeredShiftRead R order step atoms F G u i) ≤
        ‖read‖ * (2^m*(old.value site.amplitude site.δ loss 0)^2 +
          2^m * fresh.value site.amplitude site.δ loss 0 * |unitPrice|) := by
  intro Family flat e W A B source J bill rows m order₀ w small old fresh loss R₀ unitPrice active
    read inside bank budget
  unfold registeredWindowCost
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro t ht
  rcases ht with rfl | ⟨k,hk,z,hz,rfl⟩
  · have pos : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
    have nn₁ := fresh.value_nonneg site.positive.le pos loss 0
    positivity
  have hit := inside hz
  obtain ⟨fee,nf,paid,point⟩ := E₀.registered_paid_shift_point R order step d atoms F G u nn i
    source J bill rows m order₀ w small z hit old loss (bank z hit)
  have cost := budget z hit
  refine (point k hk).trans (mul_le_mul_of_nonneg_left
    (add_le_add (registered_clock_paid_squares fee nf m paid.bound) ?_) (norm_nonneg _))
  change ((active z).card:ℝ) * (2^m*unitPrice^2) ≤ _
  calc
    _ = 2^m * (((active z).card:ℝ)*unitPrice) * unitPrice := by ring
    _ ≤ 2^m * (((active z).card:ℝ)*unitPrice) * |unitPrice| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (by positivity) cost.nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cost.bound (by positivity)) (abs_nonneg _)

#print axioms ReachedGaussianPartition.registered_paid_shift_window

end RegisteredPaidClockPrices

section RegisteredRawVelocity

set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 30000

/-- The measured two-quadrature price at one point. The two clocks
may be read at any order once their smooth germs have been purchased. -/
def registeredRawClockCost (m : ℕ) (w : Pos) (z : X)
    (A : X → RegisteredClockPair n) : ℝ :=
  max (registeredWindowCost m w {z} (fun y => (A y).1))
      (registeredWindowCost m w {z} (fun y => (A y).2))

/-- Flipping both signs of a real and imaginary pair leaves the diagonal
unchanged. Choose the closer sign separately at each test point. -/
def registeredRawClockGap (m : ℕ) (w : Pos) (z : X)
    (A B : X → RegisteredClockPair n) : ℝ :=
  min (registeredRawClockCost m w z (A-B)) (registeredRawClockCost m w z (A+B))

private theorem registered_raw_clock_quote {m : ℕ} {w : Pos} {O : Set X} {z : X}
    (op : IsOpen O) (hit : z ∈ O) (A : X → RegisteredClockPair n)
    (s₁ : ContDiffOn ℝ ∞ (fun y => (A y).1) O)
    (s₂ : ContDiffOn ℝ ∞ (fun y => (A y).2) O) :
    let priced := fun p => ForcingJet m w O {z} (fun y => (A y).1) p ∧
      ForcingJet m w O {z} (fun y => (A y).2) p
    let price := registeredRawClockCost m w z A
    0 ≤ price ∧ priced price ∧ ∀ p, priced p → price ≤ p := by
  intro priced price
  have a := registered_window_jet m w {z} O _ isCompact_singleton op
    (Set.singleton_subset_iff.mpr hit) s₁
  have b := registered_window_jet m w {z} O _ isCompact_singleton op
    (Set.singleton_subset_iff.mpr hit) s₂
  exact ⟨a.1.budget.2.1.trans (le_max_left _ _),
    ⟨a.1.increase (le_max_left _ _),b.1.increase (le_max_right _ _)⟩,
    fun p h => max_le (a.2 p h.1) (b.2 p h.2)⟩

/-- The old high order table pays the large factor. Only a smooth germ
is used from the new table, even when m exceeds the purchased order of
the Hermite replacement. The gap is an actual singleton jet price. -/
private theorem registered_raw_clock_slot {m : ℕ} {w : Pos} {O : Set X} {z : X}
    (op : IsOpen O) (hit : z ∈ O) (A B : X → RegisteredClockPair n)
    {fee : ℝ} (a : ForcingJet m w O {z} (fun y => (A y).1) fee)
    (b : ForcingJet m w O {z} (fun y => (A y).2) fee)
    (s₁ : ContDiffOn ℝ ∞ (fun y => (B y).1) O)
    (s₂ : ContDiffOn ℝ ∞ (fun y => (B y).2) O) :
    let gap := registeredRawClockGap m w z A B
    0 ≤ gap ∧ ForcingJet m w O {z} (fun y => registeredClockForm (A y+B y) (A y-B y))
      (2^m * ((fee+fee)+gap) * gap) := by
  intro gap
  have inside : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr hit
  let p := registeredRawClockCost m w z (A+B)
  let q := registeredRawClockCost m w z (A-B)
  have hp := registered_raw_clock_quote (m:=m) (w:=w) op hit (A+B)
    (a.smooth.add s₁) (b.smooth.add s₂)
  have hq := registered_raw_clock_quote (m:=m) (w:=w) op hit (A-B)
    (a.smooth.sub s₁) (b.smooth.sub s₂)
  have left : p ≤ (fee+fee)+q := by
    apply hp.2.2
    rw [show A+B = (A+A)-(A-B) by abel]
    exact ⟨ForcingJet.sub op inside (ForcingJet.add op inside a a) hq.2.1.1,
      ForcingJet.sub op inside (ForcingJet.add op inside b b) hq.2.1.2⟩
  have right : q ≤ (fee+fee)+p := by
    apply hq.2.2
    rw [show A-B = (A+A)-(A+B) by abel]
    exact ⟨ForcingJet.sub op inside (ForcingJet.add op inside a a) hp.2.1.1,
      ForcingJet.sub op inside (ForcingJet.add op inside b b) hp.2.1.2⟩
  have cap : p*q ≤ ((fee+fee)+gap)*gap := by
    change p*q ≤ ((fee+fee)+min q p)*min q p
    rcases le_total q p with le|le
    · rw [min_eq_left le]
      exact mul_le_mul_of_nonneg_right left hq.1
    · rw [min_eq_right le,mul_comm p q]
      exact mul_le_mul_of_nonneg_right right hp.1
  let gram := CriticalEmbedding.NewBatch09.orderedGram («X»:=X) («H»:=Y)
  have one : ‖gram‖ ≤ 1 := CriticalEmbedding.NewBatch09.norm_orderedGram_le_one
  have jet := ForcingJet.scale op inside (1/2:ℝ) (ForcingJet.add op inside
    (ForcingJet.bilinear op inside gram one hp.2.1.1 hq.2.1.1)
    (ForcingJet.bilinear op inside gram one hp.2.1.2 hq.2.1.2))
  refine ⟨le_min hq.1 hp.1,jet.increase ?_⟩
  change |(1/2:ℝ)| * (2^m*p*q + 2^m*p*q) ≤ _
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  calc
    _ = 2^m*(p*q) := by ring
    _ ≤ 2^m*(((fee+fee)+gap)*gap) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by ring

/-- The old observed rate controls the linear term against the largest
single change. The quadratic term retains its actual sum of squares. -/
private theorem registered_raw_clock_sum {d m : ℕ} (fee : Option (Fin d) → ℝ)
    (nn : ∀ t, 0 ≤ fee t) {old : ℝ} (paid : ∑ t, fee t ≤ old)
    (gap : Fin d → ℝ) {peak : ℝ} (nonneg : 0 ≤ peak) (cap : ∀ l, gap l ≤ peak) :
    (∑ l, 2^m * ((fee (some l)+fee (some l))+gap l) * gap l) ≤
      2^m * (2*old*peak + ∑ l, (gap l)^2) := by
  have onlySome : ∑ l : Fin d, fee (some l) ≤ old := by
    rw [Fintype.sum_option] at paid
    exact (le_add_of_nonneg_left (nn none)).trans paid
  calc
    _ ≤ ∑ l, 2^m * (2*fee (some l)*peak + (gap l)^2) := by
      apply Finset.sum_le_sum
      intro l _
      have bound := mul_le_mul_of_nonneg_left (cap l)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (nn (some l)))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [bound]
    _ = 2^m*(2*(∑ l, fee (some l))*peak + ∑ l, (gap l)^2) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left onlySome
        (by norm_num : (0:ℝ) ≤ 2)) nonneg) le_rfl) (by positivity)

/-- A sufficient uniform velocity tolerance, also defined for an empty
table and when the stress read has zero norm. -/
def registeredRawTolerance (m d : ℕ) (read old limit : ℝ) : ℝ :=
  min 1 (limit / (1+read*(2^m * (2*old+(d:ℝ)))))

/-- Two tests on the actual unpaired table. The first retains the sum
of squares, the second only needs a scalar threshold per occurrence. -/
def RegisteredRawShiftQuote {d : ℕ} (m : ℕ) (w : Pos) (O : Set X)
    (gap : X → Fin d → ℝ) (read old : ℝ) (field : X → StrongDual ℝ S) : Prop :=
  let price := fun z peak => read * (2^m * (2*old*peak + ∑ l, (gap z l)^2))
  (∀ z ∈ O, (∀ l, 0 ≤ gap z l) ∧
    ∀ peak : ℝ, 0 ≤ peak → (∀ l, gap z l ≤ peak) →
    ∀ k ≤ m, (w:ℝ)^k * ‖iteratedFDeriv ℝ k field z‖ ≤ price z peak) ∧
  ∀ limit : ℝ, 0 ≤ limit →
    ((∀ z ∈ O, ∃ peak : ℝ, 0 ≤ peak ∧ (∀ l, gap z l ≤ peak) ∧ price z peak ≤ limit) ∨
     (∀ z ∈ O, ∀ l, gap z l ≤ registeredRawTolerance m d read old limit)) →
    registeredWindowCost m w O field ≤ limit

private theorem registered_raw_quote {d m : ℕ} {w : Pos} {O : Set X}
    {gap : X → Fin d → ℝ} {read old : ℝ} {field : X → StrongDual ℝ S}
    (nr : 0 ≤ read) (no : 0 ≤ old)
    (point : ∀ z ∈ O, (∀ l, 0 ≤ gap z l) ∧
      ∀ peak : ℝ, 0 ≤ peak → (∀ l, gap z l ≤ peak) →
      ∀ k ≤ m, (w:ℝ)^k * ‖iteratedFDeriv ℝ k field z‖ ≤
        read * (2^m * (2*old*peak + ∑ l, (gap z l)^2))) :
    RegisteredRawShiftQuote m w O gap read old field := by
  refine ⟨point,?_⟩
  intro limit nl test
  apply registered_contract_limit _ _ _ _ _ nl
  intro k hk z hz
  apply sub_nonpos.mpr
  rcases test with priced|each
  · obtain ⟨peak,np,cap,total⟩ := priced z hz
    exact ((point z hz).2 peak np cap k hk).trans total
  let factor := read*(2^m*(2*old+(d:ℝ)))
  let ε := registeredRawTolerance m d read old limit
  have nf : 0 ≤ factor := by dsimp only [factor]; positivity
  have denom : 0 < 1+factor := add_pos_of_pos_of_nonneg one_pos nf
  have ne : 0 ≤ ε := le_min zero_le_one (div_nonneg nl denom.le)
  have small : ε ≤ 1 := min_le_left _ _
  have fit : ε ≤ limit / (1+factor) := min_le_right _ _
  have total : (∑ l, (gap z l)^2) ≤ (d:ℝ)*ε := by
    calc
      _ ≤ ∑ _l : Fin d, ε := by
        apply Finset.sum_le_sum
        intro l _
        have lo := (point z hz).1 l
        have hi : gap z l ≤ ε := each z hz l
        rw [sq]
        exact (mul_le_of_le_one_right lo (hi.trans small)).trans hi
      _ = _ := by simp [nsmul_eq_mul]
  refine ((point z hz).2 ε ne (each z hz) k hk).trans ?_
  calc
    _ ≤ read * (2^m * (2*old*ε + (d:ℝ)*ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl total) (by positivity)) nr
    _ = ε*factor := by dsimp only [factor]; ring
    _ ≤ ε*(1+factor) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ne
    _ ≤ limit := (le_div_iff₀ denom).mp fit

/-- If the requested test fails, a single occurrence exceeds the
threshold with both possible signs, in the same observing chart. -/
theorem RegisteredRawShiftQuote.offender {d m : ℕ} {w : Pos} {O : Set X}
    {A B : Fin d → X → RegisteredClockPair n}
    {read old : ℝ} {field : X → StrongDual ℝ S}
    (paid : RegisteredRawShiftQuote m w O
      (fun z l => registeredRawClockGap m w z (A l) (B l)) read old field)
    {limit : ℝ} (nl : 0 ≤ limit) (failed : limit < registeredWindowCost m w O field) :
    ∃ z ∈ O, ∃ l : Fin d,
      registeredRawTolerance m d read old limit < registeredRawClockCost m w z (A l-B l) ∧
      registeredRawTolerance m d read old limit < registeredRawClockCost m w z (A l+B l) := by
  by_contra missing
  refine (not_le.mpr failed) (paid.2 limit nl (Or.inr ?_))
  intro z hz l
  exact le_of_not_gt fun big => missing ⟨z,hz,l,
    lt_of_lt_of_le big (min_le_left _ _),lt_of_lt_of_le big (min_le_right _ _)⟩

#print axioms RegisteredRawShiftQuote.offender

/-- The same old-gain response for every density on the raw sheet grid. -/
abbrev ReachedGaussianPartition.RegisteredRawShiftPurchase
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (i : ↥E₀.labels)
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    (m : ℕ) (w : Pos) (old : ForcingSeedRate) (loss : ℝ) : Prop :=
    let I₀ := E₀.registeredSheetIndex R step
    let o := owner i.val
    let installed := site.withMaterialPhases phase wave
    let revised := fun gain : I₀ → ℝ => fun j l => (G j l).reweight (fun _ => gain ⟨j,l⟩)
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (revised gain) (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let applied := fun j l => (F j l).reweight (fun _ => u ⟨j,l⟩)
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    ∀ r ∈ Set.Icc (0 : I₀ → ℝ) 1,
      let V := selected (fun j => r j * u j)
      let A := fun (l : Fin U.weight.count) (y : X) =>
        fullIntegerVelocityOperators (registeredPrimaryCarrierTable installed U o) (site.chart o) y (some l)
      let B := fun (l : Fin U.weight.count) (y : X) =>
        fullIntegerVelocityOperators (registeredPrimaryCarrierTable installed V o) (site.chart o) y (some l)
      let gap := fun z l => registeredRawClockGap m w z (A l) (B l)
      let read := integerFeedbackStressRead (E₀.equation R i).stress
      RegisteredRawShiftQuote m w (E₀.equation R i).domain gap ‖read‖
        (old.value site.amplitude site.δ loss 0)
        (E₀.registeredShiftRead R order step atoms F (revised r) u i)

/-- The old gain u is held fixed in the measured response. A trial density
r on each whole sheet uses the actual receipt with gain r·u. The order,
width and prices of that receipt are independent of m and w. -/
theorem ReachedGaussianPartition.registered_raw_shift_purchase
    (order : ℕ) (step d : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (F G : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ) (nn : ∀ j, 0 ≤ u j) (upper : ∀ j, u j ≤ 2)
    (i : ↥E₀.labels) (inside : (E₀.equation R i).domain ⊆ site.obs (owner i.val))
    (phase : Key → M → ℝ) (wave : Key → ℝ)
    (m : ℕ) (w : Pos) (old : ForcingSeedRate) (loss : ℝ)
    (k₀ : ℕ) (v : Pos) (fresh : ForcingSeedRate) :
    let I₀ := E₀.registeredSheetIndex R step
    let o := owner i.val
    let installed := site.withMaterialPhases phase wave
    let revised := fun gain : I₀ → ℝ => fun j l => (G j l).reweight (fun _ => gain ⟨j,l⟩)
    let selected := fun gain : I₀ → ℝ =>
      (⟨originalSiteLatticeWeight atoms (revised gain) (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩ : Weight)
    let applied := fun j l => (F j l).reweight (fun _ => u ⟨j,l⟩)
    let U : Weight := ⟨originalSiteLatticeWeight atoms applied (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    (∀ z ∈ site.obs o, installed.observedVelocityWindow U o m w old loss 0 z) →
    (∀ gain : I₀ → ℝ, (∀ j, gain j ≤ 2) → ∀ z ∈ site.obs o,
      installed.observedVelocityWindow (selected gain) o k₀ v fresh loss 0 z) →
    ∀ r ∈ Set.Icc (0 : I₀ → ℝ) 1,
      let V := selected (fun j => r j * u j)
      let A := fun (l : Fin U.weight.count) (y : X) =>
        fullIntegerVelocityOperators (registeredPrimaryCarrierTable installed U o) (site.chart o) y (some l)
      let B := fun (l : Fin U.weight.count) (y : X) =>
        fullIntegerVelocityOperators (registeredPrimaryCarrierTable installed V o) (site.chart o) y (some l)
      let gap := fun z l => registeredRawClockGap m w z (A l) (B l)
      let read := integerFeedbackStressRead (E₀.equation R i).stress
      RegisteredRawShiftQuote m w (E₀.equation R i).domain gap ‖read‖
        (old.value site.amplitude site.δ loss 0)
        (E₀.registeredShiftRead R order step atoms F (revised r) u i) := by
  intro I₀ o installed revised selected applied U bank lattice r good V A B gap read
  have occupied := lattice (fun j => r j * u j)
    (registered_contract_schedule (r:=r) good.1 good.2 u upper)
  let chosen := fun j l => ((revised r) j l).reweight (fun _ => u ⟨j,l⟩)
  let W : Weight := ⟨originalSiteLatticeWeight atoms chosen (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
  have eq : chosen = revised (fun j => r j * u j) := by
    funext j l
    exact registered_primary_two_factors (G j l) _ _ (good.1 ⟨j,l⟩)
  let Family := ∀ j : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R j step)) →
    GlobalSamplingPrimary ((R j.val).packet.commonBody) n M
  let compare := fun f : Family =>
    let P : Weight := ⟨originalSiteLatticeWeight atoms f (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
    let T := registeredPrimaryCarrierTable installed P o
    let C := fun (l : Fin U.weight.count) (y : X) =>
      fullIntegerVelocityOperators T (site.chart o) y (some l)
    fun y => read (∑ l, registeredClockForm (A l y+C l y) (A l y-C l y))
  have field : E₀.registeredShiftRead R order step atoms F (revised r) u i =
      fun y => read (∑ l, registeredClockForm (A l y+B l y) (A l y-B l y)) := by
    have raw : E₀.registeredShiftRead R order step atoms F (revised r) u i = compare chosen :=
      (E₀.registered_shift_clocks R order step d atoms F (revised r) u nn i
        (registeredPrimaryCarrierTable installed U o) (registeredPrimaryCarrierTable installed W o)).1
    rw [eq] at raw
    exact raw
  have pos : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  refine registered_raw_quote (norm_nonneg read) (old.value_nonneg site.positive.le pos loss 0) ?_
  intro z hz
  obtain ⟨P,fee,opP,hitP,_,paid,charged⟩ := bank z (inside hz)
  obtain ⟨Q,_,opQ,hitQ,_,ready,_⟩ := occupied z (inside hz)
  have op := opP.inter opQ
  have hit : z ∈ P ∩ Q := ⟨hitP,hitQ⟩
  have sub := Set.singleton_subset_iff.mpr hit
  have slots (l : Fin U.weight.count) := registered_raw_clock_slot op hit (A l) (B l)
    ((paid (some l)).1.restrict_domain inter_subset_left)
    ((paid (some l)).2.restrict_domain inter_subset_left)
    ((ready (some l)).1.smooth.mono inter_subset_right)
    ((ready (some l)).2.smooth.mono inter_subset_right)
  refine ⟨fun l => (slots l).1,?_⟩
  intro peak np small k hk
  have sum := ForcingJet.sum op sub Finset.univ
    (fun l y => registeredClockForm (A l y+B l y) (A l y-B l y))
    (fun l => 2^m * ((fee (some l)+fee (some l))+gap z l) * gap z l)
    (fun l _ => (slots l).2)
  have jet := ForcingJet.linear op sub read sum
  have total := registered_raw_clock_sum (m:=m) fee
    (fun t => (paid t).1.budget.2.1) charged.bound (gap z) np small
  rw [field]
  exact (jet.budget.2.2 k hk z (Set.mem_singleton z)).trans
    (mul_le_mul_of_nonneg_left total (norm_nonneg read))

#print axioms ReachedGaussianPartition.registered_raw_shift_purchase

end RegisteredRawVelocity

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
