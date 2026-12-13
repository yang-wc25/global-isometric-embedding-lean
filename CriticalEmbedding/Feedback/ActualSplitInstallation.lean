import CriticalEmbedding.Feedback.ActualSplitPhases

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
@[reducible] private local instance (priority := 2500) registeredActualSplitInstallationRiemannianENorm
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

section RegisteredExplicitSplit

set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

/-- The constant rotation at a point is free of derivative losses.
Only positive derivatives of the clock enter the two remainder prices. -/
private theorem registered_split_trig {N : ℕ} {v : Pos} {O : Set X} {z : X}
    {θ : X → ℝ} {K : ℝ} (op : IsOpen O) (hz : z ∈ O) (smooth : ContDiffOn ℝ ∞ θ O)
    (measured : ForcingJet (N-1) v O {z} (fderiv ℝ θ) K)
    (small : 4*((2:ℝ)^N)^2*((v:ℝ)*K) ≤ 1) :
    let c := fun y => Real.cos (θ y)
    let s := fun y => Real.sin (θ y)
    let ε := (2:ℝ)^N*((v:ℝ)*K)
    ForcingJet N v O {z} (c - fun _ => c z) ε ∧
      ForcingJet N v O {z} (s - fun _ => s z) ε := by
  intro c s ε
  have sub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr hz
  have kn := measured.budget.2.1
  have nn : 0 ≤ ε := mul_nonneg (by positivity) (mul_nonneg v.property.le kn)
  have below : ε ≤ 1 := by
    have one : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
    have sq : (2:ℝ)^N ≤ 4*((2:ℝ)^N)^2 := by nlinarith only [one,sq_nonneg ((2:ℝ)^N-1)]
    exact (mul_le_mul_of_nonneg_right sq (mul_nonneg v.property.le kn)).trans small
  let bounded := fun (m : ℕ) (f : X → ℝ) =>
    ∀ k : ℕ, k+1 ≤ m → (v:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f z‖ ≤ ε
  have unit {m : ℕ} {f : X → ℝ} (sf : ContDiffOn ℝ ∞ f O)
      (value : |f z| ≤ 1) (jet : bounded m f) : ForcingJet m v O {z} f 1 := by
    refine ⟨sf,sf.of_le (by simp),zero_le_one,?_⟩
    intro k hk y hy
    have same : y = z := Set.mem_singleton_iff.mp hy
    subst y
    cases k with
    | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using value
    | succ k => exact (jet k hk).trans below
  have step {m : ℕ} (hm : m+1 ≤ N) {f g : X → ℝ}
      (jet : ForcingJet m v O {z} g 1)
      (eq : EqOn (fderiv ℝ f) (fun y => g y • fderiv ℝ θ y) O) : bounded (m+1) f := by
    have low : ForcingJet m v O {z} (fderiv ℝ θ) K :=
      ⟨measured.smooth,measured.smooth.of_le (by simp),kn,
        fun i hi => measured.budget.2.2 i (by omega)⟩
    have paid := ForcingJet.congr op sub (ForcingJet.product op sub jet low) eq
    intro k hk
    rw [← norm_iteratedFDeriv_fderiv,pow_succ',mul_assoc]
    calc
      _ ≤ (v:ℝ)*((2:ℝ)^m*1*K) := mul_le_mul_of_nonneg_left
        (paid.budget.2.2 k (by omega) z (Set.mem_singleton _)) v.property.le
      _ = (2:ℝ)^m*((v:ℝ)*K) := by ring
      _ ≤ ε := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : m ≤ N))
        (mul_nonneg v.property.le kn)
  have pair (m : ℕ) (hm : m ≤ N) : bounded m c ∧ bounded m s := by
    induction m with
    | zero => exact ⟨fun k hk => by omega,fun k hk => by omega⟩
    | succ m ih =>
      obtain ⟨hc,hs⟩ := ih (by omega)
      have cosPaid := unit smooth.cos (Real.abs_cos_le_one (θ z)) hc
      have sinPaid := unit smooth.sin (Real.abs_sin_le_one (θ z)) hs
      have deriv (y : X) (hy : y ∈ O) :=
        ((smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      exact ⟨step hm (ForcingJet.neg op sub sinPaid) (fun y hy => (deriv y hy).cos.fderiv),
        step hm cosPaid (fun y hy => (deriv y hy).sin.fderiv)⟩
  have centered {f : X → ℝ} (sf : ContDiffOn ℝ ∞ f O) (jet : bounded N f) :
      ForcingJet N v O {z} (f - fun _ => f z) ε := by
    have sm : ContDiffOn ℝ ∞ (f - fun _ => f z) O := sf.sub contDiffOn_const
    refine ⟨sm,sm.of_le (by simp),nn,?_⟩
    intro k hk y hy
    have same : y = z := Set.mem_singleton_iff.mp hy
    subst y
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero,Pi.sub_apply,sub_self,norm_zero,mul_zero] using nn
    | succ k =>
      have sd : ContDiffAt ℝ (k+1 : ℕ) f z := (sf.contDiffAt (op.mem_nhds hz)).of_le (by simp)
      rw [iteratedFDeriv_sub_apply sd contDiffAt_const,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (f z),
        Pi.zero_apply,sub_zero]
      exact jet k hk
  exact ⟨centered smooth.cos (pair N le_rfl).1,centered smooth.sin (pair N le_rfl).2⟩

private theorem registered_split_rotate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {v : Pos} {O : Set X} {z : X} {θ : X → ℝ} {K p : ℝ}
    (op : IsOpen O) (hz : z ∈ O) (smooth : ContDiffOn ℝ ∞ θ O)
    (measured : ForcingJet (N-1) v O {z} (fderiv ℝ θ) K)
    (small : 4*((2:ℝ)^N)^2*((v:ℝ)*K) ≤ 1)
    {P Q : X → V} (first : ForcingJet N v O {z} P p) (second : ForcingJet N v O {z} Q p) :
    ForcingJet N v O {z} (fun y => Real.cos (θ y) • P y + Real.sin (θ y) • Q y) (2*p) := by
  let c := Real.cos (θ z)
  let s := Real.sin (θ z)
  let ε := (2:ℝ)^N*((v:ℝ)*K)
  have sub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr hz
  have unit : |s|^2+|c|^2 = 1 := by rw [sq_abs,sq_abs]; exact Real.sin_sq_add_cos_sq _
  have total : |c|+|s| ≤ 3/2 := by
    nlinarith only [unit,sq_nonneg (|c|-|s|),sq_nonneg (|c|+|s|-3/2)]
  obtain ⟨cs,sn⟩ := registered_split_trig op hz smooth measured small
  have cap : |c|*p+|s|*p+((2:ℝ)^N*ε*p+(2:ℝ)^N*ε*p) ≤ 2*p := by
    have bound : |c|+|s|+2*((2:ℝ)^N*ε) ≤ 2 := by
      dsimp only [ε]
      linarith only [total,small]
    exact le_trans (le_of_eq (by ring :
      |c|*p+|s|*p+((2:ℝ)^N*ε*p+(2:ℝ)^N*ε*p) = (|c|+|s|+2*((2:ℝ)^N*ε))*p))
      (mul_le_mul_of_nonneg_right bound first.budget.2.1)
  have base := ForcingJet.add op sub (ForcingJet.scale op sub c first) (ForcingJet.scale op sub s second)
  have rest := ForcingJet.add op sub (ForcingJet.product op sub cs first) (ForcingJet.product op sub sn second)
  apply ForcingJet.congr op sub ((ForcingJet.add op sub base rest).increase cap)
  intro y _
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,c,s]
  module

/-- Reuse any purchased derivative table. The phase difference need
not be uniformly small in value. The jets of its differential suffice. -/
theorem registered_split_explicit_at (site : Site) (W : Weight)
    (named : W.label = sampledPrimaryLabel) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (direction : Fin W.weight.count → M → ℝ) (t : ℝ)
    (N : ℕ) (v : Pos) (o : L) (z : X) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) :
    let e := site.chart o
    let α := fun j => direction j ∘ (e.symm : X → M)
    let old := site.withMaterialPhases phase wave
    let live := site.withMaterialPhases (registeredSplitPhase phase direction t) wave
    (∀ j, ContDiffOn ℝ ∞ (α j) e.target ∧ ∃ K : ℝ,
      ForcingJet (N-1) v e.target {z} (fderiv ℝ (α j)) K ∧
      4*((2:ℝ)^N)^2*((v:ℝ)*(|-t / wave (.inl j.val)|*K)) ≤ 1) →
    old.observedVelocityWindow W o N v (registeredSplitHalf rate) τ prior z →
    live.observedVelocityWindow W o N v rate τ prior z := by
  intro e α old live incoming observed
  obtain ⟨O,fees,op,hz,target,table,bill⟩ := observed
  let A := WeightCarrierTable.integer W.weight W.label (old.phase o) wave
  let B := WeightCarrierTable.integer W.weight W.label (live.phase o) wave
  have sub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr hz
  have slots : FullVelocityJetTable A e N v O {z} fees := table
  refine ⟨O,fun j => 2*fees j,op,hz,target,?_,?_⟩
  · intro slot
    cases slot with
    | none =>
      have cap := le_mul_of_one_le_left (table none).1.budget.2.1 (by norm_num : (1:ℝ) ≤ 2)
      exact ⟨(table none).1.increase cap,(table none).2.increase cap⟩
    | some j =>
      let r := -t / wave (.inl j.val)
      let θ := r • α j
      obtain ⟨smooth,K,measured,small⟩ := incoming j
      have regular : ContDiffOn ℝ ∞ θ O := (smooth.mono target).const_smul r
      have jets : ForcingJet (N-1) v O {z} (fderiv ℝ θ) (|r|*K) := by
        apply ForcingJet.congr op sub (ForcingJet.scale op sub r (measured.restrict_domain target))
        intro y hy
        exact (((smooth.contDiffAt (e.open_target.mem_nhds (target hy))).differentiableAt
          (by simp)).hasFDerivAt.const_smul r).fderiv
      have rotate (y : X) : (B.phase j y)⁻¹ =
          Complex.exp (((θ y : ℝ) : ℂ)*Complex.I)*(A.phase j y)⁻¹ := by
        have single (φ : Letter → X → ℝ) :
            materialIntegerPhase (W.label j) φ wave y =
              Complex.exp (Complex.I * ((φ (.inl j.val) y / wave (.inl j.val) : ℝ) : ℂ)) := by
          rw [named]
          simp [materialIntegerPhase,sampledPrimaryLabel]
        change (materialIntegerPhase (W.label j) (live.phase o) wave y)⁻¹ =
          Complex.exp (((θ y : ℝ) : ℂ)*Complex.I)*
            (materialIntegerPhase (W.label j) (old.phase o) wave y)⁻¹
        have shift : live.phase o (.inl j.val) y =
            old.phase o (.inl j.val) y + t * α j y := by
          change registeredSplitPhase phase direction t (.inl j.val) (e.symm y) = _
          rw [registeredSplitPhase,dif_pos j.isLt] <;> rfl
        have opposite : θ y = -(t * α j y / wave (.inl j.val)) := by
          change (-t / wave (.inl j.val)) * α j y = _
          ring
        rw [single,single,shift,add_div,Complex.ofReal_add,mul_add,Complex.exp_add,mul_inv_rev,
          opposite,Complex.ofReal_neg,neg_mul,Complex.exp_neg,mul_comm Complex.I]
      have first := registered_split_rotate op hz regular jets small (slots (some j)).1 (slots (some j)).2
      have second := registered_split_rotate op hz regular jets small (slots (some j)).2
        (ForcingJet.neg op sub (slots (some j)).1)
      change ForcingJet N v O {z} (fun y => (fullIntegerVelocityOperators B e y (some j)).1)
          (2*fees (some j)) ∧
        ForcingJet N v O {z} (fun y => (fullIntegerVelocityOperators B e y (some j)).2)
          (2*fees (some j))
      refine ⟨ForcingJet.congr op sub first ?_,ForcingJet.congr op sub second ?_⟩
      all_goals
        intro y _
        simp only [fullIntegerVelocityOperators,weightPhaseSlot,rotate,Complex.mul_re,Complex.mul_im,
          Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Pi.neg_apply]
        module
  rw [← Finset.mul_sum,mul_comm]
  have fixed : (ForcingSeedRate.fixed 2).Pays site.amplitude site.δ τ 0 2 :=
    ForcingSeedRate.fixed_pays (by norm_num) (by norm_num)
  have pay := ForcingSeedRate.Pays.mul site.positive (Real.rpow_pos_of_pos site.positive _) bill fixed
  rw [registered_split_half_twice] at pay
  exact pay

#print axioms registered_split_explicit_at

/-- The largest differential cost over the finite register and all
observers. The price keeps the original observation width inside each jet. -/
def registeredSplitSpeedPrice {k : ℕ} (site : Site) (direction : Fin k → M → ℝ)
    (N : ℕ) (v : Pos) : ℝ≥0 :=
  Finset.univ.sup (fun p : Fin k × L =>
    (registeredWindowCost (N-1) v (site.obs p.2)
      (fderiv ℝ (direction p.1 ∘ ((site.chart p.2).symm : X → M)))).toNNReal)

/-- Any existing uniform purchase can replace the measured differential
price. Its zeroth phase values are immaterial. -/
theorem registered_split_speed_le {k : ℕ} (site : Site) (direction : Fin k → M → ℝ)
    (N : ℕ) (v : Pos) (C : ℝ≥0)
    (paid : ∀ j o, ForcingJet (N-1) v (site.chart o).target (site.obs o)
      (fderiv ℝ (direction j ∘ ((site.chart o).symm : X → M))) C) :
    registeredSplitSpeedPrice site direction N v ≤ C := by
  unfold registeredSplitSpeedPrice
  apply Finset.sup_le
  rintro ⟨j,o⟩ _
  have compact : IsCompact (site.obs o) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) _ _
  have sub : site.obs o ⊆ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
  have picked := registered_window_jet (N-1) v _ _ _ compact
    (site.chart o).open_target sub (paid j o).smooth
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ picked.1.budget.2.1]
  exact picked.2 _ (paid j o)

/-- A permissible radius in the actual, unnormalized phase units.
Here the charged wave is the square of d. -/
def registeredSplitSpeedRadius (d v : Pos) (N : ℕ) (C : ℝ≥0) : ℝ :=
  (d:ℝ)^2 / (4*((2:ℝ)^N)^2*(v:ℝ)*max 1 (C:ℝ))

theorem registered_split_speed_radius_pos (d v : Pos) (N : ℕ) (C : ℝ≥0) :
    0 < registeredSplitSpeedRadius d v N C :=
  div_pos (sq_pos_of_pos d.property)
    (mul_pos (mul_pos (by positivity) v.property) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))

/-- Simultaneous explicit phase motion at the original price. The maximum
ranges over one table, not over a later perturbation of that table. -/
theorem registered_split_explicit (site : Site) (W : Weight) (named : W.label = sampledPrimaryLabel)
    (phase : Letter → M → ℝ) (later : Letter → ℝ) (d : Pos)
    (direction : Fin W.weight.count → M → ℝ)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction j))
    (N : ℕ) (v : Pos) (rate : ForcingSeedRate) (τ : ℝ) :
    let wave := chargedWaveRegister W.weight.count d later
    let old := site.withMaterialPhases phase wave
    let K := registeredSplitSpeedPrice site direction N v
    (∀ o z, z ∈ site.obs o → old.observedVelocityWindow W o N v (registeredSplitHalf rate) τ 0 z) →
    ∀ C : ℝ≥0, K ≤ C → ∀ t : ℝ, |t| ≤ registeredSplitSpeedRadius d v N C →
      let live := site.withMaterialPhases (registeredSplitPhase phase direction t) wave
      ∀ o : L, ∀ z ∈ site.obs o, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ v →
        live.observedVelocityWindow W o m w rate τ 0 z := by
  intro wave old K halfPaid C bound t ht live o z hz m hm w hw
  let e := site.chart o
  let B := max 1 (C:ℝ)
  have bp : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have width : 0 < (d:ℝ)^2 := sq_pos_of_pos d.property
  have big : 0 < 4*((2:ℝ)^N)^2*(v:ℝ)*B := mul_pos (mul_pos (by positivity) v.property) bp
  have cap := (le_div_iff₀ big).mp ht
  have pay : 4*((2:ℝ)^N)^2*((v:ℝ)*(|-t / (d:ℝ)^2|*B)) ≤ 1 := by
    rw [abs_div,abs_neg,abs_of_pos width]
    calc
      _ = (|t|*(4*((2:ℝ)^N)^2*(v:ℝ)*B))/(d:ℝ)^2 := by ring
      _ ≤ 1 := (div_le_one width).mpr cap
  have high : live.observedVelocityWindow W o N v rate τ 0 z := by
    refine registered_split_explicit_at site W named phase wave direction t N v o z rate τ 0
      ?_ (halfPaid o z hz)
    intro j
    let α := direction j ∘ (e.symm : X → M)
    have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have regular : ContDiffOn ℝ ∞ α e.target := by
      intro x hx
      exact (((smooth j _).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas atlas hx)).contDiffAt).contDiffWithinAt
    have compact : IsCompact (site.obs o) :=
      nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) _ _
    have sub : site.obs o ⊆ e.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
    have measured := (registered_window_jet (N-1) v _ _ (fderiv ℝ α) compact e.open_target sub
      (regular.fderiv_of_isOpen e.open_target (m:=∞) (by simp))).1
    let f := fun p : Fin W.weight.count × L =>
      (registeredWindowCost (N-1) v (site.obs p.2)
        (fderiv ℝ (direction p.1 ∘ ((site.chart p.2).symm : X → M)))).toNNReal
    have ok : f (j,o) ≤ C := (Finset.le_sup (f:=f) (Finset.mem_univ (j,o))).trans bound
    have atMost : registeredWindowCost (N-1) v (site.obs o) (fderiv ℝ α) ≤ B :=
      (Real.le_coe_toNNReal _).trans ((show (f (j,o):ℝ) ≤ (C:ℝ) from ok).trans (le_max_right _ _))
    have full := measured.increase atMost
    refine ⟨regular,B,⟨full.smooth,full.budget.1,bp.le,
      fun i hi y hy => full.budget.2.2 i hi y (Set.singleton_subset_iff.mpr hz hy)⟩,?_⟩
    simpa only [wave,chargedWaveRegister,if_pos j.isLt] using pay
  exact registered_velocity_window_lower live W high hm hw

#print axioms registered_split_speed_le
#print axioms registered_split_speed_radius_pos
#print axioms registered_split_explicit

end RegisteredExplicitSplit

section RegisteredSplitInstallation

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01

set_option maxHeartbeats 46000000
set_option maxRecDepth 32000

variable [DecidableEq L]
  {site : Site} {owner : M → L} {r : ℝ}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {H : L → Type*} {laws : ∀ i, H i → ∀ k, Measure (CriticalEmbedding.SignedPencils.P04.NativeMarkSource 96 k)}
  {bodies : ∀ i, H i → ∀ k, Set (CriticalEmbedding.SignedPencils.P04.NativeMarkSource 96 k)}
  (R : ∀ p : M, OriginalSpatialSiteRoom (h:=h) site (owner p) tensor metric
    (laws (owner p)) (bodies (owner p)) r p) (E₀ : ReachedGaussianPartition R)

/-- A changed carrier register on the same physical weight. The old
gain is already in W. The new buffer retains the actual source, bodies,
integer keys and charges, even for observations of a vanishing slot. -/
def ReachedGaussianPartition.RegisteredSplitInstallation
    (W : Weight) (src : Fin W.weight.count → FixedGaussianMaterial site)
    (geo : Fin W.weight.count → L × X × StrongDual ℝ X)
    (groups : Fin W.weight.count → ↥E₀.labels)
    (other : Letter → M → ℝ) (later : Letter → ℝ) (d : Pos) (N : ℕ) (v : Pos)
    (rate : ForcingSeedRate) (τ : ℝ)
    (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister W.weight.count d later)) W) : Prop :=
  let phase := chargedPhaseRegister src other
  let wave := chargedWaveRegister W.weight.count d later
  ∀ direction : Fin W.weight.count → M → ℝ,
    (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction j)) →
    ∀ C : ℝ≥0, registeredSplitSpeedPrice site direction N v ≤ C →
      let radius := registeredSplitSpeedRadius d v N C
      0 < radius ∧ ∀ t : ℝ, |t| ≤ radius →
        let angles := registeredSplitPhase phase direction t
        let live := site.withMaterialPhases angles wave
        ∃ Q : MixedPrimaryCover live W,
          Q.source = P.source ∧ Q.body = P.body ∧ Q.primary = P.primary ∧
          Q.countRate = P.countRate ∧ Q.loss = P.loss ∧
          E₀.ChargedBufferedLayout R Q src geo groups ∧
          (∀ j : Fin W.weight.count,
            angles (.inl j.val) = (src j).extension.phase + t • direction j ∧
            wave (.inl j.val) = (d:ℝ)^2) ∧
          ∀ o : L, ∀ z ∈ site.obs o, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ v →
            live.observedVelocityWindow W o m w rate τ 0 z

theorem ReachedGaussianPartition.registered_split_install
    (W : Weight) (named : W.label = sampledPrimaryLabel)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (geo : Fin W.weight.count → L × X × StrongDual ℝ X)
    (groups : Fin W.weight.count → ↥E₀.labels)
    (other : Letter → M → ℝ) (later : Letter → ℝ) (d : Pos) (N : ℕ) (v : Pos)
    (rate : ForcingSeedRate) (τ : ℝ)
    (P : MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister W.weight.count d later)) W)
    (layout : E₀.ChargedBufferedLayout R P src geo groups)
    (paid : ∀ o z, z ∈ site.obs o →
      (site.withMaterialPhases (chargedPhaseRegister src other)
        (chargedWaveRegister W.weight.count d later)).observedVelocityWindow
          W o N v (registeredSplitHalf rate) τ 0 z) :
    E₀.RegisteredSplitInstallation R W src geo groups other later d N v rate τ P := by
  unfold ReachedGaussianPartition.RegisteredSplitInstallation
  intro phase wave direction smooth C cap radius
  refine ⟨registered_split_speed_radius_pos d v N C,?_⟩
  intro t ht angles live
  let Q : MixedPrimaryCover live W :=
    ⟨P.source,P.body,P.primary,P.closed,P.realBody,P.imagBody,P.label,P.countRate,P.loss,P.count⟩
  refine ⟨Q,rfl,rfl,rfl,rfl,rfl,layout,?_,?_⟩
  · intro j
    constructor
    · funext x
      simp only [angles,registeredSplitPhase,phase,chargedPhaseRegister,dif_pos j.isLt,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simp only [wave,chargedWaveRegister,if_pos j.isLt]
  exact registered_split_explicit site W named phase later d direction smooth N v rate τ paid C cap t ht

#print axioms ReachedGaussianPartition.registered_split_install

end RegisteredSplitInstallation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
