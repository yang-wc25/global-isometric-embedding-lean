import CriticalEmbedding.Feedback.ActualTiltLabels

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
@[reducible] private local instance (priority := 2500) registeredActualSplitPhasesRiemannianENorm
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

section RegisteredSplitPhase

set_option maxHeartbeats 52000000
set_option maxRecDepth 24000

/-- Change only the installed phases of the occupied register. The wave
register and all original position fields remain unchanged. -/
def registeredSplitPhase {k : ℕ} (base : Letter → M → ℝ)
    (direction : Fin k → M → ℝ) (t : ℝ) : Letter → M → ℝ
  | .inl j => if h : j < k then fun x => base (.inl j) x + t * direction ⟨j,h⟩ x
              else base (.inl j)
  | .inr j => base (.inr j)

/-- Exact inverse-carrier multiplier for an additive change of the
real material phase. The error is measured from the identity. -/
private def registeredSplitError (wave t x : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((t*x/wave : ℝ) : ℂ))) - 1

private theorem registered_split_small {k : ℕ} (site : Site)
    (wave : Letter → ℝ) (direction : Fin k → M → ℝ)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction j))
    (N : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ o : L, ∀ j : Fin k, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ 1 →
      ForcingJet m w (site.chart o).target (site.obs o)
        (fun y => registeredSplitError (wave (.inl j.val)) t (direction j ((site.chart o).symm y))) ε := by
  apply Filter.eventually_all.mpr
  intro o
  let e := site.chart o
  let Ω := (Set.univ : Set ℝ) ×ˢ e.target
  let F := fun (j : Fin k) (p : ℝ × X) =>
    registeredSplitError (wave (.inl j.val)) p.1 (direction j (e.symm p.2))
  have compact : IsCompact (site.obs o) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale
  have inside : site.obs o ⊆ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale
  have regular (j : Fin k) : ContDiffOn ℝ ∞ (F j) Ω := by
    have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have reg : ContDiffOn ℝ ∞ (direction j ∘ (e.symm : X → M)) e.target := by
      intro z hz
      exact (((smooth j _).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt).contDiffWithinAt
    have a : ContDiffOn ℝ ∞ (fun p : ℝ × X =>
        p.1 * direction j (e.symm p.2) / wave (.inl j.val)) Ω :=
      (contDiff_fst.contDiffOn.mul (reg.comp contDiff_snd.contDiffOn (fun _ hx => hx.2))).div_const _
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn a)).neg.cexp.sub contDiffOn_const
  obtain ⟨r,hr,small⟩ := CriticalEmbedding.Coefficients.Continuation.compactSmoothParameterJetsStable
    N F (fun _ => Ω) (fun _ => isOpen_univ.prod e.open_target)
    (fun j => (regular j).of_le (by simp)) (site.obs o) compact 0
    (fun _ _ hx => ⟨Set.mem_univ _,inside hx⟩) ε pos
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) hr] with t ht
  intro j m hm w hw
  have atZero : (fun y : X => F j (0,y)) = fun _ => (0:ℂ) := by
    funext y
    simp [F,registeredSplitError]
  have live : ContDiffOn ℝ ∞ (fun y => F j (t,y)) e.target :=
    (regular j).comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨Set.mem_univ _,hx⟩)
  refine ⟨live,live.of_le (by simp),pos.le,?_⟩
  intro i hi y hy
  have bound := small t ht j i (hi.trans hm) y hy
  rw [atZero,iteratedFDeriv_fun_zero,Pi.zero_apply,sub_zero] at bound
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ w.property.le hw)).trans bound.le

/-- A pointwise inverse character change rotates the two actual full
velocities. Both quadratures keep their old fee plus the two error terms. -/
private theorem registered_split_slot {U : QuarticWeight n M} (A B : WeightCarrierTable U)
    (e : OpenPartialHomeomorph M X) (j : Fin U.count) {m : ℕ} {w : Pos} {O Z : Set X}
    (op : IsOpen O) (sub : Z ⊆ O) {p ε : ℝ} {g : X → ℂ}
    (rotate : ∀ y, (B.phase j y)⁻¹ = (1 + g y)*(A.phase j y)⁻¹)
    (changeJet : ForcingJet m w O Z g ε)
    (paid : ForcingJet m w O Z (fun y => (fullIntegerVelocityOperators A e y (some j)).1) p ∧
      ForcingJet m w O Z (fun y => (fullIntegerVelocityOperators A e y (some j)).2) p) :
    let fee := (1 + (2:ℝ)^(m+1)*ε)*p
    ForcingJet m w O Z (fun y => (fullIntegerVelocityOperators B e y (some j)).1) fee ∧
      ForcingJet m w O Z (fun y => (fullIntegerVelocityOperators B e y (some j)).2) fee := by
  intro fee
  have take (L₁ : ℂ →L[ℝ] ℝ) (le : ‖L₁‖ ≤ 1) :=
    (ForcingJet.linear op sub L₁ changeJet).increase (mul_le_of_le_one_left changeJet.budget.2.1 le)
  have re := take Complex.reCLM (by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    simpa only [Complex.reCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_re_le_norm a)
  have im := take Complex.imCLM (by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    simpa only [Complex.imCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_im_le_norm a)
  have price : p + (2:ℝ)^m*ε*p + (2:ℝ)^m*ε*p ≤ fee := by
    apply le_of_eq
    dsimp only [fee]
    ring
  constructor
  · apply ForcingJet.congr op sub ((ForcingJet.add op sub
      (ForcingJet.add op sub paid.1 (ForcingJet.product op sub re paid.1))
      (ForcingJet.product op sub im paid.2)).increase price)
    intro y _
    simp only [Pi.add_apply,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
      fullIntegerVelocityOperators,weightPhaseSlot,rotate,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    module
  apply ForcingJet.congr op sub ((ForcingJet.sub op sub
    (ForcingJet.add op sub paid.2 (ForcingJet.product op sub re paid.2))
    (ForcingJet.product op sub im paid.1)).increase price)
  intro y _
  simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    fullIntegerVelocityOperators,weightPhaseSlot,rotate,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  module

/-- One positive radius works simultaneously for the whole installed
register, all charts, all orders through N and every width up to one.
The requested multiplicative price can be arbitrarily close to one. -/
theorem registered_split_velocity_window (site : Site) (W : Weight)
    (named : W.label = sampledPrimaryLabel) (phase : Letter → M → ℝ) (wave : Letter → ℝ)
    (direction : Fin W.weight.count → M → ℝ)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction j))
    (N : ℕ) (q : ℝ≥0) (hq : 1 < q) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      let old := site.withMaterialPhases phase wave
      let live := site.withMaterialPhases (registeredSplitPhase phase direction t) wave
      ∀ o : L, ∀ z ∈ site.obs o, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ 1 →
        ∀ (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ),
          old.observedVelocityWindow W o m w rate τ prior z →
          live.observedVelocityWindow W o m w (rate.times (ForcingSeedRate.fixed q)) τ prior z := by
  classical
  have qp : 1 < (q:ℝ) := by exact_mod_cast hq
  let ε := ((q:ℝ)-1)/(2:ℝ)^(N+1)
  have pos : 0 < ε := div_pos (sub_pos.mpr qp) (by positivity)
  obtain ⟨a,ha,ball⟩ := Metric.mem_nhds_iff.mp
    (registered_split_small site wave direction smooth N ε pos)
  refine ⟨a/2,half_pos ha,?_⟩
  intro t ht old live o z hz m hm w hw rate τ prior observed
  have near : t ∈ Metric.ball (0:ℝ) a := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact ht.trans_lt (half_lt_self ha)
  have ratio : 1 + (2:ℝ)^(m+1)*ε ≤ (q:ℝ) := by
    calc
      _ ≤ 1 + (2:ℝ)^(N+1)*ε := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hm)) pos.le)
      _ = _ := by
        dsimp only [ε]
        rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^(N+1) ≠ 0)]
        ring
  obtain ⟨O,fees,op,atZ,target,table,bill⟩ := observed
  let e := site.chart o
  let A := WeightCarrierTable.integer W.weight W.label (old.phase o) wave
  let B := WeightCarrierTable.integer W.weight W.label (live.phase o) wave
  have sub : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr atZ
  refine ⟨O,fun j => (q:ℝ)*fees j,op,atZ,target,?_,?_⟩
  · intro slot
    cases slot with
    | none =>
      have limit := le_mul_of_one_le_left (table none).1.budget.2.1 qp.le
      exact ⟨(table none).1.increase limit,(table none).2.increase limit⟩
    | some j =>
      let g := fun y => registeredSplitError (wave (.inl j.val)) t (direction j (e.symm y))
      have rotate (y : X) : (B.phase j y)⁻¹ = (1 + g y)*(A.phase j y)⁻¹ := by
        have single (φ : Letter → X → ℝ) :
            materialIntegerPhase (W.label j) φ wave y =
              Complex.exp (Complex.I * ((φ (.inl j.val) y / wave (.inl j.val) : ℝ) : ℂ)) := by
          rw [named]
          simp [materialIntegerPhase,sampledPrimaryLabel]
        change (materialIntegerPhase (W.label j) (live.phase o) wave y)⁻¹ =
          (1 + g y)*(materialIntegerPhase (W.label j) (old.phase o) wave y)⁻¹
        rw [single,single]
        have shift : live.phase o (.inl j.val) y =
            old.phase o (.inl j.val) y + t * direction j (e.symm y) := by
          change registeredSplitPhase phase direction t (.inl j.val) (e.symm y) = _
          rw [registeredSplitPhase,dif_pos j.isLt] <;> rfl
        rw [shift,add_div,Complex.ofReal_add,mul_add,Complex.exp_add,mul_inv_rev]
        dsimp only [g,registeredSplitError]
        rw [Complex.exp_neg]
        ring
      have err : ForcingJet m w O {z} g ε := by
        have all := ball near o j m hm w hw
        exact ⟨all.smooth.mono target,all.budget.1.mono target,pos.le,
          fun k hk y hy => all.budget.2.2 k hk y (Set.singleton_subset_iff.mpr hz hy)⟩
      have paid := registered_split_slot A B e j op sub rotate err (table (some j))
      have limit := mul_le_mul_of_nonneg_right ratio (table (some j)).1.budget.2.1
      exact ⟨paid.1.increase limit,paid.2.increase limit⟩
  rw [← Finset.mul_sum,mul_comm]
  have fixed : (ForcingSeedRate.fixed q).Pays site.amplitude site.δ τ 0 (q:ℝ) :=
    ForcingSeedRate.fixed_pays q.property le_rfl
  exact ForcingSeedRate.Pays.mul site.positive (Real.rpow_pos_of_pos site.positive _) bill fixed

#print axioms registered_split_velocity_window

/-- Only use the collar to extend an independently chosen covector.
The old Gaussian position amplitudes are not re-evaluated. -/
def registeredSplitDirection {site : Site} (U : FixedGaussianMaterial site) (ξ : StrongDual ℝ X) :
    M → ℝ :=
  ({U with frequency := ξ} : FixedGaussianMaterial site).extension.phase

/-- A fresh covector for each source can be installed with either sign,
including directions transverse to the original Gaussian frequency. -/
theorem registered_split_charged (site : Site) (W : Weight)
    (named : W.label = sampledPrimaryLabel)
    (src : Fin W.weight.count → FixedGaussianMaterial site) (other : Letter → M → ℝ)
    (wave : Letter → ℝ) (ξ : Fin W.weight.count → StrongDual ℝ X)
    (c : Fin W.weight.count → ℝ) (N : ℕ) (q : ℝ≥0) (hq : 1 < q) :
    let phase := chargedPhaseRegister src other
    let direction := fun j => c j • registeredSplitDirection (src j) (ξ j)
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      let phase₁ := registeredSplitPhase phase direction t
      let old := site.withMaterialPhases phase wave
      let live := site.withMaterialPhases phase₁ wave
      (∀ j : Fin W.weight.count, phase₁ (.inl j.val) = phase (.inl j.val) +
        (t*c j) • registeredSplitDirection (src j) (ξ j)) ∧
      ∀ o : L, ∀ z ∈ site.obs o, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ 1 →
        ∀ (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ),
          old.observedVelocityWindow W o m w rate τ prior z →
          live.observedVelocityWindow W o m w (rate.times (ForcingSeedRate.fixed q)) τ prior z := by
  intro phase direction
  obtain ⟨r,hr,all⟩ := registered_split_velocity_window site W named phase wave direction
    (fun j => ({src j with frequency := ξ j} : FixedGaussianMaterial site).extension.smooth.const_smul (c j))
    N q hq
  refine ⟨r,hr,?_⟩
  intro t ht phase₁ old live
  refine ⟨?_,all t ht⟩
  intro j
  funext x
  simp only [phase₁,registeredSplitPhase,dif_pos j.isLt,direction,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

#print axioms registered_split_charged


/-- The original phase disappears from the difference of two copies.
The coefficient is exact for the common charged wavelength. -/
theorem registered_split_difference_frequency {site : Site} {k : ℕ}
    (src : Fin k → FixedGaussianMaterial site) (other : Letter → M → ℝ)
    (later : Letter → ℝ) (d : Pos) (direction : Fin k → M → ℝ)
    (i j : Fin k) (same : src j = src i) (opposite : direction j = -direction i)
    (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction i))
    (t : ℝ) (o : L) (z : X) (hz : z ∈ (site.chart o).target) :
    let phase := registeredSplitPhase (chargedPhaseRegister src other) direction t
    let wave := chargedWaveRegister k d later
    let live := site.withMaterialPhases phase wave
    forcingWordFrequency (sampledPrimaryLabel i - sampledPrimaryLabel j)
      (live.phase o) (live.wavelength o) ((d:ℝ)^2) z =
      (2*t) • fderiv ℝ (direction i ∘ ((site.chart o).symm : X → M)) z := by
  intro phase wave live
  let read : (Letter →₀ ℤ) →+ StrongDual ℝ X :=
    { toFun := fun m => m.sum (fun l a =>
        ((a:ℝ)*((d:ℝ)^2 / wave l)) • fderiv ℝ (live.phase o l) z)
      map_zero' := by simp
      map_add' := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by simp [add_mul,add_smul]) }
  have single (a : Fin k) :
      read (sampledPrimaryLabel a) = fderiv ℝ (live.phase o (.inl a.val)) z := by
    simp [read,sampledPrimaryLabel,wave,chargedWaveRegister,a.isLt,div_self (pow_ne_zero 2 d.property.ne')]
  let e := site.chart o
  let base := (src i).extension.phase ∘ (e.symm : X → M)
  let slope := direction i ∘ (e.symm : X → M)
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : DifferentiableAt ℝ base z :=
    ((((src i).extension.smooth _).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt).differentiableAt (by simp)
  have dir : DifferentiableAt ℝ slope z :=
    (((smooth _).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt).differentiableAt
      (by simp)
  have left : live.phase o (.inl i.val) = base + t • slope := by
    funext y
    change phase (.inl i.val) (e.symm y) = _
    simp only [phase,registeredSplitPhase,dif_pos i.isLt,chargedPhaseRegister,base,slope,
      Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have right : live.phase o (.inl j.val) = base - t • slope := by
    funext y
    change phase (.inl j.val) (e.symm y) = _
    simp only [phase,registeredSplitPhase,dif_pos j.isLt,chargedPhaseRegister,same,opposite,base,slope,
      Function.comp_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,mul_neg,sub_eq_add_neg]
  change read (sampledPrimaryLabel i - sampledPrimaryLabel j) = (2*t) • fderiv ℝ slope z
  rw [map_sub,single,single,left,right]
  have plus : fderiv ℝ (base + t • slope) z = fderiv ℝ base z + t • fderiv ℝ slope z :=
    (reg.hasFDerivAt.add (dir.hasFDerivAt.const_smul t)).fderiv
  have minus : fderiv ℝ (base - t • slope) z = fderiv ℝ base z - t • fderiv ℝ slope z :=
    (reg.hasFDerivAt.sub (dir.hasFDerivAt.const_smul t)).fderiv
  rw [plus,minus]
  module

#print axioms registered_split_difference_frequency

/-- Exact row on the occupied source body, in any observing chart.
Its direction is the new mark pulled back by the genuine chart transition. -/
theorem registered_split_marked_difference {site : Site} {k : ℕ}
    (src : Fin k → FixedGaussianMaterial site) (other : Letter → M → ℝ)
    (later : Letter → ℝ) (d : Pos) (ξ : Fin k → StrongDual ℝ X) (c : Fin k → ℝ)
    (i j : Fin k) (same : src j = src i) (paired : ξ j = ξ i) (up : c i = 1) (down : c j = -1)
    (t : ℝ) (o : L) (z : X) (hz : z ∈ (site.chart o).target)
    (seen : (site.chart o).symm z ∈ (src i).chart.symm '' (src i).body) :
    let direction := fun a => c a • registeredSplitDirection (src a) (ξ a)
    let phase := registeredSplitPhase (chargedPhaseRegister src other) direction t
    let live := site.withMaterialPhases phase (chargedWaveRegister k d later)
    let transition := ((src i).chart : M → X) ∘ ((site.chart o).symm : X → M)
    forcingWordFrequency (sampledPrimaryLabel i - sampledPrimaryLabel j)
      (live.phase o) (live.wavelength o) ((d:ℝ)^2) z =
      (2*t) • (ξ i).comp (fderiv ℝ transition z) := by
  intro direction phase live transition
  let e := site.chart o
  let U : FixedGaussianMaterial site := {src i with frequency := ξ i}
  have first : direction i = U.extension.phase := by
    dsimp only [direction]
    rw [up,one_smul] <;> rfl
  have opposite : direction j = -direction i := by
    simp only [direction,down,up,same,paired,neg_one_smul,one_smul]
  have smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction i) := by
    rw [first]
    exact U.extension.smooth
  refine (registered_split_difference_frequency src other later d direction i j same opposite
    smooth t o z hz).trans ?_
  rw [first]
  obtain ⟨p,hp,back⟩ := seen
  have dom : p ∈ U.chart.target := U.target hp
  have hit : e.symm z ∈ U.chart.source := back ▸ U.chart.map_target dom
  have body : U.chart (e.symm z) ∈ U.body := by
    change U.chart.symm p = e.symm z at back
    rw [← back,U.chart.right_inv dom]
    exact hp
  have germ := (U.extension.observed_germ e hz hit body).symm
  let Ω := e.target ∩ (e.symm : X → M) ⁻¹' U.chart.source
  have reg : ContDiffOn ℝ ∞ transition Ω := maximalTransition_contDiffOn
    U.localPhase.smoothChart (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) _ _)
  have op : IsOpen Ω := e.isOpen_inter_preimage_symm U.chart.open_source
  have diff := (reg.contDiffAt (op.mem_nhds ⟨hz,hit⟩)).differentiableAt (by simp)
  apply congrArg (fun v : StrongDual ℝ X => (2*t) • v)
  refine germ.fderiv_eq.trans ?_
  exact ((ξ i).hasFDerivAt.comp z (diff.hasFDerivAt.sub_const (src i).center)).fderiv

#print axioms registered_split_marked_difference

end RegisteredSplitPhase

section RegisteredTiltSplit

set_option maxHeartbeats 64000000
set_option maxRecDepth 26000

/-- The two halves of the actual rate book pay for the inverse-carrier
perturbation at every lower order and every smaller width. -/
theorem registered_split_paid (site : Site) (W : Weight) (named : W.label = sampledPrimaryLabel)
    (phase : Letter → M → ℝ) (wave : Letter → ℝ) (N : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1)
    (rate : ForcingSeedRate) (τ : ℝ)
    (old : ∀ o z, z ∈ site.obs o →
      (site.withMaterialPhases phase wave).observedVelocityWindow W o N v (registeredSplitHalf rate) τ 0 z)
    (direction : Fin W.weight.count → M → ℝ)
    (smooth : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction j)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      let live := site.withMaterialPhases (registeredSplitPhase phase direction t) wave
      ∀ o : L, ∀ z ∈ site.obs o, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ v →
        live.observedVelocityWindow W o m w rate τ 0 z := by
  obtain ⟨r,hr,run⟩ := registered_split_velocity_window site W named phase wave direction smooth
    N 2 (by norm_num)
  refine ⟨r,hr,?_⟩
  intro t ht live o z hz m hm w hw
  have paid := run t ht o z hz N le_rfl v small (registeredSplitHalf rate) τ 0 (old o z hz)
  rw [registered_split_half_twice] at paid
  exact registered_velocity_window_lower live W paid hm hw

#print axioms registered_split_paid

/-- Both real copies of every original letter carry mutually opposite
phase increments, at the same old wavelength. -/
def registeredTiltSign (U : Weight) (a b : ℝ)
    (k : Fin (registeredTiltWeight U a b).weight.count) : ℝ :=
  let p := (Fintype.equivFin (Σ r : Fin 2, Fin (registeredTiltPair U a b r).weight.count)).symm k
  if p.1 = 0 then 1 else -1

/-- One radius works simultaneously for all desired transverse marks
of a fixed choice, all observations and all lower orders. -/
def RegisteredTiltSplit (site : Site) (U : Weight) (a b : ℝ)
    (src : Fin U.weight.count → FixedGaussianMaterial site) (other : Letter → M → ℝ)
    (later : Letter → ℝ) (d : Pos) (N : ℕ) (v : Pos) (rate : ForcingSeedRate) (τ : ℝ) : Prop :=
  let W := registeredTiltWeight U a b
  let key := registeredTiltKey U a b
  let slot := registeredTiltSlot U a b
  let phase := chargedPhaseRegister (site:=site) (src ∘ key) other
  let wave := chargedWaveRegister W.weight.count d later
  ∀ ξ : Fin U.weight.count → StrongDual ℝ X,
    let direction := fun j => registeredTiltSign U a b j •
      registeredSplitDirection (src (key j)) (ξ (key j))
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      let angles := registeredSplitPhase phase direction t
      let live := site.withMaterialPhases angles wave
      (∀ i : Fin U.weight.count,
        angles (.inl (slot 0 i).val) = (src i).extension.phase + t • registeredSplitDirection (src i) (ξ i) ∧
        angles (.inl (slot 1 i).val) = (src i).extension.phase - t • registeredSplitDirection (src i) (ξ i)) ∧
      (∀ i : Fin U.weight.count, ∀ o : L, ∀ z ∈ (site.chart o).target,
        (site.chart o).symm z ∈ (src i).chart.symm '' (src i).body →
        forcingWordFrequency (W.label (slot 0 i) - W.label (slot 1 i))
          (live.phase o) (live.wavelength o) ((d:ℝ)^2) z =
          (2*t) • (ξ i).comp (fderiv ℝ (((src i).chart : M → X) ∘ ((site.chart o).symm : X → M)) z)) ∧
      ∀ o : L, ∀ z ∈ site.obs o, ∀ m ≤ N, ∀ w : Pos, (w:ℝ) ≤ v →
        live.observedVelocityWindow W o m w rate τ 0 z

theorem registered_tilt_split (site : Site) (U : Weight) (a b : ℝ)
    (src : Fin U.weight.count → FixedGaussianMaterial site) (other : Letter → M → ℝ)
    (later : Letter → ℝ) (d : Pos) (N : ℕ) (v : Pos) (small : (v:ℝ) ≤ 1)
    (rate : ForcingSeedRate) (τ : ℝ) :
    let W := registeredTiltWeight U a b
    let key := registeredTiltKey U a b
    let phase := chargedPhaseRegister (site:=site) (src ∘ key) other
    let wave := chargedWaveRegister W.weight.count d later
    (∀ o z, z ∈ site.obs o →
      (site.withMaterialPhases phase wave).observedVelocityWindow W o N v (registeredSplitHalf rate) τ 0 z) →
    RegisteredTiltSplit site U a b src other later d N v rate τ := by
  intro W key phase wave old
  unfold RegisteredTiltSplit
  intro W₁ key₁ slot phase₁ wave₁ ξ direction
  have atSlot (t : Fin 2) (i : Fin U.weight.count) : key (slot t i) = i :=
    registered_tilt_slot_key U a b t i
  have sign (t : Fin 2) (i : Fin U.weight.count) :
      registeredTiltSign U a b (slot t i) = if t = 0 then 1 else -1 := by
    dsimp only [registeredTiltSign,slot,registeredTiltSlot]
    rw [Equiv.symm_apply_apply]
  obtain ⟨r,hr,run⟩ := registered_split_charged site W rfl (src ∘ key) other wave
    (ξ ∘ key) (registeredTiltSign U a b) N 2 (by norm_num)
  refine ⟨r,hr,?_⟩
  intro t ht angles live
  have actual := run t ht
  have forward (i : Fin U.weight.count) : registeredTiltSign U a b (slot 0 i) = 1 :=
    (sign 0 i).trans (if_pos rfl)
  have backward (i : Fin U.weight.count) : registeredTiltSign U a b (slot 1 i) = -1 :=
    (sign 1 i).trans (if_neg (by decide))
  refine ⟨?_,?_,?_⟩
  · intro i
    constructor
    · simpa only [chargedPhaseRegister,dif_pos (slot 0 i).isLt,Function.comp_apply,atSlot,forward,mul_one]
        using actual.1 (slot 0 i)
    simpa only [chargedPhaseRegister,dif_pos (slot 1 i).isLt,Function.comp_apply,atSlot,backward,
      mul_neg_one,neg_smul,sub_eq_add_neg] using actual.1 (slot 1 i)
  · intro i o z hz seen
    have one : (src ∘ key) (slot 0 i) = src i := congrArg src (atSlot 0 i)
    have two : (src ∘ key) (slot 1 i) = src i := congrArg src (atSlot 1 i)
    have pick : (ξ ∘ key) (slot 0 i) = ξ i := congrArg ξ (atSlot 0 i)
    have paired : (ξ ∘ key) (slot 1 i) = (ξ ∘ key) (slot 0 i) :=
      (congrArg ξ (atSlot 1 i)).trans pick.symm
    have read := registered_split_marked_difference (src ∘ key) other later d (ξ ∘ key)
      (registeredTiltSign U a b) (slot 0 i) (slot 1 i) (two.trans one.symm) paired
      (forward i) (backward i) t o z hz (by rw [one]; exact seen)
    refine read.trans ?_
    change (2*t) • ((ξ ∘ key) (slot 0 i)).comp
      (fderiv ℝ ((((src ∘ key) (slot 0 i)).chart : M → X) ∘ ((site.chart o).symm : X → M)) z) = _
    rw [one,pick]
  intro o z hz m hm w hw
  have paid := actual.2 o z hz N le_rfl v small (registeredSplitHalf rate) τ 0 (old o z hz)
  rw [registered_split_half_twice] at paid
  exact registered_velocity_window_lower live W paid hm hw

#print axioms registered_tilt_split

end RegisteredTiltSplit

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
