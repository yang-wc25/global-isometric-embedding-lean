import CriticalEmbedding.Feedback.HarmonicRectangles
import CriticalEmbedding.Feedback.QuarterGauge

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
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore
section QuarterGauge

section SupportPrice

def registeredGaugeSignal (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (im : Bool) (y : X) : ℝ :=
  χ y * Real.exp (-(m.damping y y)/2) *
    (if im then Real.sin (m.chirp y y/2) else Real.cos (m.chirp y y/2))

theorem registered_gauge_signal_smooth (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (im : Bool) (smooth : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (registeredGaugeSignal m χ im) := by
  have a : ContDiff ℝ ∞ (fun y => χ y * Real.exp (-(m.damping y y)/2)) := smooth.mul (((m.damping.contDiff.clm_apply contDiff_id).neg.div_const 2).exp)
  have t : ContDiff ℝ ∞ (fun y => m.chirp y y / 2) :=
    (m.chirp.contDiff.clm_apply contDiff_id).div_const _
  cases im
  · exact a.mul t.cos
  · exact a.mul t.sin

set_option maxHeartbeats 3800000 in
/-- Recover both normalized profiles from the physical fields, even when
the material is only specified by its native output. -/
theorem registered_gauge_profiles {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) :
    let z := T.center
    let d := T.width
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let V := fun a b => registeredGaugeField a b z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    let P := fun y : X => m.realCoeff 0 + (d:ℝ)^2 • C₁ - L₀ ((d:ℝ) • y)
    let Q := fun y : X => m.imagCoeff 0 - (d:ℝ)^2 • C₀ - L₁ ((d:ℝ) • y)
    let g := registeredGaugeSignal m T.cutoff false
    let j := registeredGaugeSignal m T.cutoff true
    T.nativeReal = V c s → T.nativeImag = V s (-c) →
      registeredCoreProfile T false = (fun y => g y • P y - j y • Q y) ∧
      registeredCoreProfile T true = (fun y => j y • P y + g y • Q y) := by
  intro z d c s V P Q g j re im
  let δ := (d:ℝ)^2
  have nz : δ ≠ 0 := pow_ne_zero _ d.property.ne'
  have read (y : X) :
      registeredCoreProfile T false y = g y • P y - j y • Q y ∧
      registeredCoreProfile T true y = j y • P y + g y • Q y := by
    let x := z+(d:ℝ) • y
    let t := GaussianPrimary.phase m.frequency z x/δ
    have yy : GaussianPrimary.offset z d x = y := GaussianPrimary.offset_centered d.property.ne' z y
    have back : x-z = (d:ℝ) • y := add_sub_cancel_left _ _
    have hc : c x = δ*(Real.cos t*g y - Real.sin t*j y) := by
      simp only [c,registeredGroundCarrier,one_smul,yy,g,j,registeredGaugeSignal,
        Bool.false_eq_true,if_false,if_true,t,GaussianPrimary.phase,δ,Real.cos_add]
      ring
    have hs : s x = δ*(Real.sin t*g y + Real.cos t*j y) := by
      simp only [s,registeredGroundCarrier,one_smul,yy,g,j,registeredGaugeSignal,
        Bool.false_eq_true,if_false,if_true,t,GaussianPrimary.phase,δ,Real.sin_add]
      ring
    have r : T.nativeReal x = Real.cos t • (δ • registeredCoreProfile T false y) -
        Real.sin t • (δ • registeredCoreProfile T true y) := by
      rw [← yy]
      change GaussianPrimary.realPosition T.frequency T.realShape T.imagShape z d x = _
      rw [freq]
      exact (GaussianPrimary.position_rotation m.frequency T.realShape T.imagShape z d x).1
    have i : T.nativeImag x = Real.sin t • (δ • registeredCoreProfile T false y) +
        Real.cos t • (δ • registeredCoreProfile T true y) := by
      rw [← yy]
      change GaussianPrimary.imagPosition T.frequency T.realShape T.imagShape z d x = _
      rw [freq]
      exact (GaussianPrimary.position_rotation m.frequency T.realShape T.imagShape z d x).2
    have undo (a : Y) : (Real.cos t ^ 2 + Real.sin t ^ 2) • (δ • a) = δ • a := by
      rw [Real.cos_sq_add_sin_sq,one_smul]
    have cancel {a b : Y} (h : δ • a = δ • b) : a = b := by
      simpa only [inv_smul_smul₀ nz] using congrArg (fun w : Y => δ⁻¹ • w) h
    constructor
    · apply cancel
      calc
        _ = Real.cos t • T.nativeReal x + Real.sin t • T.nativeImag x := by
          rw [← undo (registeredCoreProfile T false y),r,i]
          module
        _ = _ := by
          rw [re,im,← undo (g y • P y - j y • Q y)]
          simp only [V,registeredGaugeField,Pi.neg_apply,hc,hs,back,P,Q,δ]
          module
    apply cancel
    calc
      _ = Real.cos t • T.nativeImag x - Real.sin t • T.nativeReal x := by
        rw [← undo (registeredCoreProfile T true y),r,i]
        module
      _ = _ := by
        rw [re,im,← undo (j y • P y + g y • Q y)]
        simp only [V,registeredGaugeField,Pi.neg_apply,hc,hs,back,P,Q,δ]
        module
  exact ⟨funext fun y => (read y).1,funext fun y => (read y).2⟩

#print axioms registered_gauge_profiles

set_option maxHeartbeats 3300000 in
theorem registered_gauge_profile_cost {site : Site} (T : FixedGaussianMaterial site)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (freq : T.frequency = m.frequency)
    (C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (N : ℕ) :
    let z := T.center
    let d := T.width
    let c := registeredGroundCarrier m T.cutoff 1 d z false
    let s := registeredGroundCarrier m T.cutoff 1 d z true
    let V := fun a b => registeredGaugeField a b z ((d:ℝ)^2)
      (m.realCoeff 0) (m.imagCoeff 0) C₀ C₁ L₀ L₁
    let Z := GaussianPrimary.offset z d '' T.body
    let ell : Pos := ⟨1,one_pos⟩
    let K := fun im => registeredWindowCost (N+1) ell Z (registeredGaugeSignal m T.cutoff im)
    let r := registeredWindowCost (N+1) ell Z (id : X → X)
    let P := ‖m.realCoeff 0 + (d:ℝ)^2 • C₁‖ + ‖L₀‖*(|d.val| * r)
    let Q := ‖m.imagCoeff 0 - (d:ℝ)^2 • C₀‖ + ‖L₁‖*(|d.val| * r)
    T.nativeReal = V c s → T.nativeImag = V s (-c) →
      registeredTransitionShape T N ≤ max
        (2^(N+1)*K false*P + 2^(N+1)*K true*Q)
        (2^(N+1)*K true*P + 2^(N+1)*K false*Q) := by
  intro z d c s V Z ell K r P Q re im
  have off : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have compact : IsCompact Z :=
    (primaryCutoffBody_compact T.cutoff T.compact z d).image off.continuous
  have sig (i : Bool) : ForcingJet (N+1) ell univ Z (registeredGaugeSignal m T.cutoff i) (K i) :=
    (registered_window_jet (N+1) ell Z univ _ compact isOpen_univ (subset_univ _)
      (registered_gauge_signal_smooth m T.cutoff i T.regular).contDiffOn).1
  have coord := ForcingJet.scale isOpen_univ (subset_univ Z) (d:ℝ)
    (registered_window_jet (N+1) ell Z univ id compact isOpen_univ (subset_univ _)
      contDiff_id.contDiffOn).1
  have p := ForcingJet.sub isOpen_univ (subset_univ Z) (ForcingJet.const (m.realCoeff 0 + (d:ℝ)^2 • C₁))
    (ForcingJet.linear isOpen_univ (subset_univ Z) L₀ coord)
  have q := ForcingJet.sub isOpen_univ (subset_univ Z) (ForcingJet.const (m.imagCoeff 0 - (d:ℝ)^2 • C₀))
    (ForcingJet.linear isOpen_univ (subset_univ Z) L₁ coord)
  obtain ⟨a,b⟩ := registered_gauge_profiles T m freq C₀ C₁ L₀ L₁ re im
  change max (registeredWindowCost (N+1) ell Z (registeredCoreProfile T false))
    (registeredWindowCost (N+1) ell Z (registeredCoreProfile T true)) ≤ _
  rw [a,b]
  have left := ForcingJet.sub isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) p)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) q)
  have right := ForcingJet.add isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig true) p)
    (ForcingJet.product isOpen_univ (subset_univ Z) (sig false) q)
  exact max_le_max
    ((registered_window_jet (N+1) ell Z univ _ compact isOpen_univ (subset_univ _) left.smooth).2 _ left)
    ((registered_window_jet (N+1) ell Z univ _ compact isOpen_univ (subset_univ _) right.smooth).2 _ right)

#print axioms registered_gauge_profile_cost

set_option maxHeartbeats 3200000 in
theorem registered_gauge_slow_rotation (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (z x u : X) :
    let δ := (d:ℝ)^2
    let y := GaussianPrimary.offset z d
    let t := GaussianPrimary.phase m.frequency z x/δ
    let g := registeredGaugeSignal m χ false ∘ y
    let j := registeredGaugeSignal m χ true ∘ y
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    δ*fderiv ℝ c x u+s x*m.frequency u =
      δ^2*(Real.cos t*fderiv ℝ g x u - Real.sin t*fderiv ℝ j x u) ∧
    δ*fderiv ℝ s x u-c x*m.frequency u =
      δ^2*(Real.cos t*fderiv ℝ j x u + Real.sin t*fderiv ℝ g x u) := by
  intro δ y t g j c s
  let a := fun v => χ (y v) * Real.exp (-(m.damping (y v) (y v))/2)
  let b := fun v => m.chirp (y v) (y v)/2
  have sy : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have sa : ContDiff ℝ ∞ a := (sc.comp sy).mul ((((m.damping.contDiff.comp sy).clm_apply sy).neg.div_const 2).exp)
  have sb : ContDiff ℝ ∞ b := ((m.chirp.contDiff.comp sy).clm_apply sy).div_const _
  have da := (sa.differentiable (by simp) x).hasFDerivAt
  have db := (sb.differentiable (by simp) x).hasFDerivAt
  have dg : g = fun v => a v * Real.cos (b v) := rfl
  have dj : j = fun v => a v * Real.sin (b v) := rfl
  obtain ⟨r,i⟩ := registered_gauge_channels m χ sc d z x u
  change δ*fderiv ℝ c x u+s x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.cos (t+b x) - a x*Real.sin (t+b x)*fderiv ℝ b x u) at r
  change δ*fderiv ℝ s x u-c x*m.frequency u =
      δ^2*(fderiv ℝ a x u*Real.sin (t+b x) + a x*Real.cos (t+b x)*fderiv ℝ b x u) at i
  rw [r,i,dg,dj,(da.mul db.cos).fderiv,(da.mul db.sin).fderiv,Real.cos_add,Real.sin_add]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  constructor <;> ring

private theorem registered_gauge_pull {N : ℕ} (d : Pos) (z : X) (Z : Set X) (g : X → ℝ)
    (K : ℝ) (jet : ForcingJet N ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z) g K) :
    ForcingJet N d univ Z (g ∘ GaussianPrimary.offset z d) K := by
  let f := g ∘ GaussianPrimary.offset z d
  have off : ContDiff ℝ ∞ (GaussianPrimary.offset z d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have sm : ContDiff ℝ ∞ f := (contDiffOn_univ.mp jet.smooth).comp off
  have same : (fun y => f (z+(d:ℝ) • y)) = g :=
    funext fun y => congrArg g (GaussianPrimary.offset_centered d.property.ne' z y)
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk x hx
  let y := GaussianPrimary.offset z d x
  have back : z+(d:ℝ) • y = x := by
    change z+(d:ℝ) • ((d:ℝ)⁻¹ • (x-z)) = x
    rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
  have b : (1:ℝ)^k * ‖iteratedFDeriv ℝ k g y‖ ≤ K :=
    jet.budget.2.2 k hk y ⟨x,hx,rfl⟩
  rw [one_pow,one_mul,← same,registered_affine_jet_norm,back] at b
  exact b

private theorem registered_gauge_deriv_cost {N : ℕ} {d : Pos} {Z : Set X} {g : X → ℝ}
    {K : ℝ} (jet : ForcingJet (N+1) d univ Z g K) (u : X) :
    ForcingJet N d univ Z (fun x => fderiv ℝ g x u) (‖u‖*(K/(d:ℝ))) := by
  have raw : ForcingJet N d univ Z (fderiv ℝ g) (K/(d:ℝ)) := by
    apply ForcingJet.derivative isOpen_univ jet.smooth (div_nonneg jet.budget.2.1 d.property.le)
    intro l hl x hx
    rw [le_div_iff₀ d.property]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      jet.budget.2.2 (l+1) (Nat.succ_le_succ hl) x hx
  let L : StrongDual ℝ X →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have cap : ‖L‖ ≤ ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    exact (a.le_opNorm u).trans_eq (mul_comm _ _)
  exact (ForcingJet.linear isOpen_univ (subset_univ Z) L raw).increase
    (mul_le_mul_of_nonneg_right cap raw.budget.2.1)

set_option maxHeartbeats 3500000 in
/-- The cutoff is differentiated at its actual slow width. The two
fast terms cancel before taking the jet, leaving the factor d³. -/
theorem registered_gauge_slow_cost (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (small : (d:ℝ) ≤ 1)
    (z : X) (Z : Set X) (compact : IsCompact Z) (N : ℕ) (u : X) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let y := GaussianPrimary.offset z d
    let K := fun i => registeredWindowCost (N+1) ⟨1,one_pos⟩ (y '' Z)
      (registeredGaugeSignal m χ i)
    let C := (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖u‖*(K false+K true)
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    ForcingJet N δ univ Z (fun x => (δ:ℝ)*fderiv ℝ c x u+s x*m.frequency u) C ∧
    ForcingJet N δ univ Z (fun x => (δ:ℝ)*fderiv ℝ s x u-c x*m.frequency u) C := by
  intro δ y K C c s
  have off : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have fit : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have paid (i : Bool) : ForcingJet N δ univ Z
      (fun x => fderiv ℝ (registeredGaugeSignal m χ i ∘ y) x u) (‖u‖*(K i/(d:ℝ))) := by
    have jet := (registered_window_jet (N+1) ⟨1,one_pos⟩ (y '' Z) univ _
      (compact.image off.continuous) isOpen_univ (subset_univ _)
      (registered_gauge_signal_smooth m χ i sc).contDiffOn).1
    have raw := registered_gauge_deriv_cost (registered_gauge_pull d z Z _ _ jet) u
    simpa only [max_eq_left ((div_le_one d.property).mpr fit),one_pow,one_mul] using
      raw.change_width (v:=δ) (le_refl N) (Subset.refl univ) (Subset.refl Z)
  obtain ⟨r,t⟩ := registered_K_trig m.frequency z δ N
  have a := registered_trim_jet r Subset.rfl (subset_univ Z)
  have b := registered_trim_jet t Subset.rfl (subset_univ Z)
  have left := ForcingJet.scale isOpen_univ (subset_univ Z) ((δ:ℝ)^2)
    (ForcingJet.sub isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) a (paid false))
      (ForcingJet.product isOpen_univ (subset_univ Z) b (paid true)))
  have right := ForcingJet.scale isOpen_univ (subset_univ Z) ((δ:ℝ)^2)
    (ForcingJet.add isOpen_univ (subset_univ Z)
      (ForcingJet.product isOpen_univ (subset_univ Z) a (paid true))
      (ForcingJet.product isOpen_univ (subset_univ Z) b (paid false)))
  have nz := d.property.ne'
  constructor
  · apply ForcingJet.congr isOpen_univ (subset_univ Z) (left.increase («D»:=C) (by
      rw [abs_of_nonneg (sq_nonneg _)]
      apply le_of_eq
      dsimp only [δ,C]
      field_simp [nz] <;> ring))
    exact fun x _ => (registered_gauge_slow_rotation m χ sc d z x u).1
  apply ForcingJet.congr isOpen_univ (subset_univ Z) (right.increase («D»:=C) (by
    rw [abs_of_nonneg (sq_nonneg _)]
    apply le_of_eq
    dsimp only [δ,C]
    field_simp [nz] <;> ring))
  exact fun x _ => (registered_gauge_slow_rotation m χ sc d z x u).2

#print axioms registered_gauge_slow_rotation
#print axioms registered_gauge_slow_cost

/-- Cost of the unsymmetrized Taylor term. The two reference increments
are charged separately at orders two and one. -/
def registeredGaugeTailCost (N : ℕ) (δ r R₁ R₂ «D» E : ℝ)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (u v : X) : ℝ :=
  let p := ‖u‖*(«D»/δ)
  let q := ‖u‖*(E/δ)
  let move := 2^N*p*(‖δ • C₁‖+‖L₀‖*r) + 2^N*q*(‖(-δ) • C₀‖+‖L₁‖*r)
    + 2^N*«D»*‖L₀ u‖ + 2^N*E*‖L₁ u‖
  2^N*(‖v‖*R₂)*(2^N*p*‖A‖+2^N*q*‖B‖) + 2^N*(‖v‖*R₁)*move

set_option maxHeartbeats 4300000 in
theorem registered_gauge_tail_cost (N : ℕ) (δ : Pos) (O Z : Set X)
    (op : IsOpen O) (sub : Z ⊆ O) (compact : IsCompact Z)
    (F : X → X →L[ℝ] Y) (sf : ContDiffOn ℝ ∞ F O)
    (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y) (z u v : X)
    (c s : X → ℝ) (sc : ContDiff ℝ ∞ c) (ss : ContDiff ℝ ∞ s) :
    let h := fun x => x-z
    let r := registeredWindowCost N δ Z h
    let R₁ := registeredWindowCost N δ Z (fun x => F x-J)
    let R₂ := registeredWindowCost N δ Z (fun x => F x-J-H (h x))
    let «D» := registeredWindowCost (N+1) δ Z c
    let E := registeredWindowCost (N+1) δ Z s
    let change := fun x w => registeredGaugeChange δ (c x) (s x)
      (fderiv ℝ c x w) (fderiv ℝ s x w) C₀ C₁ L₀ L₁ (h x) w
    ForcingJet N δ O Z (fun x => registeredGaugeTail (F x) J (H (h x)) A B
      (fderiv ℝ c x) (fderiv ℝ s x) (change x) u v)
      (registeredGaugeTailCost N δ r R₁ R₂ «D» E A B C₀ C₁ L₀ L₁ u v) := by
  intro h r R₁ R₂ «D» E change
  have sh : ContDiff ℝ ∞ h := contDiff_id.sub contDiff_const
  have coord := (registered_window_jet N δ Z O h compact op sub sh.contDiffOn).1
  have f₁ := (registered_window_jet N δ Z O (fun x => F x-J) compact op sub
    (sf.sub contDiffOn_const)).1
  have f₂ := (registered_window_jet N δ Z O (fun x => F x-J-H (h x)) compact op sub
    ((sf.sub contDiffOn_const).sub (H.contDiff.comp sh).contDiffOn)).1
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y v
  have cap : ‖ev‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    exact (a.le_opNorm v).trans_eq (mul_comm _ _)
  have first := (ForcingJet.linear op sub ev f₁).increase
    (mul_le_mul_of_nonneg_right cap f₁.budget.2.1)
  have second := (ForcingJet.linear op sub ev f₂).increase
    (mul_le_mul_of_nonneg_right cap f₂.budget.2.1)
  have jc := (registered_window_jet (N+1) δ Z univ c compact isOpen_univ (subset_univ Z) sc.contDiffOn).1
  have js := (registered_window_jet (N+1) δ Z univ s compact isOpen_univ (subset_univ Z) ss.contDiffOn).1
  have dc := registered_trim_jet (registered_gauge_deriv_cost jc u) (subset_univ O) (Subset.refl Z)
  have ds := registered_trim_jet (registered_gauge_deriv_cost js u) (subset_univ O) (Subset.refl Z)
  have a := registered_trim_jet (registered_lower_jet jc) (subset_univ O) (Subset.refl Z)
  have b := registered_trim_jet (registered_lower_jet js) (subset_univ O) (Subset.refl Z)
  have p := ForcingJet.sub op sub (ForcingJet.const ((δ:ℝ) • C₁)) (ForcingJet.linear op sub L₀ coord)
  have q := ForcingJet.sub op sub (ForcingJet.const ((-(δ:ℝ)) • C₀)) (ForcingJet.linear op sub L₁ coord)
  have base := ForcingJet.sub op sub (ForcingJet.product op sub dc (ForcingJet.const A))
    (ForcingJet.product op sub ds (ForcingJet.const B))
  have move := ForcingJet.add op sub (ForcingJet.sub op sub
    (ForcingJet.sub op sub (ForcingJet.product op sub dc p) (ForcingJet.product op sub ds q))
    (ForcingJet.product op sub a (ForcingJet.const (L₀ u))))
    (ForcingJet.product op sub b (ForcingJet.const (L₁ u)))
  let ip : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have bound : ‖ip‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun y => norm_inner_le_norm x y)
  exact ForcingJet.add op sub (ForcingJet.bilinear op sub ip bound second base)
    (ForcingJet.bilinear op sub ip bound first move)

#print axioms registered_gauge_tail_cost

set_option maxHeartbeats 5500000 in
/-- Apply directly to the identity returned by registered_gauge_atom. -/
theorem registered_gauge_support_cost (N : ℕ) (O Z : Set X)
    (op : IsOpen O) (sub : Z ⊆ O) (compact : IsCompact Z)
    (F : X → X →L[ℝ] Y) (sf : ContDiffOn ℝ ∞ F O)
    (J : X →L[ℝ] Y) (H : X →L[ℝ] X →L[ℝ] Y)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (χ : X → ℝ) (regular : ContDiff ℝ ∞ χ)
    (d : Pos) (small : (d:ℝ) ≤ 1) (z u v : X) (b : Fin 2 → StrongDual ℝ X)
    (σ : ℝ) (out : X → ℝ) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let h := fun x => x-z
    let c := registeredGroundCarrier m χ 1 d z false
    let s := registeredGroundCarrier m χ 1 d z true
    let r := registeredWindowCost N δ Z h
    let R₁ := registeredWindowCost N δ Z (fun x => F x-J)
    let R₂ := registeredWindowCost N δ Z (fun x => F x-J-H (h x))
    let «D» := registeredWindowCost (N+1) δ Z c
    let E := registeredWindowCost (N+1) δ Z s
    let K := fun i => registeredWindowCost (N+1) ⟨1,one_pos⟩ (GaussianPrimary.offset z d '' Z)
      (registeredGaugeSignal m χ i)
    let P := registeredGaugeTailCost N δ r R₁ R₂ «D» E A B C₀ C₁ L₀ L₁
    let W := fun w : X => (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖w‖*(K false+K true)
    let S := fun w t : X => |b 1 t| * W w + |b 0 t| * W w
    (∀ x ∈ O,
      let dc := fderiv ℝ c x
      let ds := fderiv ℝ s x
      let change := fun w => registeredGaugeChange δ (c x) (s x) (dc w) (ds w) C₀ C₁ L₀ L₁ (h x) w
      let tail := registeredGaugeTail (F x) J (H (h x)) A B dc ds change
      let slow := fun w t => ((δ:ℝ)*dc w+s x*m.frequency w)*b 1 t + ((δ:ℝ)*ds w-c x*m.frequency w)*b 0 t
      out x = σ⁻¹*(tail u v+tail v u) + slow u v+slow v u) →
    ForcingJet N δ O Z out (|σ⁻¹| * (P u v+P v u) + S u v + S v u) := by
  intro δ h c s r R₁ R₂ «D» E K P W S eq
  let off := GaussianPrimary.offset z d
  let t := fun x => m.frequency (x-z)/(d:ℝ)^2 + m.chirp (off x) (off x)/2
  let amp := fun x => (d:ℝ)^2*χ (off x)*Real.exp (-(m.damping (off x) (off x))/2)
  have so : ContDiff ℝ ∞ off := (contDiff_id.sub contDiff_const).const_smul _
  have st : ContDiff ℝ ∞ t :=
    ((m.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _).add
      (((m.chirp.contDiff.comp so).clm_apply so).div_const _)
  have sa : ContDiff ℝ ∞ amp := (contDiff_const.mul (regular.comp so)).mul
    ((((m.damping.contDiff.comp so).clm_apply so).neg.div_const 2).exp)
  have sc : ContDiff ℝ ∞ c := by
    have same : c = fun x => amp x*Real.cos (t x) := by
      funext x
      simp only [c,registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false] <;> rfl
    rw [same]
    exact sa.mul st.cos
  have ss : ContDiff ℝ ∞ s := by
    have same : s = fun x => amp x*Real.sin (t x) := by
      funext x
      simp only [s,registeredGroundCarrier,one_smul,if_true] <;> rfl
    rw [same]
    exact sa.mul st.sin
  have tail (w k : X) := registered_gauge_tail_cost N δ O Z op sub compact F sf J H
    A B C₀ C₁ L₀ L₁ z w k c s sc ss
  have slow (w k : X) : ForcingJet N δ O Z
      (fun x => ((δ:ℝ)*fderiv ℝ c x w+s x*m.frequency w)*b 1 k +
        ((δ:ℝ)*fderiv ℝ s x w-c x*m.frequency w)*b 0 k) (S w k) := by
    obtain ⟨a,e⟩ := registered_gauge_slow_cost m χ regular d small z Z compact N w
    apply ForcingJet.congr op sub (ForcingJet.add op sub
      (ForcingJet.scale op sub (b 1 k) (registered_trim_jet a (subset_univ O) (Subset.refl Z)))
      (ForcingJet.scale op sub (b 0 k) (registered_trim_jet e (subset_univ O) (Subset.refl Z))))
    intro x _
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  exact ForcingJet.congr op sub (ForcingJet.add op sub (ForcingJet.add op sub
    (ForcingJet.scale op sub σ⁻¹ (ForcingJet.add op sub (tail u v) (tail v u))) (slow u v))
    (slow v u)) (fun x hx => eq x hx)

#print axioms registered_gauge_support_cost

set_option maxHeartbeats 4200000 in
private theorem registered_gauge_scalar (N : ℕ)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (rate value : ℝ) (positive : 0 < rate)
    (floor : ∀ u : X, rate*‖u‖^2 ≤ m.damping u u)
    (size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value)
    (w : Y) (unit : ‖w‖ = 1) (scale : ℝ) (hs : scale ∈ Icc (0:ℝ) 1)
    (Z : Set X) (im : Bool) :
    let A := groundParameterMenu n rate value positive
    ForcingJet N ⟨1,one_pos⟩ univ Z
      (registeredGaugeSignal m (fun y => A.cutoff (scale • y)) im) (A.positionPrice N) := by
  intro A
  let p : GroundParameterSpace n := ((0,0),0,m.damping,m.chirp,w,0)
  have inside : p ∈ A.parameters := by
    change p ∈ groundParameterBody n rate value
    refine ⟨?_,Set.mem_iInter.mpr floor⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    change max ‖m.frequency‖ (max ‖m.damping‖ (max ‖m.chirp‖ (max ‖m.realCoeff 0‖ ‖m.imagCoeff 0‖))) ≤ value at size
    change max (max ‖(0:ℝ)‖ ‖(0:ℝ)‖)
      (max ‖(0:StrongDual ℝ X)‖ (max ‖m.damping‖ (max ‖m.chirp‖ (max ‖w‖ ‖(0:Y)‖)))) ≤ max 1 value
    simp only [max_le_iff] at size
    simp only [abs_zero,norm_zero,unit,max_le_iff]
    have one : (1:ℝ) ≤ max 1 value := le_max_left _ _
    have z := zero_le_one.trans one
    have top : value ≤ max 1 value := le_max_right _ _
    exact ⟨⟨z,z⟩,z,size.2.1.trans top,size.2.2.1.trans top,one,z⟩
  let read : Y →L[ℝ] ℝ := innerSL ℝ w
  have short : ‖read‖ ≤ 1 := (ContinuousLinearMap.opNorm_le_bound read (norm_nonneg w)
    (fun z => norm_inner_le_norm w z)).trans_eq unit
  have field := (A.paid N hs inside Z).2 true im
  have jet := ForcingJet.linear isOpen_univ (subset_univ Z) read field
  apply ForcingJet.congr isOpen_univ (subset_univ Z) (jet.increase («D»:=(A.positionPrice N:ℝ))
    ((mul_le_mul_of_nonneg_right short field.budget.2.1).trans_eq (one_mul _)))
  intro y _
  have poly (f : Fin 1 → Y) :
      (A.mark p).polynomial A.coordinate A.grade A.powers f y = f 0 := by
    change (A.mark p).polynomial A.coordinate (fun _ => 0) (fun _ _ => 0) f y = _
    simp [PolynomialMark.polynomial,Fin.sum_univ_one]
  have real : (A.mark p).realCoeff 0 = w := rfl
  have imag : (A.mark p).imagCoeff 0 = 0 := rfl
  have damp : (A.mark p).damping = m.damping := rfl
  have chirp : (A.mark p).chirp = m.chirp := rfl
  rw [Function.comp_apply,growingPrimaryProfile_eq]
  simp only [PolynomialMark.chirped,poly,real,imag,damp,chirp,if_true,smul_zero,add_zero,sub_zero]
  change _ = inner ℝ w _
  cases im <;> simp only [registeredGaugeSignal,Bool.false_eq_true,if_true,if_false,
    real_inner_smul_right,real_inner_self_eq_norm_sq,unit,neg_div] <;> ring

set_option maxHeartbeats 4500000 in
theorem ReachedGaussianPartition.registered_gauge_signal (order N : ℕ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (d w : Pos) (small : (d:ℝ)≤1) (within : (d:ℝ)≤w)
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale:ℝ)≤1) (scale : ℝ)
    (hs : scale∈Icc (0:ℝ) 1) (c : X) (hc : c∈(E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (Z : Set X) :
    let G := E₀.gaussian R order i
    let mk : PolynomialMark (Fin 1) n (criticalDim n) := (G.menu a).mark θ ((d:ℝ),c)
    let A := groundParameterMenu n rate value positive
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let fee := (2:ℝ)^N * materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N *
      (A.positionPrice N:ℝ)
    ∀ im : Bool, ForcingJet N ⟨1,one_pos⟩ univ Z
      (registeredGaugeSignal mk (fun y => mask (c+(d:ℝ) • y)*(R i.val).ground.cut (scale • y)) im) fee := by
  intro G mk A mask fee im
  have mark := (R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨c,hc⟩ (d:ℝ)
  let S := R i.val
  let field := S.packet.original a
  let pt := (c,field.offset c + S.packet.samplingRadius • (S.packet.key a θ).val)
  have live : pt ∈ field.angular.guard := S.packet.phasePoint_mem a θ c (S.subset hc)
  obtain ⟨nz,ind⟩ := registered_native_polarizations (field.angular.physical pt live)
  obtain ⟨u,v,hu,ka,kb⟩ := registered_joint_directions (field.frequency pt) (field.angular.right pt) nz ind
  let W := field.angular.realGround 1 pt
  have ne : W ≠ 0 := by
    intro zero
    have key := (field.angular.realGround_hessian_pairing 1 live v u).trans kb
    have zw : field.angular.realGround 1 pt = 0 := zero
    simp [zw] at key
  have normW := norm_ne_zero_iff.mpr ne
  have unit : ‖(‖W‖⁻¹) • W‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ normW]
  have scalar := registered_gauge_scalar N mk rate value positive mark.1 mark.2 _ unit scale hs Z im
  have maskJet := E₀.charged_offset_mask_price R i N w d within bumps siteSmall c Z
  apply ForcingJet.congr isOpen_univ (subset_univ Z)
    (ForcingJet.product isOpen_univ (subset_univ Z) maskJet scalar)
  intro y _
  rw [cut]
  simp only [registeredGaugeSignal,smul_eq_mul,mul_assoc]
  <;> rfl

#print axioms ReachedGaussianPartition.registered_gauge_signal

set_option maxHeartbeats 3600000 in
/-- The two physical carrier fees in the Taylor estimate are each
quadratic in width before the single velocity division. -/
theorem registered_gauge_carrier_cost (m : PolynomialMark (Fin 1) n (criticalDim n))
    (χ : X → ℝ) (sc : ContDiff ℝ ∞ χ) (d : Pos) (small : (d:ℝ) ≤ 1)
    (z : X) (Z : Set X) (compact : IsCompact Z) (N : ℕ) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let y := GaussianPrimary.offset z d
    let K := fun i => registeredWindowCost N ⟨1,one_pos⟩ (y '' Z)
      (registeredGaugeSignal m χ i)
    let C := 2^N*(max 1 ‖m.frequency‖)^N*(K false+K true)
    ∀ i, registeredWindowCost N δ Z (registeredGroundCarrier m χ 1 d z i) ≤ (δ:ℝ)*C := by
  intro δ y K C i
  have off : ContDiff ℝ ∞ y := (contDiff_id.sub contDiff_const).const_smul _
  have fit : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have paid (j : Bool) : ForcingJet N δ univ Z
      (registeredGaugeSignal m χ j ∘ y) (K j) := by
    have jet := (registered_window_jet N ⟨1,one_pos⟩ (y '' Z) univ _
      (compact.image off.continuous) isOpen_univ (subset_univ _)
      (registered_gauge_signal_smooth m χ j sc).contDiffOn).1
    have raw := registered_gauge_pull d z Z _ _ jet
    simpa only [max_eq_left ((div_le_one d.property).mpr fit),one_pow,one_mul] using
      raw.change_width (v:=δ) (le_refl N) (Subset.refl univ) (Subset.refl Z)
  obtain ⟨r,t⟩ := registered_K_trig m.frequency z δ N
  have a := registered_trim_jet r (Subset.refl univ) (subset_univ Z)
  have b := registered_trim_jet t (Subset.refl univ) (subset_univ Z)
  have price : ForcingJet N δ univ Z (registeredGroundCarrier m χ 1 d z i) ((δ:ℝ)*C) := by
    cases i
    · have left := ForcingJet.scale isOpen_univ (subset_univ Z) (δ:ℝ)
        (ForcingJet.sub isOpen_univ (subset_univ Z)
          (ForcingJet.product isOpen_univ (subset_univ Z) a (paid false))
          (ForcingJet.product isOpen_univ (subset_univ Z) b (paid true)))
      apply ForcingJet.congr isOpen_univ (subset_univ Z) (left.increase («D»:=(δ:ℝ)*C) (by
        rw [abs_of_pos δ.property]
        unfold C
        exact le_of_eq (by ring)))
      intro x _
      simp only [registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false,if_true,
        Pi.smul_apply,Pi.sub_apply,Function.comp_apply,registeredGaugeSignal,GaussianPrimary.phase,
        Real.cos_add,smul_eq_mul,δ,y]
      ring
    have right := ForcingJet.scale isOpen_univ (subset_univ Z) (δ:ℝ)
      (ForcingJet.add isOpen_univ (subset_univ Z)
        (ForcingJet.product isOpen_univ (subset_univ Z) b (paid false))
        (ForcingJet.product isOpen_univ (subset_univ Z) a (paid true)))
    apply ForcingJet.congr isOpen_univ (subset_univ Z) (right.increase («D»:=(δ:ℝ)*C) (by
      rw [abs_of_pos δ.property]
      unfold C
      exact le_of_eq (by ring)))
    intro x _
    simp only [registeredGroundCarrier,one_smul,Bool.false_eq_true,if_false,if_true,
      Pi.smul_apply,Pi.add_apply,Function.comp_apply,registeredGaugeSignal,GaussianPrimary.phase,
      Real.sin_add,smul_eq_mul,δ,y]
    ring
  exact (registered_window_jet N δ Z univ _ compact isOpen_univ (subset_univ _) price.smooth).2 _ price

#print axioms registered_gauge_carrier_cost

theorem registered_gauge_primitive {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (δ : Pos) (z : X) (r : ℝ) (wide : (δ:ℝ) ≤ r) (O : Set X)
    (op : IsOpen O) (inside : Metric.closedBall z r ⊆ O)
    (f : X → V) (sf : ContDiffOn ℝ ∞ f O) (zero : f z = 0) {K : ℝ}
    (paid : ForcingJet N δ O (Metric.closedBall z r) (fderiv ℝ f) K) :
    ForcingJet N δ O (Metric.closedBall z r) f (r*K) := by
  have rp := δ.property.le.trans wide
  have kp := paid.budget.2.1
  have top (x : X) (hx : x ∈ Metric.closedBall z r) : ‖fderiv ℝ f x‖ ≤ K := by
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using paid.budget.2.2 0 (by omega) x hx
  refine ⟨sf,sf.of_le (by simp),mul_nonneg rp kp,?_⟩
  intro k hk x hx
  cases k with
  | zero =>
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (sf.contDiffAt (op.mem_nhds (inside hy))).differentiableAt (by simp))
      top (Metric.mem_closedBall_self rp) hx
    rw [zero,sub_zero,← dist_eq_norm] at h
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,mul_comm r]
    exact h.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) kp)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,pow_succ,mul_comm ((δ:ℝ)^k),mul_assoc]
    exact mul_le_mul wide (paid.budget.2.2 k (by omega) x hx)
      (mul_nonneg (pow_nonneg δ.property.le _) (norm_nonneg _)) rp

set_option maxHeartbeats 3400000 in
/-- Quantitative reference costs on a chart ball. Only the unmodified
reference derivatives on the ball enter their prices. -/
theorem registered_gauge_reference_cost {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (δ : Pos) (z : X) (r : ℝ) (wide : (δ:ℝ) ≤ r)
    (O Z : Set X) (op : IsOpen O) (compact : IsCompact Z)
    (cover : Z ⊆ Metric.closedBall z r) (inside : Metric.closedBall z r ⊆ O)
    (F : X → V) (sf : ContDiffOn ℝ ∞ F O) :
    let B := Metric.closedBall z r
    let K₁ := registeredWindowCost N δ B (fderiv ℝ F)
    let K₂ := registeredWindowCost N δ B (fderiv ℝ (fderiv ℝ F))
    registeredWindowCost N δ Z (fun x => F x-F z) ≤ r*K₁ ∧
    registeredWindowCost N δ Z (fun x => F x-F z-fderiv ℝ F z (x-z)) ≤ r^2*K₂ := by
  intro B K₁ K₂
  have cb : IsCompact B := isCompact_closedBall _ _
  have sub := cover.trans inside
  have one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (g : X → W) (sg : ContDiffOn ℝ ∞ g O) :
      ForcingJet N δ O B (fun x => g x-g z)
        (r*registeredWindowCost N δ B (fderiv ℝ g)) := by
    have smooth := sg.fderiv_of_isOpen op (m:=∞) (by simp)
    have raw := (registered_window_jet N δ B O _ cb op inside smooth).1
    apply registered_gauge_primitive N δ z r wide O op inside _ (sg.sub contDiffOn_const) (sub_self _)
    apply ForcingJet.congr op inside raw
    intro x hx
    exact (((sg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.sub_const (g z)).fderiv
  have a := one F sf
  have b := one (fderiv ℝ F) (sf.fderiv_of_isOpen op (m:=∞) (by simp))
  constructor
  · exact (registered_window_jet N δ Z O _ compact op sub a.smooth).2 _
      (registered_trim_jet a (Subset.refl O) cover)
  let L := fderiv ℝ F z
  let f := fun x => F x-F z-L (x-z)
  have sm : ContDiffOn ℝ ∞ f O :=
    (sf.sub contDiffOn_const).sub (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have zero : f z = 0 := by simp [f]
  have paid : ForcingJet N δ O B f (r*(r*K₂)) := by
    apply registered_gauge_primitive N δ z r wide O op inside f sm zero
    apply ForcingJet.congr op inside b
    intro x hx
    have df := ((sf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have dl : HasFDerivAt (fun y => L (y-z)) L x := by
      simpa only [ContinuousLinearMap.comp_id] using
        (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z))
    exact ((df.sub_const (F z)).sub dl).fderiv
  rw [pow_two,mul_assoc]
  exact (registered_window_jet N δ Z O f compact op sub sm).2 _
    (registered_trim_jet paid (Subset.refl O) cover)

#print axioms registered_gauge_reference_cost

/-- The floor is for the normalized derivative.  The right inverse here
belongs to the original derivative in the chart. -/
theorem registered_rotation_inverse (J : X →L[ℝ] Y) (s : Pos) {weight α : ℝ}
    (ha : 0 < α)
    (floor : (s:ℝ)⁻¹ • J ∈ Installation.FirstJetClass.firstJets weight α) :
    ‖freeGramRightInverse J‖ ≤ 1 / ((s:ℝ)*α) := by
  have pos := mul_pos s.property ha
  have lower (u : X) : (s:ℝ)*α*‖u‖ ≤ ‖J u‖ := by
    have h : α*‖u‖ ≤ ‖((s:ℝ)⁻¹ • J) u‖ := floor.2 u
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr s.property),← div_eq_inv_mul,le_div_iff₀ s.property] at h
    rw [mul_assoc,mul_comm (s:ℝ)]
    exact h
  have inj : Function.Injective J := by
    intro u w eq
    have bound := lower (u-w)
    rw [map_sub,eq,sub_self,norm_zero] at bound
    by_contra ne
    exact (mul_pos pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).not_ge bound
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg zero_le_one pos.le)
  intro x
  let e := InnerProductSpace.toDual ℝ X
  obtain ⟨u,hu⟩ := Installation.dualTangentLift_mem_range J (e x)
  change J u = freeGramRightInverse J (e.symm (e x)) at hu
  rw [e.symm_apply_apply] at hu
  have hit : J.adjoint (J u) = x := by
    rw [hu]
    exact DFunLike.congr_fun (freeGramRightInverse_spec J inj) x
  rw [← hu,one_div,← div_eq_inv_mul,le_div_iff₀ pos]
  by_cases zero : u = 0
  · simp [zero]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  calc
    ‖J u‖ * ((s:ℝ)*α) * ‖u‖ = ‖J u‖ * ((s:ℝ)*α*‖u‖) := mul_assoc _ _ _
    _ ≤ ‖J u‖ * ‖J u‖ := mul_le_mul_of_nonneg_left (lower u) (norm_nonneg _)
    _ = inner ℝ (J u) (J u) := by rw [real_inner_self_eq_norm_sq,pow_two]
    _ = inner ℝ x u := by rw [← J.adjoint_inner_left,hit]
    _ ≤ ‖x‖ * ‖u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)

#print axioms registered_rotation_inverse

/-- The reference is sampled on the chart ball. Only the derivative
support of the chosen cutoff is used in its own price. -/
def registeredTransitionBallPrice (F : X → Y) (v : Y) («D» : X →L[ℝ] Y)
    (z : X) (χ : X → ℝ) (σ L : ℝ) (m : ℕ) (δ b : Pos) (Z : Set X) : ℝ :=
  let B := Metric.closedBall z (b:ℝ)
  let K₁ := registeredWindowCost m δ B (fderiv ℝ F)
  let K₂ := registeredWindowCost m δ B (fderiv ℝ (fderiv ℝ F))
  let c := registeredWindowCost (m+1) b Z χ
  2*((2:ℝ)^m*c*|σ⁻¹|*((2:ℝ)^m*K₂*(‖v‖ + 2*‖«D»‖*L*((b:ℝ)*K₁)) + ‖«D»‖*((b:ℝ)*K₂)))

set_option maxHeartbeats 5000000 in
/-- Pay one cutoff derivative by the radius gained from a normal central
value. The remaining terms use the original velocity and inverse floor. -/
theorem registered_transition_ball_price (F : X → Y) (v : Y) («D» : X →L[ℝ] Y)
    (z : X) (χ : X → ℝ) (σ L : ℝ) (m : ℕ) (δ b : Pos) {Z O : Set X}
    (compact : IsCompact Z) (op : IsOpen O) (cover : Z ⊆ Metric.closedBall z (b:ℝ))
    (inside : Metric.closedBall z (b:ℝ) ⊆ O) (wide : (δ:ℝ) ≤ (b:ℝ))
    (sf : ContDiffOn ℝ ∞ F O) (sc : ContDiff ℝ ∞ χ) (K : Y →L[ℝ] Y)
    (low cost : ℝ) :
    let J := fderiv ℝ F z
    let osc := registeredWindowCost m δ Z (fun y => fderiv ℝ F y - J)
    let travel := registeredWindowCost m δ Z (fun x => F x - F z)
    let rem := registeredWindowCost m δ Z (fun y => F y - F z - J (y-z))
    J.adjoint v = 0 → ‖freeGramRightInverse J‖ ≤ L →
    ‖K‖ ≤ 2*‖«D»‖*‖freeGramRightInverse J‖ → ‖J.adjoint.comp K‖ = ‖«D»‖ →
    low ≤ |σ⁻¹|*(‖J.adjoint v‖ + (2:ℝ)^m*osc*(‖v‖ + ‖K‖*travel) + ‖J.adjoint.comp K‖*rem) →
    cost ≤ 2*((2:ℝ)^m*(registeredWindowCost (m+1) b Z χ/(b:ℝ))*low) →
    cost ≤ registeredTransitionBallPrice F v «D» z χ σ L m δ b Z := by
  intro J osc travel rem zero inv cap bill paid outer
  let B := Metric.closedBall z (b:ℝ)
  let K₁ := registeredWindowCost m δ B (fderiv ℝ F)
  let K₂ := registeredWindowCost m δ B (fderiv ℝ (fderiv ℝ F))
  let c := registeredWindowCost (m+1) b Z χ
  have sub := cover.trans inside
  have tc := registered_gauge_reference_cost m δ z (b:ℝ) wide O Z op compact cover inside F sf
  have slope : osc ≤ (b:ℝ)*K₂ := (registered_gauge_reference_cost m δ z (b:ℝ) wide O Z
    op compact cover inside (fderiv ℝ F) (sf.fderiv_of_isOpen op (m:=∞) (by simp))).1
  have cn : 0 ≤ c := (registered_window_jet (m+1) b Z O χ compact op sub sc.contDiffOn).1.budget.2.1
  have tn : 0 ≤ travel := (registered_window_jet m δ Z O (fun x => F x-F z) compact op sub
    (sf.sub contDiffOn_const)).1.budget.2.1
  have kn : 0 ≤ K₂ := (registered_window_jet m δ B O _ (isCompact_closedBall _ _) op inside
    ((sf.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp))).1.budget.2.1
  have kp := cap.trans (mul_le_mul_of_nonneg_left inv (show 0 ≤ 2*‖«D»‖ by positivity))
  have move : ‖v‖ + ‖K‖*travel ≤ ‖v‖ + 2*‖«D»‖*L*((b:ℝ)*K₁) :=
    add_le_add le_rfl (mul_le_mul kp tc.1 tn ((norm_nonneg K).trans kp))
  have bp := b.property
  rw [zero,norm_zero,zero_add,bill] at paid
  have innerBound := paid.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left slope (show 0 ≤ (2:ℝ)^m by positivity))
      move (by positivity) (by positivity)) (mul_le_mul_of_nonneg_left tc.2 (norm_nonneg «D»)))
    (abs_nonneg _))
  refine (outer.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left innerBound (show 0 ≤ (2:ℝ)^m*(c/(b:ℝ)) by positivity))
    (by norm_num))).trans_eq ?_
  simp only [registeredTransitionBallPrice,c,K₁,K₂,B]
  field_simp [bp.ne'] <;> ring

#print axioms registered_transition_ball_price

end SupportPrice
end QuarterGauge
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
