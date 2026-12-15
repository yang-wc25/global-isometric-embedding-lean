import CriticalEmbedding.Feedback.FreshRadialPhysical
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

private theorem freshRadial_demodulate (ξ : StrongDual ℝ X)
    (P Q : X → Y) (c : X) (d : Pos) (y : X) :
    let z := c + (d:ℝ) • y
    let t := ξ y / (d:ℝ)
    let U := GaussianPrimary.realPosition ξ P Q c d z
    let V := GaussianPrimary.imagPosition ξ P Q c d z
    Real.cos t • U + Real.sin t • V = (d:ℝ)^2 • (GaussianPrimary.envelope y • P y) ∧
    Real.cos t • V - Real.sin t • U = (d:ℝ)^2 • (GaussianPrimary.envelope y • Q y) := by
  intro z t U V
  have off : GaussianPrimary.offset c d z = y :=
    GaussianPrimary.offset_centered d.property.ne' c y
  have ang : GaussianPrimary.phase ξ c z / (d:ℝ)^2 = t := by
    dsimp only [GaussianPrimary.phase,z,t]
    rw [add_sub_cancel_left,map_smul,smul_eq_mul]
    field_simp [d.property.ne'] <;> ring
  let a := (d:ℝ)^2 • (GaussianPrimary.envelope y • P y)
  let b := (d:ℝ)^2 • (GaussianPrimary.envelope y • Q y)
  have re : U = Real.cos t • a - Real.sin t • b := by
    simpa only [GaussianPrimary.positionAmplitude,off,ang] using
      (GaussianPrimary.position_rotation ξ P Q c d z).1
  have im : V = Real.sin t • a + Real.cos t • b := by
    simpa only [GaussianPrimary.positionAmplitude,off,ang] using
      (GaussianPrimary.position_rotation ξ P Q c d z).2
  rw [re,im]
  constructor
  · calc
      _ = (Real.sin t^2 + Real.cos t^2) • a := by module
      _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]
  · calc
      _ = (Real.sin t^2 + Real.cos t^2) • b := by module
      _ = _ := by rw [Real.sin_sq_add_cos_sq,one_smul]

/-- The two target profiles are recovered exactly after demodulation.
Pay the scaled cutoff once, before the choice of centre, phase, and width. -/
theorem freshRadial_profile_choice (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {site : Site} (B : FixedGaussianMaterial site) (P Q : X → Y) (A : ℝ≥0),
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (fun y => GaussianPrimary.envelope y • P y) A →
    ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (fun y => GaussianPrimary.envelope y • Q y) A →
    ∀ (rad ρ : ℝ), 0 < rad → 2*rad < ρ → ρ ≤ 1 →
    B.cutoff = (fun y => χ (rad • y)) →
    let d := (B.width:ℝ)
    let narrow := fun z => χ (ρ • GaussianPrimary.offset B.center d z)
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.body ⊆ B.body ∩ tsupport narrow ∧
      T.body ⊆ Metric.closedBall B.center (d*(2/ρ)) ∧
      (∀ y ∈ T.body, ∀ j, |(y-B.center) j| ≤ d*(3/rad)) ∧
      T.nativeReal = narrow • GaussianPrimary.realPosition B.frequency P Q B.center d ∧
      T.nativeImag = narrow • GaussianPrimary.imagPosition B.frequency P Q B.center d ∧
      (∀ y : X, T.realShape y = χ (ρ • y) • P y ∧ T.imagShape y = χ (ρ • y) • Q y) ∧
      let Z := GaussianPrimary.offset T.center T.width '' T.body
      let price := (2:ℝ≥0)^(N+1)*C*A
      ForcingJet (N+1) ⟨1,one_pos⟩ univ Z
        (fun y => GaussianPrimary.envelope y • T.realShape y) price ∧
      ForcingJet (N+1) ⟨1,one_pos⟩ univ Z
        (fun y => GaussianPrimary.envelope y • T.imagShape y) price := by
  have compact : HasCompactSupport χ :=
    (isCompact_closedBall (0:X) 2).of_isClosed_subset (isClosed_tsupport χ) supp
  obtain ⟨C,buy⟩ := growingPrimary_cutoff_price χ compact smooth (N+1)
  refine ⟨C,?_⟩
  intro site B P Q A re im rad ρ rp gap small cut d narrow
  let U := GaussianPrimary.realPosition B.frequency P Q B.center d
  let V := GaussianPrimary.imagPosition B.frequency P Q B.center d
  let ang := fun x => GaussianPrimary.phase B.frequency B.center x / d^2
  have angle : ContDiff ℝ ∞ ang :=
    (B.frequency.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _
  have offs : ContDiff ℝ ∞ (GaussianPrimary.offset B.center d) :=
    (contDiff_id.sub contDiff_const).const_smul _
  have amp (f : X → Y)
      (p : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (fun y => GaussianPrimary.envelope y • f y) A) :
      ContDiff ℝ ∞ (GaussianPrimary.positionAmplitude f B.center d) :=
    ((contDiffOn_univ.mp p.smooth).comp offs).const_smul _
  have smoothPair : ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V := by
    have real : U = fun x => Real.cos (ang x) • GaussianPrimary.positionAmplitude P B.center d x -
        Real.sin (ang x) • GaussianPrimary.positionAmplitude Q B.center d x :=
      funext fun x => (GaussianPrimary.position_rotation B.frequency P Q B.center d x).1
    have imag : V = fun x => Real.sin (ang x) • GaussianPrimary.positionAmplitude P B.center d x +
        Real.cos (ang x) • GaussianPrimary.positionAmplitude Q B.center d x :=
      funext fun x => (GaussianPrimary.position_rotation B.frequency P Q B.center d x).2
    rw [real,imag]
    exact ⟨(angle.cos.smul (amp P re)).sub (angle.sin.smul (amp Q im)),
      (angle.sin.smul (amp P re)).add (angle.cos.smul (amp Q im))⟩
  obtain ⟨T,home,ctr,wd,fq,inside,body,box,ur,vi,profiles⟩ :=
    freshRadial_comparison B U V smoothPair.1 smoothPair.2 χ smooth unit supp rp gap cut
  let Z := GaussianPrimary.offset T.center T.width '' T.body
  let a := fun y => χ (ρ • y)
  have aj : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ a C :=
    buy ρ ⟨by linarith only [rp,gap],small⟩ univ
  have pair (y : X) :
      GaussianPrimary.envelope y • T.realShape y = a y • (GaussianPrimary.envelope y • P y) ∧
      GaussianPrimary.envelope y • T.imagShape y = a y • (GaussianPrimary.envelope y • Q y) := by
    let z := B.center + d • y
    let t := B.frequency y / d
    have off : GaussianPrimary.offset B.center d z = y :=
      GaussianPrimary.offset_centered B.width.property.ne' B.center y
    have read : narrow z = a y := by simp only [narrow,a,off]
    have cancel (v : Y) : ((d^2)⁻¹ * narrow z) • (d^2 • v) = a y • v := by
      rw [read,smul_smul,mul_right_comm,inv_mul_cancel₀ (pow_ne_zero 2 B.width.property.ne'),one_mul]
    have demod := freshRadial_demodulate B.frequency P Q B.center B.width y
    change Real.cos t • U z + Real.sin t • V z = _ ∧ Real.cos t • V z - Real.sin t • U z = _ at demod
    have raw := profiles y
    dsimp only at raw
    constructor
    · refine raw.1.trans ?_
      rw [demod.1]
      exact cancel _
    · refine raw.2.trans ?_
      rw [demod.2]
      exact cancel _
  have pay (A₀ A₁ : X → Y)
      (paid : ForcingJet (N+1) ⟨1,one_pos⟩ univ univ (fun y => GaussianPrimary.envelope y • A₀ y) A)
      (eq : ∀ y, GaussianPrimary.envelope y • A₁ y = a y • (GaussianPrimary.envelope y • A₀ y)) :
      ForcingJet (N+1) ⟨1,one_pos⟩ univ Z (fun y => GaussianPrimary.envelope y • A₁ y)
        ((2:ℝ≥0)^(N+1)*C*A) := by
    have price := ForcingJet.product isOpen_univ Subset.rfl aj paid
    have all := ForcingJet.congr (g:=fun y => GaussianPrimary.envelope y • A₁ y)
      isOpen_univ Subset.rfl price (fun y _ => eq y)
    refine ⟨all.smooth,all.budget.1,?_,?_⟩
    · positivity
    · intro k hk y _
      simpa using all.budget.2.2 k hk y (mem_univ _)
  have demask (y : X) (g k : Y)
      (eq : GaussianPrimary.envelope y • g = a y • (GaussianPrimary.envelope y • k)) :
      g = a y • k := by
    have nz : GaussianPrimary.envelope y ≠ 0 := (Real.exp_pos _).ne'
    rw [smul_comm (a y) (GaussianPrimary.envelope y)] at eq
    simpa only [inv_smul_smul₀ nz] using
      congrArg (fun v : Y => (GaussianPrimary.envelope y)⁻¹ • v) eq
  exact ⟨T,home,ctr,wd,fq,inside,body,box,ur,vi,
    fun y => ⟨demask y _ _ (pair y).1,demask y _ _ (pair y).2⟩,
    pay _ _ re (fun y => (pair y).1),pay _ _ im (fun y => (pair y).2)⟩

#print axioms freshRadial_profile_choice
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
