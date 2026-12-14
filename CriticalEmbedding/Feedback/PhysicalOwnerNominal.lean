import CriticalEmbedding.Feedback.PhysicalOwnerGrouped
import CriticalEmbedding.Feedback.PhysicalOwnerPlaced
import CriticalEmbedding.Feedback.PhysicalHistorySupport

/-! One price for every live subfamily of an original room. A row may
select either real or imaginary velocities at each site. The angular
and spatial indices are not selected again. -/
noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open CriticalEmbedding.Installation.PolarGap Endpoint.GaussianPrimary Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k stage : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_nominal_projection (par : PhysicalFeedbackParameters n stage)
    (c L atom cost : ℝ) (hc : 0 < c) (nn : 0 ≤ atom) (cn : 0 ≤ cost)
    (first second : ℕ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
    ∀ (r d : Pos), (r:ℝ) = (d:ℝ)*h^par.β → (d:ℝ) ≤ 1 →
    ∀ (y : X) (w : Pos),
    let sites := physicalLatticeSites (tsupport (flightWindow y w)) (flight_window_compact y w) r
    let pt := fun i : ↥sites => physicalLatticeSite (r:ℝ) i.val
    ∀ (F : M → Y) (ob : OpenPartialHomeomorph M X) (σ : ℝ)
      (N : NormalMeanChart S k F ob σ),
    let G := F ∘ (ob.symm : X → M)
    let A := fun z => firstJetNormal (fderiv ℝ G z)
    ∀ K : Submodule ℝ Y,
    (∀ z ∈ ball y (32*(w:ℝ)), ‖(A z).starProjection-K.starProjection‖ ≤
      cost*h^(blockExponent stage/640)) →
    ∀ {J : Type*} [Fintype J] {sheets slots : ℕ}, sheets ≤ first → slots ≤ second →
    ∀ (tag : J ↪ Fin sheets × ↥sites × Fin slots) (installed : J → M → Y),
    let ρ := h^par.β
    let cut := fun y => physicalGroundCutoff n (ρ • y)
    (∀ j,
      let z := pt (tag j).2.1
      z ∈ N.domain ∧
      ∃ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X)
        (coord : Fin n → StrongDual ℝ X) (mass : ℝ) (raw : M → Y),
      let amp := fun side => cut • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
      (∀ t : X, c*‖t‖^2 ≤ m.damping t t) ∧
      ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ L ∧
      m.realCoeff 0 = N.groundVector z m.frequency (β 0) ∧
      m.imagCoeff 0 = N.groundVector z m.frequency (β 1) ∧
      mass ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom) ∧ installed j = Real.sqrt mass • raw ∧
      (EqOn (raw ∘ (ob.symm : X → M))
        (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d) ob.target ∨
       EqOn (raw ∘ (ob.symm : X → M))
        (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d) ob.target)) →
    ∀ x ∈ ob.target, ∀ u : X, ‖u‖ ≤ 1 →
    ∀ sign : J → ℝ, (∀ j, |sign j| ≤ h^(-par.η)) →
    let v := ∑ j, sign j • fderiv ℝ (installed j ∘ (ob.symm : X → M)) x u
    ‖v-K.starProjection v‖ ≤ h^(blockExponent stage/2048) := by
  let fee := (owner_gaussian_velocity n c L hc).choose
  have fn : 0 ≤ fee := (owner_gaussian_velocity n c L hc).choose_spec.1
  let B := Real.sqrt atom * fee
  have bn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) fn
  have cp : 0 < c/4 := by positivity
  let volume := (exists_original_gaussian_grid_mass n (c/4) cp).choose
  let quote := (first:ℝ)*second*B*volume
  obtain ⟨gate,early⟩ := owner_cross_entry par cost quote quote
  refine ⟨gate,?_⟩
  intro h hp room r d mesh small y w sites pt F ob σ N G A K gap J _ sheets slots
    ns nt tag installed ρ cut data x hx u norm sign scale v
  obtain ⟨unit,bill⟩ := early h hp room
  have hr : ρ ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hp _, Real.rpow_le_one hp.le unit par.beta_pos.le⟩
  have narrow : (r:ℝ) ≤ d := mesh.trans_le (mul_le_of_le_one_right d.property.le hr.2)
  let gain := h^(blockExponent stage/640)
  let velocity := fun j => fderiv ℝ (installed j ∘ (ob.symm : X → M)) x u
  let row := fun j => sign j • velocity j
  let decay := fun i : ↥sites => Real.exp (-(c/4)*‖siteOffset d x (pt i)‖^2)
  have actual (j : J) :
      row j ∈ A (pt (tag j).2.1) ∧ h^par.η*‖row j‖ ≤ B*decay (tag j).2.1 := by
    obtain ⟨hz,m,β,coord,mass,raw,damp,bound,left,right,charged,same,placed⟩ := data j
    obtain ⟨normal,paid⟩ := owner_placed_velocity N c L atom hc nn r d narrow small hr _ hz
      m damp bound β left right coord mass charged raw _ same placed x hx u
    refine ⟨(A (pt (tag j).2.1)).smul_mem _ normal,?_⟩
    have level : h^par.η*|sign j| ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left (scale j) (Real.rpow_nonneg hp.le _)).trans_eq ?_
      rw [← Real.rpow_add hp,add_neg_cancel,Real.rpow_zero]
    unfold row
    rw [norm_smul,Real.norm_eq_abs,← mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) level).trans (paid.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right bn norm) (Real.exp_pos _).le))
  have all (i : ↥sites) : pt i ∈ ball y (32*(w:ℝ)) := by
    have hold : pt i ∈ tsupport (flightWindow y w) :=
      (mem_physicalLatticeSites _ (flight_window_compact y w) r i.val).mp i.property
    rw [flight_window_support] at hold
    exact closedBall_subset_ball (by linarith only [w.property]) hold
  let a := ∑ i, ‖ownerSiteSum tag row i‖
  have positive : 0 ≤ cost*gain := mul_nonneg cn (Real.rpow_nonneg hp.le _)
  obtain ⟨an,weight,project⟩ := owner_grouped_projection par cp hp unit r d mesh x
    tag row (fun i => A (pt i)) K (fun j => (actual j).1) ns nt bn positive
    (fun i => gap _ (all i)) (fun j => (actual j).2)
  have final := bill a a an an weight weight
  refine project.trans ((sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) positive) an) (Real.rpow_nonneg hp.le _)).mp ?_)
  have gainSq : gain^2 = h^(blockExponent stage/320) := by
    unfold gain
    rw [pow_two,← Real.rpow_add hp]
    congr 1
    ring
  rw [pow_two (h^(blockExponent stage/2048)),← Real.rpow_add hp,
    show blockExponent stage/2048+blockExponent stage/2048 = blockExponent stage/1024 by ring]
  refine (le_of_eq ?_).trans final
  change (2*(cost*gain)*a)^2 = _
  rw [mul_pow,mul_pow,mul_pow,gainSq]
  ring

#print axioms owner_nominal_projection

theorem owner_nominal_residual (par : PhysicalFeedbackParameters n stage)
    (c L atom cost : ℝ) (hc : 0 < c) (nn : 0 ≤ atom) (cn : 0 ≤ cost)
    (first second : ℕ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
    ∀ (r d : Pos), (r:ℝ) = (d:ℝ)*h^par.β → (d:ℝ) ≤ 1 →
    ∀ (y : X) (w : Pos),
    let sites := physicalLatticeSites (tsupport (flightWindow y w)) (flight_window_compact y w) r
    let pt := fun i : ↥sites => physicalLatticeSite (r:ℝ) i.val
    ∀ (F : M → Y) (ob : OpenPartialHomeomorph M X) (σ : ℝ)
      (N : NormalMeanChart S k F ob σ),
    let G := F ∘ (ob.symm : X → M)
    let A := fun z => firstJetNormal (fderiv ℝ G z)
    let K := A y
    (∀ z ∈ ball y (32*(w:ℝ)), ‖(A z).starProjection-K.starProjection‖ ≤
      cost*h^(blockExponent stage/640)) →
    ∀ {J : Type*} [Fintype J] {sheets slots : ℕ}, sheets ≤ first → slots ≤ second →
    ∀ (tag : J ↪ Fin sheets × ↥sites × Fin slots) (installed : J → M → Y),
    let ρ := h^par.β
    let cut := fun y => physicalGroundCutoff n (ρ • y)
    (∀ j,
      let z := pt (tag j).2.1
      z ∈ N.domain ∧
      ∃ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X)
        (coord : Fin n → StrongDual ℝ X) (mass : ℝ) (raw : M → Y),
      let amp := fun side => cut • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
      (∀ t : X, c*‖t‖^2 ≤ m.damping t t) ∧
      ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ L ∧
      m.realCoeff 0 = N.groundVector z m.frequency (β 0) ∧
      m.imagCoeff 0 = N.groundVector z m.frequency (β 1) ∧
      mass ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom) ∧ installed j = Real.sqrt mass • raw ∧
      (EqOn (raw ∘ (ob.symm : X → M))
        (GaussianPrimary.realPosition m.frequency (amp false) (amp true) z d) ob.target ∨
       EqOn (raw ∘ (ob.symm : X → M))
        (GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z d) ob.target)) →
    ∀ x ∈ ob.target, ∀ u : X, ‖u‖ ≤ 1 →
    ∀ sign : J → ℝ, (∀ j, |sign j| ≤ h^(-par.η)) →
    let v := ∑ j, sign j • fderiv ℝ (installed j ∘ (ob.symm : X → M)) x u
    ‖v-K.starProjection v‖ ≤ h^(blockExponent stage/2048) := by
  obtain ⟨gate,run⟩ :=
    owner_nominal_projection (M:=M) (S:=S) (k:=k) par c L atom cost hc nn cn first second
  refine ⟨gate,?_⟩
  intro h hp room r d mesh small y w sites pt F ob σ N G A K
  exact run h hp room r d mesh small y w F ob σ N K

#print axioms owner_nominal_residual
end CriticalEmbedding.Feedback.PhysicalBand
