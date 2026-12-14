import CriticalEmbedding.Feedback.PhysicalOwnerNormal
import CriticalEmbedding.Feedback.PhysicalOwnerVelocity

/-! Read the derivative of a retained primary field on the original
owner chart. Its phase, centre and normal pair are exactly the ones
at registration. The angular rule enters only through the actual
positive mass and the previously paid upper bound. -/
noncomputable section
open Set Function Metric Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open CriticalEmbedding.Installation.PolarGap Endpoint.GaussianPrimary
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_placed_velocity {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
    (N : NormalMeanChart S k F e σ) (c L atom : ℝ) (hc : 0 < c) (nn : 0 ≤ atom)
    (r w : Pos) (narrow : (r:ℝ) ≤ w) (small : (w:ℝ) ≤ 1) {ρ : ℝ} (hr : ρ ∈ Ioc (0:ℝ) 1)
    (z : X) (hz : z ∈ N.domain)
    (m : PolynomialMark (Fin 1) n (criticalDim n))
    (damp : ∀ y : X, c*‖y‖^2 ≤ m.damping y y)
    (bound : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ L)
    (β : Fin 2 → StrongDual ℝ X)
    (left : m.realCoeff 0 = N.groundVector z m.frequency (β 0))
    (right : m.imagCoeff 0 = N.groundVector z m.frequency (β 1))
    (coord : Fin n → StrongDual ℝ X) (mass : ℝ) (charged : mass ∈ Ioc (0:ℝ) (((r:ℝ)/w)^n * atom))
    (raw installed : M → Y) (same : installed = Real.sqrt mass • raw) :
    let cut := fun y => physicalGroundCutoff n (ρ • y)
    let amp := fun side => cut • m.chartAmplitude cut coord (fun _ => 0) (fun _ _ => 0) false side 0
    let re := GaussianPrimary.realPosition m.frequency (amp false) (amp true) z w
    let im := GaussianPrimary.imagPosition m.frequency (amp false) (amp true) z w
    let loc := (e.symm : X → M)
    EqOn (raw ∘ loc) re e.target ∨ EqOn (raw ∘ loc) im e.target →
    ∀ x ∈ e.target, ∀ u : X,
      let v := fderiv ℝ (installed ∘ loc) x u
      let fee := (owner_gaussian_velocity n c L hc).choose
      v ∈ firstJetNormal (fderiv ℝ (F ∘ loc) z) ∧
      ‖v‖ ≤ Real.sqrt atom * fee * ‖u‖ * Real.exp (-(c/4)*‖siteOffset w x z‖^2) := by
  intro cut amp re im loc actual x hx u v fee
  let K := firstJetNormal (fderiv ℝ (F ∘ loc) z)
  let price := fee*Real.exp (-(c/4)*‖siteOffset w x z‖^2)*‖u‖
  have normal := owner_gaussian_normal N m z hz β left right cut coord w x u
  have bill := (owner_gaussian_velocity n c L hc).choose_spec.2 m bound damp coord w small ρ hr x z u
  have moved : fderiv ℝ (raw ∘ loc) x u ∈ K ∧ ‖fderiv ℝ (raw ∘ loc) x u‖ ≤ price := by
    rcases actual with eq | eq
    · rw [(eq.eventuallyEq_of_mem (e.open_target.mem_nhds hx)).fderiv_eq]
      exact ⟨normal.1,bill.1⟩
    · rw [(eq.eventuallyEq_of_mem (e.open_target.mem_nhds hx)).fderiv_eq]
      exact ⟨normal.2,bill.2⟩
  have fit : Real.sqrt mass ≤ Real.sqrt atom := Real.sqrt_le_sqrt
    (charged.2.trans (mul_le_of_le_one_left nn (pow_le_one₀ (div_nonneg r.property.le w.property.le)
      ((div_le_one w.property).mpr narrow))))
  have row : v = Real.sqrt mass • fderiv ℝ (raw ∘ loc) x u := by
    unfold v
    rw [same]
    change fderiv ℝ (Real.sqrt mass • (raw ∘ loc)) x u = _
    rw [fderiv_const_smul_field]
    rfl
  rw [row]
  refine ⟨K.smul_mem _ moved.1,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul fit moved.2 (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    (by unfold price; ring)

#print axioms owner_placed_velocity
end CriticalEmbedding.Feedback.PhysicalBand
