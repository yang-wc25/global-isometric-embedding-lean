import CriticalEmbedding.Feedback.PhysicalNominalCompanion

/-! The scalar mass charged by the original rule multiplies both
members of the pair. Off the common cutoff body both derivatives
vanish as germs. Boundary points of the body remain active. -/

noncomputable section
open Set Function Metric Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open Endpoint.GaussianPrimary Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_column_delta (ob : OpenPartialHomeomorph M X) {x : X} (hx : x ∈ ob.target)
    (u : X) (short : ‖u‖ ≤ 1) (r w : Pos) (narrow : (r:ℝ) ≤ w)
    (atom mass : ℝ) (nn : 0 ≤ atom) (charged : mass ∈ Ioc (0:ℝ) (((r:ℝ)/w)^n * atom))
    (K : Set M) (f g : M → Y) (fs : tsupport f ⊆ K) (gs : tsupport g ⊆ K)
    {price γ : ℝ} (pn : 0 ≤ price) (gn : 0 ≤ γ) :
    let loc := (ob.symm : X → M)
    let vel := fun v : M → Y => fderiv ℝ ((Real.sqrt mass • v) ∘ loc) x u
    (x ∈ ob '' K → ‖fderiv ℝ (g ∘ loc) x-fderiv ℝ (f ∘ loc) x‖ ≤ price*γ) →
    (x ∉ ob '' K → vel g = vel f) ∧ ‖vel g-vel f‖ ≤ Real.sqrt atom * price * γ := by
  intro loc vel gap
  have smul (v : M → Y) : vel v = Real.sqrt mass • fderiv ℝ (v ∘ loc) x u := by
    change fderiv ℝ (Real.sqrt mass • (v ∘ loc)) x u = _
    rw [fderiv_const_smul_field]
    rfl
  have off (no : x ∉ ob '' K) : vel g = vel f := by
    have miss : loc x ∉ K := fun h => no ⟨loc x,h,ob.right_inv hx⟩
    have zero (v : M → Y) (hs : tsupport v ⊆ K) : v ∘ loc =ᶠ[𝓝 x] (fun _ => 0) :=
      (show v =ᶠ[𝓝 (loc x)] (fun _ => 0) from notMem_tsupport_iff_eventuallyEq.mp
        (fun h => miss (hs h))).comp_tendsto (ob.continuousAt_symm hx)
    rw [smul,smul,(zero g gs).fderiv_eq,(zero f fs).fderiv_eq]
  refine ⟨off,?_⟩
  by_cases live : x ∈ ob '' K
  · have fit : Real.sqrt mass ≤ Real.sqrt atom := Real.sqrt_le_sqrt
      (charged.2.trans (mul_le_of_le_one_left nn (pow_le_one₀ (div_nonneg r.property.le w.property.le)
        ((div_le_one w.property).mpr narrow))))
    let A := fderiv ℝ (g ∘ loc) x - fderiv ℝ (f ∘ loc) x
    have draw : ‖A u‖ ≤ price*γ :=
      (A.le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg _) short).trans (gap live))
    rw [smul,smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_assoc]
    exact mul_le_mul fit draw (norm_nonneg _) (Real.sqrt_nonneg _)
  · rw [off live,sub_self,norm_zero]
    positivity

#print axioms owner_column_delta

theorem owner_companion_delta (ob : OpenPartialHomeomorph M X) {window : Set M}
    {x : X} (hx : x ∈ ob.target) (a : X) (short : ‖a‖ ≤ 1)
    (r w : Pos) (narrow : (r:ℝ) ≤ w) (atom mass : ℝ) (nn : 0 ≤ atom)
    (charged : mass ∈ Ioc (0:ℝ) (((r:ℝ)/w)^n * atom))
    {z : X} {ρ c value : ℝ} {m : PolynomialMark (Fin 1) n (criticalDim n)}
    {coord : Fin n → StrongDual ℝ X} {f g u v : M → Y}
    (companion : NominalCompanion ob window z w ρ c value m coord f g u v)
    {price γ : ℝ} (pn : 0 ≤ price) (gn : 0 ≤ γ) :
    let shape := fun y => physicalGroundCutoff n (ρ • y)
    let K := ob.symm '' primaryCutoffBody shape z w
    let loc := (ob.symm : X → M)
    let vel := fun b : M → Y => fderiv ℝ ((Real.sqrt mass • b) ∘ loc) x a
    (x ∈ ob '' K → ‖fderiv ℝ (u ∘ loc) x-fderiv ℝ (f ∘ loc) x‖ ≤ price*γ ∧
      ‖fderiv ℝ (v ∘ loc) x-fderiv ℝ (g ∘ loc) x‖ ≤ price*γ) →
    (x ∉ ob '' K → vel u = vel f ∧ vel v = vel g) ∧
      ‖vel u-vel f‖ ≤ Real.sqrt atom * price * γ ∧
      ‖vel v-vel g‖ ≤ Real.sqrt atom * price * γ := by
  intro shape K loc vel gap
  obtain ⟨_,_,_,_,fs,gs,us,vs,_,_⟩ := companion
  obtain ⟨offR,real⟩ := owner_column_delta ob hx a short r w narrow atom mass nn charged
    K f u fs us pn gn (fun h => (gap h).1)
  obtain ⟨offI,imag⟩ := owner_column_delta ob hx a short r w narrow atom mass nn charged
    K g v gs vs pn gn (fun h => (gap h).2)
  exact ⟨fun no => ⟨offR no,offI no⟩,real,imag⟩

#print axioms owner_companion_delta
end CriticalEmbedding.Feedback.PhysicalBand
