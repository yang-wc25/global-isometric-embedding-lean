import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Endpoint.NativeUniformKernelPrices

/-! The fixed ambient metric and the paid section of each measured row
control the material projection in the actual installation.  The price
of its first derivative uses the price of the *unscaled* row derivative;
in particular there is no inverse cell-width loss. -/
noncomputable section
open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open Convergence Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Phase1 Correction.Phase1 Installation.NativeAccelerationJets
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem paid_derivative_composition {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : V → W) (O : Set V) (op : IsOpen O) (reg : ContDiffOn ℝ ∞ P O)
    (J : ℕ) (A Mrow : ℝ) (hA : 0 ≤ A) :
    ∃ C:ℝ, 0 ≤ C ∧ ∀ (b : {r:ℝ // 0 < r}), (b:ℝ) ≤ 1 →
      ∀ (Ω U : Set (E n)), IsOpen Ω → U ⊆ Ω →
      ∀ (row : E n → V), MapsTo row Ω O → ContDiffOn ℝ ∞ row Ω →
      WeightedJetBound J b U (fderiv ℝ row) Mrow →
      (∀ x∈U, ∀ i≤J+1, ‖iteratedFDeriv ℝ i P (row x)‖ ≤ A) →
      WeightedJetBound (J+1) b U (P ∘ row) C ∧
      WeightedJetBound J b U (fderiv ℝ (P ∘ row)) C := by
  obtain ⟨p,hp,cost⟩ := ForcingJet.exists_weighted_composition_price
    (n:=n) P (J+1) A Mrow hA
  obtain ⟨dp,_,dcost⟩ := ForcingJet.exists_weighted_composition_price
    (n:=n) (fderiv ℝ P) J A Mrow hA
  let C := max p ((2:ℝ)^J * dp * Mrow)
  have regD : ContDiffOn ℝ ∞ (fderiv ℝ P) O := reg.fderiv_of_isOpen op (by simp)
  refine ⟨C,hp.trans (le_max_left ..),?_⟩
  intro b unit Ω U opened inside row maps smooth paid outer
  have jet (i:ℕ) (hi : 1 ≤ i) (bound : i ≤ J+1) (x : E n) (hx : x ∈ U) :
      (b:ℝ)^i * ‖iteratedFDeriv ℝ i row x‖ ≤ Mrow := by
    cases i with
    | zero => omega
    | succ i =>
      have raw := paid.2 i (by omega) x hx
      rw [norm_iteratedFDeriv_fderiv] at raw
      rw [pow_succ',mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg b.property.le i)
        (norm_nonneg (iteratedFDeriv ℝ (i+1) row x))) unit).trans raw
  have lift : ForcingJet (J+1) b Ω U (P ∘ row) p :=
    cost b Ω U row opened inside smooth (reg.comp smooth maps) jet
      (fun x hx ↦ ⟨reg.contDiffAt (op.mem_nhds (maps (inside hx))),outer x hx⟩)
  have slope : ForcingJet J b Ω U ((fderiv ℝ P) ∘ row) dp := by
    apply dcost b Ω U row opened inside smooth (regD.comp smooth maps)
      (fun i hi hJ ↦ jet i hi (by omega))
    intro x hx
    refine ⟨regD.contDiffAt (op.mem_nhds (maps (inside hx))),?_⟩
    intro i hi
    rw [norm_iteratedFDeriv_fderiv]
    exact outer x hx (i+1) (by omega)
  have inner : ForcingJet J b Ω U (fderiv ℝ row) Mrow := by
    have sd : ContDiffOn ℝ ∞ (fderiv ℝ row) Ω := smooth.fderiv_of_isOpen opened (by simp)
    exact ⟨sd,sd.of_le (by simp),paid⟩
  have joined := ForcingJet.bilinear opened inside (ContinuousLinearMap.compL ℝ (E n) V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) slope inner
  have d : ForcingJet J b Ω U (fderiv ℝ (P ∘ row)) ((2:ℝ)^J * dp * Mrow) := by
    apply ForcingJet.congr opened inside joined
    intro x hx
    exact fderiv_comp x
      ((reg.contDiffAt (op.mem_nhds (maps hx))).differentiableAt (by simp))
      ((smooth.contDiffAt (opened.mem_nhds hx)).differentiableAt (by simp))
  exact ⟨(lift.increase (le_max_left _ ((2:ℝ)^J * dp * Mrow))).budget.2,
    (d.increase (le_max_right p _)).budget.2⟩

theorem exists_material_projection_prices {n k : ℕ}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q≠0 → 0<met q q)
    (Mrow R_B : ℝ) (J : ℕ) :
    ∃ C:ℝ, 0 ≤ C ∧ ∀ (b : {r:ℝ // 0 < r}), (b:ℝ) ≤ 1 →
      ∀ Ω U : Set (E n), IsOpen Ω → U ⊆ Ω →
      ∀ row:E n → S →L[ℝ] E k, (∀ x∈Ω, Surjective (row x)) → ContDiffOn ℝ ∞ row Ω →
      WeightedJetBound J b U (fderiv ℝ row) Mrow →
      (∀ x∈U, ∃ R:E k →L[ℝ] S, (row x).comp R = ContinuousLinearMap.id ℝ (E k) ∧ ‖R‖ ≤ R_B) →
      let f := fun z ↦ metricKernelProjection met (row z)
      WeightedJetBound (J+1) b U f C ∧ WeightedJetBound J b U (fderiv ℝ f) C := by
  let O : Set (S →L[ℝ] E k) := {T | Surjective T}
  let P : (S →L[ℝ] E k) → S →L[ℝ] S := metricKernelProjection met
  have op : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro B hB
    have sur : Surjective B := hB
    obtain ⟨j,right⟩ := B.toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr sur)
    let R := j.toContinuousLinearMap
    have inv : (B.comp R).IsInvertible := by
      have split : B.comp R = ContinuousLinearMap.id ℝ (E k) := by
        apply ContinuousLinearMap.ext
        intro q
        exact LinearMap.congr_fun right q
      rw [split]
      exact ⟨ContinuousLinearEquiv.refl ℝ (E k),rfl⟩
    have around : Continuous (fun T : S →L[ℝ] E k ↦ T.comp R) := continuous_id.clm_comp_const R
    have many : ∀ᶠ T : S →L[ℝ] E k in 𝓝 B, (T.comp R).IsInvertible :=
      around.continuousAt.preimage_mem_nhds inv.eventually_nhds
    change ∀ᶠ T : S →L[ℝ] E k in 𝓝 B, Surjective T
    filter_upwards [many] with T hT
    exact fun w ↦ ⟨R ((T.comp R).inverse w),hT.self_apply_inverse w⟩
  have reg : ContDiffOn ℝ ∞ P O :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) id contDiffOn_const contDiffOn_id
      (fun _ _ ↦ positive) (fun _ hx ↦ hx)
  obtain ⟨A,hA,outer⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (W:=E k) met positive R_B (J+1)
  obtain ⟨C,hC,buy⟩ := paid_derivative_composition (n:=n) P O op reg J A Mrow hA
  refine ⟨C,hC,?_⟩
  intro b unit Ω U opened inside row onto regRow paid right
  apply buy b unit Ω U opened inside row (fun x hx ↦ onto x hx) regRow paid
  intro x hx
  obtain ⟨R,hit,fee⟩ := right x hx
  exact (outer (row x) R hit fee).2

theorem exists_graph_projection_price {n k : ℕ}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q≠0 → 0<met q q)
    (Mrow R_B : ℝ) (J : ℕ) :
    ∃ C:ℝ, 0 ≤ C ∧ ∀ (b : {r:ℝ // 0 < r}), (b:ℝ) ≤ 1 →
      ∀ {M:Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
      {F:M→E (criticalDim n)} {e:OpenPartialHomeomorph M (E n)} {σ:ℝ}
      (N:NormalMeanChart S k F e σ), N.metric = (fun _ ↦ met) →
      ∀ U:Set (E n), U ⊆ N.domain →
      WeightedJetBound J b U (fderiv ℝ N.row) Mrow →
      (∀ x∈U, ∃ R:E k →L[ℝ] S, (N.row x).comp R = ContinuousLinearMap.id ℝ (E k) ∧ ‖R‖ ≤ R_B) →
      WeightedJetBound (J+1) b U (graphMaterialProjection N) C ∧
      WeightedJetBound J b U (fderiv ℝ (graphMaterialProjection N)) C := by
  obtain ⟨C,hC,buy⟩ := exists_material_projection_prices (n:=n) (k:=k) met positive Mrow R_B J
  refine ⟨C,hC,?_⟩
  intro b unit M _ _ _ F e σ N fixed U inside paid right
  have eqn : graphMaterialProjection N = (fun z ↦ metricKernelProjection met (N.row z)) := by
    funext z
    unfold graphMaterialProjection
    rw [fixed]; rfl
  rw [eqn]
  exact buy b unit N.domain U N.openDomain inside N.row (fun x hx ↦ N.onto x hx)
    N.rowSmooth paid right

#print axioms exists_material_projection_prices
#print axioms exists_graph_projection_price
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
