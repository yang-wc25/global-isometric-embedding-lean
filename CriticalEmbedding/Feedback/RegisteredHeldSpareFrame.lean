import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-! Exact payment of the spare labels at the registered chart center.
No lower bound on the ordinary gains enters this estimate. -/
noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical ContDiff Topology InnerProductSpace TensorProduct
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint CriticalEmbedding.Installation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.PolarGap
open Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.PulseStageMetricBudget GlobalEmbedding.NormalPolar
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

private theorem registered_held_spare_value {n p k : ℕ}
    (frame : OldFrame n p k) (C : ℝ) (y : E n) (v : E k)
    (i : Fin k) (spare : frame.kind i = .spare) :
    terminalHeldStrength frame C y v i = v i := by
  let basis₁ := EuclideanSpace.basisFun (Fin k) ℝ
  have gain : frame.gain C i y = 1 := by simp only [OldFrame.gain,spare]
  have col : inner ℝ (basis₁ i) (terminalHeldStrength frame C y v) =
      inner ℝ (basis₁ i) v := by
    change inner ℝ (basis₁ i) ((∑ j : Fin k,
      (innerSL ℝ (basis₁ j)).smulRight (frame.gain C j y • basis₁ j)) v) = _
    rw [_root_.sum_apply,inner_sum,Finset.sum_eq_single i]
    · change inner ℝ (basis₁ i) (inner ℝ (basis₁ i) v •
        (frame.gain C i y • basis₁ i)) = _
      rw [gain,one_smul,real_inner_smul_right,basis₁.inner_eq_ite,if_pos rfl,mul_one]
    · intro j _ different
      change inner ℝ (basis₁ i) (inner ℝ (basis₁ j) v •
        (frame.gain C j y • basis₁ j)) = 0
      rw [real_inner_smul_right,real_inner_smul_right,basis₁.inner_eq_ite,
        if_neg (Ne.symm different),mul_zero,mul_zero]
    · simp
  simpa only [basis₁,EuclideanSpace.basisFun_inner] using col

/-- Use the actual measured row to deduce injectivity before applying
the polar isometry identity, thus preserving all the unattenuated slots
at the very same observation point. -/
theorem registered_held_spare_frame {n k : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] {d : ℕ}
    {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (w : Window Reg La Do Co n d (criticalDim n)) (frame : OldFrame n (criticalDim n) k)
    (f₀ f₁ : E n → E (criticalDim n)) (y : E n)
    (one : 1≤w.C)
    (image : LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y))
    (cut : ∀ i:Fin k, frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1)
    (middle : fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y)
    (F : M → E (criticalDim n)) (e : OpenPartialHomeomorph M (E n)) (σ : ℝ)
    (N : NormalMeanChart S k F e σ) (inside : y∈N.domain)
    (s : ℝ) (hs : 0<s) (offset : E (criticalDim n))
    (centered : ∀ z, f₁ z = s⁻¹ • F (e.symm z)-offset)
    (smooth : ContDiffOn ℝ ∞ (F ∘ (e.symm : E n → M)) e.target)
    {m r : ℕ} (names : Fin k ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (spare : ∀ i, frame.kind (names.symm (.inr (.inr i))) = .spare) :
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    AffineMeasuredShapeChart tensor F e σ y actual N →
      ∀ v : E k, ∃ lifted : E k, ‖lifted‖ ≤ ‖N.frame y v‖ ∧
        ∀ i : Fin r, lifted (names.symm (.inr (.inr i))) = v (names.symm (.inr (.inr i))) := by
  intro moved strength actual affine
  let G := F ∘ (e.symm : E n → M)
  have property := prepaid_scaled_terminal_shape_reading tensor e.open_target G f₁ smooth s hs w.μ
    offset centered moved strength
  have normal (v : E k) : actual y v ∈ firstJetNormal (fderiv ℝ G y) := by
    rw [←(property y (N.inside inside)).1]
    change actualPolarOperator
      (firstJetNormal (fderiv ℝ f₁ y)).starProjection (firstJetNormal (fderiv ℝ f₀ y)).starProjection
      (terminalCarrierFrame w frame y (strength y v))∈_
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  obtain ⟨change,_,frames⟩ := affine
  let H := firstJetNormal (fderiv ℝ (F ∘ (e.symm : E n → M)) y)
  have project : N.frame y = H.starProjection.comp (actual y) := by
    rw [frames]
    simp only [H,sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.comp_id]
  -- Apply the actual chart's shape identity to a putative kernel vector
  -- before either polar transport. Compare physical_mean_frame_injective.
  have inj : Injective (actual y) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have dead : N.frame y v = 0 := by rw [project,ContinuousLinearMap.comp_apply,hv,map_zero]
    let l := InnerProductSpace.toDual ℝ (E k) v
    let p := (l.comp (N.row y)).toLinearMap.comp N.stress.symm.toLinearMap
    have kill : p.comp (symmetricSquareQuotient (E n)) = 0 := by
      apply TensorProduct.ext'
      intro a b
      change inner ℝ v (N.row y (N.stress.symm (symmetricSquareProduct (E n) a b))) = 0
      rw [N.shape y inside,real_inner_smul_right,(N.frame y).adjoint_inner_right,dead,inner_zero_left,mul_zero]
    have zero (u : SymmetricSquare (E n)) : p u = 0 := by
      induction u using Submodule.Quotient.induction_on with
      | _ t => exact DFunLike.congr_fun kill t
    obtain ⟨t,ht⟩ := N.onto y inside v
    have val := zero (N.stress t)
    change inner ℝ v (N.row y (N.stress.symm (N.stress t))) = 0 at val
    rw [N.stress.symm_apply_apply,ht] at val
    exact (inner_self_eq_zero (𝕜:=ℝ)).mp val
  have equal : N.frame y = actual y := by
    rw [project]
    exact ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (normal v)
  have bill := terminal_frame_from_funded_normals w frame f₀ f₁ y one image cut middle inj
  intro v
  refine ⟨strength y v,?_,fun i => registered_held_spare_value frame w.C y v _ (spare i)⟩
  rw [equal]
  exact (bill.2 v).2.ge

#print axioms registered_held_spare_frame
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
