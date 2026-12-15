import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-! A preselected tube of full rows pays for the actual measured jet,
not for a new choice of projection.  Only half the rank radius is spent
on reaching a marked point. -/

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

variable {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

/-- The first jet need not have been chosen from a fixed compact chart.
The entire bounded half-tube retains distance from all nonsurjections. -/
theorem registered_full_rank_price
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (A δ : ℝ) (hδ : 0 < δ) (J : ℕ) :
    ∃ K > (0:ℝ), ∀ C : S →L[ℝ] W, ‖C‖ ≤ A →
      (∀ F : S →L[ℝ] W, ‖F-C‖ ≤ δ → Surjective F) →
      ∀ B : S →L[ℝ] W, dist B C ≤ δ/2 → FullMetricRowJetPrice metric J K B := by
  classical
  let X := S →L[ℝ] W
  let Y := W →L[ℝ] S
  let margin : Set X := ⋂ F : {F : X // ¬Surjective F}, {B | δ/2 ≤ dist F.val B}
  let rows := Metric.closedBall (0:X) (δ/2+A) ∩ margin
  have closed : IsClosed margin :=
    isClosed_iInter fun F => isClosed_le continuous_const (continuous_const.dist continuous_id)
  have bounded : IsCompact rows := (isCompact_closedBall (0:X) (δ/2+A)).inter_right closed
  have onto (F : X) (hF : F∈rows) : Surjective F := by
    by_contra no
    have gap : δ/2 ≤ dist F F := (Set.mem_iInter.mp hF.2) ⟨F,no⟩
    rw [dist_self] at gap
    exact (not_lt_of_ge gap) (half_pos hδ)
  let inv : X → Y := metricRowRightInverse metric
  have gram : ContDiff ℝ ∞ (fun F : X => metricRowGram metric F) :=
    contDiff_id.clm_comp ((contDiff_const (c:=metric.symm.toContinuousLinearMap)).clm_comp
      contDiff_metricRowTranspose)
  have smooth (F : X) (mem : F ∈ rows) : ContDiffAt ℝ ∞ inv F := by
    have inverse : ContDiffAt ℝ ∞ (fun G : X => (metricRowGram metric G).inverse) F :=
      (metricRowGram_isInvertible metric positive F (onto F mem)).contDiffAt_map_inverse.comp
        F gram.contDiffAt
    exact (contDiffAt_const (c:=metric.symm.toContinuousLinearMap)).clm_comp
      (contDiff_metricRowTranspose.contDiffAt.clm_comp inverse)
  obtain ⟨C,hC,budget⟩ := exists_compact_coefficient_jet_price
    (fun _ : Unit => rows) (fun _ => bounded) (fun _ => inv) (fun _ => smooth) 0 J
  refine ⟨C+1,add_pos_of_nonneg_of_pos hC one_pos,?_⟩
  intro nominal price rank B close
  have member : B∈rows := by
    refine ⟨Metric.mem_closedBall.mpr ?_,Set.mem_iInter.mpr ?_⟩
    · exact (dist_triangle B nominal 0).trans (add_le_add close
        (by simpa only [dist_zero_right] using price))
    · intro F
      change δ/2 ≤ dist F.val B
      by_contra! tiny
      have fit : dist F.val nominal ≤ δ :=
        (dist_triangle F.val B nominal).trans (by linarith only [tiny,close])
      rw [dist_eq_norm] at fit
      exact F.property (rank F.val fit)
  have surj := onto B member
  refine ⟨surj,metricRowRightInverse_rightInverse metric positive B surj,?_,?_⟩
  · have value : ‖inv B‖ ≤ C := by
      simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using budget () 0 (Nat.zero_le _) B member
    exact value.trans (le_add_of_nonneg_right zero_le_one)
  · exact fun k hk => (budget () k hk B member).trans (le_add_of_nonneg_right zero_le_one)

private theorem registered_near_norm {X : Type*} [NormedAddCommGroup X]
    {x y : X} {δ A : ℝ} (h : dist x y ≤ δ) (cap : ‖y‖ ≤ A) : ‖x‖ ≤ δ+A := by
  simpa only [dist_zero_right] using (dist_triangle x y 0).trans
    (add_le_add h (show dist y 0 ≤ A by simpa only [dist_zero_right] using cap))

/-- On a funded last-pulse frame the two inequalities that pay for the
actual affine calibration use the same nominal pair and the same old row.
The floor is obtained from the unspent half of the original rank reserve;
no inverse estimate is asked of the post-installation state. -/
theorem registered_polar_center_payment {n k : ℕ}
    (metric : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q ≠ 0 → 0 < metric q q)
    (A δ : ℝ) (hδ : 0 < δ) (J : ℕ) :
    ∃ K > (0:ℝ),
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
      [IsManifold 𝓘(ℝ,E n) ∞ M] {d : ℕ}
      {Reg La Do Co : Type*} [Fintype La] [Fintype Do] [Fintype Co]
      (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n))
      (w : Window Reg La Do Co n d (criticalDim n)) (frame : OldFrame n (criticalDim n) k)
      (f₀ f₁ : E n → E (criticalDim n)) (y : E n),
    1 ≤ w.C →
    LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) →
    (∀ i:Fin k, frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) →
    fderiv ℝ f₀ y = fderiv ℝ (w.old+w.Z) y →
    let moved := carrierTransportedFrame f₀ f₁ (terminalCarrierFrame w frame)
    let strength := terminalHeldStrength frame w.C
    let actual := fun z => (moved z).comp (strength z)
    let field := physicalMaterialShapeRow tensor w.μ f₁ moved strength
    ∀ (old : S →L[ℝ] E k) (fast : E n →L[ℝ] S →L[ℝ] E k),
    ‖old‖ ≤ A → ‖fast‖ ≤ A →
    (∀ F : S →L[ℝ] E k, ‖F-old‖ ≤ δ → Surjective F) →
    dist (field y,fderiv ℝ field y) (old,fast) ≤ δ/2 →
    ∀ (F : M → E (criticalDim n)) (e : OpenPartialHomeomorph M (E n)) (σ : ℝ)
      (N : NormalMeanChart S k F e σ),
    y∈e.target → N.domain = e.target ∩ {z | Surjective (N.row z)} →
    N.row y = field y → fderiv ℝ N.row y = fderiv ℝ field y →
    AffineMeasuredShapeChart tensor F e σ y actual N →
      y ∈ N.domain ∧ ‖actual y‖ ≤ 1 ∧ ‖N.frame y‖ ≤ 1 ∧
      FullMetricRowJetPrice metric J K (N.row y) ∧
      ‖N.row y‖ ≤ δ/2+A ∧ ‖fderiv ℝ N.row y‖ ≤ δ/2+A := by
  obtain ⟨K,hK,buy⟩ := registered_full_rank_price (W := E k) metric positive A δ hδ J
  refine ⟨K,hK,?_⟩
  intro M _ _ _ d Reg La Do Co _ _ _ tensor w frame f₀ f₁ y one image cut middle
    moved strength actual field old fast cap₀ cap₁ rank close F e σ N ye domain center first affine
  have value : dist (N.row y) old ≤ δ/2 := by
    rw [center]
    exact (le_max_left _ (dist (fderiv ℝ field y) fast)).trans close
  have derivative : dist (fderiv ℝ N.row y) fast ≤ δ/2 := by
    rw [first]
    exact (le_max_right (dist (field y) old) _).trans close
  have price := buy old cap₀ rank (N.row y) value
  have inside : y ∈ N.domain := by rw [domain]; exact ⟨ye,price.1⟩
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
    obtain ⟨t,ht⟩ := price.1 v
    have val := zero (N.stress t)
    change inner ℝ v (N.row y (N.stress.symm (N.stress t))) = 0 at val
    rw [N.stress.symm_apply_apply,ht] at val
    exact (inner_self_eq_zero (𝕜:=ℝ)).mp val
  have unit : ‖actual y‖ ≤ 1 :=
    (terminal_frame_from_funded_normals w frame f₀ f₁ y one image cut middle inj).1
  refine ⟨inside,unit,?_,price,?_,?_⟩
  · rw [project]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right H.starProjection_norm_le (norm_nonneg _)).trans
        (by rw [one_mul]; exact unit))
  · exact registered_near_norm value cap₀
  · exact @registered_near_norm (E n →L[ℝ] S →L[ℝ] E k)
      ContinuousLinearMap.toNormedAddCommGroup (fderiv ℝ N.row y) fast (δ/2) A derivative cap₁

#print axioms registered_full_rank_price
#print axioms registered_polar_center_payment
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
