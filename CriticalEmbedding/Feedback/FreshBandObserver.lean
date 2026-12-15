import CriticalEmbedding.Feedback.FreshBandEndRate

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}


variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY₀" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- Pull the already cancelled strain across the actual atlas.
The exterior cost is zero by a germ argument and does not require a
closed carrier hull in any observation chart. -/
theorem broad_observed_strain (site : Site₀) (i : idx)
    (F : M → Y₀) (smooth : ContMDiff IM₀ IY₀ ∞ F)
    (body : Set M) (support : tsupport F ⊆ body) (win : body ⊆ site.window i)
    (O : Set X₀) (within : ∀ p ∈ body,site.chart i p ∈ O)
    (m : ℕ) (d : Pos₀) (thin : site.δ ≤ (d:ℝ)) (C : ℝ) (hc : 0 ≤ C)
    (paid : ∀ u v : X₀, ForcingJet m d O O
      (quarticPacketComponent (site.chart i) u v (linearStrain (I:=IM₀) site.σ site.reference F))
      (C*(‖u‖*‖v‖))) :
    let B := gaussianProjectionFactor site.atlas site.window site.closed site.inside m
    ∀ b z,z ∈ site.obs b → ∀ k ≤ m, ∀ u v : X₀,
      let price := if (site.chart b).symm z ∈ body then B*C else 0
      Nonempty (QuarticComponentJet
        (quarticPacketComponent (site.chart b) u v (linearStrain (I:=IM₀) site.σ site.reference F))
        z k site.δ (price*(‖u‖*‖v‖))) := by
  classical
  intro B b z hz k hk u v price
  let ob := site.chart b
  let e := site.chart i
  let W := linearStrain (I:=IM₀) site.σ site.reference F
  let actual := quarticPacketComponent ob u v W
  have he : e ∈ maximalAtlas IM₀ ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have hb : ob ∈ maximalAtlas IM₀ ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hz' : z∈ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  by_cases hit : ob.symm z ∈ body
  · let U := ob.target ∩ (ob.symm : X₀ → M) ⁻¹' e.source
    let R := (e : M → X₀) ∘ (ob.symm : X₀ → M)
    have op : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have loc : z ∈ U := ⟨hz',site.inside i (win hit)⟩
    have maps : MapsTo R U e.target := fun _ hy => e.map_source hy.2
    let tensor := chartTensorField e W
    have reg : ContDiffOn ℝ ∞ tensor e.target := by
      change ContDiffOn ℝ ∞
        (chartTensorField e (site.σ⁻¹ • metricCrossTerm (I:=IM₀) site.reference F)) e.target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn e he _ _ site.smooth smooth).const_smul (site.σ⁻¹:ℝ)
    let T := gaussianProjectionTransition site.atlas site.window site.closed site.inside m
    have bank := gaussianProjectionFactor_spec site.atlas site.window site.closed site.inside m
    have tr := bank.2.2.2 site.center site.scale site.smallScale i b z hz (win hit)
    have ep : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have native (q : ℕ) (hq : q ≤ k) (a p : X₀) :
        site.δ^q*‖iteratedFDeriv ℝ q (fun y => tensor y a p) (R z)‖ ≤ C*‖a‖*‖p‖ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ep.le thin q) (norm_nonneg _)).trans
        ((paid a p).budget.2.2 q (hq.trans hk) (R z) (within _ hit))
    have cost := packetTransport_chart_jet e.open_target op R (maximalTransition_contDiffOn he hb)
      maps tensor reg z loc k site.δ T C ep small (zero_le_one.trans bank.1) hc
      (fun j h1 hj => tr j h1 (by omega)) native u v
    have eq : EqOn actual
        (fun y => tensor (R y) (fderiv ℝ R y u) (fderiv ℝ R y v)) U :=
      fun y hy => quarticPacketComponent_chart_transition e ob he hb W y u v hy.1 hy.2
    have smoothO : ContDiffOn ℝ ∞ (chartTensorField ob W) ob.target := by
      change ContDiffOn ℝ ∞
        (chartTensorField ob (site.σ⁻¹ • metricCrossTerm (I:=IM₀) site.reference F)) ob.target
      rw [chartTensorField_smul]
      exact (chartTensorField_metricCrossTerm_contDiffOn ob hb _ _ site.smooth smooth).const_smul (site.σ⁻¹:ℝ)
    have scalar := (smoothO.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))
    change Nonempty (QuarticComponentJet actual z k site.δ (price*(‖u‖*‖v‖)))
    refine ⟨⟨U,op,loc,((scalar z hz').of_le (by simp)).mono inter_subset_left,?_⟩⟩
    rw [eq.iteratedFDerivWithin k loc,iteratedFDerivWithin_of_isOpen _ op loc]
    apply cost.trans
    have p : price = B*C := if_pos hit
    rw [p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (bank.2.2.1 k hk) hc)
      (by positivity)
  · let U := ob.target ∩ (ob.symm : X₀ → M) ⁻¹' (tsupport F)ᶜ
    have op : IsOpen U := ob.isOpen_inter_preimage_symm (isClosed_tsupport F).isOpen_compl
    have loc : z ∈ U := ⟨hz',fun h => hit (support h)⟩
    have eq : EqOn actual (fun _ => (0:ℝ)) U := by
      intro x hx
      have killed : (F ∘ (ob.symm : X₀ → M)) =ᶠ[𝓝 x] (fun _ => (0:Y₀)) := by
        filter_upwards [op.mem_nhds hx] with y hy
        change F (ob.symm y) = 0
        exact image_eq_zero_of_notMem_tsupport (show ob.symm y ∉ tsupport F from hy.2)
      have zero : fderiv ℝ (F ∘ (ob.symm : X₀ → M)) x = 0 := by
        erw [killed.fderiv_eq (𝕜:=ℝ),fderiv_const] <;> rfl
      have vel (a : X₀) : weightChartVelocity ob F x a = 0 := by
        unfold weightChartVelocity
        erw [←fderiv_chart_repr_apply F ob hb hx.1
          (smooth.contMDiffAt.mdifferentiableAt (by simp)) a,zero] <;> rfl
      change site.σ⁻¹*(inner ℝ (weightChartVelocity ob site.reference x u) (weightChartVelocity ob F x v)+
        inner ℝ (weightChartVelocity ob F x u) (weightChartVelocity ob site.reference x v)) = 0
      simp [vel]
    change Nonempty (QuarticComponentJet actual z k site.δ (price*(‖u‖*‖v‖)))
    refine ⟨⟨U,op,loc,contDiffWithinAt_const.congr_of_mem (fun _ hy => eq hy) loc,?_⟩⟩
    have p : price = 0 := if_neg hit
    rw [p,zero_mul,eq.iteratedFDerivWithin k loc]
    cases k with
    | zero => simp only [norm_iteratedFDerivWithin_zero,norm_zero,mul_zero,le_refl]
    | succ j => simp only [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j),Pi.zero_apply,
        norm_zero,mul_zero,le_refl]

#print axioms broad_observed_strain
end CriticalEmbedding.Feedback.PhysicalBand
end
