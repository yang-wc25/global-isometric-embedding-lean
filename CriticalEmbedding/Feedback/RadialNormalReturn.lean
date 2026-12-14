import CriticalEmbedding.Feedback.RadialSlotTaylor

/-! The stress on the actual Gaussian mark of a radial return.
The covector is recovered by lowering that mark. The old normal frame
and metric reconstruct its determined component. The difference from
the actual normal and the two derivatives of the outer mask stay in
the signed formula, before any price is applied. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Convergence
open Correction.Phase1 Convergence.Smoothing Installation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {n k : ℕ} {M L S : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [Fintype L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {w : ℝ // 0 < w}

section Reconstruction
variable {σ : ℝ} {F : M → CriticalEmbedding.E (criticalDim n)}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}

/-- Lower the original position, including its carrier, before taking
the covariant derivative. The physical division occurs exactly once. -/
def radialLoweredStress
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) (x : X) : StrongDual ℝ S :=
  σ⁻¹ • homogeneousStress N.stress (F ∘ (e.symm : CriticalEmbedding.E n → M)) (primaryLowered (F ∘ (e.symm : CriticalEmbedding.E n → M)) V) x

/-- The reconstruction uses the installed metric, including when
its right inverse differs from the Euclidean right inverse. -/
def radialNormalLift
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) (x : X) : Y :=
  let c := metricRowCoefficient (N.metric x) (N.row x) (radialLoweredStress N V x)
  N.frame x ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm c)

/-- The part of the normal field not supplied by the chosen right inverse. -/
def radialNormalDifference
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) (x : X) : Y :=
  primaryNormal (F ∘ (e.symm : CriticalEmbedding.E n → M)) V x - radialNormalLift N V x

theorem radial_normal_reconstruction
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) {x : X} (hx : x ∈ N.domain)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x)) :
    let J := fderiv ℝ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x
    let diff := radialNormalDifference N V x
    V x = freeGramRightInverse J (primaryLowered (F ∘ (e.symm : CriticalEmbedding.E n → M)) V x) + radialNormalLift N V x + diff ∧
    diff ∈ (LinearMap.range J.toLinearMap)ᗮ ∧
    ∀ u v : X,
      let t := N.stress.symm (symmetricSquareProduct X u v)
      let T := radialLoweredStress N V x
      N.kernelPart x t ∈ (N.row x).ker ∧
      σ⁻¹ * inner ℝ (primaryNormalHessian (F ∘ (e.symm : CriticalEmbedding.E n → M)) x u v) (radialNormalLift N V x) =
        T t - T (N.kernelPart x t) := by
  intro J diff
  have normal : radialNormalLift N V x ∈ (LinearMap.range J.toLinearMap)ᗮ :=
    N.normal x hx _
  refine ⟨?_,Submodule.sub_mem _ (primaryNormal_orthogonal (F ∘ (e.symm : CriticalEmbedding.E n → M)) V x imm) normal,?_⟩
  · dsimp only [diff,radialNormalDifference,primaryNormal,J]
    abel
  intro u v t T
  refine ⟨N.kernelPart_mem hx t,?_⟩
  let H := primaryNormalHessian (F ∘ (e.symm : CriticalEmbedding.E n → M)) x u v
  let c := metricRowCoefficient (N.metric x) (N.row x) T
  have shape : N.row x t = σ⁻¹ • (N.frame x).adjoint H := N.shape x hx u v
  calc
    _ = σ⁻¹ * inner ℝ ((N.frame x).adjoint H)
          ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E k)).symm c) :=
      congrArg (fun a : ℝ => σ⁻¹*a) ((N.frame x).adjoint_inner_left _ H).symm
    _ = σ⁻¹ * c ((N.frame x).adjoint H) :=
      congrArg (fun a : ℝ => σ⁻¹*a)
        ((real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply)
    _ = c (N.row x t) := by rw [shape,map_smul,smul_eq_mul]
    _ = T t - T (N.kernelPart x t) := by
      simp only [c,metricRowCoefficient,ContinuousLinearMap.comp_apply,
        NormalMeanChart.kernelPart,map_sub]
      ring

/-- The two summands are the stress on the kernel and the Hessian
paired with the unreconstructed normal. They are signed, and neither
summand is silently dropped when the other is zero. -/
def radialUnmaskedReturn
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) (u v x : X) : ℝ :=
  let t := N.stress.symm (symmetricSquareProduct X u v)
  2 * (radialLoweredStress N V x (N.kernelPart x t) -
    σ⁻¹ * inner ℝ (primaryNormalHessian (F ∘ (e.symm : CriticalEmbedding.E n → M)) x u v) (radialNormalDifference N V x))

theorem radial_unmasked_return
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) {x : X} (hx : x ∈ N.domain)
    (smooth : ContDiffAt ℝ ∞ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x) (imm : Injective (fderiv ℝ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x))
    (regular : DifferentiableAt ℝ V x) (u v : X) :
    σ⁻¹ * incrementsCoordinateMetricVariation (F ∘ (e.symm : CriticalEmbedding.E n → M)) V x u v =
      radialUnmaskedReturn N V u v x := by
  let G₀ : X → Y := F ∘ (e.symm : CriticalEmbedding.E n → M)
  let J := fderiv ℝ G₀
  let L₀ := primaryLowered G₀ V
  let adj : (X →L[ℝ] Y) ≃ₗᵢ[ℝ] (Y →L[ℝ] X) := ContinuousLinearMap.adjoint
  have dj : DifferentiableAt ℝ J x :=
    (smooth.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have dl : DifferentiableAt ℝ L₀ x :=
    (adj.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x dj).clm_apply regular
  let t := N.stress.symm (symmetricSquareProduct X u v)
  let T := radialLoweredStress N V x
  have lc : 2*T t = σ⁻¹ * primaryLCPair G₀ V u v x := by
    change 2 * (σ⁻¹ * homogeneousStress N.stress G₀ L₀ x t) = _
    rw [mul_left_comm,show 2 * homogeneousStress N.stress G₀ L₀ x t = _ from
      homogeneousStress_product N.stress G₀ L₀ smooth u v,primaryLCPair_eq_covariant G₀ V u v x dl] <;> rfl
  have read : σ⁻¹ * inner ℝ (primaryNormalHessian G₀ x u v) (radialNormalLift N V x) =
      T t - T (N.kernelPart x t) :=
    ((radial_normal_reconstruction N V hx imm).2.2 u v).2
  change σ⁻¹ * incrementsCoordinateMetricVariation G₀ V x u v = _
  rw [primary_metric_lc_normal G₀ V x u v (smooth.of_le (by simp)) imm regular]
  dsimp only [radialUnmaskedReturn,radialNormalDifference,primaryIIPair]
  rw [inner_sub_right]
  change σ⁻¹ * (primaryLCPair G₀ V u v x +
    -2*inner ℝ (primaryNormalHessian G₀ x u v) (primaryNormal G₀ V x)) =
    2*(T (N.kernelPart x t) - σ⁻¹ * (inner ℝ (primaryNormalHessian G₀ x u v) (primaryNormal G₀ V x) -
      inner ℝ (primaryNormalHessian G₀ x u v) (radialNormalLift N V x)))
  linear_combination -lc - 2 * read

/-- Physical room mask applied outside the original compact Gaussian.
The extra two terms involve the actual lowered field on the collar. -/
def radialSignedReturn
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) (χ : X → ℝ) (u v x : X) : ℝ :=
  χ x * radialUnmaskedReturn N V u v x + σ⁻¹ * (
    fderiv ℝ χ x u * inner ℝ (primaryLowered (F ∘ (e.symm : CriticalEmbedding.E n → M)) V x) v +
    fderiv ℝ χ x v * inner ℝ (primaryLowered (F ∘ (e.symm : CriticalEmbedding.E n → M)) V x) u)

theorem radial_signed_return
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k F e σ) (V : X → Y) (χ : X → ℝ) {x : X} (hx : x ∈ N.domain)
    (smooth : ContDiffAt ℝ ∞ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x) (imm : Injective (fderiv ℝ (F ∘ (e.symm : CriticalEmbedding.E n → M)) x))
    (regular : DifferentiableAt ℝ V x) (cut : DifferentiableAt ℝ χ x) (u v : X) :
    σ⁻¹ * incrementsCoordinateMetricVariation (F ∘ (e.symm : CriticalEmbedding.E n → M)) (fun y => χ y • V y) x u v =
      radialSignedReturn N V χ u v x := by
  let G₀ : X → Y := F ∘ (e.symm : CriticalEmbedding.E n → M)
  have dg := smooth.differentiableAt (by simp)
  have first := (increments_inducedMetric_hasDerivAt G₀ V x u v dg regular).deriv
  have both := (increments_inducedMetric_hasDerivAt G₀ (fun y => χ y • V y) x u v dg
    (cut.smul regular)).deriv
  change incrementsCoordinateMetricVariation G₀ V x u v = _ at first
  change incrementsCoordinateMetricVariation G₀ (fun y => χ y • V y) x u v = _ at both
  have prod := (cut.hasFDerivAt.smul regular.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => χ y • V y) x = _ at prod
  have lower (w : X) : inner ℝ (primaryLowered G₀ V x) w = inner ℝ (V x) (fderiv ℝ G₀ x w) :=
    (fderiv ℝ G₀ x).adjoint_inner_left w (V x)
  rw [radialSignedReturn,← radial_unmasked_return N V hx smooth imm regular u v]
  change σ⁻¹ * incrementsCoordinateMetricVariation G₀ (fun y => χ y • V y) x u v =
    χ x * (σ⁻¹ * incrementsCoordinateMetricVariation G₀ V x u v) + σ⁻¹ * (
      fderiv ℝ χ x u * inner ℝ (primaryLowered G₀ V x) v +
      fderiv ℝ χ x v * inner ℝ (primaryLowered G₀ V x) u)
  rw [both,first,prod,lower u,lower v]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (fderiv ℝ G₀ x u) (V x)]
  ring

end Reconstruction

#print axioms radialLoweredStress
#print axioms radialNormalLift
#print axioms radialNormalDifference
#print axioms radial_normal_reconstruction
#print axioms radialUnmaskedReturn
#print axioms radial_unmasked_return
#print axioms radialSignedReturn
#print axioms radial_signed_return

section Gaussian
variable {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}

/-- The immersion used for lowering is that of the actual reference.
It can be read on the whole chart target before choosing a mask. -/
private theorem radial_reference_injective (B : FixedGaussianMaterial site)
    (imm : ∀ p : M, Injective (mfderiv IM IY (site.reference : M → Y) p))
    {x : X} (hx : x ∈ B.chart.target) :
    Injective (fderiv ℝ (site.reference ∘ (B.chart.symm : X → M)) x) := by
  have chart : B.chart ∈ maximalAtlas IM ∞ M := B.spatialSite.maximal
  have back : Injective (inverseChartTangent B.chart x) := by
    have inj : Injective (mfderiv IM IM (B.chart.symm : X → M) x) :=
      ((maximalChart_mdifferentiable chart).symm.mfderiv_bijective (x:=x) hx).1
    exact inj.comp (tangentSpaceCastModel IM x).symm.injective
  intro v w same
  rw [fderiv_chart_repr_apply site.reference B.chart chart hx
      ((site.smooth _).mdifferentiableAt (by simp)) v,
    fderiv_chart_repr_apply site.reference B.chart chart hx
      ((site.smooth _).mdifferentiableAt (by simp)) w] at same
  exact back (imm (B.chart.symm x)
    ((tangentSpaceCastModel IY (site.reference (B.chart.symm x))).injective same))

/-- Read the *same* compact Gaussian after the actual room mask is
applied to the cutoff in the offset coordinates. The equality holds
on the whole normal room, including the transition of that mask. -/
theorem radial_masked_source_return (B : FixedGaussianMaterial site)
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k site.reference B.chart site.σ)
    (imm : ∀ p : M, Injective (mfderiv IM IY (site.reference : M → Y) p))
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (u v : X) :
    let T := B.masked χ reg
    let result := radialSignedReturn N B.nativeReal χ u v
    EqOn (T.spatialSite.sourceProjection site.reference site.σ u v) result N.domain ∧
      ContDiffOn ℝ ∞ result N.domain := by
  intro T result
  let G := site.reference ∘ (B.chart.symm : X → M)
  let W := fun y => χ y • B.nativeReal y
  have position : T.spatialSite.localReal = W := funext fun y => (B.masked_positions χ reg y).1
  have sg : ContDiffOn ℝ ∞ G B.chart.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas B.spatialSite.maximal)).contDiffOn
  have sw : ContDiff ℝ ∞ W := reg.smul B.native_regular.1
  have value (x : X) (hx : x ∈ N.domain) :
      site.σ⁻¹ * incrementsCoordinateMetricVariation G W x u v = result x :=
    radial_signed_return N B.nativeReal χ hx (sg.contDiffAt (B.chart.open_target.mem_nhds (N.inside hx)))
      (radial_reference_injective B imm (N.inside hx))
      (B.native_regular.1.differentiable (by simp) x) (reg.differentiable (by simp) x) u v
  constructor
  · intro x hx
    rw [primaryGaussianProjection_metric T.spatialSite site.reference site.smooth site.σ x u v
      (N.inside hx),position]
    exact value x hx
  · have dg := (sg.mono N.inside).fderiv_of_isOpen N.openDomain (m:=∞) (by simp)
    have dw := (sw.fderiv_right (m:=∞) (by simp)).contDiffOn (s:=N.domain)
    have left := (dg.clm_apply (contDiffOn_const (c:=u))).inner ℝ
      (dw.clm_apply (contDiffOn_const (c:=v)))
    have right := (dw.clm_apply (contDiffOn_const (c:=u))).inner ℝ
      (dg.clm_apply (contDiffOn_const (c:=v)))
    apply ((left.add right).const_smul (site.σ⁻¹)).congr
    intro x hx
    have paid := (increments_inducedMetric_hasDerivAt G W x u v
      ((sg.contDiffAt (B.chart.open_target.mem_nhds (N.inside hx))).differentiableAt (by simp))
      (sw.differentiable (by simp) x)).deriv
    change incrementsCoordinateMetricVariation G W x u v = _ at paid
    rw [← value x hx,paid] <;> rfl

/-- The jet budget transfers in both directions without loss. In
particular no nonzero residual can be discarded by this change of
coordinates, even when the quoted price is zero. -/
theorem radial_masked_source_jet (B : FixedGaussianMaterial site)
    (N : CriticalEmbedding.Endpoint.NormalMeanChart (n:=n) S k site.reference B.chart site.σ)
    (imm : ∀ p : M, Injective (mfderiv IM IY (site.reference : M → Y) p))
    (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ) (u v : X)
    (m : ℕ) (δ : Pos) {O Z : Set X} (op : IsOpen O) (seen : Z ⊆ O)
    (inside : O ⊆ N.domain) (price : ℝ) :
    ForcingJet m δ O Z ((B.masked χ reg).spatialSite.sourceProjection site.reference site.σ u v) price ↔
    ForcingJet m δ O Z (radialSignedReturn N B.nativeReal χ u v) price := by
  have agree := (radial_masked_source_return B N imm χ reg u v).1.mono inside
  exact ⟨fun h => ForcingJet.congr op seen h agree.symm,fun h => ForcingJet.congr op seen h agree⟩

end Gaussian

#print axioms radial_masked_source_return
#print axioms radial_masked_source_jet

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
