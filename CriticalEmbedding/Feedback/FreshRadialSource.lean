import CriticalEmbedding.Feedback.ForwardGrid
import CriticalEmbedding.Feedback.TrimmedPrimary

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

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

section FreshRealization

variable {site : Site}

/-- Demodulate on the old installed chart, then restrict by a narrow aperture.
Only the old cutoff, not the moving partition amplitude, is retained.
A dead centre carries an empty body. -/
theorem freshRadialNarrow (B : FixedGaussianMaterial site)
    (U V : X → Y) (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ)
    (support : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    (α rad ρ : ℝ) (rp : 0 < rad) (tight : rad ≤ ρ) (allowed : Set M) :
    let d := (B.width:ℝ)
    let off := GaussianPrimary.offset B.center d
    let narrow := fun z => χ (ρ • off z)
    let gate := if α = 0 then (fun _ : X => (0:ℝ)) else narrow
    (α ≠ 0 → B.chart.symm '' (B.body ∩ tsupport narrow) ⊆ allowed) →
    ∃ T : FixedGaussianMaterial site,
      T.source = B.source ∧ T.center = B.center ∧ T.width = B.width ∧
      T.frequency = B.frequency ∧ T.body ⊆ B.body ∩ tsupport narrow ∧
      T.chart.symm '' T.body ⊆ allowed ∧
      (α = 0 → T.body = ∅) ∧
      (∀ y ∈ T.body, ∀ j, |(y-B.center) j| ≤ d*(3/rad)) ∧
      T.nativeReal = (fun x => gate x • (B.cutoff (off x) • U x)) ∧
      T.nativeImag = (fun x => gate x • (B.cutoff (off x) • V x)) ∧
      ∀ y : X, let z := B.center + d • y
        let t := B.frequency y / d
        let a := (d^2)⁻¹ * (gate z * B.cutoff y)
        GaussianPrimary.envelope y • T.realShape y =
          a • (Real.cos t • U z + Real.sin t • V z) ∧
        GaussianPrimary.envelope y • T.imagShape y =
          a • (Real.cos t • V z - Real.sin t • U z) := by
  intro d off narrow gate fits
  let warp := fun x : X => ρ • off x
  have regular : ContDiff ℝ ∞ warp :=
    ((contDiff_id.sub contDiff_const).const_smul d⁻¹).const_smul ρ
  have sg : ContDiff ℝ ∞ gate := by
    by_cases h : α = 0
    · simp only [gate,if_pos h]
      exact contDiff_const
    · simp only [gate,if_neg h]
      exact smooth.comp regular
  obtain ⟨A,src,ctr,wd,fq,cut,profiles,re,im⟩ := registered_inverse_material B U V su sv
  let T := A.masked gate sg
  have same : A.body = B.body := by
    change primaryCutoffBody A.cutoff A.center A.width =
      primaryCutoffBody B.cutoff B.center B.width
    rw [cut,ctr,wd]
  have chart : T.chart = B.chart := congrArg site.chart src
  have inside : T.body ⊆ B.body ∩ tsupport gate := by
    rw [← same]
    exact A.masked_body_subset gate sg
  have dead (h : α = 0) : T.body = ∅ := by
    have hempty : tsupport gate = ∅ := by
      simp [gate,h,tsupport,Function.support]
    exact Set.eq_empty_of_subset_empty ((inside.trans inter_subset_right).trans hempty.le)
  have live : T.body ⊆ B.body ∩ tsupport narrow := by
    by_cases h : α = 0
    · rw [dead h]
      exact empty_subset _
    · simpa only [gate,if_neg h] using inside
  refine ⟨T,src,ctr,wd,fq,live,?_,dead,?_,?_,?_,?_⟩
  · rw [chart]
    by_cases h : α = 0
    · rw [dead h,Set.image_empty]; exact empty_subset _
    · exact (Set.image_mono live).trans (fits h)
  · intro x hx j
    have mem : warp x ∈ Metric.closedBall (0:X) 2 :=
      support (tsupport_comp_subset_preimage χ regular.continuous (live hx).2)
    have bound : ‖warp x‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using mem
    have coord : |(warp x) j| ≤ 2 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (warp x) j).trans bound
    have hp := rp.trans_le tight
    have dp : 0 < d := B.width.property
    change |ρ * (d⁻¹ * (x-B.center) j)| ≤ 2 at coord
    rw [abs_mul,abs_of_pos hp,abs_mul,abs_inv,abs_of_pos dp] at coord
    have small : rad * (d⁻¹ * |(x-B.center) j|) ≤ 2 :=
      (mul_le_mul_of_nonneg_right tight (by positivity)).trans coord
    field_simp [dp,rp] at small ⊢
    linarith only [small,dp]
  · funext x
    exact (A.masked_positions gate sg x).1.trans (congrArg (fun v : Y => gate x • v) (congrFun re x))
  · funext x
    exact (A.masked_positions gate sg x).2.trans (congrArg (fun v : Y => gate x • v) (congrFun im x))
  · intro y z t a
    have scale (G : X → Y) (v : Y)
        (e : GaussianPrimary.envelope y • G y = ((d^2)⁻¹ * B.cutoff y) • v) :
        GaussianPrimary.envelope y • (gate z • G y) = a • v := by
      rw [smul_comm (GaussianPrimary.envelope y) (gate z),e,smul_smul]
      dsimp only [a]
      rw [mul_left_comm]
    constructor
    · rw [show T.realShape = _ from (A.masked_shapes gate sg).1]
      simp only [ctr,wd]
      exact scale _ _ (profiles y).1
    · rw [show T.imagShape = _ from (A.masked_shapes gate sg).2]
      simp only [ctr,wd]
      exact scale _ _ (profiles y).2

end FreshRealization


section FreshPrimary

variable {site : Site} {Θ : Type*}

/-- One installed material per actual mark. Repeated occurrences share
the same physical fields; their individual atomic weights remain separate. -/
def freshRadialCarrier (src : Θ → FixedGaussianMaterial site) :
    GlobalSamplingPrimary Θ n M :=
  FixedGaussianMaterial.family src

def freshRadialPrimary (src : Θ → FixedGaussianMaterial site)
    (jac α : ℝ) (intensity : Θ → ℝ) : GlobalSamplingPrimary Θ n M :=
  (freshRadialCarrier src).reweight (fun θ => jac * (α^2 * intensity θ))

variable [MeasurableSpace Θ] {ν : Measure Θ}

/-- The identity holds on every observation chart, not just the emitter.
In particular no derivative of the partition amplitude appears. -/
theorem freshRadialPrimary_chartMean (Q : OriginalAngularAtoms ν)
    (src : Θ → FixedGaussianMaterial site) (jac α : ℝ) (intensity : Θ → ℝ)
    (jp : 0 ≤ jac) (nn : ∀ θ, 0 ≤ intensity θ)
    (ob : OpenPartialHomeomorph M X) (j : Fin Q.count) (x : X) :
    (Q.positions (freshRadialPrimary src jac α intensity)).chartMean ob j x =
      (Q.weight j * (jac * (α^2 * intensity (Q.point j)))) •
        (freshRadialCarrier src).chartMean ob (Q.point j) x := by
  let P := freshRadialPrimary src jac α intensity
  have atom := (P.select Q.point).chartMean_reweight Q.weight
    (fun k => (Q.positive k).le) ob j x
  change (Q.positions P).chartMean ob j x = Q.weight j • P.chartMean ob (Q.point j) x at atom
  have mass := (freshRadialCarrier src).chartMean_reweight
    (fun θ => jac * (α^2 * intensity θ))
    (fun θ => mul_nonneg jp (mul_nonneg (sq_nonneg α) (nn θ))) ob (Q.point j) x
  change P.chartMean ob (Q.point j) x = _ at mass
  change (Q.positions P).chartMean ob j x = _
  rw [atom,mass,smul_smul]

theorem freshRadialPrimary_positions (Q : OriginalAngularAtoms ν)
    (src : Θ → FixedGaussianMaterial site) (jac α : ℝ) (intensity : Θ → ℝ)
    (jp : 0 ≤ jac) (j : Fin Q.count) :
    let A := src (Q.point j)
    let ρ := Real.sqrt jac * Real.sqrt (Q.weight j * (α^2 * intensity (Q.point j)))
    let V := Q.positions (freshRadialPrimary src jac α intensity)
    V.realPosition j = ρ • A.onManifold A.nativeReal ∧
    V.imagPosition j = ρ • A.onManifold A.nativeImag := by
  intro A ρ V
  constructor
  · exact registered_primary_reweight (a:=α^2 * intensity (Q.point j)) (Q.positive j) jp
      (A.onManifold A.nativeReal)
  · exact registered_primary_reweight (a:=α^2 * intensity (Q.point j)) (Q.positive j) jp
      (A.onManifold A.nativeImag)

theorem freshRadialPrimary_amount (Q : OriginalAngularAtoms ν)
    (α : ℝ) (intensity : Θ → ℝ) (j : Fin Q.count)
    (unit : |α| ≤ 1) (pos : 0 ≤ intensity (Q.point j)) :
    0 ≤ Q.weight j * (α^2 * intensity (Q.point j)) ∧
    Q.weight j * (α^2 * intensity (Q.point j)) ≤ Q.weight j * intensity (Q.point j) := by
  have cap : α^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg α) unit 2
  exact ⟨mul_nonneg (Q.positive j).le (mul_nonneg (sq_nonneg α) pos),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pos cap) (Q.positive j).le⟩

end FreshPrimary


section FreshProjection

private theorem freshRadialAlong {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X → X →L[ℝ] V} {m : ℕ} {ell : Pos} {O : Set X} {x : X}
    (op : IsOpen O) (hit : x ∈ O) {p : ℝ} (jet : ForcingJet m ell O {x} F p) (u : X) :
    ForcingJet m ell O {x} (fun y => F y u) (‖u‖ * p) := by
  let ev : (X →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V u
  have norm : ‖ev‖ ≤ ‖u‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun A => (A.le_opNorm u).trans_eq (mul_comm _ _))
  exact (ForcingJet.linear op (singleton_subset_iff.mpr hit) ev jet).increase
    (mul_le_mul_of_nonneg_right norm jet.budget.2.1)

/-- Differentiate the *lowered* defect at the physical wavelength.
The positional error loses no derivative.  The first price has already
paid the inverse physical slope; it is not estimated using a naked Hessian. -/
private theorem freshRadialCross {m : ℕ} {ell : Pos} {O : Set X} {x : X}
    (op : IsOpen O) (hit : x ∈ O) (G Δ : X → Y) (t : ℝ)
    (reg : ContDiffOn ℝ ∞ G O) (u v : X) {R H E : ℝ}
    (pos : ForcingJet m ell O {x} Δ E)
    (lower : ForcingJet (m+1) ell O {x} (t • primaryLowered G Δ) ((ell:ℝ)*R))
    (hess : ForcingJet m ell O {x} (t • ShapeResponse.rawHessian G) H) :
    ForcingJet m ell O {x}
      (fun y => t * inner ℝ (fderiv ℝ G y v) (fderiv ℝ Δ y u))
      ((R+2^m*H*E)*‖u‖*‖v‖) := by
  let L := t • primaryLowered G Δ
  have sub : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr hit
  have nn : 0 ≤ R := by
    by_contra! bad
    exact (mul_neg_of_pos_of_neg ell.property bad).not_ge lower.budget.2.1
  have derivative : ForcingJet m ell O {x} (fderiv ℝ L) R := by
    apply ForcingJet.derivative op lower.smooth nn
    intro k hk y hy
    apply le_of_mul_le_mul_left _ ell.property
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      lower.budget.2.2 (k+1) (Nat.succ_le_succ hk) y hy
  have first := freshRadialAlong op hit derivative u
  let read : X →L[ℝ] ℝ := innerSL ℝ v
  have readBound : ‖read‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun z => norm_inner_le_norm v z)
  have lowJet : ForcingJet m ell O {x} (fun y => inner ℝ v (fderiv ℝ L y u))
      (‖v‖*(‖u‖*R)) :=
    (ForcingJet.linear op sub read first).increase
      (mul_le_mul_of_nonneg_right readBound first.budget.2.1)
  have hjet := freshRadialAlong op hit (freshRadialAlong op hit hess u) v
  let dot : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have short : ‖dot‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun b => norm_inner_le_norm a b)
  have prod := ForcingJet.bilinear op sub dot short hjet pos
  refine (ForcingJet.congr op sub (ForcingJet.sub op sub lowJet prod) ?_).increase ?_
  · intro y hy
    symm
    have dr := reg.fderiv_of_isOpen op (m:=∞) (by simp)
    have dj := (dr.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have dw := (pos.smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have dl : DifferentiableAt ℝ L y :=
      (lower.smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    let J := fun z => fderiv ℝ G z v
    have dJ : DifferentiableAt ℝ J y := dj.clm_apply (differentiableAt_const v)
    have eq : (fun z => inner ℝ (L z) v) = t • (fun z => inner ℝ (J z) (Δ z)) := by
      funext z
      simp only [L,J,Pi.smul_apply,real_inner_smul_left,smul_eq_mul]
      rw [show inner ℝ (primaryLowered G Δ z) v = inner ℝ (Δ z) (fderiv ℝ G z v)
        from (fderiv ℝ G z).adjoint_inner_left v (Δ z),real_inner_comm (Δ z)]
    have d := congrArg (fun f : X → ℝ => fderiv ℝ f y u) eq
    change fderiv ℝ (fun z => inner ℝ (L z) v) y u =
      fderiv ℝ (fun z => t • inner ℝ (J z) (Δ z)) y u at d
    rw [fderiv_inner_apply ℝ dl (differentiableAt_const v),
      ((dJ.inner ℝ dw).hasFDerivAt.const_smul t).fderiv,ContinuousLinearMap.smul_apply,
      fderiv_inner_apply ℝ dJ dw] at d
    unfold J at d
    rw [fderiv_clm_apply dj (differentiableAt_const v)] at d
    simp [smul_eq_mul] at d
    change inner ℝ v (fderiv ℝ L y u) -
      inner ℝ (t • fderiv ℝ (fderiv ℝ G) y u v) (Δ y) = _
    rw [real_inner_comm v,real_inner_smul_left]
    linear_combination d
  · apply le_of_eq
    ring

/-- A direct h² estimate on the actual fresh field. The outer comparison
need not have the old Gaussian form. The differentiated defect has one
extra wavelength in its lowered estimate, not in its position estimate. -/
theorem freshRadialProjection {site : Site} (B : FixedGaussianMaterial site)
    {m : ℕ} {x : X} (u v : X) {O : Set X} (op : IsOpen O)
    (hit : x ∈ O) (target : O ⊆ B.chart.target) (outer : X → Y)
    (D₀ R₀ H₀ L₀ : ℝ) (err : ℝ≥0) :
    let G := site.reference ∘ (B.chart.symm : X → M)
    let Δ := B.nativeReal - outer
    let t := site.σ⁻¹
    let s := site.amplitude^(2:ℝ)
    let ell : Pos := ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩
    ForcingJet m ell O {x} Δ (s*D₀) →
    ForcingJet (m+1) ell O {x} (t • primaryLowered G Δ) ((ell:ℝ)*(s*R₀)) →
    ForcingJet m ell O {x} (t • ShapeResponse.rawHessian G) H₀ →
    ForcingJet m ell O {x} (fun y => t *
      (inner ℝ (fderiv ℝ G y u) (fderiv ℝ outer y v) +
       inner ℝ (fderiv ℝ outer y u) (fderiv ℝ G y v))) (s*(L₀*‖u‖*‖v‖)) →
    L₀ + 2*(R₀ + 2^m*H₀*D₀) ≤ (err:ℝ) →
    ForcingJet m ell O {x} (B.spatialSite.sourceProjection site.reference site.σ u v)
      (s*((err:ℝ)*‖u‖*‖v‖)) := by
  intro G Δ t s ell pos lower hess model total
  have sub : ({x}:Set X) ⊆ O := singleton_subset_iff.mpr hit
  have atlas : B.chart ∈ maximalAtlas IM ∞ M := B.spatialSite.maximal
  have reg : ContDiffOn ℝ ∞ G O :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn.mono target
  have outReg : ContDiffOn ℝ ∞ outer O := by
    simpa only [Δ,sub_sub_cancel] using
      (B.native_regular.1.contDiffOn.sub pos.smooth : ContDiffOn ℝ ∞ (B.nativeReal - Δ) O)
  have left := freshRadialCross op hit G Δ t reg v u pos lower hess
  have right := freshRadialCross op hit G Δ t reg u v pos lower hess
  have combined := ForcingJet.add op sub model (ForcingJet.add op sub left right)
  refine (ForcingJet.congr op sub combined ?_).increase ?_
  · intro y hy
    rw [primaryGaussianProjection_metric B.spatialSite site.reference site.smooth site.σ y u v (target hy)]
    change t * incrementsCoordinateMetricVariation G B.nativeReal y u v = _
    have refDer := (reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
    have metric := (increments_inducedMetric_hasDerivAt G B.nativeReal y u v refDer
      (B.native_regular.1.differentiable (by simp) y)).deriv
    change incrementsCoordinateMetricVariation G B.nativeReal y u v = _ at metric
    have diff : fderiv ℝ Δ y = fderiv ℝ B.nativeReal y - fderiv ℝ outer y :=
      ((B.native_regular.1.differentiable (by simp) y).hasFDerivAt.sub
        ((outReg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [metric]
    simp only [Pi.add_apply,diff,ContinuousLinearMap.sub_apply,inner_sub_right]
    rw [real_inner_comm (fderiv ℝ outer y u) (fderiv ℝ G y v),
      real_inner_comm (fderiv ℝ B.nativeReal y u) (fderiv ℝ G y v)]
    ring
  · have ns : 0 ≤ s := Real.rpow_nonneg site.positive.le _
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right total (norm_nonneg u))
        (norm_nonneg v)) ns)
    apply le_of_eq
    ring

end FreshProjection


section FreshGrid

/-- Local inputs on the new positions themselves. No quotation for the old
per-atom projection, or small difference from an old atom, occurs here. -/
def FreshRadialEstimates {site : Site} (B : FixedGaussianMaterial site)
    (m N : ℕ) (shape err : ℝ≥0) : Prop :=
  let Z := GaussianPrimary.offset B.center B.width '' B.body
  let G := site.reference ∘ (B.chart.symm : X → M)
  let t := site.σ⁻¹
  let s := site.amplitude^(2:ℝ)
  let ell : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  ForcingJet (N+1) ⟨1,one_pos⟩ univ Z
    (fun y => GaussianPrimary.envelope y • B.realShape y) shape ∧
  ForcingJet (N+1) ⟨1,one_pos⟩ univ Z
    (fun y => GaussianPrimary.envelope y • B.imagShape y) shape ∧
  ∀ x ∈ B.body, ∀ u v : X,
    ∃ (O : Set X) (outer : X → Y) (D₀ R₀ H₀ L₀ : ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ B.chart.target ∧
      let Δ := B.nativeReal - outer
      ForcingJet m ell O {x} Δ (s*D₀) ∧
      ForcingJet (m+1) ell O {x} (t • primaryLowered G Δ) ((ell:ℝ)*(s*R₀)) ∧
      ForcingJet m ell O {x} (t • ShapeResponse.rawHessian G) H₀ ∧
      ForcingJet m ell O {x} (fun y => t *
        (inner ℝ (fderiv ℝ G y u) (fderiv ℝ outer y v) +
         inner ℝ (fderiv ℝ outer y u) (fderiv ℝ G y v))) (s*(L₀*‖u‖*‖v‖)) ∧
      L₀ + 2*(R₀ + 2^m*H₀*D₀) ≤ (err:ℝ)

theorem freshRadialSample {site : Site} (B : FixedGaussianMaterial site)
    {m N : ℕ} {shape err : ℝ≥0} (prices : FreshRadialEstimates B m N shape err) :
    ∃ raw : SampledGaussianMaterial B.chart B.body (B.onManifold B.nativeReal)
      (B.onManifold B.nativeImag) (B.extension.phase ∘ (B.chart.symm : X → M))
      ((B.width:ℝ)^2) N,
      raw.profile = shape ∧ raw.frequency = B.frequency ∧
      ∀ x ∈ B.body, ∀ u v : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
          (B.spatialSite.sourceProjection site.reference site.σ u v)
          ((site.amplitude^(2:ℝ))*((err:ℝ)*‖u‖*‖v‖)) := by
  refine ⟨⟨B.center,B.frequency,B.width,rfl,B.realShape,B.imagShape,B.extension.buffer,univ,
    B.extension.openBuffer,isOpen_univ,B.extension.bodyIn,B.extension.domainIn,
    (fun _ _ => mem_univ _),B.extension.agrees,
    (fun y hy => (B.real_spec.2.2 y (B.extension.domainIn hy)).eq_of_nhds),
    (fun y hy => (B.imag_spec.2.2 y (B.extension.domainIn hy)).eq_of_nhds),
    shape,prices.1,prices.2.1⟩,rfl,rfl,?_⟩
  intro x hx u v
  obtain ⟨O,f,D₀,R₀,H₀,L₀,op,hit,target,pos,lower,hess,strain,total⟩ := prices.2.2 x hx u v
  exact ⟨O,op,hit,freshRadialProjection B u v op hit target f D₀ R₀ H₀ L₀ err
    pos lower hess strain total⟩

variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 5200000 in
/-- Assemble fresh, mark-dependent intensities on the actual charged grid.
The phase data, owner, displacement scale and narrow wavelength are the
original ones. The new diagonal uses freshRadialPrimary_chartMean. -/
theorem ReachedGaussianPartition.registered_fresh_radial_exit [DecidableEq L]
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → FixedGaussianMaterial site)
    (α : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) → ℝ)
    (intensity : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      (R i.val).packet.commonBody → ℝ)
    (unit : ∀ i l, |α i l| ≤ 1) (nn : ∀ i l θ, 0 ≤ intensity i l θ)
    (m depth : ℕ) (radius freq shape err : ℝ≥0) :
    let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let jac := site.amplitude^((n:ℝ)*P.β)
    let prim := fun i l => freshRadialPrimary (fresh i l) jac (α i l) (intensity i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => site.δ)
    let H₀ := quarticFeedbackOrder m depth
    let tags := registeredReturnCount n M L sheets*angles
    let A := spatialPrimaryTotalPrice n tags 1 2 radius
    let key := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
    let center := fun i l => physicalLatticeSite (step:ℝ) (key i l).2.val
    (∀ i l j, (atoms i l).weight j * intensity i l ((atoms i l).point j) ≤ (radius:ℝ)^2) →
    (∀ i l j, let θ := (atoms i l).point j
      let B := fresh i l θ
      B.source = owner i.val ∧ B.center = center i l ∧ B.width = d ∧
      B.frequency = (((E₀.gaussian R order i).menu (key i l).1).mark θ (d,center i l)).frequency ∧
      B.chart.symm '' B.body ⊆ tsupport (E₀.amplitude R i) ∧
      (∀ y ∈ B.body, ∀ k, |(y-center i l) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
      ‖B.frequency‖ ≤ freq ∧ FreshRadialEstimates B m H₀ shape err) →
    A*(packetTransitionPrice (site.transition H₀) H₀*spatialPrimaryNativePrice H₀ freq shape)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    A*(gaussianProjectionFactor site.atlas site.window site.closed site.inside m*err)*
      site.amplitude^(3/160:ℝ) ≤ 11 →
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 11 11) := by
  intro d jac prim W H₀ tags A key center bound paid move last
  have jp : 0 ≤ jac := Real.rpow_nonneg site.positive.le _
  let index := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin index).symm
  let room := E₀.chargedGridRoom R order step atoms
  let l := fun a : Fin W.weight.count => (enum a).1.2
  let Q := fun a : Fin W.weight.count => atoms (room a) (l a)
  let j := fun a : Fin W.weight.count => (enum a).2.2
  let θ := fun a : Fin W.weight.count => (Q a).point (j a)
  let src := fun a : Fin W.weight.count => fresh (room a) (l a) (θ a)
  let amount := fun a : Fin W.weight.count =>
    (Q a).weight (j a) * (α (room a) (l a)^2 * intensity (room a) (l a) (θ a))
  have cells (a : Fin W.weight.count) := paid (room a) (l a) (j a)
  have position (a : Fin W.weight.count) :=
    freshRadialPrimary_positions (Q a) (fresh (room a) (l a)) jac (α (room a) (l a))
      (intensity (room a) (l a)) jp (j a)
  choose raw profiles frequencies projection using fun a : Fin W.weight.count =>
    freshRadialSample (src a) (cells a).2.2.2.2.2.2.2
  refine E₀.registered_secondary_exit_at_square R P sheets angles order w bumps
    sheetCap step spacing atoms angleCap prim m depth radius freq shape err src amount
    (fun a => (cells a).2.2.1) ?_ ?_ raw (fun a => (profiles a).le) ?_ projection
    (fun a => (position a).1) (fun a => (position a).2) move last
  · intro a
    exact ⟨(cells a).1,(cells a).2.2.2.2.1,(cells a).2.2.2.2.2.1⟩
  · intro a
    exact (freshRadialPrimary_amount (Q a) (α (room a) (l a)) (intensity (room a) (l a))
      (j a) (unit _ _) (nn _ _ _)).2.trans (bound (room a) (l a) (j a))
  · intro a
    rw [frequencies a]
    exact (cells a).2.2.2.2.2.2.1

end FreshGrid

#print axioms freshRadialNarrow
#print axioms freshRadialPrimary_chartMean
#print axioms freshRadialProjection
#print axioms ReachedGaussianPartition.registered_fresh_radial_exit

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
