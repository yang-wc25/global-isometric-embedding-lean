import CriticalEmbedding.Endpoint.NativeUniformKernelPrices
import CriticalEmbedding.Feedback.FreshRadialWhitened

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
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

open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
open Metric
variable {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
variable (N : NormalMeanChart S k F e σ) {o : CriticalEmbedding.E n}
variable (c : KernelAtlasChart N.row (N.row o).ker o)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem freshRadial_paid_guard {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {r : ℝ} (hr : 0 < r) :
    ∃ threshold > (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ 1 → a ≤ threshold →
      let b := blockExponent stage
      let d := Real.sqrt (a^(b + 2*fourthExitSlope stage))
      let ρ := 2 * Real.sqrt (a^par.β)
      a^par.β ≤ 1/36 ∧ d*(2/ρ) < r/2 := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos stage
  refine ⟨min ((1/36:ℝ)^(par.β⁻¹)) (((r/4)^2)^(e⁻¹)), by positivity, ?_⟩
  intro a ap small ready b d ρ
  have thin : a^par.β ≤ 1/36 := by
    have buy := Real.rpow_le_rpow ap.le (ready.trans (min_le_left _ _)) par.beta_pos.le
    rwa [Real.rpow_inv_rpow (by norm_num : (0:ℝ) ≤ 1/36) par.beta_pos.ne'] at buy
  refine ⟨thin,?_⟩
  let w := Real.sqrt (a^e)
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have paid : w ≤ r/4 := by
    have buy := Real.rpow_le_rpow ap.le (ready.trans (min_le_right _ _)) ep.le
    rw [Real.rpow_inv_rpow (sq_nonneg (r/4)) ep.ne'] at buy
    exact (Real.sqrt_le_sqrt buy).trans_eq (Real.sqrt_sq (by positivity))
  have ratio : d/w ≤ 1 := by
    apply (div_le_one wp).mpr
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge ap small
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le)
  have narrow : (d*(2/ρ)/w)^2 ≤ 1 :=
    (freshRadialCenter_fourth_scale par ap small (thin.trans (by norm_num))).2.2.trans ratio
  have collar : d*(2/ρ) ≤ w := (div_le_one wp).mp (by nlinarith only [narrow])
  linarith only [collar,paid,hr]

/-- Price the true finite native pair on the normal graph. The aperture
is applied to the covector before reconstructing. The same marked pair is
used for every observer, both choices of channel and every positive fast
resolution up to the installed fine wavelength. -/
theorem freshRadial_native_stress (inside : c.domain ⊆ N.domain)
    (basis : Module.Basis κ ℝ (N.row o).ker) (α : ℝ) (nz : σ ≠ 0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) N.frame
      (fun _ => ContinuousLinearMap.id ℝ Qn) N.domain)
    (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (Ω K : Set P) (ki : K ⊆ Ω) (ck : IsCompact K)
    (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (sh : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (sξ : ContinuousOn ξ K)
    (sym : ∀ p ∈ Ω, (H p).transpose = H p)
    (pos : ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ)
    (oneχ : ∀ y, ‖y‖ < 1 → χ y = 1) (supp : tsupport χ ⊆ closedBall (0:X) 2) :
    let G := F ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
    ∃ radius > (0:ℝ), let U := ball o radius
      let K₀ := closedBall o (radius/2)
      U ⊆ c.domain ∧
      ∀ (J stage : ℕ) (par : PhysicalFeedbackParameters n stage) (A : ℝ), 0 ≤ A →
      let b := blockExponent stage
      let m := nativeGridFeedbackDepth n stage - 520 + 1
      ∃ threshold > (0:ℝ), ∃ rate > (0:ℝ), ∃ price > (0:ℝ),
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} (B : FixedGaussianMaterial site)
        (p : P) (hp : p ∈ K),
      let z := B.center
      let a := site.amplitude
      let rad := a^par.β
      let ρ := 2*Real.sqrt rad
      let gain := (a^b)^(-3:ℝ) * a^(-(b/32))
      let w : Pos := ⟨Real.sqrt (a^b),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let d := B.width
      z ∈ K₀ → B.frequency = ξ p → a ≤ threshold →
      B.cutoff = (fun y => χ (rad • y)) → (d:ℝ) = Real.sqrt (a^(b+2*fourthExitSlope stage)) →
      ∀ vs : List Col,
      let C := physicalCutChannel χ (H p) (sym p (ki hp)) (pos p (ki hp)) (ξ p) z d (3*ρ) vs
      let R := fun im => reconstructedPosition N.stress σ G (C im) N.frame str
      ∃ T : FixedGaussianMaterial site, T.source = B.source ∧ T.center = z ∧ T.width = d ∧
        T.frequency = ξ p ∧ T.body ⊆ B.body ∧ T.body ⊆ closedBall z ((d:ℝ)*(2/ρ)) ∧
        T.nativeReal = R false ∧ T.nativeImag = R true ∧
        ∀ x ∈ K₀, ∀ v : Pos, (v:ℝ) ≤ (d:ℝ)^2 →
        let W := physicalCoframe (H p) (sym p (ki hp)) (pos p (ki hp))
        let H' := whitenedHessian (H p)
        let rows := nativeGraphRows N c basis z
        let ops := (physicalStressArrays N.stress G rows (ξ p)).inCoframe W (nativeRoot (H p))
        let obs := primaryNormalized 1 (W z) d (W x)
        ((3*ρ) • primaryOffset z d x ∈ tsupport χ →
          vs.length = m+1 ∧ CoefficientsVanish (ops.operators 1 H' (W z)) vs ∧
          PrimaryColumnJets J 1 H' obs w vs (A*(1+‖obs‖)^(3*m+1))) →
        ∀ (im : Bool) (u f : X),
          let V := if im then T.nativeImag else T.nativeReal
          ForcingJet J v U {x} (gain • primaryMetricVariation G V u f)
            (price * ‖N.stress.symm (symmetricSquareProduct X u f)‖ * (d:ℝ)^3 *
              a^(1/8+1/40:ℝ) * Real.exp (-rate*‖siteOffset d x z‖^2)) := by
  intro G str
  obtain ⟨r,hr,win,book⟩ := exists_uniform_graph_metric_price N c inside basis α nz phys imm K K
    Subset.rfl ck H ξ (fun i j => (sh i j).mono ki) sξ (fun p hp => sym p (ki hp))
    (fun p hp => pos p (ki hp)) χ cχ sχ oneχ
  let U := ball o r
  let K₀ := closedBall o (r/2)
  have small : K₀ ⊆ U := closedBall_subset_ball (half_lt_self hr)
  have compact : IsCompact K₀ := isCompact_closedBall _ _
  refine ⟨r,hr,win,?_⟩
  intro J stage par A ha b m
  obtain ⟨order,cutPrice⟩ := freshRadial_cut_pressure par
  obtain ⟨rate,ratePos,fee,feePos,paid⟩ :=
    book K₀ K₀ small small compact compact J m order A ha
  obtain ⟨threshold,thPos,take⟩ := freshRadial_paid_guard par hr
  refine ⟨threshold,thPos,rate,ratePos,fee * (1+(6:ℝ)^(order+1)),by positivity,?_⟩
  intro site B p hp z a rad ρ gain w d hz freq ready cut dim vs C R
  have ap : 0 < a := site.positive
  have atMost : a ≤ 1 := site.small
  obtain ⟨thin,clearance⟩ := take a ap atMost ready
  have fit : (d:ℝ)*(2/ρ) < r/2 := by rw [dim]; exact clearance
  have rp : 0 < rad := Real.rpow_pos_of_pos ap _
  have gap : 2*rad < ρ := (freshRadialCenter_fourth_scale par ap atMost (thin.trans (by norm_num))).1
  have guardInside : B.body ∩ closedBall z ((d:ℝ)*(2/ρ)) ⊆ N.domain := by
    intro y hy
    apply inside
    apply win
    rw [mem_ball]
    refine (dist_triangle y z o).trans_lt ?_
    have neighborDist : dist y z < r/2 := (mem_closedBall.mp hy.2).trans_lt fit
    linarith only [neighborDist,mem_closedBall.mp hz]
  obtain ⟨T,src,ctr,width,freq₀,body,box,_,re,im,_⟩ :=
    freshRadial_whitened_position B N.stress σ α nz G N.frame str N.domain N.openDomain phys
      imm N.frameSmooth contDiffOn_const (fun y hy v => N.normal y hy v)
      χ sχ oneχ supp rp gap cut (H p) (sym p (ki hp)) (pos p (ki hp)) vs guardInside
  rw [freq] at re im
  have realPart : T.nativeReal = R false := re
  have imagPart : T.nativeImag = R true := im
  refine ⟨T,src,ctr,width,freq₀.trans freq,body.trans inter_subset_left,box,
    realPart,imagPart,?_⟩
  intro x hx v fast W H' rows ops obs columns side u f V
  have normalized := cutPrice ap atMost thin
  have narrow : (d:ℝ) ≤ w := by
    rw [dim]
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge ap atMost
    linarith only [(fourthExitSlope_spec stage).1]
  have broad : (w:ℝ) ≤ 1 := by
    have bound : (w:ℝ)^2 ≤ 1 := (Real.sq_sqrt (Real.rpow_nonneg ap.le b)).trans_le
      (Real.rpow_le_one ap.le atMost (blockExponent_pos stage).le)
    nlinarith only [bound]
  have full := paid p hp z hz x hx v d w broad narrow fast (3*ρ) normalized.1 vs
    (fun live => ⟨fun τ ht => (convex_closedBall o (r/2)).add_smul_sub_mem hz hx ht,columns live⟩)
    side u f
  have eq : V = R side := by cases side <;> first | exact realPart | exact imagPart
  rw [eq]
  have scaled := ForcingJet.scale isOpen_ball (singleton_subset_iff.mpr (small hx)) gain full
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ap _) _)
    (Real.rpow_pos_of_pos ap _)
  rw [abs_of_pos gp] at scaled
  have bill : gain * ((d:ℝ)^3 * (((d:ℝ)/(w:ℝ))^m + (3*ρ)^(order+1))) ≤
      (1+(6:ℝ)^(order+1)) * (d:ℝ)^3 * a^(1/8+1/40:ℝ) := by
    rw [dim]
    exact normalized.2
  apply scaled.increase
  let cost := ‖N.stress.symm (symmetricSquareProduct X u f)‖
  let tail := Real.exp (-rate*‖siteOffset d x z‖^2)
  have test := mul_le_mul_of_nonneg_right bill
    (show 0 ≤ fee * cost * tail from mul_nonneg (mul_nonneg feePos.le (norm_nonneg _))
      (Real.exp_pos _).le)
  dsimp only [cost,tail] at test
  convert test using 1 <;> ring


/-- Hand the identical chart marks to the observer. The interface
`positions` is precisely the output of selected_primary_positions, also
at zero weight. A first variation pays the square root of each occurrence
mass, not that full mass. The same gains are used on every chart. -/
theorem freshRadial_installed_strain {Θ J : Type*} [Fintype J]
    (Z : Θ → FixedGaussianMaterial site) (jac α : ℝ)
    (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
    (chart : OpenPartialHomeomorph M X)
    (source : ∀ i, (Z (pick i)).chart = chart)
    (G : X → Y) {U : Set X} (op : IsOpen U) (inc : U ⊆ chart.target)
    (reg : ∀ z ∈ U, DifferentiableAt ℝ G z) {x : X} (hx : x ∈ U)
    (m : ℕ) (v : Pos) (gain : ℝ) (u w : X) (side : Bool) (fee : J → ℝ) :
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let a := fun i => Real.sqrt (weight i)*Real.sqrt (jac*(α^2*intensity (pick i)))
    let carrier := fun i => if side then (Z (pick i)).nativeImag else (Z (pick i)).nativeReal
    let position := fun i => if side then V.imagPosition i else V.realPosition i
    (∀ i, let T := Z (pick i)
      V.realPosition i = a i • T.onManifold T.nativeReal ∧
      V.imagPosition i = a i • T.onManifold T.nativeImag) →
    (∀ i, ForcingJet m v U {x} (gain • primaryMetricVariation G (carrier i) u w) (fee i)) →
    ForcingJet m v U {x}
      (gain • primaryMetricVariation G (fun y => ∑ i, position i (chart.symm y)) u w)
      (∑ i, |a i| * fee i) := by
  intro V a carrier position positions paid
  have sub : ({x} : Set X) ⊆ U := singleton_subset_iff.mpr hx
  have money := ForcingJet.sum op sub Finset.univ _ _
    (fun i _ => ForcingJet.scale op sub (a i) (paid i))
  apply ForcingJet.congr op sub money
  intro y hy
  have first (i) : DifferentiableAt ℝ (carrier i) y := by
    have hs : ContDiff ℝ ∞ (carrier i) := by
      cases side
      · exact (Z (pick i)).native_regular.1
      · exact (Z (pick i)).native_regular.2
    exact hs.differentiable (by simp) y
  have place (i : J) : ∀ᶠ t in 𝓝 y, a i • carrier i t = position i (chart.symm t) := by
    have hit : y ∈ (Z (pick i)).chart.target := by rw [source i]; exact inc hy
    have re := (Z (pick i)).real_spec.2.2 y hit
    have im := (Z (pick i)).imag_spec.2.2 y hit
    rw [source i] at re im
    filter_upwards [re,im] with t rt it
    cases side
    · change a i • (Z (pick i)).nativeReal t = V.realPosition i (chart.symm t)
      rw [(positions i).1]
      exact congrArg (fun b : Y => a i • b) rt.symm
    · change a i • (Z (pick i)).nativeImag t = V.imagPosition i (chart.symm t)
      rw [(positions i).2]
      exact congrArg (fun b : Y => a i • b) it.symm
  have same : (fun t => ∑ i, a i • carrier i t) =ᶠ[𝓝 y]
      (fun t => ∑ i, position i (chart.symm t)) := by
    filter_upwards [eventually_all.mpr place] with t ht
    exact Finset.sum_congr rfl (fun i _ => ht i)
  have diff : DifferentiableAt ℝ (fun t => ∑ i, a i • carrier i t) y :=
    DifferentiableAt.fun_sum (fun i _ => (first i).const_smul (a i))
  rw [Pi.smul_apply, ← metricVariation_eq_of_position_germ G _ _ u w y same (reg y hy) diff,
    metricVariation_weighted_sum G a carrier u w y (reg y hy) first]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms freshRadial_installed_strain

#print axioms freshRadial_native_stress
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
