import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum
import CriticalEmbedding.Feedback.FreshRadialPhysical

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

/-- The genuine *covector-cut then reconstructed* field is smooth globally,
and an outer aperture does not change it. In particular no commutation
of differentiation with a variable cutoff is asserted. -/
theorem freshRadial_cut_regular (B : FixedGaussianMaterial site)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ)
    (G : X → Y) (frame : X → Qn →L[ℝ] Y) (str : X → Qn →L[ℝ] Qn)
    (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    {ρ : ℝ} (rp : 0 < ρ) (H : Matrix (Fin n) (Fin n) ℂ)
    (hs : H.transpose = H) (pos : (phaseImaginaryWeight H).PosDef)
    (vs : List Col) (im : Bool) (O : Set X) (op : IsOpen O) :
    let d := (B.width:ℝ)
    let cut := fun x => χ (ρ • GaussianPrimary.offset B.center d x)
    let C := physicalCutChannel χ H hs pos B.frequency B.center d (3*ρ) vs im
    let U := reconstructedPosition j σ G C frame str
    (tsupport cut ⊆ O) → ContDiffOn ℝ ∞ U O → ContDiff ℝ ∞ U ∧ cut • U = U := by
  intro d cut C U fit regular
  let gate := fun y : X => (3*ρ) • primaryOffset B.center d y
  let exterior := gate ⁻¹' (tsupport χ)ᶜ
  have opU : IsOpen exterior := (isClosed_tsupport χ).isOpen_compl.preimage
    (((continuous_id.sub continuous_const).const_smul d⁻¹).const_smul (3*ρ))
  have zc : EqOn C (fun _ => 0) exterior := by
    intro y hy
    change χ (gate y) • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have zu : EqOn U (fun _ => 0) exterior := by
    intro y hy
    exact (reconstructedPosition_congr_germ j σ G frame str
      (zc.eventuallyEq_of_mem (opU.mem_nhds hy))).trans (reconstructedPosition_zero j σ G frame str y)
  have interior (y) (hy : y ∉ exterior) : cut y = 1 := by
    have h : gate y ∈ tsupport χ := by
      by_contra hf
      exact hy hf
    have mag : ‖(3*ρ) • GaussianPrimary.offset B.center d y‖ ≤ 2 := by
      change ‖gate y‖ ≤ 2
      simpa only [Metric.mem_closedBall,dist_zero_right] using supp h
    apply unit
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < 3*ρ by positivity)] at mag
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    linarith only [mag]
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ exterior
    · exact contDiffAt_const.congr_of_eventuallyEq (zu.eventuallyEq_of_mem (opU.mem_nhds hx))
    · have live : x ∈ tsupport cut := subset_tsupport _ (show cut x ≠ 0 from
        fun e => one_ne_zero ((interior x hx).symm.trans e))
      exact regular.contDiffAt (op.mem_nhds (fit live))
  · funext x
    change cut x • U x = U x
    by_cases hx : x ∈ exterior
    · rw [show U x = 0 from zu hx,smul_zero]
    · rw [interior x hx,one_smul]

/-- Both native positions are the actual reconstructed cut channels. The
support remains entirely inside the original paid mark and the smaller
physical ball. No variable multiplier is commuted through reconstruction. -/
theorem freshRadial_whitened_position (B : FixedGaussianMaterial site)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nonzero : σ ≠ 0)
    (G : X → Y) (frame : X → Qn →L[ℝ] Y) (str : X → Qn →L[ℝ] Qn)
    (O : Set X) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame str O)
    (imm : ∀ y ∈ O, Function.Injective (fderiv ℝ G y))
    (hf : ContDiffOn ℝ ∞ frame O) (hrt : ContDiffOn ℝ ∞ str O)
    (normal : ∀ y ∈ O, ∀ a : Qn, frame y (str y a) ∈ (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (supp : tsupport χ ⊆ Metric.closedBall (0:X) 2)
    {rad ρ : ℝ} (rp : 0 < rad) (gap : 2*rad < ρ)
    (cut : B.cutoff = fun y => χ (rad • y)) (H : Matrix (Fin n) (Fin n) ℂ)
    (hs : H.transpose = H) (pos : (phaseImaginaryWeight H).PosDef)
    (vs : List Col) :
    let d := (B.width:ℝ)
    let narrow := fun x => χ (ρ • GaussianPrimary.offset B.center d x)
    let C := physicalCutChannel χ H hs pos B.frequency B.center d (3*ρ) vs
    let U := fun im => reconstructedPosition j σ G (C im) frame str
    (B.body ∩ Metric.closedBall B.center (d*(2/ρ)) ⊆ O) →
    ∃ Z : FixedGaussianMaterial site,
      Z.source = B.source ∧ Z.center = B.center ∧ Z.width = B.width ∧
      Z.frequency = B.frequency ∧ Z.body ⊆ B.body ∩ tsupport narrow ∧
      Z.body ⊆ Metric.closedBall B.center (d*(2/ρ)) ∧
      (∀ y ∈ Z.body, ∀ i, |(y-B.center) i| ≤ d*(3/rad)) ∧
      Z.nativeReal = U false ∧ Z.nativeImag = U true ∧
      ∀ y : X, let z := B.center + d • y
        let t := B.frequency y / d
        let a := (d^2)⁻¹
        GaussianPrimary.envelope y • Z.realShape y =
          a • (Real.cos t • U false z + Real.sin t • U true z) ∧
        GaussianPrimary.envelope y • Z.imagShape y =
          a • (Real.cos t • U true z - Real.sin t • U false z) := by
  intro d narrow C U fit
  have hp : 0 < ρ := (mul_pos (by norm_num) rp).trans gap
  have guardInside : tsupport narrow ⊆ O :=
    (freshRadial_aperture_support B χ unit supp rp gap cut).1.trans fit
  have whole (im : Bool) : ContDiff ℝ ∞ (U im) ∧ narrow • U im = U im := by
    have reg := (original_primary_metric_projection j σ α nonzero G (C im) frame str op phys imm
      (physicalCutChannel_smooth χ smooth H hs pos B.frequency B.center d (3*ρ) vs im).contDiffOn
      hf hrt normal).1
    exact freshRadial_cut_regular B j σ G frame str χ unit supp hp H hs pos vs im O op guardInside reg
  obtain ⟨Z,src,ctr,width,freq,body,small,box,re,im,read⟩ :=
    freshRadial_comparison B (U false) (U true) (whole false).1 (whole true).1 χ smooth unit supp rp gap cut
  refine ⟨Z,src,ctr,width,freq,body,small,box,re.trans (whole false).2,im.trans (whole true).2,?_⟩
  intro y z t a
  have hold (i : Bool) : narrow z • U i z = U i z := congrFun (whole i).2 z
  constructor
  · refine (read y).1.trans ?_
    change (a*narrow z) • (Real.cos t • U false z + Real.sin t • U true z) = _
    rw [mul_smul,smul_add,smul_comm (narrow z) (Real.cos t),smul_comm (narrow z) (Real.sin t),
      hold false,hold true]
  · refine (read y).2.trans ?_
    change (a*narrow z) • (Real.cos t • U true z - Real.sin t • U false z) = _
    rw [mul_smul,smul_sub,smul_comm (narrow z) (Real.cos t),smul_comm (narrow z) (Real.sin t),
      hold false,hold true]


/-- Buy the auxiliary annular order *before* choosing a mesh or a centre.
The extra aperture is paid by the installed fourth exponent, including
the entire inverse gain, not by a pointwise smallness assertion. -/
theorem freshRadial_cut_pressure {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    ∃ L₀ : ℕ, ∀ {a : ℝ}, 0 < a → a ≤ 1 → a^par.β ≤ 1/36 →
    let e := blockExponent stage
    let m := nativeGridFeedbackDepth n stage - 520 + 1
    let gain := (a^e)^(-3:ℝ) * a^(-(e/32))
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e + 2*fourthExitSlope stage))
    let ρ := 2 * Real.sqrt (a^par.β)
    3*ρ ∈ Icc (0:ℝ) 1 ∧
    gain * (d^3*((d/w)^m + (3*ρ)^(L₀+1))) ≤
      (1 + (6:ℝ)^(L₀+1)) * d^3 * a^(1/8+1/40:ℝ) := by
  let M₀ := nativeGridFeedbackDepth n stage - 520 + 1
  have positive : 0 < par.β / 2 := by linarith only [par.beta_pos]
  obtain ⟨L₀,hL⟩ := exists_nat_gt (((M₀:ℝ) * fourthExitSlope stage) / (par.β / 2))
  refine ⟨L₀,?_⟩
  intro a ap small thin e m gain w d ρ
  have root : 0 < Real.sqrt (a^par.β) := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have rp : 0 < ρ := mul_pos (by norm_num) root
  have upper : 3*ρ ≤ 1 := by
    have eq := Real.sq_sqrt (Real.rpow_nonneg ap.le par.β)
    dsimp only [ρ]
    nlinarith only [eq,thin,sq_nonneg (Real.sqrt (a^par.β)-1/6)]
  refine ⟨⟨by positivity,upper⟩,?_⟩
  have ratio : d/w = a^(fourthExitSlope stage) := by
    dsimp only [d,w]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ap.le,
      ← Real.rpow_mul ap.le,← Real.rpow_sub ap]
    congr 1
    ring
  have budget : (3*ρ)^(L₀+1) ≤ (6:ℝ)^(L₀+1) * (d/w)^m := by
    rw [show 3*ρ = 6*Real.sqrt (a^par.β) by dsimp only [ρ]; ring, mul_pow,ratio]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ap.le,
      ← Real.rpow_natCast (a^(par.β * (1/2) : ℝ)),← Real.rpow_mul ap.le,
      ← Real.rpow_natCast (a^fourthExitSlope stage),← Real.rpow_mul ap.le]
    apply Real.rpow_le_rpow_of_exponent_ge ap small
    have choice : (m:ℝ) * fourthExitSlope stage < L₀ * (par.β/2) :=
      (div_lt_iff₀ positive).mp hL
    push_cast
    linarith only [choice,positive]
  have lift : gain * (d/w)^m ≤ a^(1/8+1/40:ℝ) :=
    fourthExitSlope_zero_price n stage ap small
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ap _) _)
    (Real.rpow_pos_of_pos ap _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  calc
    _ ≤ gain * (d^3 * ((d/w)^m + (6:ℝ)^(L₀+1) * (d/w)^m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl budget) (by positivity)) gp.le
    _ = (1 + (6:ℝ)^(L₀+1)) * d^3 * (gain * (d/w)^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lift (by positivity)

#print axioms freshRadial_cut_pressure
#print axioms freshRadial_cut_regular
#print axioms freshRadial_whitened_position
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
