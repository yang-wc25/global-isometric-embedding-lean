import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed

/-! A uniform first-derivative price for the actual incoming pulse.
Both pulse and terminal radii are free after the material weights,
their phase, and the chart buffer have been fixed. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Set Function Manifold Installation Installation.FiniteInstallationFamily
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

private def waveformSpeed {k : ℕ} (z : (Fin k → ℝ)×ℝ) : ℝ :=
  Real.sqrt (pulseWeightSquare z)

private theorem speed_smooth_at {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i,|w i|≤1) (t : ℝ) :
    ContDiffAt ℝ ∞ waveformSpeed (w,t) := by
  have pos : 0 < Real.sqrt (pulseWeightSquare (w,t)) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let p := b 0
    let v (_ : Fin k) := b 1
    have gram := orthonormal_iff_ite.mp b.orthonormal
    have hp : inner ℝ p p = 1 := by simpa [p] using gram (0 : Fin 2) 0
    have hv (i : Fin k) (_ : w i ≠ 0) :
        inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1 := by
      exact ⟨by simpa [p,v] using gram (0 : Fin 2) 1,
        by simpa [v] using gram (1 : Fin 2) 1⟩
    have price := (exists_waveform_prices k).choose_spec.2.2.2 2 p w v hp hw hv t
    rw [← square_for_profile p w v t hp hv, Real.sqrt_sq (norm_nonneg _)]
    exact (materialPulseInterval k).1.trans price.1
  have nz : pulseWeightSquare (w,t)≠0 := by
    intro hz
    rw [hz,Real.sqrt_zero] at pos
    exact pos.false
  exact (Real.contDiffAt_sqrt nz).comp (w,t) (pulseWeightSquare_smooth k).contDiffAt

private theorem speed_derivative_periodic {k : ℕ} (w : Fin k → ℝ) :
    Periodic (fun t => fderiv ℝ waveformSpeed (w,t)) (2*Real.pi) := by
  let shift : (Fin k → ℝ)×ℝ := (0,2*Real.pi)
  have same : (fun z => waveformSpeed (z+shift))=waveformSpeed (k := k) := by
    funext z
    rcases z with ⟨v,t⟩
    change Real.sqrt (pulseWeightSquare (v+0,t+2*Real.pi))=Real.sqrt (pulseWeightSquare (v,t))
    rw [add_zero]
    exact congrArg Real.sqrt (pulseWeightSquare_periodic v t)
  intro t
  have move := fderiv_comp_add_right (𝕜 := ℝ) (f := waveformSpeed (k := k)) (x := (w,t)) shift
  rw [same] at move
  change fderiv ℝ waveformSpeed (w,t) = fderiv ℝ waveformSpeed (w+0,t+2*Real.pi) at move
  simpa only [add_zero] using move.symm

/-- One price bounds the full derivative with respect to every weight
and the free pulse angle, all along the real covering line. -/
theorem waveformSpeed_uniform_derivative (k : ℕ) :
    ∃ L : ℝ,0<L ∧ ∀ (w : Fin k → ℝ), (∀ i,|w i|≤1) → ∀ t : ℝ,
      ‖fderiv ℝ (fun z : (Fin k → ℝ)×ℝ => Real.sqrt (pulseWeightSquare z)) (w,t)‖≤L := by
  let box := Metric.closedBall (0:Fin k → ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
  have compact : IsCompact box := (isCompact_closedBall _ _).prod isCompact_Icc
  have cont : ContinuousOn (fun z : (Fin k → ℝ)×ℝ => ‖fderiv ℝ waveformSpeed z‖) box := by
    intro z hz
    have hw : ‖z.1‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1
    have feasible (i : Fin k) : |z.1 i|≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hw i
    exact ((speed_smooth_at z.1 feasible z.2).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨L,hL⟩ := compact.bddAbove_image cont
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro w hw t
  let a := (t:Real.Angle).toReal
  have same : (t:Real.Angle)=(a:Real.Angle) := (Real.Angle.coe_toReal _).symm
  obtain ⟨j,hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp same
  have repr : t=a+(j:ℝ)*(2*Real.pi) := by rw [mul_comm (j:ℝ) (2*Real.pi)]; linarith only [hj]
  have equal := (speed_derivative_periodic w).int_mul j a
  have bounded : (w,a)∈box := by
    refine ⟨?_,(Real.Angle.neg_pi_lt_toReal (t : Real.Angle)).le,
      Real.Angle.toReal_le_pi (t : Real.Angle)⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hw
  change ‖fderiv ℝ waveformSpeed (w,t)‖≤_
  have shifted : fderiv ℝ waveformSpeed (w,t) = fderiv ℝ waveformSpeed (w,a) :=
    (congrArg (fun q : ℝ => fderiv ℝ waveformSpeed (w,q)) repr).trans equal
  rw [shifted]
  exact (hL ⟨(w,a),bounded,rfl⟩).trans (le_max_right _ _)

section Material

variable {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

/-- The same bound applies to every incoming graph and every carrying
state. The physical pulse contributes a factor of the terminal radius
over the earlier pulse radius. -/
theorem incomingPulseMark_ratio_price (data : Recipe M m k)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (c : M) (K : Set M) (hK : IsCompact K) (hc : K⊆(extChartAt IM c).source) :
    ∃ B : ℝ,0<B ∧ ∀ N (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
      (st : State M N) (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st)
      (rp : Scale) (s : ℝ),0≤s → ∀ x∈K, ∀ v : Model,
      let chart := extChartAt IM c
      let p := fun y : Model => (incomingPulseMark data cols F st valid carry rp (chart.symm y)).val
      s*‖fderiv ℝ p (chart x) v‖ ≤ B*(s+s/(rp:ℝ))*‖v‖ := by
  let chart := extChartAt IM c
  let W (u : Model) (i : Fin k) := data.weight i (chart.symm u)
  let ψ (u : Model) := data.pulsePhase (chart.symm u)
  have wc : ContMDiff IM 𝓘(ℝ,Fin k → ℝ) ∞ (fun x i => data.weight i x) :=
    contMDiff_pi_module_iff.mpr hw
  have wsm : ContDiffOn ℝ ∞ W chart.target :=
    (wc.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have psm : ContDiffOn ℝ ∞ ψ chart.target :=
    (hp.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have openC := isOpen_extChartAt_target (I := IM) c
  have dw : ContDiffOn ℝ ∞ (fderiv ℝ W) chart.target := wsm.fderiv_of_isOpen openC (by simp)
  have dp : ContDiffOn ℝ ∞ (fderiv ℝ ψ) chart.target := psm.fderiv_of_isOpen openC (by simp)
  have compact := hK.image_of_continuousOn ((continuousOn_extChartAt (I := IM) c).mono hc)
  have inside : chart '' K ⊆ chart.target := by rintro _ ⟨x,hx,rfl⟩; exact chart.map_source (hc hx)
  obtain ⟨A,hA⟩ := compact.bddAbove_image (dw.continuousOn.norm.mono inside)
  obtain ⟨C,hC⟩ := compact.bddAbove_image (dp.continuousOn.norm.mono inside)
  obtain ⟨L,lpos,hL⟩ := waveformSpeed_uniform_derivative k
  let J := max 1 (max A C)
  have jpos : 0<J := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L*J,mul_pos lpos jpos,?_⟩
  intro N cols F st valid carry rp s spos x hx v e p
  let u := chart x
  let d := (rp:ℝ)⁻¹
  let t := d*ψ u
  let z (y : Model) := (W y,d*ψ y)
  have dpulse : p=waveformSpeed ∘ z := by
    funext y
    let x := chart.symm y
    let angle := (rp : ℝ)⁻¹ * data.pulsePhase x
    change ‖pulseK data cols st (x,angle)‖ =
      Real.sqrt (pulseWeightSquare (fun i => data.weight i x,angle))
    rw [← incomingPulse_square data cols F st valid carry x angle, Real.sqrt_sq (norm_nonneg _)]
  have feasible (i : Fin k) : |W u i|≤1 := valid.weight_abs i _
  have hu : u∈chart.target := chart.map_source (hc hx)
  have wd := ((wsm.contDiffAt (openC.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have pd := ((psm.contDiffAt (openC.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have chain := (((speed_smooth_at (W u) feasible t).differentiableAt (by simp)).hasFDerivAt.comp u
    (wd.prodMk (pd.const_smul d))).fderiv
  have wBound : ‖fderiv ℝ W u‖≤J := ((hA ⟨u,⟨x,hx,rfl⟩,rfl⟩).trans (le_max_left A C)).trans (le_max_right _ _)
  have pBound : ‖fderiv ℝ ψ u‖≤J := ((hC ⟨u,⟨x,hx,rfl⟩,rfl⟩).trans (le_max_right A C)).trans (le_max_right _ _)
  have dpos : 0≤d := inv_nonneg.mpr rp.property.le
  have wv := ((fderiv ℝ W u).le_opNorm v).trans (mul_le_mul_of_nonneg_right wBound (norm_nonneg v))
  have pv := ((fderiv ℝ ψ u).le_opNorm v).trans (mul_le_mul_of_nonneg_right pBound (norm_nonneg v))
  have pvd : ‖d • (fderiv ℝ ψ u v)‖≤d*(J*‖v‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg dpos]
    exact mul_le_mul_of_nonneg_left pv dpos
  have pairBound : ‖(fderiv ℝ W u v,d • fderiv ℝ ψ u v)‖≤J*‖v‖+d*(J*‖v‖) := by
    rw [Prod.norm_def,max_le_iff]
    have base : 0≤J*‖v‖ := mul_nonneg jpos.le (norm_nonneg v)
    exact ⟨wv.trans (le_add_of_nonneg_right (mul_nonneg dpos base)),pvd.trans (le_add_of_nonneg_left base)⟩
  let reader := fderiv ℝ waveformSpeed (W u,t)
  have applied : fderiv ℝ (waveformSpeed ∘ z) u v =
      reader (fderiv ℝ W u v,d • fderiv ℝ ψ u v) :=
    congrArg (fun A : Model →L[ℝ] ℝ => A v) chain
  rw [dpulse]
  change s * ‖fderiv ℝ (waveformSpeed ∘ z) u v‖ ≤ _
  rw [applied]
  calc
    _ ≤ s*(L*(J*‖v‖+d*(J*‖v‖))) := by
      apply mul_le_mul_of_nonneg_left _ spos
      exact (reader.le_opNorm _).trans (mul_le_mul (hL (W u) feasible t) pairBound
        (norm_nonneg _) lpos.le)
    _ = _ := by dsimp only [d]; rw [div_eq_mul_inv]; ring

end Material

end CriticalEmbedding.Coefficients.NativeStress
