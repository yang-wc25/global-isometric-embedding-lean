import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import Mathlib.Geometry.Manifold.Instances.Icc

/-! The full set of feasible incoming speeds is compact inside the
physical pulse interval. A chart of the interval is smooth on this
open slab and agrees there with the actual marked time. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Function Set Manifold Installation Installation.FiniteInstallationFamily
open Installation.PulseWindowAcceleration
open scoped Classical ContDiff Topology InnerProductSpace

/-- All admissible weights and a single closed period of the angle. -/
def feasiblePulseRange (k : ℕ) : Set ℝ :=
  (fun p : (Fin k → ℝ) × ℝ => Real.sqrt (pulseWeightSquare p)) ''
    (Metric.closedBall 0 1 ×ˢ Icc 0 (2*Real.pi))

theorem feasiblePulseRange_compact (k : ℕ) : IsCompact (feasiblePulseRange k) :=
  ((isCompact_closedBall (0 : Fin k → ℝ) 1).prod isCompact_Icc).image
    (Real.continuous_sqrt.comp (pulseWeightSquare_smooth k).continuous)

private theorem feasible_weight_speed {k : ℕ} (w : Fin k → ℝ) (bound : ∀ i,|w i|≤1) (t : ℝ) :
    materialPulseLower k < Real.sqrt (pulseWeightSquare (w,t)) ∧
      Real.sqrt (pulseWeightSquare (w,t)) < materialPulseUpper k := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let p := b 0
  let v (_ : Fin k) := b 1
  have gram := orthonormal_iff_ite.mp b.orthonormal
  have hp : inner ℝ p p=1 := by simpa [p] using gram (0:Fin 2) 0
  have hv (i : Fin k) (_ : w i≠0) : inner ℝ p (v i)=0 ∧ inner ℝ (v i) (v i)=1 := by
    constructor
    · simpa [p,v] using gram (0:Fin 2) 1
    · simpa [v] using gram (1:Fin 2) 1
  have price := (exists_waveform_prices k).choose_spec.2.2.2 2 p w v hp bound hv t
  rw [←square_for_profile p w v t hp hv,Real.sqrt_sq (norm_nonneg _)]
  exact ⟨price.1,price.2.1⟩

theorem feasiblePulseRange_inside (k : ℕ) :
    feasiblePulseRange k ⊆ Ioo (materialPulseLower k) (materialPulseUpper k) := by
  rintro t ⟨⟨w,a⟩,hw,rfl⟩
  have hb : ‖w‖≤1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hw.1
  exact feasible_weight_speed w (fun j => by
    simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).mp hb j) a

theorem weightSpeed_mem_feasible {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i,|w i|≤1) (t : ℝ) :
    Real.sqrt (pulseWeightSquare (w,t))∈feasiblePulseRange k := by
  have hb : ‖w‖≤1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by
    simpa only [Real.norm_eq_abs] using hw j)
  let a := ((t-Real.pi : ℝ) : Real.Angle).toReal
  have same : ((t-Real.pi : ℝ) : Real.Angle) = (a : Real.Angle) :=
    (Real.Angle.coe_toReal _).symm
  obtain ⟨j,hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp same
  have repr : t=a+Real.pi+(j:ℝ)*(2*Real.pi) := by
    rw [mul_comm (j:ℝ) (2*Real.pi)]
    linarith only [hj]
  have lo : -Real.pi<a := Real.Angle.neg_pi_lt_toReal _
  have hi : a≤Real.pi := Real.Angle.toReal_le_pi _
  refine ⟨(w,a+Real.pi),⟨?_,by linarith only [lo],by linarith only [hi]⟩,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  · apply congrArg Real.sqrt
    exact ((congrArg (fun s : ℝ => pulseWeightSquare (w,s)) repr).trans
      ((pulseWeightSquare_periodic w).int_mul j (a+Real.pi))).symm

theorem acceleration_mem_feasible {k : ℕ} {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (p : Y) (w : Fin k → ℝ) (v : Fin k → Y) (t : ℝ) (hp : inner ℝ p p=1)
    (hw : ∀ i, |w i|≤1) (hv : ∀ i,w i≠0 → inner ℝ p (v i)=0 ∧ inner ℝ (v i) (v i)=1) :
    ‖acceleration p w v t‖∈feasiblePulseRange k := by
  have h := weightSpeed_mem_feasible w hw t
  rwa [←square_for_profile p w v t hp hv,Real.sqrt_sq (norm_nonneg _)] at h

theorem incomingPulseMark_mem_feasible {n N m k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
    (st : State M N) (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st)
    (rp : Scale) (bound : ∀ i x,|data.weight i x|≤1) (x : M) :
    (incomingPulseMark data cols F st valid carry rp x).val ∈ feasiblePulseRange k := by
  let t := (rp:ℝ)⁻¹*data.pulsePhase x
  have h := weightSpeed_mem_feasible (fun i => data.weight i x) (fun i => bound i x) t
  rw [← incomingPulse_square data cols F st valid carry x t, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

end CriticalEmbedding.Coefficients.NativeStress

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold Installation.FiniteInstallationFamily NativeStress
open scoped ContDiff Topology

/-- The affine slab parameter, before any Fourier or normal election. -/
private abbrev slabParameter {u v : ℝ} (width : u<v) (p : Icc u v) : Icc (0:ℝ) 1 :=
  ⟨(p.val-u)/(v-u),div_nonneg (sub_nonneg.mpr p.property.1) (sub_nonneg.mpr width.le),
    (div_le_one (sub_pos.mpr width)).mpr (sub_le_sub_right p.property.2 _)⟩

/-- A representative on the real line for use in derivative estimates.
The field only needs smoothness on the open slab containing every
physical mark. -/
def pulseChartCoordinate (k : ℕ) (t : ℝ) : Icc (0:ℝ) 1 :=
  Set.projIcc 0 1 zero_le_one
    ((t-materialPulseLower k)/(materialPulseUpper k-materialPulseLower k))

theorem pulseChartCoordinate_read {k : ℕ} (p : Icc (materialPulseLower k) (materialPulseUpper k)) :
    pulseChartCoordinate k p.val=slabParameter (materialPulseInterval k).2.1 p := by
  let τ := slabParameter (materialPulseInterval k).2.1 p
  change Set.projIcc 0 1 zero_le_one τ.val=τ
  exact Set.projIcc_val zero_le_one τ

theorem pulseChartCoordinate_smooth (k : ℕ) :
    ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ (pulseChartCoordinate k)
      (Ioo (materialPulseLower k) (materialPulseUpper k)) := by
  let f (t : ℝ) := (t-materialPulseLower k)/(materialPulseUpper k-materialPulseLower k)
  have h : ContDiff ℝ ∞ f := by dsimp [f,div_eq_mul_inv]; fun_prop
  have maps : MapsTo f (Ioo (materialPulseLower k) (materialPulseUpper k)) (Icc (0:ℝ) 1) := by
    intro t ht
    exact (slabParameter (materialPulseInterval k).2.1 ⟨t,ht.1.le,ht.2.le⟩).property
  have hp : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ (Set.projIcc 0 1 zero_le_one) (Icc (0:ℝ) 1) :=
    contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := ∞)
  exact hp.comp h.contMDiff.contMDiffOn maps

#print axioms incomingPulseMark_mem_feasible
#print axioms pulseChartCoordinate_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
