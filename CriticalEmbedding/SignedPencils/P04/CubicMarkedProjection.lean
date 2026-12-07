import CriticalEmbedding.SignedPencils.P04.PhysicalCubicFailureCharts
import CriticalEmbedding.Coefficients.QuadraticIncidence

/-! # Project the simultaneous physical cubic failures off the marking variables

The witness for a failed group is one point of its finite family of
deficient charts. At simultaneous failure the product of these witnesses
adds their dimensions. The equations are the differences between the
actual readout and these chart values. Submersivity of the readout gives
the full rank of these equations at every relevant mark.
-/
noncomputable section
open Set Module MeasureTheory Filter Topology GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch06
open scoped ContDiff Matrix.Norms.Elementwise BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {G : Type*} [Fintype G]

abbrev CubicFailureProductSource (i : G → CubicFailureIndex) := (g : G) → Fin (cubicFailureDim (i g)) → ℝ

def cubicFailureProduct (i : G → CubicFailureIndex) (w : CubicFailureProductSource i) : G → CubicStructuredTarget :=
  fun g => cubicFailureChart (i g) (w g)

theorem cubicFailureProduct_smooth (i : G → CubicFailureIndex) : ContDiff ℝ ∞ (cubicFailureProduct i) :=
  contDiff_pi.mpr (fun g => (cubicFailureChart_smooth (i g)).comp
    (contDiff_apply ℝ (fun h : G => Fin (cubicFailureDim (i h)) → ℝ) g))

theorem cubicFailureProduct_dimension (i : G → CubicFailureIndex) :
    finrank ℝ (CubicFailureProductSource i) + Fintype.card G * 3916 ≤ finrank ℝ (G → CubicStructuredTarget) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (g : G) _ => cubicFailureChart_dimension (i g))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simpa only [CubicFailureProductSource,Module.finrank_pi_fintype,Module.finrank_fin_fun,
    Fintype.card_fin,Module.finrank_self,mul_one,Nat.cast_id,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using h

variable {p : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
local notation "Param" => Fin p → ℝ

/-- A fixed tuple of actual rank charts. The full jet may be submersive
only on the relevant portion of the open parameter and marking patch. -/
private theorem cubic_charted_failure_projection_null (i : G → CubicFailureIndex)
    (O R : Set (Param × X)) (hO : IsOpen O) (hRO : R ⊆ O) (read : Param × X → G → CubicStructuredTarget)
    (hs : ContDiffOn ℝ ∞ read O) (hr : ∀ z ∈ R, Function.Surjective (fderiv ℝ read z))
    (hd : finrank ℝ X < Fintype.card G * 3916) :
    volume (Prod.fst '' {z ∈ R | ∃ w, read z = cubicFailureProduct i w}) = 0 := by
  let W := CubicFailureProductSource i
  let eqn := fun y : (Param × X) × W => read y.1 - cubicFailureProduct i y.2
  let pr := fun y : (Param × X) × W => y.1.1
  let Q := {y : (Param × X) × W | y.1 ∈ R ∧ eqn y = 0}
  have heq : ContDiffOn ℝ ∞ eqn (O ×ˢ univ) :=
    (hs.comp contDiff_fst.contDiffOn (fun _ hy => hy.1)).sub
      (((cubicFailureProduct_smooth i).comp contDiff_snd).contDiffOn)
  have hp : ContDiff ℝ ∞ pr := contDiff_fst.fst
  have hnull : volume (pr '' Q) = 0 := by
    apply avoidance_image_null_of_locally_null volume Q pr
    intro y hy
    have hyO : y ∈ O ×ˢ (univ : Set W) := ⟨hRO hy.1,mem_univ _⟩
    have hread := (hs.contDiffAt (hO.mem_nhds hyO.1)).differentiableAt (by simp)
    have hchart := (cubicFailureProduct_smooth i).differentiable (by simp) y.2
    have hD := (hread.hasFDerivAt.comp y hasFDerivAt_fst).sub
      (hchart.hasFDerivAt.comp y hasFDerivAt_snd)
    have hon : Function.Surjective (fderiv ℝ eqn y) := by
      rw [show fderiv ℝ eqn y = _ from hD.fderiv]
      intro a
      obtain ⟨v,hv⟩ := hr y.1 hy.1 a
      refine ⟨(v,0),?_⟩
      change fderiv ℝ read y.1 v - fderiv ℝ (cubicFailureProduct i) y.2 0 = a
      rw [map_zero,sub_zero,hv]
    have hsize : finrank ℝ ((Param × X) × W) < p + finrank ℝ (fderiv ℝ eqn y).range := by
      rw [LinearMap.range_eq_top.mpr hon,finrank_top,Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun]
      have hw := cubicFailureProduct_dimension i
      change finrank ℝ W + Fintype.card G * 3916 ≤ _ at hw
      omega
    obtain ⟨N,hN,hyN,_,hl⟩ := avoidance_euclidean_local_projection_null (hO.prod isOpen_univ)
      heq hp.contDiffOn hyO hy.2 hsize
    refine ⟨N,hN,hyN,measure_mono_null ?_ hl⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,⟨hv.2,hv.1.2⟩,rfl⟩
  apply measure_mono_null _ hnull
  rintro _ ⟨z,⟨hz,w,hw⟩,rfl⟩
  exact ⟨(z,w),⟨hz,sub_eq_zero.mpr hw⟩,rfl⟩

/-- For one smooth patch in the original parameter space, the set of
parameters admitting any continuously varying mark with failure at all
its groups is null. The geometric rank and independence are tested on
the physical matrices of that very marked family. -/
theorem physical_all_groups_failure_projection_null {ι : Type*} [Fintype ι]
    (O R : Set (Param × X)) (hO : IsOpen O) (hRO : R ⊆ O)
    (pos cov : Param × X → G → Matrix ι (Fin 96) ℂ)
    (hs : ContDiffOn ℝ ∞ (fun z g => physicalCubicTarget (pos z g) (cov z g)) O)
    (hsub : ∀ z ∈ R, Function.Surjective (fderiv ℝ (fun z g => physicalCubicTarget (pos z g) (cov z g)) z))
    (hd : finrank ℝ X < Fintype.card G * 3916) :
    volume (Prod.fst '' {z ∈ R | ∀ g : G,
      ¬ (9 ≤ ((phaseRowGram (pos z g) (cov z g)).map Complex.re).rank ∧
        ∃ a : Fin 96 → ℝ, LinearIndependent ℝ (fun k => physicalReadingForms (pos z g) (cov z g) k a))}) = 0 := by
  classical
  let read := fun (z : Param × X) (g : G) => physicalCubicTarget (pos z g) (cov z g)
  let B := fun i : G → CubicFailureIndex => Prod.fst '' {z ∈ R | ∃ w, read z = cubicFailureProduct i w}
  have hb : ∀ i, volume (B i) = 0 := fun i =>
    cubic_charted_failure_projection_null i O R hO hRO read hs hsub hd
  apply measure_mono_null _ (measure_iUnion_null hb)
  rintro _ ⟨z,⟨hz,hbad⟩,rfl⟩
  choose i hi using fun g => physical_cubic_failure_chart_covers (pos z g) (cov z g) (hbad g)
  choose w hw using hi
  exact mem_iUnion.mpr ⟨i,z,⟨hz,w,funext (fun g => (hw g).symm)⟩,rfl⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.cubicFailureProduct_dimension
#print axioms CriticalEmbedding.SignedPencils.P04.physical_all_groups_failure_projection_null
