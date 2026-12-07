import GlobalEmbedding.Offline.TaylorAlongLine
import Mathlib.Topology.MetricSpace.HausdorffDimension

open scoped ContDiff

namespace CriticalEmbedding.NewBatch10

theorem volume_image_eq_zero_of_iteratedFDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m k : ℕ} {s : Set E} {f : E → (Fin m → ℝ)}
    (hf : ∀ x ∈ s, ContDiffAt ℝ (k + 1) f x)
    (hflat : ∀ x ∈ s, ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0)
    (hdim : Module.finrank ℝ E < (k + 1) * m) :
    MeasureTheory.volume (f '' s) = 0
    := by
  classical
  have hlocal (a : E) (ha : a ∈ s) :
      ∃ C : NNReal, ∃ t ∈ nhdsWithin a s, HolderOnWith C ((k + 1 : ℕ) : NNReal) f t := by
    let B := ‖iteratedFDeriv ℝ (k + 1) f a‖ + 1
    have hreg : ContDiffAt ℝ (k + 1 : ℕ) f a := by
      exact_mod_cast hf a ha
    have hcont : ContinuousAt (iteratedFDeriv ℝ (k + 1) f) a :=
      hreg.continuousAt_iteratedFDeriv le_rfl
    have hbound : {y | ‖iteratedFDeriv ℝ (k + 1) f y‖ < B} ∈ nhds a :=
      hcont.norm.tendsto.eventually_lt_const (lt_add_one _)
    have hnear : {y | ContDiffAt ℝ (k + 1 : ℕ) f y ∧
        ‖iteratedFDeriv ℝ (k + 1) f y‖ < B} ∈ nhds a :=
      (hreg.eventually (by simp)).and hbound
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    let C : NNReal := ⟨B / (k.factorial : ℝ), by dsimp [B]; positivity⟩
    refine ⟨C, s ∩ Metric.ball a ε, inter_mem_nhdsWithin s (Metric.ball_mem_nhds a hε), ?_⟩
    intro z hz y hy
    have hsegment (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        y + u • (z - y) ∈ Metric.ball a ε :=
      (convex_ball a ε).add_smul_sub_mem hy.2 hz.2 hu
    have hpoly : GlobalEmbedding.Offline.frechetTaylor f k y (z - y) = f y := by
      unfold GlobalEmbedding.Offline.frechetTaylor
      rw [Finset.sum_eq_single_of_mem 0 (s := Finset.range (k + 1)) (by simp)]
      · simp
      · intro j hj hj0
        have hjpos : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hflat y hy.1 j hjpos hjle]
    have hstep := GlobalEmbedding.Offline.norm_sub_frechetTaylor_le_of_contDiffAt
      (u := f) (n := k) y (z - y) B
      (fun t ht ↦ (hball (hsegment t ht)).1)
      (fun t ht ↦ (hball (hsegment t ht)).2.le)
    have hadd : y + (z - y) = z := by abel
    have hd : dist (f z) (f y) ≤ (C : ℝ) * dist z y ^ (k + 1) := calc
      dist (f z) (f y) = ‖f z - f y‖ := dist_eq_norm _ _
      _ ≤ B * ‖z - y‖ ^ (k + 1) / (k.factorial : ℝ) := by
        simpa only [hadd, hpoly] using hstep
      _ = (C : ℝ) * dist z y ^ (k + 1) := by
        change _ = (B / (k.factorial : ℝ)) * dist z y ^ (k + 1)
        rw [dist_eq_norm]
        ring
    rw [edist_dist, edist_dist, NNReal.coe_natCast, ENNReal.rpow_natCast]
    refine (ENNReal.ofReal_le_ofReal hd).trans_eq ?_
    exact (ENNReal.ofReal_mul (p := (C : ℝ)) (q := dist z y ^ (k + 1)) C.coe_nonneg).trans
      (congrArg₂ (fun a b : ENNReal ↦ a * b) (ENNReal.coe_nnreal_eq C).symm
        (ENNReal.ofReal_pow (p := dist z y) dist_nonneg (k + 1)))
  have hq : 0 < ((k + 1 : ℕ) : NNReal) := by exact_mod_cast Nat.succ_pos k
  have himage := dimH_image_le_of_locally_holder_on (f := f) (s := s) hq hlocal
  have hs : dimH s ≤ (Module.finrank ℝ E : ENNReal) :=
    (dimH_mono (Set.subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E)
  have hnat : Module.finrank ℝ E < m * (k + 1) := by
    rw [Nat.mul_comm m (k + 1)]
    exact hdim
  have hcast : (Module.finrank ℝ E : ENNReal) < (m : ENNReal) * ((k + 1 : ℕ) : ENNReal) := by
    exact_mod_cast hnat
  have hpositive : (0 : ENNReal) < ((k + 1 : ℕ) : ENNReal) := by
    exact_mod_cast Nat.succ_pos k
  have hdiv : dimH s / ((k + 1 : ℕ) : ENNReal) < (m : ENNReal) :=
    (ENNReal.div_lt_iff (Or.inl hpositive.ne') (Or.inl (ENNReal.natCast_ne_top (k + 1)))).2
      (hs.trans_lt hcast)
  have hsmall : dimH (f '' s) < ((m : NNReal) : ENNReal) :=
    himage.trans_lt hdiv
  have hnull := hausdorffMeasure_of_dimH_lt hsmall
  rw [NNReal.coe_natCast] at hnull
  have hvolume : (MeasureTheory.Measure.hausdorffMeasure (m : ℝ) :
      MeasureTheory.Measure (Fin m → ℝ)) = MeasureTheory.volume := by
    simpa only [Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin m))
  rwa [hvolume] at hnull

end CriticalEmbedding.NewBatch10

#print axioms CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero
