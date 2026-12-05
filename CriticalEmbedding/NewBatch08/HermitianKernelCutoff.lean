import CriticalEmbedding.NewBatch08.ObservationKernelCutoff
import CriticalEmbedding.NewBatch08.NeutralPacketJets

/-!
# Outer cutoff on the half-Hermitian kernel of two supplied slots

The finite Schwartz seminorms of both centered slot arrays produce all
input kernel jets. The real Hermitian contraction carries the factor one
half at every grade, including its value. Identification of the supplied
slots with the physical velocity and integration over centers and angles
are separate steps.
-/

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a fixed site the actual cutoff defect of the half-Hermitian kernel
is priced by the slow cutoff and the two original slot profiles. -/
theorem halfHermitianKernel_cutoff_defect_jet_le {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) {d ell R A : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (p : E) (χ : E → ℝ)
    (f g : 𝓢(E, EuclideanSpace ℂ ι)) (K N J : ℕ)
    (hχ : ContDiffOn ℝ J χ O)
    (hone : Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → ∀ i ≤ J,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => χ y - 1) x‖ ≤ A)
    (j : ℕ) (hj : j ≤ J) :
    let H : E → ℝ := fun y => (1/2 : ℝ) *
      hermitianReal (centeredProfile d p f y) (centeredProfile d p g y)
    packetWeight d x p ^ K *
      (d^j * ‖iteratedFDeriv ℝ j (fun y => (χ y - 1) * H y) x‖) ≤
      (d/R)^N * (2^J * A *
        ((2^J * (schwartzPacketPrice (K+N) J f * schwartzPacketPrice 0 J g)) / 2)) := by
  let H : E → ℝ := fun y => (1/2 : ℝ) *
    hermitianReal (centeredProfile d p f y) (centeredProfile d p g y)
  let B := (2^J * (schwartzPacketPrice (K+N) J f * schwartzPacketPrice 0 J g)) / 2
  have hreg : ContDiffOn ℝ J H O := by
    change ContDiffOn ℝ J (fun y => (1/2 : ℝ) *
      hermitianReal (centeredProfile d p f y) (centeredProfile d p g y)) O
    simp only [hermitianReal_eq_inner]
    exact contDiffOn_const.mul (((centeredProfile_contDiff d p f J).inner ℝ
      (centeredProfile_contDiff d p g J)).contDiffOn)
  have hneutral : (fun y => carrierPairWithoutDouble (1 : ℂ)
      (centeredProfile d p f y) (centeredProfile d p g y)) = H := by
    funext y
    exact carrierPairWithoutDouble_eq_half 1 (by simp) _ _
  have hnonneg (m i : ℕ) (t : 𝓢(E, EuclideanSpace ℂ ι)) : 0 ≤ schwartzPacketPrice m i t := by
    unfold schwartzPacketPrice
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  have hmono (m i : ℕ) (hi : i ≤ J) (t : 𝓢(E, EuclideanSpace ℂ ι)) :
      schwartzPacketPrice m i t ≤ schwartzPacketPrice m J t := by
    unfold schwartzPacketPrice
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Seminorm.le_def.1
    exact Finset.sup_mono (Finset.Iic_subset_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hi⟩))
  have hB₀ : 0 ≤ B := div_nonneg
    (mul_nonneg (by positivity) (mul_nonneg (hnonneg (K+N) J f) (hnonneg 0 J g))) (by norm_num)
  have htable (i : ℕ) (hi : i ≤ J) :
      packetWeight d x p ^ (K+N) * (d^i * ‖iteratedFDeriv ℝ i H x‖) ≤ B := by
    have h := separated_neutral_packet_jet_le hd (s := Set.univ) isOpen_univ (Set.mem_univ x)
      p p (fun _ => (1 : ℂ)) (fun _ _ => norm_one) f g (K+N) 0 i
    have hb : packetWeight d x p ^ (K+N) * (d^i * ‖iteratedFDeriv ℝ i H x‖) ≤
        (2^i * (schwartzPacketPrice (K+N) i f * schwartzPacketPrice 0 i g)) / 2 := by
      simpa only [hneutral, iteratedFDerivWithin_univ, pow_zero, one_mul, Nat.add_zero] using h
    apply hb.trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi)
      (mul_le_mul (hmono (K+N) i hi f) (hmono 0 i hi g) (hnonneg 0 i g) (hnonneg (K+N) J f))
      (mul_nonneg (hnonneg (K+N) i f) (hnonneg 0 i g)) (by positivity)
  have h := observationKernel_cutoff_defect_jet_le hO hx hd hdell hR hA₀ hB₀ p χ H K N J
    hχ hreg hone hA (fun _ => htable) j hj
  simpa only [smul_eq_mul] using h

#print axioms halfHermitianKernel_cutoff_defect_jet_le

end CriticalEmbedding.NewBatch08
