import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.NewBatch08.PacketWeights

/-!
# Outer cutoff on a supplied observation kernel

At fixed center and parameters, the cutoff acts on the kernel value at the
observation point. Its defect is the actual field `(χ - 1) • H`. The
estimate uses derivatives through the stated grade of the two factors.
Identifying H with the physical kernel in TeX 3022–3024, transporting its
tensor values, and integrating over the parameters are separate steps.
-/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Installation.NativeAccelerationJets

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The outer cutoff defect on an actual kernel has an arbitrary algebraic
tail. The grade-zero claim bounds its value, and the two input tables are
needed only off the open plateau ball. -/
theorem observationKernel_cutoff_defect_jet_le {O : Set E} (hO : IsOpen O)
    {x : E} (hx : x ∈ O) {d ell R A B : ℝ} (hd : 0 < d) (hdell : d ≤ ell)
    (hR : 0 < R) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (p : E) (χ : E → ℝ) (H : E → V) (K N J : ℕ)
    (hχ : ContDiffOn ℝ J χ O) (hH : ContDiffOn ℝ J H O)
    (hone : Set.EqOn χ (fun _ => 1) (O ∩ Metric.ball p R))
    (hA : x ∉ Metric.ball p R → ∀ i ≤ J,
      ell^i * ‖iteratedFDeriv ℝ i (fun y => χ y - 1) x‖ ≤ A)
    (hB : x ∉ Metric.ball p R → ∀ i ≤ J,
      packetWeight d x p ^ (K+N) *
        (d^i * ‖iteratedFDeriv ℝ i H x‖) ≤ B)
    (j : ℕ) (hj : j ≤ J) :
    packetWeight d x p ^ K *
      (d^j * ‖iteratedFDeriv ℝ j (fun y => (χ y - 1) • H y) x‖) ≤
      (d/R)^N * (2^J * A * B) := by
  by_cases hball : x ∈ Metric.ball p R
  · have hzero : (fun y => (χ y - 1) • H y) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
      filter_upwards [(hO.inter Metric.isOpen_ball).mem_nhds ⟨hx,hball⟩] with y hy
      rw [hone hy, sub_self, zero_smul]
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using (mul_nonneg (pow_nonneg (div_nonneg hd.le hR.le) N)
      (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^J) hA₀) hB₀))
  · let r : {s : ℝ // 0 < s} := ⟨d, hd⟩
    let W := packetWeight d x p
    let Q := W^(K+N)
    have hW : 0 < W := packetWeight_pos hd x p
    have hQ : 0 < Q := pow_pos hW _
    have hS : ({x} : Set E) ⊆ O := Set.singleton_subset_iff.mpr hx
    have hslow : JetBudget J r O {x} (fun y => χ y - 1) A := by
      refine ⟨hχ.sub contDiffOn_const, hA₀, ?_⟩
      intro i hi y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst y
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hdell i) (norm_nonneg _)).trans
        (hA hball i hi)
    have hkernel : JetBudget J r O {x} H (B/Q) := by
      refine ⟨hH, div_nonneg hB₀ hQ.le, ?_⟩
      intro i hi y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst y
      apply (le_div_iff₀ hQ).mpr
      exact (mul_comm _ Q).le.trans (hB hball i hi)
    let Y := d^j * ‖iteratedFDeriv ℝ j (fun y => (χ y - 1) • H y) x‖
    have hY : 0 ≤ Y := mul_nonneg (pow_nonneg hd.le _) (norm_nonneg _)
    have hgrade := (JetBudget.smul hO hS hslow hkernel).2.2 j hj x (Set.mem_singleton x)
    change Y ≤ 2^J * A * (B/Q) at hgrade
    have hhigh : Q * Y ≤ 2^J * A * B := by
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hgrade hQ.le
        _ = (2^J * A) * ((B/Q)*Q) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hQ.ne']
    have hfar : R ≤ ‖x-p‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hball
    have hratio : R/d ≤ W :=
      (div_le_div_of_nonneg_right hfar hd.le).trans (le_add_of_nonneg_left zero_le_one)
    have hbudget := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hR.le hd.le) hratio N) (pow_nonneg hW.le K)
    have hscaled : (R/d)^N * (W^K * Y) ≤ Q * Y := by
      calc
        _ = (W^K * (R/d)^N) * Y := by ring
        _ ≤ (W^K * W^N) * Y := mul_le_mul_of_nonneg_right hbudget hY
        _ = _ := by rw [show Q = W^K * W^N from pow_add W K N]
    have hcancel : (d/R)^N * (R/d)^N = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hR.ne', div_self hd.ne', one_pow]
    change W^K * Y ≤ _
    calc
      W^K * Y = (d/R)^N * ((R/d)^N * (W^K * Y)) := by
        rw [← mul_assoc ((d/R)^N) ((R/d)^N) (W^K * Y), hcancel, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hscaled.trans hhigh) (pow_nonneg (div_nonneg hd.le hR.le) N)

#print axioms observationKernel_cutoff_defect_jet_le

end CriticalEmbedding.NewBatch08
