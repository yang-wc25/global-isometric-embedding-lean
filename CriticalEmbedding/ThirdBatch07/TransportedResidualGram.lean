import CriticalEmbedding.ThirdBatch07.MixedGramTensor

noncomputable section
open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.ThirdBatch07.MixedGramTensor

namespace CriticalEmbedding.ThirdBatch07.TransportedResidualGram
variable {n N d : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "F" => EuclideanSpace ℝ (Fin d)

theorem masked_transport_packet_eq
    (s : Finset ι) (e : OrthonormalBasis (Fin d) ℝ F) (T : D → F →L[ℝ] V)
    (m : ι → D → ℝ) (R : ι → D → F) :
    (fun x => ∑ i ∈ s, m i x • T x (R i x)) =
      packetPosition (s ×ˢ (Finset.univ : Finset (Fin d)))
        (fun ik x => m ik.1 x * inner ℝ (e ik.2) (R ik.1 x))
        (fun ik x => T x (e ik.2)) := by
  classical
  funext x
  simp only [packetPosition, rowPosition, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    m i x • T x (R i x) = m i x • T x (∑ k, inner ℝ (e k) (R i x) • e k) :=
      congrArg (fun y => m i x • T x y) (e.sum_repr' (R i x)).symm
    _ = _ := by simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]

private theorem read_coordinate {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (e : OrthonormalBasis (Fin d) ℝ F) (k : Fin d) {R : D → F} {K : ℝ}
    (hR : JetBudget J nativeScale O S R K) :
    JetBudget J nativeScale O S (fun x => inner ℝ (e k) (R x)) K := by
  let L : F →L[ℝ] ℝ := innerSL ℝ (e k)
  change JetBudget J nativeScale O S (L ∘ R) K
  refine ⟨L.contDiff.comp_contDiffOn hR.1, hR.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hb := L.norm_iteratedFDeriv_comp_left (hR.1.contDiffAt (hO.mem_nhds (hSO hx))) hj'
  have hL : ‖L‖ = 1 := (innerSL_apply_norm ℝ (e k)).trans (e.norm_eq_one k)
  rw [hL, one_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg nativeScale.property.le _)).trans
    (hR.2.2 j hj x hx)

private theorem transported_column {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (e : OrthonormalBasis (Fin d) ℝ F) (k : Fin d) {T : D → F →L[ℝ] V} {P R : ℝ}
    (hT : ContDiffOn ℝ (J+1 : ℕ) T O) (bT : WeightedJetBound J nativeScale S T P)
    (dT : positiveJets J S T R) :
    ContDiffOn ℝ (J+1 : ℕ) (fun x => T x (e k)) O ∧
      WeightedJetBound J nativeScale S (fun x => T x (e k)) P ∧
      positiveJets J S (fun x => T x (e k)) R := by
  have hbound (p : ℕ) (hp : p ≤ J+1) (x : D) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ p (fun y => T y (e k)) x‖ ≤ ‖iteratedFDeriv ℝ p T x‖ := by
    have hp' : (p : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast hp
    simpa only [e.norm_eq_one, one_mul] using
      norm_iteratedFDeriv_clm_apply_const (c := e k) (hT.contDiffAt (hO.mem_nhds (hSO hx))) hp'
  refine ⟨hT.clm_apply (g := fun _ => e k) contDiffOn_const, ⟨bT.1, ?_⟩, ⟨dT.1, ?_⟩⟩
  · intro j hj x hx
    exact (mul_le_mul_of_nonneg_left (hbound j (by omega) x hx)
      (pow_nonneg nativeScale.property.le _)).trans (bT.2 j hj x hx)
  · intro j hj x hx
    exact (hbound (j+1) (by omega) x hx).trans (dT.2 j hj x hx)


theorem masked_transport_cross_divided_tensor_jets
    (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (s : Finset ι) (z : Finset κ) (e : OrthonormalBasis (Fin d) ℝ F)
    (T : D → F →L[ℝ] V) (m : ι → D → ℝ) (R : ι → D → F)
    (b : κ → D → ℝ) (W : κ → D → V) (M H : ι → ℝ) (B Q : κ → ℝ)
    (P μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (hm : ∀ i ∈ s, JetBudget (J+1) nativeScale O S (m i) (M i))
    (hR : ∀ i ∈ s, JetBudget (J+1) nativeScale O S (R i) (H i))
    (hT : ContDiffOn ℝ (J+1 : ℕ) T O) (bT : WeightedJetBound J nativeScale S T P)
    (dT : positiveJets J S T (t*P))
    (hb : ∀ j ∈ z, JetBudget (J+1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J+1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (dW : ∀ j ∈ z, positiveJets J S (W j) (t*Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (m i) → x ∈ tsupport (b j) →
      ∀ u : F, inner ℝ (T x u) (W j x) = 0) :
    let main := μ • (fun x => ∑ i ∈ s, m i x • T x (R i x))
    let donor := (μ / (2*C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (μ^2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ (main + donor) x) -
         nativeChartGramForm (fderiv ℝ main x) -
         nativeChartGramForm (fderiv ℝ donor x)))
      ((((2 : ℝ)^J)^3 * (d : ℝ) *
        (∑ i ∈ s, ((2 : ℝ)^(J+1) * M i * H i) * P) *
        (∑ j ∈ z, B j * Q j) * (2*t + t^2)) / C) := by
  classical
  let rows := s ×ˢ (Finset.univ : Finset (Fin d))
  let coeff (ik : ι × Fin d) (x : D) := m ik.1 x * inner ℝ (e ik.2) (R ik.1 x)
  let col (ik : ι × Fin d) (x : D) := T x (e ik.2)
  let price (ik : ι × Fin d) := (2:ℝ)^(J+1) * M ik.1 * H ik.1
  have hcoeff (ik : ι × Fin d) (hk : ik ∈ rows) :
      JetBudget (J+1) nativeScale O S (coeff ik) (price ik) := by
    have hi : ik.1 ∈ s := (Finset.mem_product.mp hk).1
    exact JetBudget.smul hO hSO (hm ik.1 hi) (read_coordinate hO hSO e ik.2 (hR ik.1 hi))
  have hcol (ik : ι × Fin d) := transported_column hO hSO e ik.2 hT bT dT
  have hpair (x : D) (hx : x ∈ O) (ik : ι × Fin d) (hk : ik ∈ rows) (j : κ) (hj : j ∈ z)
      (hxk : x ∈ tsupport (coeff ik)) (hxj : x ∈ tsupport (b j)) :
      inner ℝ (col ik x) (W j x) = 0 := by
    have hsub : tsupport (coeff ik) ⊆ tsupport (m ik.1) := tsupport_mul_subset_left
    exact horth x hx ik.1 (Finset.mem_product.mp hk).1 j hj (hsub hxk) hxj (e ik.2)
  have hsum : (∑ ik ∈ rows, price ik * P) =
      (d : ℝ) * ∑ i ∈ s, ((2 : ℝ)^(J+1) * M i * H i) * P := by
    rw [Finset.mul_sum]
    simp only [rows, price, Finset.sum_product, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h := packet_gram_cross_divided_tensor_jets J O S hO hSO rows z coeff col b W
    price (fun _ => P) B Q μ C t hμ hC ht hcoeff
    (fun ik _ => (hcol ik).1) (fun ik _ => (hcol ik).2.1) (fun ik _ => (hcol ik).2.2)
    hb hW bW dW hpair
  rw [masked_transport_packet_eq s e T m R]
  apply JetBudget.le h
  rw [hsum]
  exact le_of_eq (by ring)

end CriticalEmbedding.ThirdBatch07.TransportedResidualGram
