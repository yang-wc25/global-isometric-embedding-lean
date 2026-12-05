import CriticalEmbedding.NewBatch08.ComplexNeutralPair
import CriticalEmbedding.NewBatch08.SchwartzPacketJets

/-!
# Weighted jets of the Hermitian component of a real packet pair

For the two slot envelopes, remove the complete doubled-carrier contribution
to the real Euclidean pairing (TeX 2971–2979). The resulting function on the
whole open buffer is exactly half the real Hermitian contraction. Its jets
therefore admit the equal-width separation estimate of TeX 3132–3147, with
no derivatives of the unit carrier. The input slots are prescribed envelopes.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace ComplexConjugate SchwartzMap ContDiff

namespace CriticalEmbedding.NewBatch08

variable {ι : Type*} [Fintype ι]

/-- Real part of the Hermitian contraction, using the first slot as
the conjugate-linear slot. -/
def hermitianReal (a b : EuclideanSpace ℂ ι) : ℝ :=
  (∑ i, conj (a i) * b i).re

theorem hermitianReal_eq_inner (a b : EuclideanSpace ℂ ι) :
    hermitianReal a b = ⟪a, b⟫ := by
  simp only [hermitianReal, Complex.re_sum, PiLp.inner_apply, Complex.inner, mul_comm]

/-- Subtract the entire doubled-carrier contraction from the actual real
Euclidean pairing before taking any derivative. -/
def carrierPairWithoutDouble (u : ℂ) (a b : EuclideanSpace ℂ ι) : ℝ :=
  ⟪realCarrierSlots u a, realCarrierSlots u b⟫ - (u^2 * ∑ i, a i * b i).re / 2

theorem carrierPairWithoutDouble_eq_half (u : ℂ) (hu : ‖u‖ = 1)
    (a b : EuclideanSpace ℂ ι) :
    carrierPairWithoutDouble u a b = (1/2 : ℝ) * hermitianReal a b := by
  rw [carrierPairWithoutDouble, realCarrier_inner_split u hu, add_sub_cancel_right, hermitianReal]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Separation and localization of the real Hermitian component, using the
finite Schwartz seminorms of the actual two centered slot arrays. -/
theorem separated_hermitian_packet_jet_le {d : ℝ} (hd : 0 < d) (p q x : E)
    (f g : 𝓢(E, EuclideanSpace ℂ ι)) (K L k : ℕ) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (d^k * ‖iteratedFDeriv ℝ k
        (fun y => hermitianReal (centeredProfile d p f y) (centeredProfile d q g y)) x‖) ≤
      2^k * (schwartzPacketPrice (K+L) k f * schwartzPacketPrice L k g) := by
  simpa only [hermitianReal_eq_inner] using separated_schwartz_inner_jet_le hd p q x f g K L k

/-- All derivatives of the actual real metric pairing after subtracting
its complete doubled term. Equality holds on the buffer before taking jets,
so the unit carrier may vary arbitrarily there. -/
theorem separated_neutral_packet_jet_le {d : ℝ} (hd : 0 < d) {s : Set E}
    (hs : IsOpen s) {x : E} (hx : x ∈ s) (p q : E)
    (u : E → ℂ) (hu : ∀ y ∈ s, ‖u y‖ = 1)
    (f g : 𝓢(E, EuclideanSpace ℂ ι)) (K L k : ℕ) :
    (packetWeight d p q ^ L * packetWeight d x p ^ K) *
      (d^k * ‖iteratedFDerivWithin ℝ k (fun y =>
        carrierPairWithoutDouble (u y) (centeredProfile d p f y) (centeredProfile d q g y)) s x‖) ≤
      (2^k * (schwartzPacketPrice (K+L) k f * schwartzPacketPrice L k g)) / 2 := by
  let hpair := fun y => ⟪centeredProfile d p f y, centeredProfile d q g y⟫
  have heq : s.EqOn (fun y =>
      carrierPairWithoutDouble (u y) (centeredProfile d p f y) (centeredProfile d q g y))
      (fun y => (1/2 : ℝ) • hpair y) := by
    intro y hy
    change carrierPairWithoutDouble (u y) (centeredProfile d p f y) (centeredProfile d q g y) =
      (1/2 : ℝ) * ⟪centeredProfile d p f y, centeredProfile d q g y⟫
    rw [carrierPairWithoutDouble_eq_half _ (hu y hy), hermitianReal_eq_inner]
  have hreg : ContDiffAt ℝ k hpair x :=
    ((centeredProfile_contDiff d p f k).inner ℝ (centeredProfile_contDiff d q g k)).contDiffAt
  rw [iteratedFDerivWithin_congr heq hx k, iteratedFDerivWithin_of_isOpen k hs hx,
    iteratedFDeriv_const_smul_apply' hreg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  have h := separated_schwartz_inner_jet_le hd p q x f g K L k
  calc
    _ = ((packetWeight d p q ^ L * packetWeight d x p ^ K) *
        (d^k * ‖iteratedFDeriv ℝ k hpair x‖)) / 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num)

#print axioms hermitianReal_eq_inner
#print axioms carrierPairWithoutDouble_eq_half
#print axioms separated_hermitian_packet_jet_le
#print axioms separated_neutral_packet_jet_le

end CriticalEmbedding.NewBatch08
