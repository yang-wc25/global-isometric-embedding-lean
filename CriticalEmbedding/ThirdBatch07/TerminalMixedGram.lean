import CriticalEmbedding.Installation.NormalStrain

/-! # Mixed Gram of the terminal main position and strong donors

On a common native chart the two packets have positions μ Σ aᵢUᵢ and
μ/(2C) Σ bⱼWⱼ. Their frame columns can rotate. Where both scalar profiles
have support, orthogonality eliminates the pairing of their two amplitude
derivatives. The identity retains every derivative of a frame column.
-/

noncomputable section

open Manifold
open CriticalEmbedding.Installation.NormalStrain

namespace CriticalEmbedding.ThirdBatch07.TerminalMixedGram

variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- Native position of one modulated column before the constant packet scaling. -/
def rowPosition (a : D → ℝ) (U : D → V) (x : D) : V := a x • U x

/-- The part of the velocity which differentiates the scalar profile. -/
def leadingVelocity (a : D → ℝ) (U : D → V) (v x : D) : V :=
  fderiv ℝ a x v • U x

/-- The part of the velocity which differentiates the transported column. -/
def slowVelocity (a : D → ℝ) (U : D → V) (v x : D) : V :=
  a x • fderiv ℝ U x v

/-- Each surviving ordered pairing differentiates at least one transported column. -/
def mixedRowRemainder (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w x : D) : ℝ :=
  inner ℝ (leadingVelocity a U v x) (slowVelocity b W w x) +
  inner ℝ (slowVelocity a U v x) (leadingVelocity b W w x) +
  inner ℝ (slowVelocity a U v x) (slowVelocity b W w x)

/-- Sum the actual positions before taking the Gram. -/
def packetPosition (s : Finset ι) (a : ι → D → ℝ) (U : ι → D → V) (x : D) : V :=
  ∑ i ∈ s, rowPosition (a i) (U i) x

theorem row_derivative (a : D → ℝ) (U : D → V) (v x : D)
    (ha : DifferentiableAt ℝ a x) (hU : DifferentiableAt ℝ U x) :
    fderiv ℝ (rowPosition a U) x v = leadingVelocity a U v x + slowVelocity a U v x := by
  unfold rowPosition
  rw [fderiv_fun_smul ha hU]
  exact add_comm _ _

/-- Only the two topological supports' intersection requires an orthogonality reading. -/
theorem row_ordered_cross (a : D → ℝ) (U : D → V) (b : D → ℝ) (W : D → V)
    (v w x : D) (ha : DifferentiableAt ℝ a x) (hU : DifferentiableAt ℝ U x)
    (hb : DifferentiableAt ℝ b x) (hW : DifferentiableAt ℝ W x)
    (horth : x ∈ tsupport a → x ∈ tsupport b → inner ℝ (U x) (W x) = 0) :
    inner ℝ (fderiv ℝ (rowPosition a U) x v) (fderiv ℝ (rowPosition b W) x w) =
      mixedRowRemainder a U b W v w x := by
  have hfast : inner ℝ (leadingVelocity a U v x) (leadingVelocity b W w x) = 0 := by
    unfold leadingVelocity
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hax : x ∈ tsupport a
    · by_cases hbx : x ∈ tsupport b
      · simp [horth hax hbx]
      · simp [fderiv_of_notMem_tsupport ℝ hbx]
    · simp [fderiv_of_notMem_tsupport ℝ hax]
  rw [row_derivative a U v x ha hU, row_derivative b W w x hb hW]
  simp only [inner_add_left, inner_add_right, hfast, zero_add, mixedRowRemainder]
  abel

private theorem packet_derivative (s : Finset ι) (a : ι → D → ℝ) (U : ι → D → V)
    (v x : D) (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x)
    (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x) :
    fderiv ℝ (packetPosition s a U) x v = ∑ i ∈ s, fderiv ℝ (rowPosition (a i) (U i)) x v := by
  have hrow i (hi : i ∈ s) : DifferentiableAt ℝ (rowPosition (a i) (U i)) x :=
    (ha i hi).smul (hU i hi)
  unfold packetPosition
  rw [fderiv_fun_sum hrow]
  simp only [sum_apply]

private theorem scaled_cross (P Q : D → V) (p q : ℝ) (v w x : D)
    (hp : DifferentiableAt ℝ P x) (hq : DifferentiableAt ℝ Q x) :
    coordinateGram (p • P + q • Q) x v w - coordinateGram (p • P) x v w -
        coordinateGram (q • Q) x v w =
      p*q*(inner ℝ (fderiv ℝ P x v) (fderiv ℝ Q x w) +
        inner ℝ (fderiv ℝ Q x v) (fderiv ℝ P x w)) := by
  have hg (F : D → V) : coordinateGram F x v w =
      inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) := by
    rw [coordinateGram, GlobalEmbedding.Paper.inducedMetric_apply, mfderiv_eq_fderiv]
    rfl
  simp only [hg, fderiv_add (hp.const_smul p) (hq.const_smul q),
    fderiv_const_smul hp, fderiv_const_smul hq, add_apply, smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Both slot orders of the actual cross Gram, including the physical donor scaling.
The two packets may each have internal support overlaps and repeated columns. -/
theorem packet_gram_cross (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (μ C : ℝ) (v w x : D)
    (ha : ∀ i ∈ s, DifferentiableAt ℝ (a i) x) (hU : ∀ i ∈ s, DifferentiableAt ℝ (U i) x)
    (hb : ∀ j ∈ z, DifferentiableAt ℝ (b j) x) (hW : ∀ j ∈ z, DifferentiableAt ℝ (W j) x)
    (horth : ∀ i ∈ s, ∀ j ∈ z, x ∈ tsupport (a i) → x ∈ tsupport (b j) →
      inner ℝ (U i x) (W j x) = 0) :
    let P := μ • packetPosition s a U
    let Q := (μ / (2*C)) • packetPosition z b W
    coordinateGram (P+Q) x v w - coordinateGram P x v w - coordinateGram Q x v w =
      μ^2/(2*C) * ∑ i ∈ s, ∑ j ∈ z,
        (mixedRowRemainder (a i) (U i) (b j) (W j) v w x +
         mixedRowRemainder (a i) (U i) (b j) (W j) w v x) := by
  have hp : DifferentiableAt ℝ (packetPosition s a U) x := by
    apply DifferentiableAt.fun_sum
    intro i hi
    exact (ha i hi).smul (hU i hi)
  have hq : DifferentiableAt ℝ (packetPosition z b W) x := by
    apply DifferentiableAt.fun_sum
    intro j hj
    exact (hb j hj).smul (hW j hj)
  have hordered (v₁ w₁ : D) :
      inner ℝ (fderiv ℝ (packetPosition s a U) x v₁) (fderiv ℝ (packetPosition z b W) x w₁) =
        ∑ i ∈ s, ∑ j ∈ z, mixedRowRemainder (a i) (U i) (b j) (W j) v₁ w₁ x := by
    rw [packet_derivative s a U v₁ x ha hU, packet_derivative z b W w₁ x hb hW, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact row_ordered_cross _ _ _ _ _ _ _ (ha i hi) (hU i hi) (hb j hj) (hW j hj)
      (horth i hi j hj)
  dsimp only
  rw [scaled_cross _ _ _ _ v w x hp hq,
    real_inner_comm (fderiv ℝ (packetPosition s a U) x w) (fderiv ℝ (packetPosition z b W) x v),
    hordered v w, hordered w v]
  simp only [Finset.sum_add_distrib, div_eq_mul_inv]
  ring

end CriticalEmbedding.ThirdBatch07.TerminalMixedGram
