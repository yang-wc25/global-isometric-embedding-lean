import CriticalEmbedding.ThirdBatch07.MixedGramJets

/-! # The terminal mixed Gram from physical old columns

All columns are pulled back at the terminal width and center. Each row retains
the physical width used to estimate its own old derivatives.
-/

noncomputable section

open scoped ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NormalStrain CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open CriticalEmbedding.ThirdBatch07.MixedGramJets

namespace CriticalEmbedding.ThirdBatch07.PhysicalMixedGram

variable {n N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem physical_frame_jets (J : ℕ) (O S Ω : Set D) (c : D)
    (s r : {u : ℝ // 0 < u}) (hmap : Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω)
    (f : D → V) (P t : ℝ) (hs : (s : ℝ) ≤ (r : ℝ)) (ht : (s : ℝ) / (r : ℝ) ≤ t)
    (hf : JetBudget (J + 1) r Ω ((fun y : D => c + (s : ℝ) • y) '' S) f P) :
    let g := fun y => f (c + (s : ℝ) • y)
    ContDiffOn ℝ (J + 1 : ℕ) g O ∧ WeightedJetBound J nativeScale S g P ∧
      positiveJets J S g (t * P) := by
  have smooth : ContDiff ℝ (J + 1 : ℕ) (fun y : D => c + (s : ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have old := previous_width_positiveJets J S f c s r hs P hf.2.1
    (fun j hj y hy => hf.2.2 (j + 1) (by omega) _ ⟨y, hy, rfl⟩)
  have hratio : (s : ℝ) / (r : ℝ) ≤ 1 := (div_le_one r.property).2 hs
  have small := mul_le_mul_of_nonneg_right ht hf.2.1
  refine ⟨hf.1.comp smooth.contDiffOn hmap, ⟨hf.2.1, ?_⟩, old.1.trans small, ?_⟩
  · intro j hj y hy
    cases j with
    | zero =>
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        hf.2.2 0 (by omega) (c + (s : ℝ) • y) ⟨y, hy, rfl⟩
    | succ j =>
      have hb := old.2 j (by omega) y hy
      simpa [nativeScale] using hb.trans (mul_le_of_le_one_left hf.2.1 hratio)
  · intro j hj y hy
    exact (old.2 j hj y hy).trans small

private theorem physical_support (a : D → ℝ) (c : D) (s : {u : ℝ // 0 < u})
    {y : D} (hy : y ∈ tsupport a) :
    c + (s : ℝ) • y ∈ tsupport (fun q => a ((s : ℝ)⁻¹ • (q - c))) := by
  let e : D ≃ₜ D :=
    (Homeomorph.smulOfNeZero (s : ℝ) s.property.ne').trans (Homeomorph.addLeft c)
  let amplitude (q : D) := a ((s : ℝ)⁻¹ • (q - c))
  have hcomp : amplitude ∘ e = a := by
    funext x
    change a ((s : ℝ)⁻¹ • (c + (s : ℝ) • x - c)) = a x
    simp [s.property.ne']
  change y ∈ e ⁻¹' tsupport amplitude
  rw [← tsupport_comp_eq_preimage amplitude e, hcomp]
  exact hy

/-- Bounds at the physical old widths supply the actual two terminal packets
with the same finite-grade price on every unit pair of slots. -/
theorem packet_gram_cross_divided_jets_of_physical_frames
    (J : ℕ) (O S Ω : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (c : D) (s : {r : ℝ // 0 < r})
    (hmap : Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω)
    (I : Finset ι) (L : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (r : ι → {u : ℝ // 0 < u}) (r' : κ → {u : ℝ // 0 < u})
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : ∀ i ∈ I, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hb : ∀ j ∈ L, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hU : ∀ i ∈ I, JetBudget (J + 1) (r i) Ω
      ((fun y : D => c + (s : ℝ) • y) '' S) (U i) (P i))
    (hW : ∀ j ∈ L, JetBudget (J + 1) (r' j) Ω
      ((fun y : D => c + (s : ℝ) • y) '' S) (W j) (Q j))
    (hsU : ∀ i ∈ I, (s : ℝ) ≤ (r i : ℝ))
    (hsW : ∀ j ∈ L, (s : ℝ) ≤ (r' j : ℝ))
    (htU : ∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ t)
    (htW : ∀ j ∈ L, (s : ℝ) / (r' j : ℝ) ≤ t)
    (horth : ∀ p ∈ (fun y : D => c + (s : ℝ) • y) '' O, ∀ i ∈ I, ∀ j ∈ L,
      p ∈ tsupport (fun q => a i ((s : ℝ)⁻¹ • (q - c))) →
      p ∈ tsupport (fun q => b j ((s : ℝ)⁻¹ • (q - c))) →
      inner ℝ (U i p) (W j p) = 0) :
    let main := μ • packetPosition I a (fun i y => U i (c + (s : ℝ) • y))
    let donor := (μ / (2 * C)) • packetPosition L b (fun j y => W j (c + (s : ℝ) • y))
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2)
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ I, A i * P i) * (∑ j ∈ L, B j * Q j) *
        (2 * t + t ^ 2)) / C) := by
  have mainFrame (i : ι) (hi : i ∈ I) :=
    physical_frame_jets J O S Ω c s (r i) hmap (U i) (P i) t (hsU i hi) (htU i hi) (hU i hi)
  have donorFrame (j : κ) (hj : j ∈ L) :=
    physical_frame_jets J O S Ω c s (r' j) hmap (W j) (Q j) t (hsW j hj) (htW j hj) (hW j hj)
  exact packet_gram_cross_divided_jets J O S hO hSO I L
    a (fun i y => U i (c + (s : ℝ) • y)) b (fun j y => W j (c + (s : ℝ) • y))
    A P B Q μ C t hμ hC ht v w hv hw
    ha (fun i hi => (mainFrame i hi).1) (fun i hi => (mainFrame i hi).2.1)
    (fun i hi => (mainFrame i hi).2.2)
    hb (fun j hj => (donorFrame j hj).1) (fun j hj => (donorFrame j hj).2.1)
    (fun j hj => (donorFrame j hj).2.2)
    (fun x hx i hi j hj hai hbj => horth _ ⟨x, hx, rfl⟩ i hi j hj
      (physical_support (a i) c s hai) (physical_support (b j) c s hbj))

end CriticalEmbedding.ThirdBatch07.PhysicalMixedGram
