import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Convergence.SmoothedCorrectionPair
import CriticalEmbedding.Convergence.Smoothing.AtlasTaylorWindows
import CriticalEmbedding.Convergence.Smoothing.ChartDisplacementGain

noncomputable section
open Set Bundle Manifold IsManifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.ThirdBatch09
open Convergence Convergence.Smoothing Installation Correction.Phase1

variable {n : ℕ} {M ι κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι] [Finite κ]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

theorem exists_later_threshold_for_smoothed_comparison_first_array
    (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (d : κ → OpenPartialHomeomorph M X) (hd : ∀ p, d p ∈ maximalAtlas IM ∞ M)
    (K : κ → Set X) (hK : ∀ p, IsCompact (K p)) (hKd : ∀ p, K p ⊆ (d p).target)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (μ ε : ℝ) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1) (hε : 0 < ε)
    (M₀ J L : ℕ) (P T B : ℝ) (hP : 0 ≤ P) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (part : SmoothPartitionOfUnity ι IM M univ)
    (e : ι → OpenPartialHomeomorph M X) (he : ∀ i, e i ∈ maximalAtlas IM ∞ M)
    (hpart : part.IsSubordinate (fun i ↦ (e i).source))
    (θ : ι → X → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hsupp : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (U V : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hone : ∀ i, EqOn (θ i) (fun _ ↦ 1) (V i))
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hbuf : ∀ b : ℝ, 0 < b → b ≤ b₀ → ∀ i, ∀ w ∈ U i,
      ∀ a ∈ tsupport (smoothingKernel n M₀), w - b • a ∈ V i)
    (hcard : ∀ p, ∀ z ∈ K p, (part.fintsupport ((d p).symm z)).card ≤ L)
    (hmem : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z),
      e i ((d p).symm z) ∈ U i)
    (hpartJet : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z), ∀ a ≤ J + 1,
      ‖iteratedFDeriv ℝ a ((part i) ∘ (d p).symm) z‖ ≤ P)
    (htransJet : ∀ p, ∀ z ∈ K p, ∀ i ∈ part.fintsupport ((d p).symm z),
      ∀ a, 1 ≤ a → a ≤ J + 1 → ‖iteratedFDeriv ℝ a ((e i) ∘ (d p).symm) z‖ ≤ T ^ a) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ t → ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ W : M → Y, ContMDiff IM IY ∞ W →
        (∀ i, ∀ a ≤ 3, ∀ w ∈ V i, ‖iteratedFDeriv ℝ a (W ∘ (e i).symm) w‖ ≤ B) →
        ∀ D : SymmetricTensorSection (I := IM) (M := M),
          let b := u * h ^ ε
          let pair := smoothedCorrectionPair M₀ b part e θ W D
          let Fbar : M → Y := fun x ↦ F x + ((s : ℝ) * μ) • pair.1 x
          ∀ (p : κ) (c y : X), c + (s : ℝ) • y ∈ K p → ∀ j : ℕ, 2 ≤ j → j ≤ J →
            b ^ (j - 1) * ‖iteratedFDeriv ℝ j
              (fderiv ℝ (nativePosition (Fbar ∘ ((d p).symm : X → M)) c s)) y‖ ≤ 1 := by
  classical
  letI : Fintype κ := Fintype.ofFinite κ
  choose C hC hreference using
    fun p => exists_native_chart_jet_bounds F hF (d p) (hd p) (K p) (hK p) (hKd p)
  let kernel := smoothingKernel n M₀
  let price (j : ℕ) := atlasJetCost L P T (j + 1) * kernelJetBudget volume kernel (j - 2) * B
  let R := Finset.univ.sum fun p : κ => (Finset.range (J + 1)).sum fun j => C p (j + 1)
  let G := (Finset.range (J + 1)).sum fun j => max 0 (price j)
  let A := 1 + R + G
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => hC p _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun j _ => le_max_left _ _
  have hA : 0 < A := by dsimp only [A]; linarith
  have hR (p : κ) (j : ℕ) (hj : j ≤ J) : C p (j + 1) ≤ R := by
    have hinner := Finset.single_le_sum (f := fun l => C p (l + 1))
      (fun l _ => hC p _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact hinner.trans (Finset.single_le_sum
      (f := fun q : κ => (Finset.range (J + 1)).sum fun l => C q (l + 1))
      (fun q _ => Finset.sum_nonneg fun l _ => hC q _) (Finset.mem_univ p))
  have hG (j : ℕ) (hj : j ≤ J) : price j ≤ G :=
    (le_max_right _ _).trans (Finset.single_le_sum (f := fun l => max 0 (price l))
      (fun l _ => le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have hmin : 0 < min b₀ A⁻¹ := lt_min hb₀ (inv_pos.mpr hA)
  obtain ⟨η, hη, _, hwidth⟩ := atlasTaylorWidth_threshold (ρ := 2 * min b₀ A⁻¹)
    (mul_pos (by norm_num) hmin) hε
  refine ⟨min η (1 / 2), lt_min hη (by norm_num), (min_le_right ..).trans_lt (by norm_num), ?_⟩
  intro h hh hsmall u hu hu1 W hW hWthree D b pair Fbar p c y hy j hj hJ
  obtain ⟨hb, hb1, htwice⟩ := hwidth h u hh (hsmall.trans (min_le_left ..)) hu hu1
  have hbmin : b ≤ min b₀ A⁻¹ := by change u * h ^ ε ≤ _; linarith only [htwice]
  have hpositive : 0 < b := hb
  have hunit : b ≤ 1 := hb1
  have hbufWidth : b ≤ b₀ := hbmin.trans (min_le_left ..)
  have hpaid : b * A ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hbmin.trans (min_le_right ..)) hA.le).trans_eq
      (inv_mul_cancel₀ hA.ne')
  let z := c + (s : ℝ) • y
  let f := F ∘ ((d p).symm : X → M)
  let w := pair.1 ∘ ((d p).symm : X → M)
  let δ := (s : ℝ) * μ
  have hz : z ∈ (d p).target := hKd p hy
  have hk := smoothingKernel_spec n M₀
  have hwSmooth : ContMDiff IM IY ∞ pair.1 := by
    change ContMDiff IM IY ∞ (chartSmoothing volume (scaledMomentKernel b kernel) part e θ W)
    exact chartSmoothing_contMDiff volume
      ((scaledMomentKernel_contDiff hk.1 b).continuous.locallyIntegrable)
      part he hpart hθ hc hsupp hW
  have reg (v : M → Y) (hv : ContMDiff IM IY ∞ v) :
      ContDiffAt ℝ (j + 1 : ℕ) (v ∘ ((d p).symm : X → M)) z :=
    (((hv ((d p).symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas (hd p) hz)).contDiffAt).of_le
      (by simp)
  have hf : ContDiffAt ℝ (j + 1 : ℕ) f z := reg F hF
  have hw : ContDiffAt ℝ (j + 1 : ℕ) w z := reg pair.1 hwSmooth
  have href : ‖(s : ℝ)^j • iteratedFDeriv ℝ (j + 1) f z‖ ≤ R := by
    rw [← iteratedFDeriv_nativePosition_succ f c s j y hf]
    exact (hreference p c s j y hy).trans
      ((mul_le_of_le_one_left (hC p _) (pow_le_one₀ s.property.le hs)).trans (hR p j hJ))
  have hδ : 0 ≤ δ := mul_nonneg s.property.le hμ.le
  have hδ1 : δ ≤ 1 := mul_le_one₀ hs hμ.le hμ1
  have hfactor : (s : ℝ)^j * δ ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ s.property.le hs) hδ hδ1
  have hsplit : ‖iteratedFDeriv ℝ j (fderiv ℝ
      (nativePosition (Fbar ∘ ((d p).symm : X → M)) c s)) y‖ ≤
      R + ‖iteratedFDeriv ℝ (j + 1) w z‖ := by
    rw [norm_iteratedFDeriv_fderiv]
    change ‖iteratedFDeriv ℝ (j + 1) (nativePosition (f + δ • w) c s) y‖ ≤ _
    rw [iteratedFDeriv_nativePosition_succ (f + δ • w) c s j y (hf.add (hw.const_smul δ))]
    change ‖(s : ℝ)^j • iteratedFDeriv ℝ (j + 1) (f + δ • w) z‖ ≤ _
    rw [iteratedFDeriv_add_apply (g := δ • w) hf (hw.const_smul δ),
      iteratedFDeriv_const_smul_apply (a := δ) hw, smul_add]
    apply (norm_add_le _ _).trans (add_le_add href ?_)
    rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg s.property.le _) hδ)]
    exact mul_le_of_le_one_left (norm_nonneg _) hfactor
  have horder : 3 + (j - 2) = j + 1 := by omega
  have hsmooth := chartSmoothing_displacement_high_gain part e he hpart θ hθ hc hsupp
    (d p) (hd p) hz (j - 2) L hP hT (hcard p z hy)
    (fun i hi a ha => hpartJet p z hy i hi a (by omega))
    (fun i hi a ha hupper => htransJet p z hy i hi a ha (by omega))
    U V hU hV (hmem p z hy) (fun i _ => hone i) volume hk.1 hk.2.1 hpositive hunit
    (fun i _ => hbuf b hpositive hbufWidth i) W hW hB (fun i _ => hWthree i)
  rw [horder] at hsmooth
  have hwjets : ‖iteratedFDeriv ℝ (j + 1) w z‖ ≤ price j * (b⁻¹)^(j - 2) :=
    hsmooth.trans_eq (by dsimp only [price, kernel]; ring)
  have hpower : b^(j - 1) ≤ b :=
    (pow_le_pow_of_le_one hpositive.le hunit (by omega : 1 ≤ j - 1)).trans_eq (pow_one b)
  have hcancel : b^(j - 1) * (b⁻¹)^(j - 2) = b := by
    rw [show j - 1 = j - 2 + 1 by omega, pow_succ', mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hpositive.ne', one_pow, mul_one]
  have hmove : b^(j - 1) * ‖iteratedFDeriv ℝ (j + 1) w z‖ ≤ b * G := by
    calc
      _ ≤ b^(j - 1) * (price j * (b⁻¹)^(j - 2)) :=
        mul_le_mul_of_nonneg_left hwjets (pow_nonneg hpositive.le _)
      _ = (b^(j - 1) * (b⁻¹)^(j - 2)) * price j := by ring
      _ ≤ b * G := by rw [hcancel]; exact mul_le_mul_of_nonneg_left (hG j hJ) hpositive.le
  calc
    _ ≤ b^(j - 1) * (R + ‖iteratedFDeriv ℝ (j + 1) w z‖) :=
      mul_le_mul_of_nonneg_left hsplit (pow_nonneg hpositive.le _)
    _ ≤ b * R + b * G := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hpower hR0) hmove
    _ ≤ b * A := by dsimp only [A]; nlinarith only [hpositive.le]
    _ ≤ 1 := hpaid

end CriticalEmbedding.ThirdBatch09
end
