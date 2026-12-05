import CriticalEmbedding.NewBatch06.PhysicalGram
import CriticalEmbedding.Installation.UniformMargins
import Mathlib.Topology.Instances.Matrix

/-! Uniform bounds for the same weighted physical spectrum, using the
original compact-window reserve on four actual scalar readings. -/

noncomputable section
open Filter Set
open scoped Topology ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

private theorem continuous_physicalGram_map {ι : Type*} [Fintype ι] :
    Continuous (fun w : Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ =>
      phaseRowGram w.1 w.2) := by
  unfold phaseRowGram
  exact (continuous_const : Continuous
    (fun _ : Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ => (2 * Complex.I)⁻¹)).smul
    ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).sub
      (continuous_snd.matrix_conjTranspose.matrix_mul continuous_fst))

private theorem continuous_signed_matrix_formulas :
    Continuous (fun T : Matrix (Fin 2) (Fin 2) ℂ => spectralPlus (T 0 1).im T.det.re) ∧
      Continuous (fun T : Matrix (Fin 2) (Fin 2) ℂ => spectralMinus (T 0 1).im T.det.re) := by
  have ha : Continuous (fun T : Matrix (Fin 2) (Fin 2) ℂ => (T 0 1).im) :=
    Complex.continuous_im.comp (continuous_apply_apply 0 1)
  have hd : Continuous (fun T : Matrix (Fin 2) (Fin 2) ℂ => T.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  have hs := ((ha.pow 2).add hd).sqrt
  constructor
  · exact continuous_const.mul (ha.add hs)
  · exact continuous_const.mul (ha.sub hs)

/-- On a genuine parameter ball and the same compact set of marks, both
actual signed spectral values have a common positive magnitude floor and
a common finite upper bound. H need not itself be continuous. -/
theorem exists_uniform_physical_signed_spectral_bounds
    {P ι : Type*} [PseudoMetricSpace P] [Fintype ι] [DecidableEq ι]
    (U V : P × ℝ → Matrix ι (Fin 2) ℂ) (H : P × ℝ → Matrix ι ι ℂ)
    (p₀ : P) {K : Set ℝ} (hK : IsCompact K)
    (hgood : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ K,
      ContinuousAt U (p, s) ∧ ContinuousAt V (p, s) ∧
        (H (p, s)).transpose = H (p, s) ∧ H (p, s) * U (p, s) = V (p, s) ∧
        (phaseImaginaryWeight (H (p, s))).PosSemidef ∧
        (phaseRowGram (U (p, s)) (V (p, s))).PosDef) :
    ∃ c C ρ : ℝ, 0 < c ∧ c < C ∧ 0 < ρ ∧
      ∀ p : P, dist p p₀ ≤ ρ → ∀ s ∈ K,
        let Z := sqrtWeightedColumns (phaseImaginaryWeight (H (p, s))) (U (p, s))
        let pos := spectralPlus (gramCross Z) (gramDet Z)
        let neg := spectralMinus (gramCross Z) (gramDet Z)
        c < pos ∧ pos < C ∧ c < |neg| ∧ |neg| < C ∧ neg < 0 ∧
          (pos : ℂ) ∈ spectrum ℂ (twoColumnOperator Z) ∧
          (neg : ℂ) ∈ spectrum ℂ (twoColumnOperator Z) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨O, hOgood, hOopen, hp₀⟩ := mem_nhds_iff.mp hgood
  let e (w : P × K) : P × ℝ := (w.1, w.2.val)
  have he : Continuous e := continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)
  let T (w : P × K) := phaseRowGram (U (e w)) (V (e w))
  let Z (w : P × K) := sqrtWeightedColumns (phaseImaginaryWeight (H (e w))) (U (e w))
  let pos (w : P × K) := spectralPlus (gramCross (Z w)) (gramDet (Z w))
  let neg (w : P × K) := spectralMinus (gramCross (Z w)) (gramDet (Z w))
  have hT : ContinuousOn T (O ×ˢ univ) := by
    intro w hw
    have h := hOgood hw.1 w.2.val w.2.property
    have huv : ContinuousAt (fun y : P × ℝ => (U y, V y)) (e w) := h.1.prodMk h.2.1
    have hpair : ContinuousAt (fun y : P × K => (U (e y), V (e y))) w :=
      huv.comp (f := e) he.continuousAt
    exact (continuous_physicalGram_map.continuousAt.comp
      (f := fun y : P × K => (U (e y), V (e y))) hpair).continuousWithinAt
  have hGram (w : P × K) (hw : w ∈ O ×ˢ univ) : twoColumnGram (Z w) = T w := by
    obtain ⟨_, _, hsym, hphase, hB, _⟩ := hOgood hw.1 w.2.val w.2.property
    exact sqrtWeightedColumns_gram_eq_phaseRowGram _ _ _ hsym hphase hB
  have hspec (w : P × K) (hw : w ∈ O ×ˢ univ) :
      0 < pos w ∧ neg w < 0 ∧
        (pos w : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z w)) ∧
        (neg w : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z w)) := by
    have hpos : (twoColumnGram (Z w)).PosDef :=
      (hGram w hw).symm ▸ (hOgood hw.1 w.2.val w.2.property).2.2.2.2.2
    obtain ⟨hp, hm, hps, hms, _, _⟩ := signed_gram_eigenvalues (Z w) hpos
    exact ⟨hp, hm, hps, hms⟩
  have hpcont : ContinuousOn pos (O ×ˢ univ) := by
    apply (continuous_signed_matrix_formulas.1.comp_continuousOn hT).congr
    intro w hw
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ =>
      spectralPlus (A 0 1).im A.det.re) (hGram w hw)
  have hmcont : ContinuousOn neg (O ×ˢ univ) := by
    apply (continuous_signed_matrix_formulas.2.comp_continuousOn hT).congr
    intro w hw
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ =>
      spectralMinus (A 0 1).im A.det.re) (hGram w hw)
  let reading (i : Fin 4) (w : P × K) : ℝ :=
    ![pos w, -neg w, 1 / (1 + |pos w|), 1 / (1 + |neg w|)] i
  have hone : ContinuousOn (fun _ : P × K => (1 : ℝ)) (O ×ˢ univ) := continuousOn_const
  have hcont (i : Fin 4) : ContinuousOn (reading i) (O ×ˢ univ) := by
    fin_cases i
    · exact hpcont
    · exact hmcont.neg
    · exact hone.div (hone.add hpcont.abs) (fun w _ => by positivity)
    · exact hone.div (hone.add hmcont.abs) (fun w _ => by positivity)
  have hreading (i : Fin 4) (w : P × K) (hw : w ∈ O ×ˢ univ) : 0 < reading i w := by
    have h := hspec w hw
    fin_cases i
    · exact h.1
    · exact neg_pos.mpr h.2.1
    · dsimp [reading]
      positivity
    · dsimp [reading]
      positivity
  let windows (i : Fin 4) : Installation.UniformMargins.Window P K := {
    guard := {p₀}
    host := O
    compact_guard := isCompact_singleton
    open_host := hOopen
    guard_subset := by
      intro p hp
      rcases mem_singleton_iff.mp hp with rfl
      exact hp₀
    reading := reading i
    continuousOn := hcont i
    positive := by
      intro p hp s
      have hp' : p = p₀ := mem_singleton_iff.mp hp
      have hpO : p ∈ O := by simpa only [hp'] using hp₀
      exact hreading i (p, s) ⟨hpO, mem_univ s⟩ }
  obtain ⟨c, hc, ρ, hρ, hreserve⟩ :=
    Installation.UniformMargins.finiteWindowReserve windows
  let C := 1 + c + 1 / c
  have hcC : c < C := by
    have hi : 0 < 1 / c := one_div_pos.mpr hc
    dsimp [C]
    linarith
  have upper (x : ℝ) (hx : c < 1 / (1 + |x|)) : x < C ∧ |x| < C := by
    have hx' := (lt_div_iff₀ (by positivity : 0 < (1 : ℝ) + |x|)).mp hx
    have hb : |x| < 1 / c := (lt_div_iff₀ hc).mpr (by nlinarith only [hx', hc])
    have hC : 1 / c < C := by dsimp [C]; linarith
    exact ⟨(le_abs_self x).trans_lt (hb.trans hC), hb.trans hC⟩
  refine ⟨c, C, ρ, hc, hcC, hρ, ?_⟩
  intro p hp s hs
  let k : K := ⟨s, hs⟩
  have hr (i : Fin 4) : p ∈ O ∧ ∀ k : K, c < reading i (p, k) :=
    hreserve i p₀ (by simp [windows]) p hp
  have hsp := hspec (p, k) ⟨(hr 0).1, mem_univ k⟩
  have hlo : c < pos (p, k) := by simpa [reading] using (hr 0).2 k
  have hneg : c < -neg (p, k) := by simpa [reading] using (hr 1).2 k
  have hup := upper (pos (p, k)) (by simpa [reading] using (hr 2).2 k)
  have hum := upper (neg (p, k)) (by simpa [reading] using (hr 3).2 k)
  have hmag : c < |neg (p, k)| := by rw [abs_of_neg hsp.2.1]; exact hneg
  exact ⟨hlo, hup.1, hmag, hum.2, hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩

end CriticalEmbedding.NewBatch06
