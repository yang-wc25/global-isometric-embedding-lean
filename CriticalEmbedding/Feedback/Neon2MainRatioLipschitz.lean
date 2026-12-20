import CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra

/-!
# Half-Radius Tube Ratio Lipschitz & Transport Matrix Bounds (`Neon2MainRatioLipschitz`)

Fast zero-heavy-`Coefficients/` module (imports ONLY `Neon2SlotConditioningAlgebra`) extending
`cell_halfRadius_conditioning_bounds` with the five remaining pre-state transport/sub-ball bounds
on the exact same compact half-radius tube `dist w (nominal z) ≤ r / 2`, `scale ∈ [0, r / 2]`,
`t ∈ L_k`, `α ∈ [1, 1 + r / 2]`:

1. **Stage-A (`I_row`-independent)**:
   - `M_H_mat > 0`: uniform entrywise bound `‖(α • cell.hessian pt) i l‖ ≤ M_H_mat`,
   - `L_ratio ≥ 0`: global Lipschitz constant of `nativePhysicalRatio` in `(w, scale • t)` on the
     compact half-radius tube (obtained cleanly in 5 lines from `cell.works`'s `ContDiffAt ℝ ∞ rate`
     and `ContDiffAt ℝ ∞ cell.sectionPoint` via `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`).
2. **Stage-B/C (`∀ I_row ≥ 0`)**:
   - `M_minus > 0`: uniform lower bound `M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re|`,
   - `c_U > 0`: uniform 2×2 Gram coercivity `c_U * ‖v‖^2 ≤ (star v ⬝ᵥ G *ᵥ v).re` proved
     purely algebraically via `G.det.re / ((G 0 0).re + (G 1 1).re) * ‖v‖^2 ≤ (star v ⬝ᵥ G *ᵥ v).re`,
   - `M_U > 0`: uniform Hilbert–Schmidt norm bound `Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U`.
3. **`finite_halfRadius_ratio_and_transport_bounds`**:
   Finite aggregation helper for any `[Fintype Idx]` cell family.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory Module Submodule Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical ComplexConjugate MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainRatioLipschitz

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint
open CriticalEmbedding.SignedPencils.P03
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 1: Compact `C¹` Lipschitz & 2×2 Positive-Definite Coercivity -/

section ElementaryBounds

/-- Any real function that is `C¹` at every point of a compact set `K` is globally Lipschitz on `K`. -/
theorem exists_lipschitzOn_compact_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro x hx
  obtain ⟨L, t, ht, hLip⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hLip⟩

/-- Exact algebraic coercivity floor for any 2×2 complex positive-definite matrix:
`(G.det.re / ((G 0 0).re + (G 1 1).re)) * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ G *ᵥ v).re`. -/
theorem posDef_two_by_two_quad_ge_det_div_trace
    (G : Matrix (Fin 2) (Fin 2) ℂ) (hG : G.PosDef) :
    0 < G.det.re / ((G 0 0).re + (G 1 1).re) ∧
    ∀ v : EuclideanSpace ℂ (Fin 2),
      (G.det.re / ((G 0 0).re + (G 1 1).re)) * ‖v‖ ^ 2 ≤
        (star (fun i : Fin 2 ↦ v i) ⬝ᵥ G *ᵥ (fun i : Fin 2 ↦ v i)).re := by
  have h00_pos : 0 < (G 0 0).re := by
    let e0 : Fin 2 → ℂ := Pi.single 0 1
    have he0 : e0 ≠ 0 := by intro h; simpa [e0] using congrFun h 0
    have h := (Complex.pos_iff.mp (hG.dotProduct_mulVec_pos he0)).1
    have hq : star e0 ⬝ᵥ G *ᵥ e0 = G 0 0 := by
      simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rwa [hq] at h
  have h11_pos : 0 < (G 1 1).re := by
    let e1 : Fin 2 → ℂ := Pi.single 1 1
    have he1 : e1 ≠ 0 := by intro h; simpa [e1] using congrFun h 1
    have h := (Complex.pos_iff.mp (hG.dotProduct_mulVec_pos he1)).1
    have hq : star e1 ⬝ᵥ G *ᵥ e1 = G 1 1 := by
      simp [e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rwa [hq] at h
  have h00_im : (G 0 0).im = 0 := by
    have h := congrArg Complex.im (hG.1.apply 0 0)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h11_im : (G 1 1).im = 0 := by
    have h := congrArg Complex.im (hG.1.apply 1 1)
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : G 1 0 = star (G 0 1) := (hG.1.apply 1 0).symm
  have hdet_pos : 0 < G.det.re := (Complex.pos_iff.mp hG.det_pos).1
  have htr_pos : 0 < (G 0 0).re + (G 1 1).re := add_pos h00_pos h11_pos
  have hdet_re : G.det.re = (G 0 0).re * (G 1 1).re - ‖G 0 1‖ ^ 2 := by
    rw [Matrix.det_fin_two, h10, Complex.sub_re, Complex.mul_re, h00_im, h11_im]
    have hc : (G 0 1 * star (G 0 1)).re = ‖G 0 1‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj]
      norm_cast
    rw [hc]; ring
  refine ⟨div_pos hdet_pos htr_pos, fun v ↦ ?_⟩
  have hnorm_sq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hdiag_term (z : ℂ) (d : ℂ) (hd : d.im = 0) :
      (star z * (d * z)).re = d.re * ‖z‖ ^ 2 := by
    have h1 : star z * (d * z) = d * (star z * z) := by ring
    rw [h1, Complex.star_def, Complex.conj_mul', Complex.mul_re, hd]
    norm_cast
    ring
  have hcross_term (x y c : ℂ) :
      (star x * (c * y) + star y * (star c * x)).re = 2 * (star x * c * y).re := by
    have hstar : star y * (star c * x) = star (star x * c * y) := by
      simp only [star_mul, star_star]; ring
    rw [hstar, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hquad : (star (fun i : Fin 2 ↦ v i) ⬝ᵥ G *ᵥ (fun i : Fin 2 ↦ v i)).re =
      (G 0 0).re * ‖v 0‖ ^ 2 + (G 1 1).re * ‖v 1‖ ^ 2 + 2 * (star (v 0) * G 0 1 * v 1).re := by
    have hexp : star (fun i : Fin 2 ↦ v i) ⬝ᵥ G *ᵥ (fun i : Fin 2 ↦ v i) =
        star (v 0) * (G 0 0 * v 0) + star (v 1) * (G 1 1 * v 1) +
        (star (v 0) * (G 0 1 * v 1) + star (v 1) * (star (G 0 1) * v 0)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, h10]
      ring
    rw [hexp, Complex.add_re, Complex.add_re,
      hdiag_term (v 0) (G 0 0) h00_im, hdiag_term (v 1) (G 1 1) h11_im,
      hcross_term (v 0) (v 1) (G 0 1)]
  have hre_ge : -(‖v 0‖ * ‖G 0 1‖ * ‖v 1‖) ≤ (star (v 0) * G 0 1 * v 1).re := by
    have habs : |(star (v 0) * G 0 1 * v 1).re| ≤ ‖v 0‖ * ‖G 0 1‖ * ‖v 1‖ := by
      calc
        |(star (v 0) * G 0 1 * v 1).re| ≤ ‖star (v 0) * G 0 1 * v 1‖ := Complex.abs_re_le_norm _
        _ = ‖v 0‖ * ‖G 0 1‖ * ‖v 1‖ := by simp only [norm_mul, norm_star]
    exact (abs_le.mp habs).1
  have hsq_nn : 0 ≤ ((G 0 0).re * ‖v 0‖ - ‖G 0 1‖ * ‖v 1‖) ^ 2 +
      (‖G 0 1‖ * ‖v 0‖ - (G 1 1).re * ‖v 1‖) ^ 2 := by positivity
  have hmain : G.det.re * ‖v‖ ^ 2 ≤
      ((G 0 0).re + (G 1 1).re) * (star (fun i : Fin 2 ↦ v i) ⬝ᵥ G *ᵥ (fun i : Fin 2 ↦ v i)).re := by
    rw [hdet_re, hnorm_sq, hquad]
    nlinarith [hsq_nn, hre_ge, htr_pos]
  rw [div_mul_eq_mul_div, div_le_iff₀ htr_pos]
  linarith [hmain]

private theorem det_div_trace_continuousOn :
    ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det.re / ((G 0 0).re + (G 1 1).re))
      {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := by
  let S_pos : Set (Matrix (Fin 2) (Fin 2) ℂ) := {G | G.PosDef}
  have hentry (i j : Fin 2) : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G i j) S_pos :=
    ((continuous_apply j).comp (continuous_apply i)).continuousOn
  have hdet : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det.re) S_pos := by
    have heq : (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det) = fun G ↦ G 0 0 * G 1 1 - G 0 1 * G 1 0 :=
      funext fun G ↦ Matrix.det_fin_two G
    exact Complex.continuous_re.comp_continuousOn
      (by rw [heq]; exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0)))
  have htr : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ (G 0 0).re + (G 1 1).re) S_pos :=
    (Complex.continuous_re.comp_continuousOn (hentry 0 0)).add
      (Complex.continuous_re.comp_continuousOn (hentry 1 1))
  refine hdet.div htr fun G hG ↦ ?_
  have h0 : 0 < (G 0 0).re := by
    let e0 : Fin 2 → ℂ := Pi.single 0 1
    have he0 : e0 ≠ 0 := by intro h; simpa [e0] using congrFun h 0
    have h := (Complex.pos_iff.mp (hG.dotProduct_mulVec_pos he0)).1
    have hq : star e0 ⬝ᵥ G *ᵥ e0 = G 0 0 := by simp [e0, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rwa [hq] at h
  have h1 : 0 < (G 1 1).re := by
    let e1 : Fin 2 → ℂ := Pi.single 1 1
    have he1 : e1 ≠ 0 := by intro h; simpa [e1] using congrFun h 1
    have h := (Complex.pos_iff.mp (hG.dotProduct_mulVec_pos he1)).1
    have hq : star e1 ⬝ᵥ G *ᵥ e1 = G 1 1 := by simp [e1, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rwa [hq] at h
  linarith

private theorem spectralMinus_abs_continuousOn :
    ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ |spectralMinus ((G 0 1).im) G.det.re|)
      {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := by
  let S_pos : Set (Matrix (Fin 2) (Fin 2) ℂ) := {G | G.PosDef}
  have hentry (i j : Fin 2) : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G i j) S_pos :=
    ((continuous_apply j).comp (continuous_apply i)).continuousOn
  have ha : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ (G 0 1).im) S_pos :=
    Complex.continuous_im.comp_continuousOn (hentry 0 1)
  have hd : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det.re) S_pos := by
    have heq : (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G.det) = fun G ↦ G 0 0 * G 1 1 - G 0 1 * G 1 0 :=
      funext fun G ↦ Matrix.det_fin_two G
    exact Complex.continuous_re.comp_continuousOn
      (by rw [heq]; exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0)))
  exact (continuousOn_const.mul (ha.sub (((ha.pow 2).add hd).sqrt))).abs

private theorem sqrt_trace_continuousOn :
    ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ Real.sqrt ((G 0 0).re + (G 1 1).re))
      {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := by
  let S_pos : Set (Matrix (Fin 2) (Fin 2) ℂ) := {G | G.PosDef}
  have hentry (i j : Fin 2) : ContinuousOn (fun G : Matrix (Fin 2) (Fin 2) ℂ ↦ G i j) S_pos :=
    ((continuous_apply j).comp (continuous_apply i)).continuousOn
  exact ((Complex.continuous_re.comp_continuousOn (hentry 0 0)).add
    (Complex.continuous_re.comp_continuousOn (hentry 1 1))).sqrt

end ElementaryBounds

/-! ## Section 2: Compact Half-Radius Tube Ratio Lipschitz & Transport Bounds -/

section CellRatioAndTransport

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

/-- Compact half-radius tube extension of `cell_halfRadius_conditioning_bounds`:
- **Stage-A (`I_row`-independent)**: `M_H_mat > 0` (uniform entrywise Hessian bound) and
  `L_ratio ≥ 0` (uniform Lipschitz bound for `nativePhysicalRatio` in `(w, scale • t)`).
- **Stage-B/C (`∀ I_row ≥ 0`)**: `M_minus > 0`, `c_U > 0`, `M_U > 0` for `G := α • phaseRowGram pair.1 pair.2`. -/
theorem cell_halfRadius_ratio_and_transport_bounds
    {n m h N : ℕ} {M A : Type*}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N - n))}
    {room : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {angular : A → CriticalEmbedding.E n →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m + 1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {r : ℝ}
    {law : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {body : B → ∀ d, Set (NativeMarkSource 96 d)}
    (T : ReferenceOutputRoom.SamplingTemplate room j met eb packet angular σ sg law body r)
    (hmet_pos : ∀ w : S, w ≠ 0 → 0 < met w w)
    (cp : ContinuousOn packet B) (ca : ContinuousOn angular B)
    (compact : ∀ x d, IsCompact (body x d))
    (k : T.centers) :
    let Out := CriticalEmbedding.E h
    let Stem := A × (Out →L[ℝ] Out)
    let Raw := Stem × ((S →L[ℝ] Out) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out))
    let anchors := room.core ×ˢ orthogonalOutputActions Out
    let nominal : Stem → Raw := fun z ↦
      (z, (outputOrbitShape (room.shape packet) z, outputOrbitJet (room.jet angular) z))
    let cell := T.cell k
    let src := T.source k.val
    let L_k := body ⟨k.val.val.1, room.subset k.val.property.1⟩ cell.d
    ∃ M_H_mat L_ratio : ℝ,
      0 < M_H_mat ∧ 0 ≤ L_ratio ∧
      (∀ z : anchors, z ∈ T.window k →
        ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w, cell.sectionPoint w + scale • t)
            ∀ i l : Fin n, ‖(α • cell.hessian pt) i l‖ ≤ M_H_mat) ∧
      (∀ z₁ z₂ : anchors, z₁ ∈ T.window k → z₂ ∈ T.window k →
        ∀ w₁ w₂ : Raw, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
          ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2), ∀ t₁ ∈ L_k, ∀ t₂ ∈ L_k,
            let p₁ := (w₁, cell.sectionPoint w₁ + s₁ • t₁)
            let p₂ := (w₂, cell.sectionPoint w₂ + s₂ • t₂)
            |nativePhysicalRatio j met eb w₁.2.1 w₁.2.2 (src.chart (1, cell.angle p₁))
                (cell.right p₁) (cell.left p₁) (cell.hessian p₁) -
             nativePhysicalRatio j met eb w₂.2.1 w₂.2.2 (src.chart (1, cell.angle p₂))
                (cell.right p₂) (cell.left p₂) (cell.hessian p₂)| ≤
              L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂))) ∧
      ∀ (I_row : ℝ), 0 ≤ I_row →
        ∃ M_minus c_U M_U : ℝ, 0 < M_minus ∧ 0 < c_U ∧ 0 < M_U ∧
          ∀ z : anchors, z ∈ T.window k →
            ∀ w : Raw, dist w (nominal z.val) ≤ r / 2 →
              (∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
              ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ L_k, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
                let pt := (w, cell.sectionPoint w + scale • t)
                let ξ := src.chart (1, cell.angle pt)
                let pair := nativePhysicalPair j met eb w.2.1 w.2.2 ξ (cell.right pt) (cell.left pt)
                let G := α • phaseRowGram pair.1 pair.2
                spectralMinus ((G 0 1).im) G.det.re < 0 ∧
                M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
                (∀ v : EuclideanSpace ℂ (Fin 2),
                  c_U * ‖v‖ ^ 2 ≤ (star (fun i : Fin 2 ↦ v i) ⬝ᵥ G *ᵥ (fun i : Fin 2 ↦ v i)).re) ∧
                Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U := by
  classical
  intro Out Stem Raw anchors nominal cell src L_k
  let _ : NormedAddCommGroup (Out →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (S →L[ℝ] Out) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : ProperSpace (Out →L[ℝ] Out) := FiniteDimensional.proper ℝ (Out →L[ℝ] Out)
  let _ : ProperSpace Stem := prod_properSpace
  let _ : ProperSpace (S →L[ℝ] Out) := FiniteDimensional.proper ℝ (S →L[ℝ] Out)
  let _ : ProperSpace (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out) :=
    FiniteDimensional.proper ℝ (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)
  let _ : ProperSpace ((S →L[ℝ] Out) × (CriticalEmbedding.E n →L[ℝ] S →L[ℝ] Out)) := prod_properSpace
  let _ : ProperSpace Raw := prod_properSpace
  have hdist_raw (a b : Raw) : dist a b = ‖a - b‖ := by
    rcases a with ⟨⟨a1, a2⟩, a3, a4⟩
    rcases b with ⟨⟨b1, b2⟩, b3, b4⟩
    change dist ((a1, a2), (a3, a4)) ((b1, b2), (b3, b4)) = ‖((a1, a2), (a3, a4)) - ((b1, b2), (b3, b4))‖
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, dist_eq_norm]
  have hr : 0 < r := T.positive
  have ck : ContinuousOn (room.shape packet) room.core :=
    room.continuousCarrier.clm_comp (cp.mono room.subset)
  have cj : ContinuousOn (room.jet angular) room.core :=
    ((ContinuousLinearMap.compL ℝ S _ Out).continuous.comp_continuousOn room.continuousCarrier).clm_comp
      (ca.mono room.subset)
  have c₀ : ContinuousOn (outputOrbitShape (room.shape packet)) anchors :=
    continuous_snd.continuousOn.clm_comp (ck.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have d₀ : ContinuousOn (outputOrbitJet (room.jet angular)) anchors :=
    ((ContinuousLinearMap.compL ℝ S Out Out).continuous.comp continuous_snd).continuousOn.clm_comp
      (cj.comp continuous_fst.continuousOn fun _ hu ↦ hu.1)
  have cn : ContinuousOn nominal anchors := continuous_id.continuousOn.prodMk (c₀.prodMk d₀)
  have kb : IsCompact (nominal '' anchors) :=
    (room.compact.prod (isCompact_orthogonalOutputActions (N := Out))).image_of_continuousOn cn
  let family : Set Raw := (fun z : anchors ↦ nominal z.val) '' T.window k
  have hincl : family ⊆ nominal '' anchors := by
    rintro _ ⟨z, _, rfl⟩; exact ⟨z.val, z.property, rfl⟩
  let x_k : B := ⟨k.val.val.1, room.subset k.val.property.1⟩
  obtain ⟨_, _, hscale_r, _, _, hsm_guard, _⟩ := T.paid k
  have hwf : ∀ v ∈ family, ∀ w : Raw, dist w v ≤ r →
      cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro _ ⟨z, hz, rfl⟩ w hw
    have ds : dist w.1 z.val ≤ r := (le_max_left _ _).trans hw
    have dc : ‖w.2.1 - outputOrbitShape (room.shape packet) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans hw)
    have dj : ‖w.2.2 - outputOrbitJet (room.jet angular) z.val‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hw)
    exact (T.haar_box k z hz w.1 ds w.2.1 dc w.2.2 dj (σ z.val.1)
      (by simpa only [sub_self, norm_zero] using hr.le) (sg z.val.1)
      (by simpa only [sub_self, abs_zero] using hr.le)).1
  let sumTube : Set Raw :=
    (fun p : Raw × Raw ↦ p.1 + p.2) '' ((closure family) ×ˢ Metric.closedBall (0 : Raw) (r / 2))
  have hcl_comp : IsCompact (closure family) :=
    kb.of_isClosed_subset isClosed_closure (closure_minimal hincl kb.isClosed)
  have hsum_comp : IsCompact sumTube :=
    (hcl_comp.prod (isCompact_closedBall (0 : Raw) (r / 2))).image (continuous_fst.add continuous_snd)
  have hsum_works : ∀ w ∈ sumTube, cell.works j met eb src (law x_k cell.d) L_k w := by
    rintro w ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
    have hu_le : ‖u‖ ≤ r / 2 := by
      have h1 : dist u 0 ≤ r / 2 := Metric.mem_closedBall.mp hu
      rwa [hdist_raw, sub_zero] at h1
    have hdx : dist (x + u) x ≤ r / 2 := by
      rw [hdist_raw, add_sub_cancel_left]; exact hu_le
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
    exact hwf v hv (x + u) ((dist_triangle _ x _).trans (by linarith))
  have hsum_mem (z : anchors) (hz : z ∈ T.window k) (w : Raw) (hw : dist w (nominal z.val) ≤ r / 2) :
      w ∈ sumTube := by
    refine ⟨(nominal z.val, w - nominal z.val), ⟨subset_closure ⟨z, hz, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, hdist_raw, sub_zero, ← hdist_raw]; exact hw
    · change nominal z.val + (w - nominal z.val) = w; abel
  have hL_comp : IsCompact L_k := compact x_k cell.d
  let dom := sumTube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
  have hdom_comp : IsCompact dom :=
    hsum_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
  let ptOf : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Raw × NativeMarkSource 96 cell.d :=
    fun p ↦ (p.1, cell.sectionPoint p.1 + p.2.1.1 • p.2.1.2)
  have hpt_cont : ContinuousOn ptOf dom := by
    have hsec : ContinuousOn cell.sectionPoint sumTube :=
      fun w hw ↦ (hsum_works w hw).2.1.continuousAt.continuousWithinAt
    have hsecdom : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ cell.sectionPoint p.1) dom :=
      hsec.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    exact continuous_fst.continuousOn.prodMk
      (hsecdom.add (((continuous_fst.comp (continuous_fst.comp continuous_snd)).smul
        (continuous_snd.comp (continuous_fst.comp continuous_snd))).continuousOn))
  have hpt_guard_raw (w : Raw) (hw : w ∈ sumTube) (scale : ℝ) (hscale : scale ∈ Icc (0 : ℝ) (r / 2))
      (t : NativeMarkSource 96 cell.d) (ht : t ∈ L_k) :
      (w, cell.sectionPoint w + scale • t) ∈ cell.guard := by
    rcases eq_or_lt_of_le hscale.1 with rfl | hpos
    · simpa only [zero_smul, add_zero] using (hsum_works w hw).1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfiber⟩ := hsum_works w hw
      exact (hfiber scale hpos (hscale.2.trans ((half_le_self hr.le).trans hscale_r))).1 ht
  have hpt_guard : MapsTo ptOf dom cell.guard := fun p hp ↦
    hpt_guard_raw p.1 hp.1 p.2.1.1 hp.2.1.1 p.2.1.2 hp.2.1.2
  have hpt_phys : ∀ p ∈ dom,
      NativePhysicalSampleAt j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
        (cell.right (ptOf p)) (cell.left (ptOf p)) (cell.hessian (ptOf p)) := fun p hp ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := hsum_works p.1 hp.1
    exact (hphys (ptOf p) (hpt_guard hp)).1
  have hα_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ p.2.2) dom :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hα_pos : ∀ p ∈ dom, 0 < p.2.2 := fun p hp ↦ zero_lt_one.trans_le hp.2.2.1
  have hhess_cont : ContinuousOn (fun p ↦ cell.hessian (ptOf p)) dom :=
    hsm_guard.2.2.1.continuousOn.comp hpt_cont hpt_guard
  have hαH_cont : ContinuousOn (fun p ↦ p.2.2 • cell.hessian (ptOf p)) dom :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
      hα_cont.smul (((continuous_apply l).comp
        (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i)).comp_continuousOn hhess_cont)
  -- Stage-A 1: Entrywise Hessian bound `M_H_mat`
  have hMH_ex : ∃ M_H_mat : ℝ, 0 < M_H_mat ∧ ∀ p ∈ dom, ∀ i l : Fin n,
      ‖(p.2.2 • cell.hessian (ptOf p)) i l‖ ≤ M_H_mat := by
    let sNorm : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → ℝ :=
      fun p ↦ ∑ i : Fin n, ∑ l : Fin n, ‖(p.2.2 • cell.hessian (ptOf p)) i l‖
    have hsCont : ContinuousOn sNorm dom :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun l _ ↦
        (((continuous_apply l).comp
          (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i)).comp_continuousOn hαH_cont).norm
    by_cases hne : dom.Nonempty
    · obtain ⟨p₀, _, hp₀⟩ := hdom_comp.exists_isMaxOn hne hsCont
      refine ⟨max 1 (sNorm p₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun p hp i l ↦ ?_⟩
      have hle1 : ‖(p.2.2 • cell.hessian (ptOf p)) i l‖ ≤ ∑ l' : Fin n, ‖(p.2.2 • cell.hessian (ptOf p)) i l'‖ :=
        Finset.single_le_sum (fun l' _ ↦ norm_nonneg _) (Finset.mem_univ l)
      have hle2 : ∑ l' : Fin n, ‖(p.2.2 • cell.hessian (ptOf p)) i l'‖ ≤ sNorm p :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact (hle1.trans hle2).trans ((hp₀ hp).trans (le_max_right _ _))
    · exact ⟨1, zero_lt_one, fun p hp _ _ ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨M_H_mat, hMH_pos, hMH_bd⟩ := hMH_ex
  -- Stage-A 2: Compact C¹ Lipschitz constant `L_ratio` for `nativePhysicalRatio`
  let K_shift : Set (NativeMarkSource 96 cell.d) :=
    (fun p : ℝ × NativeMarkSource 96 cell.d ↦ p.1 • p.2) '' (Icc (0 : ℝ) (r / 2) ×ˢ L_k)
  have hKshift_comp : IsCompact K_shift :=
    (isCompact_Icc.prod hL_comp).image (continuous_fst.smul continuous_snd)
  let K_base : Set (Raw × NativeMarkSource 96 cell.d) := sumTube ×ˢ K_shift
  have hKbase_comp : IsCompact K_base := hsum_comp.prod hKshift_comp
  let Φ : Raw × NativeMarkSource 96 cell.d → Raw × NativeMarkSource 96 cell.d :=
    fun q ↦ (q.1, cell.sectionPoint q.1 + q.2)
  let rateGuard : Raw × NativeMarkSource 96 cell.d → ℝ := fun t ↦
    nativePhysicalRatio j met eb t.1.2.1 t.1.2.2 (src.chart (1, cell.angle t))
      (cell.right t) (cell.left t) (cell.hessian t)
  let rateMap : Raw × NativeMarkSource 96 cell.d → ℝ := fun q ↦ rateGuard (Φ q)
  have hrate_c1 : ∀ q ∈ K_base, ContDiffAt ℝ 1 rateMap q := by
    rintro ⟨w, v⟩ ⟨hw, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hsec : ContDiffAt ℝ ∞ cell.sectionPoint w := (hsum_works w hw).2.1
    have hΦ : ContDiffAt ℝ ∞ Φ (w, s • t) :=
      contDiffAt_fst.prodMk ((hsec.comp (w, s • t) contDiffAt_fst).add contDiffAt_snd)
    have hguard : Φ (w, s • t) ∈ cell.guard := hpt_guard_raw w hw s hs t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hphys, _, _⟩ := hsum_works w hw
    exact ((hphys (Φ (w, s • t)) hguard).2.comp (w, s • t) hΦ).of_le (by simp)
  obtain ⟨L_nn, hLip⟩ := exists_lipschitzOn_compact_of_contDiffAt rateMap hKbase_comp hrate_c1
  -- Refine Stage-A outputs, then construct Stage-B/C (`M_minus, c_U, M_U`) on `domI`!
  refine ⟨M_H_mat, (L_nn : ℝ), hMH_pos, L_nn.coe_nonneg, ?_, ?_, ?_⟩
  · intro z hz w hw scale hscale t ht α hα i l
    exact hMH_bd (w, (scale, t), α) ⟨hsum_mem z hz w hw, ⟨hscale, ht⟩, hα⟩ i l
  · intro z₁ z₂ hz₁ hz₂ w₁ w₂ hw₁ hw₂ s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂
    have hq₁ : (w₁, s₁ • t₁) ∈ K_base := ⟨hsum_mem z₁ hz₁ w₁ hw₁, ⟨(s₁, t₁), ⟨hs₁, ht₁⟩, rfl⟩⟩
    have hq₂ : (w₂, s₂ • t₂) ∈ K_base := ⟨hsum_mem z₂ hz₂ w₂ hw₂, ⟨(s₂, t₂), ⟨hs₂, ht₂⟩, rfl⟩⟩
    have hd := hLip.dist_le_mul (w₁, s₁ • t₁) hq₁ (w₂, s₂ • t₂) hq₂
    rw [Real.dist_eq, Prod.dist_eq] at hd
    have hmax : max (dist w₁ w₂) (dist (s₁ • t₁) (s₂ • t₂)) ≤ dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂) :=
      max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
    exact hd.trans (mul_le_mul_of_nonneg_left hmax L_nn.coe_nonneg)
  · intro I_row _hI0
    let invSet : Set Raw :=
      {w : Raw | ∃ R_inv : Out →L[ℝ] S, w.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row}
    let tube : Set Raw := sumTube ∩ invSet
    have hinv_closed : IsClosed invSet :=
      (isClosed_hasBoundedRightInverse (S := S) (Out := Out) I_row).preimage
        (continuous_fst.comp continuous_snd)
    have htube_comp : IsCompact tube := hsum_comp.inter_right hinv_closed
    have htube_sub : tube ⊆ sumTube := inter_subset_left
    have htube_onto : ∀ w ∈ tube, Function.Surjective w.2.1 := by
      rintro w ⟨_, R_inv, hcomp, _⟩ y
      refine ⟨R_inv y, ?_⟩
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L : Out →L[ℝ] Out ↦ L y) hcomp
    let domI := tube ×ˢ ((Icc (0 : ℝ) (r / 2) ×ˢ L_k) ×ˢ Icc (1 : ℝ) (1 + r / 2))
    have hdomI_comp : IsCompact domI :=
      htube_comp.prod ((isCompact_Icc.prod hL_comp).prod isCompact_Icc)
    have hdomI_sub : domI ⊆ dom := fun _ hp ↦ ⟨htube_sub hp.1, hp.2⟩
    let G_map : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun p ↦
        let pair := nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))
        p.2.2 • phaseRowGram pair.1 pair.2
    have hξ_I : ContinuousOn (fun p ↦ src.chart (1, cell.angle (ptOf p))) domI :=
      (src.chart.continuous.comp_continuousOn
        (continuousOn_const.prodMk (hsm_guard.2.2.2.continuousOn.comp hpt_cont hpt_guard))).mono hdomI_sub
    have hright_I (i : Fin 2) : ContinuousOn (fun p ↦ cell.right (ptOf p) i) domI :=
      ((hsm_guard.1 i).continuousOn.comp hpt_cont hpt_guard).mono hdomI_sub
    have hleft_I (i : Fin 2) : ContinuousOn (fun p ↦ cell.left (ptOf p) i) domI :=
      ((hsm_guard.2.1 i).continuousOn.comp hpt_cont hpt_guard).mono hdomI_sub
    have hα_I : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦ p.2.2) domI :=
      hα_cont.mono hdomI_sub
    have hG_cont : ContinuousOn G_map domI := by
      have htab_cont (i : Fin 2) :
          ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i) (cell.left (ptOf p))) domI := by
        have h1 : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i) (cell.left (ptOf p))).1) domI := by
          apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
          change ContinuousOn (fun p ↦ (eb.coord a) (contractionKernelCovectorOperator j.toLinearMap
            (cell.right (ptOf p) i) (cell.left (ptOf p) l))) domI
          exact (eb.coord a).toContinuousLinearMap.continuous.comp_continuousOn
            (((contractionKernelCovectorOperator j.toLinearMap).continuous.comp_continuousOn (hright_I i)).clm_apply
              (hleft_I l))
        have h2 : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
            (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2) (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i) (cell.left (ptOf p))).2) domI := by
          have hrinv_cont : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
              metricRowRightInverse met p.1.2.1) domI := by
            let projC : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → (S →L[ℝ] Out) := fun q ↦ q.1.2.1
            have hproj : Continuous projC :=
              continuous_fst.comp (continuous_snd.comp continuous_fst)
            exact fun p hp ↦
              (((metricRowRightInverse_smooth met hmet_pos (projC p) (htube_onto p.1 hp.1)).continuousAt).comp
                (hproj.continuousAt (x := p))).continuousWithinAt
          apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
          change ContinuousOn (fun p ↦ (mixedStressCovector j (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p) i)) (metricRowRightInverse met p.1.2.1 (p.1.2.2 (eb a) (cell.left (ptOf p) l)))) domI
          have hmix : ContinuousOn (fun p ↦ mixedStressCovector j (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p) i)) domI :=
            hξ_I.clm_comp ((contractionKernelCovectorOperator j.toLinearMap).continuous.comp_continuousOn (hright_I i))
          have hjet_app : ContinuousOn (fun p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) ↦
              p.1.2.2 (eb a) (cell.left (ptOf p) l)) domI :=
            ((continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn.clm_apply
              continuousOn_const).clm_apply (hleft_I l)
          exact hmix.clm_apply (hrinv_cont.clm_apply hjet_app)
        exact h1.prodMk h2
      have hpair_cont : ContinuousOn (fun p ↦
          nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))) domI := by
        have hopen (sel : (Matrix (Fin n) (Fin 2) ℝ × Matrix (Fin n) (Fin 2) ℝ) → Matrix (Fin n) (Fin 2) ℝ)
            (hsel : Continuous sel) :
            ContinuousOn (fun p ↦ openedRightTable (fun i ↦ sel (fullShapeJetTable j met eb (p.1.2.1, p.1.2.2)
              (src.chart (1, cell.angle (ptOf p))) (cell.right (ptOf p) i) (cell.left (ptOf p))))) domI := by
          apply continuousOn_pi.mpr; intro a; apply continuousOn_pi.mpr; intro l
          have h0 := (((continuous_apply l).comp (continuous_apply a)).comp hsel).comp_continuousOn (htab_cont 0)
          have h1 := (((continuous_apply l).comp (continuous_apply a)).comp hsel).comp_continuousOn (htab_cont 1)
          exact ((Complex.continuous_ofReal.comp_continuousOn h0).add
            ((continuousOn_const (c := Complex.I)).mul (Complex.continuous_ofReal.comp_continuousOn h1))).congr
            fun p _ ↦ by
              apply Complex.ext <;>
                simp [openedRightTable, physicalRightColumns, columnsOfRealImag,
                  Fintype.linearCombination_apply_single]
        exact (hopen Prod.fst continuous_fst).prodMk (hopen Prod.snd continuous_snd)
      have hent {α β : Type} (M_mat : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix α β ℂ)
          (hM : ContinuousOn M_mat domI) (i : α) (l : β) :
          ContinuousOn (fun p ↦ M_mat p i l) domI :=
        ((continuous_apply l).comp
          (continuous_apply i : Continuous fun M : Matrix α β ℂ ↦ M i)).comp_continuousOn hM
      have hgram_cont : ContinuousOn (fun p ↦
          phaseRowGram
            (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p)) (cell.left (ptOf p))).1
            (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
              (cell.right (ptOf p)) (cell.left (ptOf p))).2) domI := by
        have h1 := continuous_fst.comp_continuousOn hpair_cont
        have h2 := continuous_snd.comp_continuousOn hpair_cont
        have hconj {M_mat : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin n) (Fin 2) ℂ}
            (hM : ContinuousOn M_mat domI) : ContinuousOn (fun p ↦ (M_mat p)ᴴ) domI :=
          continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
            (Complex.continuous_conj.comp_continuousOn (hent (α := Fin n) (β := Fin 2) M_mat hM l i)).congr
              fun _ _ ↦ rfl
        have hmul {A_m : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin 2) (Fin n) ℂ}
            {B_m : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) → Matrix (Fin n) (Fin 2) ℂ}
            (hA : ContinuousOn A_m domI) (hB : ContinuousOn B_m domI) :
            ContinuousOn (fun p ↦ A_m p * B_m p) domI :=
          continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
            (continuousOn_finsetSum Finset.univ fun m _ ↦
              (hent (α := Fin 2) (β := Fin n) A_m hA i m).mul
                (hent (α := Fin n) (β := Fin 2) B_m hB m l)).congr fun p _ ↦ by
                  simp only [Matrix.mul_apply]; rfl
        have hdiff := (hmul (hconj h1) h2).sub (hmul (hconj h2) h1)
        exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
          ((continuousOn_const (c := (2 * Complex.I)⁻¹)).mul
            (hent (α := Fin 2) (β := Fin 2) _ hdiff i l)).congr fun p _ ↦ rfl
      exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun l ↦
        (hα_I.smul (hent (α := Fin 2) (β := Fin 2) _ hgram_cont i l)).congr fun _ _ ↦ rfl
    have hG_pos : MapsTo G_map domI {G : Matrix (Fin 2) (Fin 2) ℂ | G.PosDef} := fun p hp ↦ by
      have hp' : p ∈ dom := hdomI_sub hp
      have hpd : (phaseRowGram
          (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))).1
          (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
            (cell.right (ptOf p)) (cell.left (ptOf p))).2).PosDef := (hpt_phys p hp').2.2.2.2.2.2.1
      set G₀ := phaseRowGram
        (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))).1
        (nativePhysicalPair j met eb p.1.2.1 p.1.2.2 (src.chart (1, cell.angle (ptOf p)))
          (cell.right (ptOf p)) (cell.left (ptOf p))).2
      change (p.2.2 • G₀).PosDef
      apply Matrix.PosDef.of_dotProduct_mulVec_pos
      · ext a b
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
          Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.star_def, hpd.1.apply a b]
      · intro v hv
        have hvp := Complex.pos_iff.mp (hpd.dotProduct_mulVec_pos hv)
        have hmul : star v ⬝ᵥ ((p.2.2 • G₀) *ᵥ v) = (p.2.2 : ℂ) * (star v ⬝ᵥ (G₀ *ᵥ v)) := by
          simp only [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
        rw [hmul, Complex.pos_iff]
        refine ⟨?_, ?_⟩
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_pos (hα_pos p hp') hvp.1
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← hvp.2, mul_zero, zero_mul, add_zero]
    -- Compact extrema on `domI` for `M_minus`, `c_U`, `M_U`
    by_cases hne : domI.Nonempty
    · obtain ⟨p₁, hp₁, hmin₁⟩ := hdomI_comp.exists_isMinOn hne (spectralMinus_abs_continuousOn.comp hG_cont hG_pos)
      obtain ⟨p₂, hp₂, hmin₂⟩ := hdomI_comp.exists_isMinOn hne (det_div_trace_continuousOn.comp hG_cont hG_pos)
      obtain ⟨p₃, _, hmax₃⟩ := hdomI_comp.exists_isMaxOn hne (sqrt_trace_continuousOn.comp hG_cont hG_pos)
      have hMmin_pos : 0 < |spectralMinus ((G_map p₁ 0 1).im) (G_map p₁).det.re| :=
        abs_pos.mpr (spectralMinus_neg (Complex.pos_iff.mp (hG_pos hp₁).det_pos).1).ne
      have hcU_pos : 0 < (G_map p₂).det.re / ((G_map p₂ 0 0).re + (G_map p₂ 1 1).re) :=
        (posDef_two_by_two_quad_ge_det_div_trace (G_map p₂) (hG_pos hp₂)).1
      let M_U := max 1 (Real.sqrt ((G_map p₃ 0 0).re + (G_map p₃ 1 1).re))
      refine ⟨|spectralMinus ((G_map p₁ 0 1).im) (G_map p₁).det.re|,
        (G_map p₂).det.re / ((G_map p₂ 0 0).re + (G_map p₂ 1 1).re),
        M_U, hMmin_pos, hcU_pos, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      intro z hz w hw hinv scale hscale t ht α hα
      let p : Raw × ((ℝ × NativeMarkSource 96 cell.d) × ℝ) := (w, (scale, t), α)
      have hpI : p ∈ domI := ⟨⟨hsum_mem z hz w hw, hinv⟩, ⟨hscale, ht⟩, hα⟩
      have hGp : (G_map p).PosDef := hG_pos hpI
      refine ⟨spectralMinus_neg (Complex.pos_iff.mp hGp.det_pos).1,
        hmin₁ hpI,
        fun v ↦ ?_,
        (hmax₃ hpI).trans (le_max_right _ _)⟩
      have hquad := (posDef_two_by_two_quad_ge_det_div_trace (G_map p) hGp).2 v
      have hcLe : (G_map p₂).det.re / ((G_map p₂ 0 0).re + (G_map p₂ 1 1).re) ≤
          (G_map p).det.re / ((G_map p 0 0).re + (G_map p 1 1).re) := hmin₂ hpI
      exact (mul_le_mul_of_nonneg_right hcLe (sq_nonneg ‖v‖)).trans hquad
    · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun z hz w hw hinv scale hscale t ht α hα ↦ ?_⟩
      exact (hne ⟨(w, (scale, t), α), ⟨hsum_mem z hz w hw, hinv⟩, ⟨hscale, ht⟩, hα⟩).elim

end CellRatioAndTransport

section FiniteAggregation

/-- Aggregate any `[Fintype Idx]` family of two-stage ratio-Lipschitz + transport bounds into ONE
uniform Stage-A pair `(M_H_mat, L_ratio)` and ONE uniform Stage-B/C triple `I_row ↦ (M_minus, c_U, M_U)`. -/
theorem finite_halfRadius_ratio_and_transport_bounds {Idx : Type*} [Fintype Idx]
    (P : Idx → ℝ → ℝ → Prop)
    (Q : Idx → ℝ → ℝ → ℝ → ℝ → Prop)
    (hPmono : ∀ i mh₁ mh₂ lr₁ lr₂, mh₁ ≤ mh₂ → lr₁ ≤ lr₂ → P i mh₁ lr₁ → P i mh₂ lr₂)
    (hQmono : ∀ i I mm₁ mm₂ cu₁ cu₂ mu₁ mu₂,
      mm₂ ≤ mm₁ → cu₂ ≤ cu₁ → mu₁ ≤ mu₂ → Q i I mm₁ cu₁ mu₁ → Q i I mm₂ cu₂ mu₂)
    (hEach : ∀ i : Idx, ∃ mh lr : ℝ,
      0 < mh ∧ 0 ≤ lr ∧ P i mh lr ∧
      ∀ I : ℝ, 0 ≤ I → ∃ mm cu mu : ℝ, 0 < mm ∧ 0 < cu ∧ 0 < mu ∧ Q i I mm cu mu) :
    ∃ M_H_mat L_ratio : ℝ,
      0 < M_H_mat ∧ 0 ≤ L_ratio ∧
      (∀ i : Idx, P i M_H_mat L_ratio) ∧
      ∀ I : ℝ, 0 ≤ I → ∃ M_minus c_U M_U : ℝ, 0 < M_minus ∧ 0 < c_U ∧ 0 < M_U ∧
        ∀ i : Idx, Q i I M_minus c_U M_U := by
  classical
  choose mh lr hmh hlr hP hQ using hEach
  let M_H_mat : ℝ := 1 + ∑ i : Idx, mh i
  let L_ratio : ℝ := ∑ i : Idx, lr i
  have hmh_nn : 0 ≤ ∑ i : Idx, mh i := Finset.sum_nonneg fun i _ ↦ (hmh i).le
  have hlr_nn : 0 ≤ ∑ i : Idx, lr i := Finset.sum_nonneg fun i _ ↦ hlr i
  refine ⟨M_H_mat, L_ratio, by dsimp only [M_H_mat]; linarith, hlr_nn, ?_, ?_⟩
  · intro i
    exact hPmono i (mh i) M_H_mat (lr i) L_ratio
      ((Finset.single_le_sum (fun j _ ↦ (hmh j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      (Finset.single_le_sum (fun j _ ↦ hlr j) (Finset.mem_univ i))
      (hP i)
  · intro I hI
    choose mm cu mu hmm hcu hmu hQi using fun i : Idx ↦ hQ i I hI
    let M_minus : ℝ := if hne : (Finset.univ : Finset Idx).Nonempty then Finset.univ.inf' hne mm else 1
    let c_U : ℝ := if hne : (Finset.univ : Finset Idx).Nonempty then Finset.univ.inf' hne cu else 1
    let M_U : ℝ := 1 + ∑ i : Idx, mu i
    have hMmin_pos : 0 < M_minus := by
      dsimp only [M_minus]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hmm i
      · exact zero_lt_one
    have hcU_pos : 0 < c_U := by
      dsimp only [c_U]; split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hcu i
      · exact zero_lt_one
    have hmu_nn : 0 ≤ ∑ i : Idx, mu i := Finset.sum_nonneg fun i _ ↦ (hmu i).le
    refine ⟨M_minus, c_U, M_U, hMmin_pos, hcU_pos, by dsimp only [M_U]; linarith, fun i ↦ ?_⟩
    have hne : (Finset.univ : Finset Idx).Nonempty := ⟨i, Finset.mem_univ i⟩
    have hMmin_le : M_minus ≤ mm i := by
      dsimp only [M_minus]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le mm (Finset.mem_univ i)
    have hcU_le : c_U ≤ cu i := by
      dsimp only [c_U]; simp only [hne, ↓reduceDIte]; exact Finset.inf'_le cu (Finset.mem_univ i)
    have hMU_le : mu i ≤ M_U :=
      (Finset.single_le_sum (fun j _ ↦ (hmu j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    exact hQmono i I (mm i) M_minus (cu i) c_U (mu i) M_U hMmin_le hcU_le hMU_le (hQi i)

end FiniteAggregation

#print axioms exists_lipschitzOn_compact_of_contDiffAt
#print axioms posDef_two_by_two_quad_ge_det_div_trace
#print axioms cell_halfRadius_ratio_and_transport_bounds
#print axioms finite_halfRadius_ratio_and_transport_bounds

end CriticalEmbedding.Feedback.Neon2MainRatioLipschitz
