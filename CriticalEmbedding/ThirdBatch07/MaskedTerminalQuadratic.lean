import CriticalEmbedding.ThirdBatch07.TerminalQuadraticTensor
import CriticalEmbedding.ThirdBatch07.FourModeResidualPacketGram
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition
import CriticalEmbedding.ThirdBatch07.TransportedResidualGram

/-! # Quadratic discrepancy on the actual masked terminal position

Read the masked primitive on columns of the transported weak-fibre basis and
compare the quadratic update with the fast Gram on those same physical data.
-/

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
namespace CriticalEmbedding.ThirdBatch07.MaskedTerminalQuadratic
variable {n d N : ℕ} {ι κ : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

set_option synthInstance.maxHeartbeats 100000

private theorem id_budget (j : ℕ) (r : {w : ℝ // 0 < w}) (Ω W : Set D) :
    JetBudget j r Ω W (fun _ => ContinuousLinearMap.id ℝ F) 1 := by
  refine ⟨contDiffOn_const, zero_le_one, ?_⟩
  intro k _ x _
  cases k with
  | zero =>
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ F‖ ≤ 1)
  | succ k => simp [iteratedFDeriv_succ_const]

private theorem read_masked {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (e : OrthonormalBasis (Fin d) ℝ F) (k : Fin d) (m : D → ℝ) (R : D → F) (A : ℝ)
    (h : JetBudget J nativeScale O S (fun y => m y • R y) A) :
    JetBudget J nativeScale O S (fun y => m y * inner ℝ (e k) (R y)) A := by
  let L : F →L[ℝ] ℝ := innerSL ℝ (e k)
  have hL : ‖L‖ = 1 := (innerSL_apply_norm ℝ (e k)).trans (e.norm_eq_one k)
  have eq : (fun y => m y * inner ℝ (e k) (R y)) = L ∘ (fun y => m y • R y) := by
    funext y
    exact (real_inner_smul_right (e k) (R y) (m y)).symm
  rw [eq]
  refine ⟨L.contDiff.comp_contDiffOn h.1, h.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hb := L.norm_iteratedFDeriv_comp_left (h.1.contDiffAt (hO.mem_nhds (hSO hx))) hj'
  rw [hL, one_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (pow_nonneg nativeScale.property.le _)).trans (h.2.2 j hj x hx)

private theorem evaluated_column (J : ℕ) (O S Ω : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (c : D) (s r : {w : ℝ // 0 < w}) (hmap : Set.MapsTo (fun y : D => c+(s:ℝ) • y) O Ω)
    (T : D → F →L[ℝ] V) (P t : ℝ) (hs : (s:ℝ) ≤ (r:ℝ)) (ht : (s:ℝ)/(r:ℝ) ≤ t)
    (hT : JetBudget (J+1) r Ω ((fun y : D => c+(s:ℝ) • y) '' S) T P)
    (e : OrthonormalBasis (Fin d) ℝ F) (k : Fin d) :
    let col := fun y : D => T (c+(s:ℝ) • y) (e k)
    ContDiffOn ℝ (J+1 : ℕ) col O ∧ WeightedJetBound J nativeScale S col P ∧
      positiveJets J S col (t*P) := by
  intro col
  let T₀ := fun y : D => T (c+(s:ℝ) • y)
  have aff : ContDiff ℝ (J+1 : ℕ) (fun y : D => c+(s:ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have smooth : ContDiffOn ℝ (J+1 : ℕ) T₀ O := hT.1.comp aff.contDiffOn hmap
  have old := previous_width_positiveJets J S T c s r hs P hT.2.1
    (fun j hj y hy => hT.2.2 (j+1) (by omega) _ ⟨y, hy, rfl⟩)
  have fixed (j : ℕ) (hj : j ≤ J+1) (y : D) (hy : y ∈ S) :
      ‖iteratedFDeriv ℝ j col y‖ ≤ ‖iteratedFDeriv ℝ j T₀ y‖ := by
    have hj' : (j : ℕ∞ω) ≤ (J+1 : ℕ) := by exact_mod_cast hj
    simpa only [e.norm_eq_one, one_mul] using
      (norm_iteratedFDeriv_clm_apply_const (c := e k) (smooth.contDiffAt (hO.mem_nhds (hSO hy))) hj')
  have ratio : (s:ℝ)/(r:ℝ) ≤ 1 := (div_le_one r.property).2 hs
  have small := mul_le_mul_of_nonneg_right ht hT.2.1
  refine ⟨smooth.clm_apply contDiffOn_const, ⟨hT.2.1, ?_⟩, old.1.trans small, ?_⟩
  · intro j hj y hy
    have raw : ‖iteratedFDeriv ℝ j T₀ y‖ ≤ P := by
      cases j with
      | zero =>
        simpa only [T₀, pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          hT.2.2 0 (Nat.zero_le _) (c+(s:ℝ) • y) ⟨y, hy, rfl⟩
      | succ k => exact (old.2 k (by omega) y hy).trans (mul_le_of_le_one_left hT.2.1 ratio)
    simpa [nativeScale] using (fixed j (by omega) y hy).trans raw
  · intro j hj y hy
    exact (fixed (j+1) (by omega) y hy).trans ((old.2 j hj y hy).trans small)

private theorem expand_rows (I : Finset ι) (e : OrthonormalBasis (Fin d) ℝ F)
    (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V) (R : ι → D → F) :
    (fun y => ∑ i ∈ I, m i y • T i y (R i y)) =
      packetPosition (I ×ˢ (Finset.univ : Finset (Fin d)))
        (fun q y => m q.1 y * inner ℝ (e q.2) (R q.1 y)) (fun q y => T q.1 y (e q.2)) := by
  classical
  funext y
  simp only [packetPosition, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  have row := congrFun (TransportedResidualGram.masked_transport_packet_eq ({i} : Finset ι) e (T i) m R) y
  simpa only [packetPosition, Finset.sum_product, Finset.sum_singleton] using row

private theorem transfer_budget {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f g : D → Form} {K : ℝ} (hg : JetBudget J nativeScale O S g K)
    (he : ∀ x ∈ O, f x = g x) : JetBudget J nativeScale O S f K := by
  refine ⟨hg.1.congr he, hg.2.1, ?_⟩
  intro j hj x hx
  have near : f =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy using he y hy
  rw [(near.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

/-- Quadratic Gram discrepancy of one masked main packet, the native strong
donors and tangent correction. The rapid operator uses the same physical
data as the position, and the two old-background linear strains stay explicit. -/
theorem exists_masked_terminal_quadratic_fast_gram_budget
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ Λ ≥ (1 : ℝ), ∀ (M P R : ι → ℝ) (c : D) (s : {w : ℝ // 0 < w})
      (rm rT ru : ι → {w : ℝ // 0 < w}) (t : ℝ), (s : ℝ) ≤ 1 →
      0 ≤ t → t ≤ 1 →
      (∀ i ∈ I, (s : ℝ)/(rm i : ℝ) ≤ t ∧
        (s : ℝ)/(rT i : ℝ) ≤ t ∧ (s : ℝ)/(ru i : ℝ) ≤ t) →
      ∀ (O S : Set D) (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V)
        (u : ι → D → (Fin 2 → F) × (Fin 2 → F)) (angle : ι → ℝ)
        (L : Finset κ) (b : κ → D → ℝ) (Vd : κ → D → V) (B Q : κ → ℝ)
        (old tangent : D → V) (μ C Lt : ℝ),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      (∀ i ∈ I, JetBudget (J+1) (rm i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (m i) (M i)) →
      (∀ i ∈ I, JetBudget (J+1) (rT i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (T i) (P i)) →
      (∀ i ∈ I, JetBudget (J+1) (ru i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (u i) (R i)) →
      0 < μ → μ ≤ 1 → 1 ≤ C → DifferentiableOn ℝ old O →
      JetBudget (J+1) nativeScale O S tangent Lt →
      (∀ j ∈ L, JetBudget (J+1) nativeScale O S (b j) (B j)) →
      (∀ j ∈ L, ContDiffOn ℝ (J+1 : ℕ) (Vd j) O) →
      (∀ j ∈ L, ∀ x ∈ S, ‖Vd j x‖ ≤ 1) → (∀ j ∈ L, 0 ≤ Q j) →
      (∀ j ∈ L, positiveJets J S (Vd j) (t * Q j)) →
      (∀ y ∈ O, ∀ i ∈ I, ∀ j ∈ L,
        y ∈ tsupport (fun z => m i (c + (s : ℝ) • z)) → y ∈ tsupport (b j) →
        ∀ z : F, inner ℝ (T i (c + (s : ℝ) • y) z) (Vd j y) = 0) →
      let freq := fun k : Fin 2 => (k.val : ℤ) + 1
      let modes : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun (i : ι) (y : D) => angle i + nativePhase (φ i) c s y
      let pos := fun (y : D) => ∑ i ∈ I, m i (point y) • T i (point y)
        (harmonicPrimitive modes freq (u i (point y)).1 (u i (point y)).2 (θ i y))
      let fast := fun (y : D) => ∑ i ∈ I, (fderiv ℝ (φ i) (point y)).smulRight
        (m i (point y) • T i (point y)
          (harmonicPrimitiveVelocity modes freq (u i (point y)).1 (u i (point y)).2 (θ i y)))
      let main := μ • pos
      let strong := (μ/(2*C)) • packetPosition L b Vd
      let Z := main + strong + μ^2 • tangent
      let G := fun (Y : D → V) (y : D) => nativeChartGramForm (fderiv ℝ Y y)
      let oldMixed := fun (y : D) =>
        ((ContinuousLinearMap.toSesqForm (fderiv ℝ Z y)).comp (fderiv ℝ old y) : Form) +
        ((ContinuousLinearMap.toSesqForm (fderiv ℝ old y)).comp (fderiv ℝ Z y) : Form)
      let H := (2:ℝ)^J
      let H₁ := (2:ℝ)^(J+1)
      let W := ∑ i ∈ I, M i * P i * R i
      let Am := (d:ℝ) * Λ * W
      let B₀ := ∑ j ∈ L, B j
      let B₁ := ∑ j ∈ L, B j * Q j
      let Dp := B₀+B₁
      JetBudget J nativeScale O S
        (fun y => (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y) -
          nativeChartGramForm (fast y))
        (H^3*B₀^2/C^2 + t*H^3*(3*Am*Dp + 2*B₀*B₁ + B₁^2) +
          μ*H*(2*(H₁*(Am+Dp/2))*Lt + Lt^2) + Λ*t*W^2) := by
  classical
  obtain ⟨C₇, h₇, packet⟩ := FourModeResidualPacketGram.exists_residual_packet_fast_gram_comparison
    (d := d) (N := N) J I φ K Ω hK hΩ hKΩ hφ
  have finitePos (i : {i // i ∈ I}) :=
    MaskedFourModeFinitePosition.exists_masked_fourModePrimitive_finite_position_budget (d := d) (N := d)
      J (φ i) K Ω hK hΩ hKΩ (hφ i i.property)
  choose C₈ h₈ finiteRows using finitePos
  let Λ := 1+C₇+∑ i ∈ I.attach, C₈ i
  have sumPos := Finset.sum_nonneg (s := I.attach) (fun i _ => (h₈ i).le)
  have hΛ : 1 ≤ Λ := by dsimp only [Λ]; linarith
  have seven_le : C₇ ≤ Λ := by dsimp only [Λ]; linarith
  have eight_le (i : {i // i ∈ I}) : C₈ i ≤ Λ := by
    have small := Finset.single_le_sum (fun j _ => (h₈ j).le) (Finset.mem_attach I i)
    dsimp only [Λ]
    linarith
  refine ⟨Λ, hΛ, ?_⟩
  intro M P R c s rm rT ru t hs ht ht₁ ratios O S m T u angle L b Vd B Q old tangent μ C Lt
  intro hO hSO hmaps hobs hm hT hu hμ hμ₁ hC hold htang hb hV bV hQ dV horth
  intro freq modes point θ pos fast main strong Z G oldMixed H H₁ W Am B₀ B₁ Dp
  let basis := EuclideanSpace.basisFun (Fin d) ℝ
  let mask (i : ι) (y : D) := m i (point y)
  let move (i : ι) (y : D) := T i (point y)
  let wave (i : ι) (y : D) := harmonicPrimitive modes freq (u i (point y)).1 (u i (point y)).2 (θ i y)
  let rows := I ×ˢ (Finset.univ : Finset (Fin d))
  let coeff (q : ι × Fin d) (y : D) := mask q.1 y * inner ℝ (basis q.2) (wave q.1 y)
  let col (q : ι × Fin d) (y : D) := move q.1 y (basis q.2)
  let cost (q : ι × Fin d) := Λ * M q.1 * R q.1
  let colCost (q : ι × Fin d) := P q.1
  have widths (r : {w : ℝ // 0 < w}) (hr : (s:ℝ)/(r:ℝ) ≤ t) : (s:ℝ) ≤ (r:ℝ) := by
    simpa using (div_le_iff₀ r.property).mp (hr.trans ht₁)
  have positionEq : pos = packetPosition rows coeff col := expand_rows I basis mask move wave
  have hcoeff (q : ι × Fin d) (hq : q ∈ rows) :
      JetBudget (J+1) nativeScale O S (coeff q) (cost q) := by
    let i := q.1
    have hi : i ∈ I := (Finset.mem_product.mp hq).1
    have r := ratios i hi
    have field := finiteRows ⟨i, hi⟩ (M i) 1 (R i) c s (rm i) s (ru i) hs
      (widths _ r.1) le_rfl (widths _ r.2.2) O S (m i) (fun _ => ContinuousLinearMap.id ℝ F)
      (u i) hO hSO hmaps hobs (hm i hi) (id_budget (d := d) (J+1) s Ω _) (hu i hi) (angle i)
    have masked : JetBudget (J+1) nativeScale O S (fun y => mask i y • wave i y) (C₈ ⟨i, hi⟩*M i*R i) := by
      simpa only [mul_one, ContinuousLinearMap.id_apply] using field
    apply JetBudget.le (read_masked hO hSO basis q.2 (mask i) (wave i) _ masked)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (eight_le ⟨i, hi⟩) (hm i hi).2.1) (hu i hi).2.1
  have hcol (q : ι × Fin d) (hq : q ∈ rows) :=
    evaluated_column J O S Ω hO hSO c s (rT q.1) hmaps (T q.1) (P q.1) t
      (widths _ (ratios q.1 (Finset.mem_product.mp hq).1).2.1)
      (ratios q.1 (Finset.mem_product.mp hq).1).2.1 (hT q.1 (Finset.mem_product.mp hq).1) basis q.2
  have cross (y : D) (hy : y ∈ O) (q : ι × Fin d) (hq : q ∈ rows) (j : κ) (hj : j ∈ L)
      (hcy : y ∈ tsupport (coeff q)) (hby : y ∈ tsupport (b j)) :
      inner ℝ (col q y) (Vd j y) = 0 := by
    have sub : tsupport (coeff q) ⊆ tsupport (mask q.1) := tsupport_mul_subset_left
    exact horth y hy q.1 (Finset.mem_product.mp hq).1 j hj (sub hcy) hby (basis q.2)
  have costEq : (∑ q ∈ rows, cost q * colCost q) = Am := by
    dsimp only [rows, cost, colCost, Am, W]
    simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have quadratic : JetBudget J nativeScale O S
      (fun y => (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y - G main y))
      (H^3*B₀^2/C^2 + t*H^3*(3*Am*Dp + 2*B₀*B₁ + B₁^2) +
        μ*H*(2*(H₁*(Am+Dp/2))*Lt+Lt^2)) := by
    have q := TerminalQuadraticTensor.terminal_quadratic_divided_tensor_jets J O S hO hSO
      rows L coeff col b Vd cost colCost B Q old tangent μ C t Lt hμ hμ₁ hC ht ht₁ hold htang
      hcoeff (fun q hq => (hcol q hq).1) (fun q hq => (hcol q hq).2.1)
      (fun q hq => (hcol q hq).2.2) hb hV bV hQ dV cross
    simpa only [← positionEq, costEq] using q
  have rapid := packet M P R c s rm rT ru t hs ht ht₁ ratios O S m T u angle hO hSO hmaps hobs hm hT hu
  have comparison : JetBudget J nativeScale O S (fun y => G pos y - nativeChartGramForm (fast y))
      (Λ*t*W^2) := JetBudget.le rapid
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right seven_le ht) (sq_nonneg W))
  have smooth : ContDiffOn ℝ (J+1 : ℕ) pos O := by
    rw [positionEq]
    exact ContDiffOn.sum fun q hq => (hcoeff q hq).1.smul (hcol q hq).1
  apply transfer_budget hO hSO (JetBudget.add hO hSO quadratic comparison)
  intro y hy
  have normalized : (μ^2)⁻¹ • G main y = G pos y := by
    ext v w
    change (μ^2)⁻¹ * inner ℝ (fderiv ℝ (μ • pos) y v) (fderiv ℝ (μ • pos) y w) =
      inner ℝ (fderiv ℝ pos y v) (fderiv ℝ pos y w)
    rw [fderiv_const_smul ((smooth.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))]
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
    field_simp [hμ.ne'] <;> ring
  change (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y) - nativeChartGramForm (fast y) =
    (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y - G main y) + (G pos y - nativeChartGramForm (fast y))
  rw [show (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y - G main y) =
    (μ^2)⁻¹ • (G (old+Z) y - G old y - oldMixed y) - G pos y by rw [smul_sub, normalized]]
  abel

end CriticalEmbedding.ThirdBatch07.MaskedTerminalQuadratic
