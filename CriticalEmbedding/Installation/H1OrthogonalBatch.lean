import CriticalEmbedding.Installation.H1OrthogonalRows

/-! # Uniform frequency prices for overlapping normal rows on one patch

The fixed physical data and the prescribed metric determine compact bounds
for the old derivative and for the sums of the actual amplitude, phase and
normal-column costs. These choices precede all signed multipliers and fast
frequencies.
-/

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Installation
variable {n k N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Sum of the principal derivative prices, directly on a tangent vector of
the prescribed physical metric. -/
def batchPrincipalPrice (a φ : Fin k → M → ℝ) (x : M) (u : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  ∑ i, |a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x u|

/-- Compactness supplies the actual uniform row budgets before the phases
are evaluated at any fast frequency. No normal-direction independence is
required to obtain these upper bounds. -/
theorem exists_compact_row_prices (g : Reference.Draft.Metric n M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (a φ : Fin k → M → ℝ) (e : Fin k → Fin 2 → M → E N)
    (U K : Set M) (ho : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U)
    (ha : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (a i))
    (hφ : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (φ i))
    (he : ∀ i c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (e i c) U) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C > (0:ℝ), ∀ x ∈ K, ∀ u : TangentSpace 𝓘(ℝ,E n) x, ‖u‖ ≤ 1 →
      ‖mvfderiv 𝓘(ℝ,E n) P x u‖ ≤ C ∧ (∑ j, |a j x|) ≤ C ∧ batchPrincipalPrice a φ x u ≤ C ∧
      (∑ j, Reference.primitiveRemainderBound (a j) (e j 0) (e j 1) x u) ≤ C := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  have get {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : M → V)
      (h : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ u x) :=
    Reference.exists_bound_mvfderiv_on_compact hK u (fun x hx => (h x hx).of_le (by simp))
  obtain ⟨D,hD,hDP⟩ := get P (fun x _ => hP x)
  choose A hA using fun i => hK.exists_bound_of_continuousOn (ha i).continuous.continuousOn
  choose D₁ h₁ b₁ using fun i => get (a i) (fun x _ => ha i x)
  choose D₂ h₂ b₂ using fun i => get (φ i) (fun x _ => hφ i x)
  choose D₃ hE bE using fun i c => get (e i c) (fun _ hx => (he i c).contMDiffAt (ho.mem_nhds (hs hx)))
  let S (i : Fin k) := |A i| + |A i| * D₂ i + D₁ i + |A i| * (D₃ i 0+D₃ i 1)
  have hS (i : Fin k) : 0 ≤ S i :=
    add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (h₂ i))) (h₁ i))
      (mul_nonneg (abs_nonneg _) (add_nonneg (hE i 0) (hE i 1)))
  let C := D + (∑ i, S i) + 1
  have hall : 0 ≤ ∑ i, S i := Finset.sum_nonneg (fun i _ => hS i)
  have dC : D ≤ C := by dsimp [C]; linarith
  have sC : (∑ i, S i) ≤ C := by dsimp [C]; linarith
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro x hx u hu
  have val (i) : |a i x| ≤ |A i| := (hA i x hx).trans (le_abs_self _)
  have da (i) : |mvfderiv 𝓘(ℝ,E n) (a i) x u| ≤ D₁ i := (b₁ i x hx u).trans
    (mul_le_of_le_one_right (h₁ i) hu)
  have dφ (i) : |mvfderiv 𝓘(ℝ,E n) (φ i) x u| ≤ D₂ i := (b₂ i x hx u).trans
    (mul_le_of_le_one_right (h₂ i) hu)
  have de (i c) : ‖mvfderiv 𝓘(ℝ,E n) (e i c) x u‖ ≤ D₃ i c := (bE i c x hx u).trans
    (mul_le_of_le_one_right (hE i c) hu)
  have adot (i) : |a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x u| ≤ |A i| * D₂ i := by
    rw [abs_mul]
    exact mul_le_mul (val i) (dφ i) (abs_nonneg _) (abs_nonneg _)
  have rem (i) : Reference.primitiveRemainderBound (a i) (e i 0) (e i 1) x u ≤ D₁ i + |A i| * (D₃ i 0+D₃ i 1) :=
    add_le_add (da i) (mul_le_mul (val i) (add_le_add (de i 0) (de i 1)) (by positivity) (abs_nonneg _))
  have terms (i) : |a i x| ≤ S i ∧ |a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x u| ≤ S i ∧
      Reference.primitiveRemainderBound (a i) (e i 0) (e i 1) x u ≤ S i := by
    have h₃ : 0 ≤ |A i| * D₂ i := mul_nonneg (abs_nonneg _) (h₂ i)
    have h₄ : 0 ≤ |A i| * (D₃ i 0+D₃ i 1) := mul_nonneg (abs_nonneg _) (add_nonneg (hE i 0) (hE i 1))
    dsimp [S]
    exact ⟨by linarith [val i,h₁ i],by linarith [adot i,abs_nonneg (A i),h₁ i],
      by linarith [rem i,abs_nonneg (A i)]⟩
  exact ⟨(hDP x hx u).trans ((mul_le_of_le_one_right hD hu).trans dC),
    (Finset.sum_le_sum (fun i _ => (terms i).1)).trans sC,
    (Finset.sum_le_sum (fun i _ => (terms i).2.1)).trans sC,
    (Finset.sum_le_sum (fun i _ => (terms i).2.2)).trans sC⟩

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The actual amplitude and amplitude derivative in a slow remainder both
scale linearly with the same signed constant. -/
theorem primitiveRemainderBound_scaled (r : ℝ) (a : M → ℝ) (ha : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a)
    (e₁ e₂ : M → E N) (x : M) (u : TangentSpace 𝓘(ℝ,E n) x) :
    Reference.primitiveRemainderBound (fun y => r*a y) e₁ e₂ x u =
      |r| * Reference.primitiveRemainderBound a e₁ e₂ x u := by
  let L := r • ContinuousLinearMap.id ℝ ℝ
  have hder : mvfderiv 𝓘(ℝ,E n) (fun y => r*a y) x u = r*mvfderiv 𝓘(ℝ,E n) a x u := by
    change mvfderiv 𝓘(ℝ,E n) (L ∘ a) x u = _
    rw [mvfderiv_comp_apply x L.differentiableAt.mdifferentiableAt (ha.mdifferentiableAt (by simp)) u,
      mvfderiv_eq_fderiv,L.fderiv]
    rfl
  simp only [Reference.primitiveRemainderBound,hder,abs_mul]
  ring

private theorem rows_product_sum_le (w z : Fin k → ℝ) (c : ℝ)
    (hw : ∀ j, w j ≤ c) (hz : ∀ j, 0 ≤ z j) : (∑ j, w j*z j) ≤ c*(∑ j, z j) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hw j) (hz j))

/-- Outside all amplitude supports the complete batch equals the input map
on a neighborhood, irrespective of overlaps elsewhere. -/
theorem overlapping_batch_germ_outside (P : M → E N) (f : Fin k → ℝ)
    (a φ : Fin k → M → ℝ) (e : Fin k → Fin 2 → M → E N) (x : M) (hx : ∀ j, x ∉ tsupport (a j)) :
    horizontalH1Batch P f a φ e =ᶠ[𝓝 x] P := by
  have zero (j : Fin k) := Reference.primitiveCorrection_eventually_zero_of_notMem_tsupport
    (f j) (a j) (φ j) (e j 0) (e j 1) (hx j)
  filter_upwards [eventually_all.2 zero] with y hy
  change P y + ∑ j, Reference.primitiveCorrection (f j) (a j) (φ j) (e j 0) (e j 1) y = P y
  simp [hy]

/-- A single price for all signed multipliers and all independent large
frequencies. All supports can coincide inside U. The full C0 and mixed
Gram errors decrease with the common frequency floor; the C1 cost scales
with the common multiplier ceiling. -/
theorem exists_overlapping_orthogonal_batch_budget [CompactSpace M] (g : Reference.Draft.Metric n M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (a φ : Fin k → M → ℝ) (e : Fin k → Fin 2 → M → E N)
    (U : Set M) (ho : IsOpen U) (hs : ∀ i, tsupport (a i) ⊆ U)
    (ha : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (a i))
    (hφ : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (φ i))
    (he : ∀ i c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (e i c) U)
    (hcols : ∀ x ∈ U, (∀ j c, e j c x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x) ∧
      Orthonormal ℝ (fun jc : Fin k × Fin 2 => e jc.1 jc.2 x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ C > (0:ℝ), ∀ L ≥ (1:ℝ), ∀ f : Fin k → ℝ, (∀ j, L ≤ f j) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ l : Fin k → ℝ, (∀ j, |l j| ≤ ρ) →
      let Q := horizontalH1Batch P f (fun j y => l j*a j y) φ e
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q ∧
      ∀ x (v w : TangentSpace 𝓘(ℝ,E n) x), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        ‖Q x-P x‖ ≤ (ρ/L)*C ∧
        ‖mvfderiv 𝓘(ℝ,E n) Q x v - mvfderiv 𝓘(ℝ,E n) P x v‖ ≤ ρ*C ∧
        |inducedMetric (I := 𝓘(ℝ,E n)) Q x v w - inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
          signedBatchSquareForm l a φ x v w| ≤ (ρ/L)*C := by
  classical
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let K := ⋃ j, tsupport (a j)
  have hK : IsCompact K := isCompact_iUnion (fun j => HasCompactSupport.of_compactSpace (a j))
  have hKU : K ⊆ U := iUnion_subset hs
  obtain ⟨D,hD,cost⟩ := exists_compact_row_prices g P hP a φ e U K ho hK hKU ha hφ he
  let C := 2*D+5*D^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hDC : D ≤ C := by dsimp [C]; nlinarith [sq_nonneg D]
  have h2C : 2*D ≤ C := by dsimp [C]; nlinarith [sq_nonneg D]
  have h5C : 5*D^2 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro L hL f hf ρ hρ hρ1 l hl Q
  let A (j : Fin k) (y : M) := l j*a j y
  have hA (j : Fin k) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (A j) :=
    (l j • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp (ha j)
  have hsub (j : Fin k) : tsupport (A j) ⊆ tsupport (a j) := tsupport_mul_subset_right
  have hsA (j) := (hsub j).trans (hs j)
  let Z (j : Fin k) := Reference.primitiveCorrection (f j) (A j) (φ j) (e j 0) (e j 1)
  have reg (j : Fin k) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (Z j) :=
    Reference.contMDiff_primitiveCorrection_of_tsupport _ _ _ _ _ (fun y _ => hA j y) (fun y _ => hφ j y)
      (fun _ hy => (he j 0).contMDiffAt (ho.mem_nhds (hsA j hy))) (fun _ hy => (he j 1).contMDiffAt (ho.mem_nhds (hsA j hy)))
  refine ⟨hP.add (contMDiff_finsetSum (fun i _ => reg i)),?_⟩
  intro x v w hv hw
  let q := ρ/L
  have hLp : 0 < L := by linarith
  have hfp (j) : 0 < f j := hLp.trans_le (hf j)
  have hq : 0 ≤ q := div_nonneg hρ hLp.le
  have hqρ : q ≤ ρ := (div_le_iff₀ hLp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hL hρ])
  have hq1 : q ≤ 1 := hqρ.trans hρ1
  have ratio (j) : |(f j)⁻¹| * |l j| ≤ q := by
    rw [abs_of_pos (inv_pos.mpr (hfp j))]
    calc
      _ ≤ L⁻¹*ρ := mul_le_mul (inv_anti₀ hLp (hf j)) (hl j) (abs_nonneg _) (inv_nonneg.mpr hLp.le)
      _ = _ := by dsimp [q]; ring
  by_cases hx : x ∈ K
  · have hxU := hKU hx
    obtain ⟨hperp,orth⟩ := hcols x hxU
    let J := batchPrincipalJet (n := n) P f A φ e x
    let R := batchSlowJet (n := n) f A φ e x
    let B := batchSlowPrice (n := n) f A e x
    let V (j : Fin k) := Reference.primitiveTangent (f j*φ j x) (e j 0 x) (e j 1 x)
    have hV : Orthonormal ℝ V := orthonormal_primitive_tangents (fun j c => e j c x) _ orth
    have lead (u : TangentSpace 𝓘(ℝ,E n) x) (hu : ‖u‖ ≤ 1) :
        ‖∑ j, (A j x * mvfderiv 𝓘(ℝ,E n) (φ j) x u) • V j‖ ≤ ρ*D := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ = ∑ j, |l j| * |a j x * mvfderiv 𝓘(ℝ,E n) (φ j) x u| := by
          apply Finset.sum_congr rfl
          intro j _
          simp [A,norm_smul,Real.norm_eq_abs,hV.norm_eq_one,mul_assoc,abs_mul]
        _ ≤ ρ*(∑ j, |a j x * mvfderiv 𝓘(ℝ,E n) (φ j) x u|) := rows_product_sum_le _ _ _ hl (fun _ => abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (cost x hx u hu).2.2.1 hρ
    have hJ (u : TangentSpace 𝓘(ℝ,E n) x) (hu : ‖u‖ ≤ 1) : ‖J u‖ ≤ 2*D := by
      refine (norm_add_le _ _).trans ((add_le_add (cost x hx u hu).1 (lead u hu)).trans ?_)
      nlinarith [mul_le_of_le_one_left hD.le hρ1]
    have hB (u : TangentSpace 𝓘(ℝ,E n) x) (hu : ‖u‖ ≤ 1) : B u ≤ q*D := by
      let D₀ (j : Fin k) := Reference.primitiveRemainderBound (a j) (e j 0) (e j 1) x u
      have hd0 (j : Fin k) : 0 ≤ D₀ j := by dsimp [D₀,Reference.primitiveRemainderBound]; positivity
      calc
        B u = ∑ j, (|(f j)⁻¹| * |l j|) * D₀ j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show Reference.primitiveRemainderBound (A j) (e j 0) (e j 1) x u = |l j| * D₀ j from
            primitiveRemainderBound_scaled (l j) _ (ha j) _ _ x u,mul_assoc]
        _ ≤ q*(∑ j, D₀ j) := rows_product_sum_le _ _ _ ratio hd0
        _ ≤ _ := mul_le_mul_of_nonneg_left (cost x hx u hu).2.2.2 hq
    have remain (u) : ‖R u‖ ≤ B u := norm_batchSlowJet_le f A φ e x orth u
    have hval : ‖Q x - P x‖ ≤ q*C := by
      change ‖P x + (∑ j, Z j x) - P x‖ ≤ _
      rw [add_sub_cancel_left]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ = ∑ j, (|(f j)⁻¹| * |l j|) * |a j x| := by
          apply Finset.sum_congr rfl
          intro j _
          have pair : Orthonormal ℝ (fun c : Fin 2 => e j c x) := orth.comp (fun c : Fin 2 => (j,c)) (fun _ _ h => congrArg Prod.snd h)
          have val := scaled_primitive_position_exact (fun _ : M => 0) (a j) (φ j) (e j) (l j) (f j) (hfp j) x pair
          simpa [Z,A,abs_mul,abs_inv,abs_of_pos (hfp j),div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using val
        _ ≤ q*(∑ j, |a j x|) := rows_product_sum_le _ _ _ ratio (fun _ => abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left ((cost x hx v hv).2.1.trans hDC) hq
    refine ⟨hval,?_,?_⟩
    · have der := mvfderiv_horizontalH1Batch P hP f (fun j => (hfp j).ne') A φ e U ho hsA hA hφ he x hxU v
      change mvfderiv 𝓘(ℝ,E n) Q x v = mvfderiv 𝓘(ℝ,E n) P x v +
        (∑ j, (A j x * mvfderiv 𝓘(ℝ,E n) (φ j) x v) • V j) + R v at der
      rw [der,add_assoc,add_sub_cancel_left]
      refine (norm_add_le _ _).trans ((add_le_add (lead v hv) ((remain v).trans (hB v hv))).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_right hqρ hD.le,mul_le_mul_of_nonneg_left h2C hρ]
    · have err := (overlapping_primitive_gram P hP f (fun j => (hfp j).ne') A φ e U ho hsA hA hφ he x hxU hperp orth v w).2
      have form : signedBatchSquareForm (fun _ => 1) A φ x v w = signedBatchSquareForm l a φ x v w := by simp [signedBatchSquareForm,A]
      rw [form] at err
      refine err.trans ?_
      have b0 (u) : 0 ≤ B u := (norm_nonneg _).trans (remain u)
      have c1 := mul_le_mul (hJ v hv) (hB w hw) (b0 w) (by positivity : 0 ≤ 2*D)
      have c2 := mul_le_mul (hB v hv) (hJ w hw) (norm_nonneg _) (mul_nonneg hq hD.le)
      have c3 := mul_le_mul (hB v hv) ((hB w hw).trans (mul_le_of_le_one_left hD.le hq1)) (b0 w) (mul_nonneg hq hD.le)
      change ‖J v‖*B w + B v*‖J w‖ + B v*B w ≤ q*C
      nlinarith [mul_le_mul_of_nonneg_left h5C hq]
  · have hoff (j) : x ∉ tsupport (a j) := fun h => hx (mem_iUnion.mpr ⟨j,h⟩)
    have off : Q =ᶠ[𝓝 x] P := overlapping_batch_germ_outside P f A φ e x (fun j h => hoff j (hsub j h))
    have hdiff := horizontal_derivative_of_germ off (n := n)
    have hg : inducedMetric (I := 𝓘(ℝ,E n)) Q x v w = inducedMetric (I := 𝓘(ℝ,E n)) P x v w := by
      change inner ℝ (mvfderiv 𝓘(ℝ,E n) Q x v) (mvfderiv 𝓘(ℝ,E n) Q x w) = _
      rw [hdiff]
      rfl
    have sq : signedBatchSquareForm l a φ x v w = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [image_eq_zero_of_notMem_tsupport (hoff j)]
    rw [off.self_of_nhds,hdiff,hg,sq]
    simp only [sub_self,norm_zero,abs_zero]
    exact ⟨mul_nonneg hq hC.le,mul_nonneg hρ hC.le,mul_nonneg hq hC.le⟩

#print axioms exists_compact_row_prices
#print axioms primitiveRemainderBound_scaled
#print axioms overlapping_batch_germ_outside
#print axioms exists_overlapping_orthogonal_batch_budget
end CriticalEmbedding.Installation
