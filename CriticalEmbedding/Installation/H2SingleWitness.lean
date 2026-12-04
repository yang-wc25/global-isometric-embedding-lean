import CriticalEmbedding.Installation.MetricDebit
import CriticalEmbedding.Reference.Checks.Inventory
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # One horizontal placement for a selected debit and accuracy

The horizontal approximation contract is an upstream hypothesis. Its two
constants precede the debit family and the eventual accuracy in this
application. All estimates refer to one smooth horizontal immersion.
-/

noncomputable section
open Set Bundle Manifold Topology
open scoped ContDiff
open GlobalEmbedding.Paper (inducedMetric)

namespace CriticalEmbedding.Installation
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Apply H2 once at the selected amplitude and accuracy. The last estimate
compares the actual derivatives of the chosen immersion and the fixed C¹
reference, in the same horizontal space of dimension `2*n-1`. -/
theorem horizontalWitness_for_debit_family (g' : Reference.Draft.Metric n M)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) (K : ℝ) (hK : 0 ≤ K) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
      ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
      0 < A → A < A₀ → K * A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
      (∀ x v, |H A x v v| ≤ K * A^2 * g'.inner x v v) →
      ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) u x)) ∧
        (∀ x (v : TangentSpace 𝓘(ℝ, E n) x), v ≠ 0 →
          let e := g'.inner x v v - H A x v v - inducedMetric (I := 𝓘(ℝ, E n)) u x v v
          0 < e ∧ e < η * g'.inner x v v) ∧
        (∀ x, ‖u x - f x‖ ≤ C * A) ∧
        (∀ x (v : TangentSpace 𝓘(ℝ, E n) x),
          ‖mvfderiv 𝓘(ℝ, E n) u x v - mvfderiv 𝓘(ℝ, E n) f x v‖ ^ 2 ≤
            (C*A)^2 * g'.inner x v v) := by
  obtain ⟨A₀, C, hA₀, hC, happ⟩ := hH2 K hK
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hρ hSmooth hBound η hη
  have hρ₀ : 0 ≤ K * A^2 := mul_nonneg hK (sq_nonneg A)
  let t := metricSubDebit g' (H A) hSmooth hρ₀ hρ hBound
  obtain ⟨u, hu, hinj, herr, hpos, hder⟩ :=
    happ A hA hsmall t (metricSubDebit_relative_bound g' (H A) hSmooth hρ₀ hρ hBound) η hη
  refine ⟨u, hu, hinj, herr, hpos, ?_⟩
  intro x v
  have hu' := (hu x).mdifferentiableAt (by simp)
  have hf' := (hf.1 x).mdifferentiableAt (by simp)
  have h := hder x v
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (u - f) x v)
    (mvfderiv 𝓘(ℝ, E n) (u - f) x v) ≤ _ at h
  simpa only [mvfderiv_sub hu' hf', sub_apply, real_inner_self_eq_norm_sq] using h

section HeightGraph


variable {m q N : ℕ}

/-- Concatenate two Euclidean coordinate blocks by the standard indexing of
`Fin m ⊕ Fin q`. The equality identifies their sum with the prescribed size. -/
private def blockIsometry (h : m + q = N) :
    WithLp 2 (E m × E q) ≃ₗᵢ[ℝ] E N :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin q => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.trans (finCongr h)))

private def joinBlocks (h : m + q = N) : E m × E q →L[ℝ] E N :=
  (blockIsometry h).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (E m) (E q)).symm.toContinuousLinearMap

private def horizontalBlock (h : m + q = N) : E m →L[ℝ] E N :=
  (joinBlocks h).comp (ContinuousLinearMap.inl ℝ (E m) (E q))

private def verticalBlock (h : m + q = N) (δ : ℝ) : E q →L[ℝ] E N :=
  (joinBlocks h).comp (δ • ContinuousLinearMap.inr ℝ (E m) (E q))

/-- The horizontal map and the fixed scaled vertical height in the original
two coordinate blocks, TeX 317. -/
def initialHeightGraph (h : m + q = N) (δ : ℝ) (u : M → E m) (b : M → E q) :
    M → E N :=
  ((horizontalBlock h) ∘ u) + ((verticalBlock h δ) ∘ b)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
theorem initialHeightGraph_contMDiff (h : m + q = N) (δ : ℝ)
    {u : M → E m} {b : M → E q}
    (hu : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ u)
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E q) ∞ b) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ (initialHeightGraph h δ u b) :=
  ((horizontalBlock h).contMDiff.comp hu).add ((verticalBlock h δ).contMDiff.comp hb)

private theorem joinBlocks_pairing (h : m + q = N) (a c : E m × E q) :
    inner ℝ (joinBlocks h a) (joinBlocks h c) =
      inner ℝ a.1 c.1 + inner ℝ a.2 c.2 := by
  change inner ℝ (blockIsometry h (WithLp.toLp 2 a)) (blockIsometry h (WithLp.toLp 2 c)) = _
  rw [LinearIsometryEquiv.inner_map_map]
  rfl

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem postcompose_mvfderiv_apply {k l : ℕ}
    (A : E k →L[ℝ] E l) {u : M → E k} (x : M)
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E k) u x)
    (v : TangentSpace 𝓘(ℝ, E n) x) :
    mvfderiv 𝓘(ℝ, E n) (A ∘ u) x v = A (mvfderiv 𝓘(ℝ, E n) u x v) := by
  rw [mvfderiv_comp_apply x A.differentiableAt.mdifferentiableAt hu v,
    mvfderiv_eq_fderiv, A.fderiv]
  rfl

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem initialHeightGraph_mvfderiv (h : m + q = N) (δ : ℝ)
    {u : M → E m} {b : M → E q} (x : M)
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)
    (v : TangentSpace 𝓘(ℝ, E n) x) :
    mvfderiv 𝓘(ℝ, E n) (initialHeightGraph h δ u b) x v =
      joinBlocks h (mvfderiv 𝓘(ℝ, E n) u x v, δ • mvfderiv 𝓘(ℝ, E n) b x v) := by
  have hu' := (horizontalBlock h).differentiableAt.mdifferentiableAt.comp x hu
  have hb' := (verticalBlock h δ).differentiableAt.mdifferentiableAt.comp x hb
  rw [initialHeightGraph, mvfderiv_add hu' hb', add_apply,
    postcompose_mvfderiv_apply _ x hu, postcompose_mvfderiv_apply _ x hb]
  change joinBlocks h _ + joinBlocks h _ = joinBlocks h _
  rw [← map_add]
  apply congrArg
  simp

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- The true Gram of the global height graph includes the two block Grams on
the same pair of tangent vectors. -/
theorem initialHeightGraph_gram (h : m + q = N) (δ : ℝ)
    {u : M → E m} {b : M → E q} (x : M)
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    inducedMetric (I := 𝓘(ℝ, E n)) (initialHeightGraph h δ u b) x v w =
      inducedMetric (I := 𝓘(ℝ, E n)) u x v w + δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w := by
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (initialHeightGraph h δ u b) x v)
    (mvfderiv 𝓘(ℝ, E n) (initialHeightGraph h δ u b) x w) =
    inner ℝ (mvfderiv 𝓘(ℝ, E n) u x v) (mvfderiv 𝓘(ℝ, E n) u x w) +
      δ^2 * inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x w)
  rw [initialHeightGraph_mvfderiv h δ x hu hb, initialHeightGraph_mvfderiv h δ x hu hb,
    joinBlocks_pairing]
  simp [real_inner_smul_left, real_inner_smul_right, pow_two, mul_assoc]

/-- In exactly the critical target the original metric residual of the height
graph is the residual of the horizontal part for the reduced metric. -/
theorem initialHeightGraph_originalResidual (hq : (2*n-1) + q = criticalDim n) (δ : ℝ)
    (g g' : Reference.Draft.Metric n M) {u : M → E (2*n-1)} {b : M → E q}
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w)
    (x : M) (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    originalResidual g (initialHeightGraph hq δ u b) x v w =
      g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w := by
  change g.inner x v w - inducedMetric _ x v w = _
  rw [initialHeightGraph_gram hq δ x hu hb, hbase]
  ring


private theorem joinBlocks_injective (h : m + q = N) : Function.Injective (joinBlocks h) :=
  (blockIsometry h).injective.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (E m) (E q)).symm.injective

omit [TopologicalSpace M] in
private theorem initialHeightGraph_apply (h : m + q = N) (δ : ℝ)
    (u : M → E m) (b : M → E q) (x : M) :
    initialHeightGraph h δ u b x = joinBlocks h (u x, δ • b x) := by
  change joinBlocks h _ + joinBlocks h _ = joinBlocks h _
  rw [← map_add]
  apply congrArg
  change (u x, 0) + δ • (0, b x) = (u x, δ • b x)
  ext <;> simp

omit [TopologicalSpace M] in
/-- Injectivity is supplied by the actual height coordinates. -/
theorem initialHeightGraph_injective (h : m + q = N) {δ : ℝ} (hδ : δ ≠ 0)
    (u : M → E m) {b : M → E q} (hb : Function.Injective b) :
    Function.Injective (initialHeightGraph h δ u b) := by
  intro x y hxy
  simp only [initialHeightGraph_apply] at hxy
  have he := congrArg Prod.snd (joinBlocks_injective h hxy)
  have he' := congrArg (fun z : E q => δ⁻¹ • z) he
  apply hb
  simpa [smul_smul, hδ] using he'

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- Horizontal immersion gives immersion of the same global graph. -/
theorem initialHeightGraph_mfderiv_injective (h : m + q = N) (δ : ℝ)
    {u : M → E m} {b : M → E q} (x : M)
    (hu : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)
    (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E q) b x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) u x)) :
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) (initialHeightGraph h δ u b) x) := by
  intro v w hvw
  change mvfderiv 𝓘(ℝ, E n) (initialHeightGraph h δ u b) x v =
    mvfderiv 𝓘(ℝ, E n) (initialHeightGraph h δ u b) x w at hvw
  simp only [initialHeightGraph_mvfderiv h δ x hu hb] at hvw
  exact hi (congrArg Prod.fst (joinBlocks_injective h hvw))

/-- The original height retains its first coordinates in the vertical block.
The remaining vertical coordinates are identically zero. -/
def padHeight {d q : ℕ} (hd : d ≤ q) (b : M → E d) : M → E q :=
  (horizontalBlock (Nat.add_sub_of_le hd)) ∘ b

omit [TopologicalSpace M] in
private theorem padHeight_injective {d q : ℕ} (hd : d ≤ q)
    {b : M → E d} (hb : Function.Injective b) : Function.Injective (padHeight hd b) := by
  intro x y he
  apply hb
  exact congrArg Prod.fst (joinBlocks_injective (Nat.add_sub_of_le hd) he)

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
private theorem padHeight_gram {d q : ℕ} (hd : d ≤ q)
    {b : M → E d} (x : M) (hb : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E d) b x)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    inducedMetric (I := 𝓘(ℝ, E n)) (padHeight hd b) x v w =
      inducedMetric (I := 𝓘(ℝ, E n)) b x v w := by
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) ((horizontalBlock (Nat.add_sub_of_le hd)) ∘ b) x v)
    (mvfderiv 𝓘(ℝ, E n) ((horizontalBlock (Nat.add_sub_of_le hd)) ∘ b) x w) = _
  rw [postcompose_mvfderiv_apply _ x hb, postcompose_mvfderiv_apply _ x hb]
  change inner ℝ (joinBlocks (Nat.add_sub_of_le hd) _) (joinBlocks (Nat.add_sub_of_le hd) _) = _
  rw [joinBlocks_pairing]
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) b x v) (mvfderiv 𝓘(ℝ, E n) b x w) +
    inner ℝ (0 : E (q-d)) 0 = _
  rw [inner_zero_left, add_zero]
  rfl

private abbrev heightRoom (n : ℕ) := (n-2)*(n-1)/2
private theorem fullSize {n : ℕ} (hn : 7 ≤ n) : (2*n-1) + heightRoom n = criticalDim n :=
  (Reference.Phase1Check.reference_inventory n hn).1
private theorem roomForHeight {n : ℕ} (hn : 7 ≤ n) : 2*n+1 ≤ heightRoom n :=
  (Reference.Phase1Check.reference_inventory n hn).2.2.1

/-- Keep the original Whitney height inside the critical target. -/
def initialCriticalGraph (hn : 7 ≤ n) (δ : ℝ) (u : M → E (2*n-1)) (b : M → E (2*n+1)) :
    M → E (criticalDim n) :=
  initialHeightGraph (fullSize hn) δ u (padHeight (roomForHeight hn) b)


private theorem joinBlocks_snd_le (h : m + q = N) (z : E m × E q) :
    ‖z.2‖ ≤ ‖joinBlocks h z‖ := by
  change ‖z.2‖ ≤ ‖blockIsometry h (WithLp.toLp 2 z)‖
  rw [LinearIsometryEquiv.norm_map]
  exact WithLp.norm_snd_le (E m) (WithLp.toLp 2 z)

private theorem joinBlocks_fst_le (h : m + q = N) (z : E m × E q) :
    ‖z.1‖ ≤ ‖joinBlocks h z‖ := by
  change ‖z.1‖ ≤ ‖blockIsometry h (WithLp.toLp 2 z)‖
  rw [LinearIsometryEquiv.norm_map]
  exact WithLp.norm_fst_le (E m) (WithLp.toLp 2 z)

omit [TopologicalSpace M] in
private theorem padHeight_sub_lower {d q : ℕ} (hd : d ≤ q)
    (b : M → E d) (x y : M) :
    ‖b x - b y‖ ≤ ‖padHeight hd b x - padHeight hd b y‖ := by
  let h := Nat.add_sub_of_le hd
  change ‖b x - b y‖ ≤ ‖horizontalBlock h (b x) - horizontalBlock h (b y)‖
  rw [← (horizontalBlock h).map_sub]
  exact joinBlocks_fst_le h (b x - b y, 0)

omit [TopologicalSpace M] in
private theorem initialHeightGraph_height_lower (h : m + q = N) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : M → E m) (b : M → E q) (x y : M) :
    δ * ‖b x - b y‖ ≤ ‖initialHeightGraph h δ u b x - initialHeightGraph h δ u b y‖ := by
  rw [initialHeightGraph_apply, initialHeightGraph_apply, ← (joinBlocks h).map_sub]
  calc
    δ * ‖b x - b y‖ = ‖δ • b x - δ • b y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
    _ ≤ _ := joinBlocks_snd_le h ((u x, δ • b x) - (u y, δ • b y))

omit [TopologicalSpace M] in
/-- Orthogonal projection onto the prescribed height coordinates recovers a
global two-point lower bound, independently of the horizontal placement. -/
theorem initialCriticalGraph_height_lower (hn : 7 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : M → E (2*n-1)) (b : M → E (2*n+1)) (x y : M) :
    δ * ‖b x - b y‖ ≤ ‖initialCriticalGraph hn δ u b x - initialCriticalGraph hn δ u b y‖ := by
  exact (mul_le_mul_of_nonneg_left (padHeight_sub_lower (roomForHeight hn) b x y) hδ).trans
    (initialHeightGraph_height_lower (fullSize hn) hδ u (padHeight (roomForHeight hn) b) x y)

omit [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] in
/-- Both quantitative separation margins scale with the same positive height,
including when there are different connected components. -/
theorem initialCriticalGraph_heightMargins (hn : 7 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (u : M → E (2*n-1)) {b : M → E (2*n+1)} {d : M → M → ℝ} {cb db : ℝ}
    (h : Reference.Draft.heightMargins b d cb db) :
    Reference.Draft.heightMargins (initialCriticalGraph hn δ u b) d (δ*cb) (δ*db) := by
  obtain ⟨hcb, hdb, hsep, hsame, hdiff⟩ := h
  refine ⟨mul_pos hδ hcb, mul_pos hδ hdb, hsep, ?_, ?_⟩
  · intro x y hy
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hsame x y hy) hδ.le).trans
      (initialCriticalGraph_height_lower hn hδ.le u b x y)
  · intro x y hy
    exact (mul_le_mul_of_nonneg_left (hdiff x y hy) hδ.le).trans
      (initialCriticalGraph_height_lower hn hδ.le u b x y)

/-- For a fixed height and reference metric, H2 supplies a single smooth
horizontal immersion. Its physical height graph is embedded and its original
residual differs from the selected mean debit by the same strict error. -/
theorem initialCriticalGraph_singleWitness [CompactSpace M] (hn : 7 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (b : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b) (hbInj : Function.Injective b)
    (g g' : Reference.Draft.Metric n M)
    (hbase : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w)
    (f : M → E (2*n-1)) (hf : Reference.Draft.c1Realizes g' f)
    (hH2 : Reference.Draft.approximationContract g' f) (K : ℝ) (hK : 0 ≤ K) :
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
      ∀ H : ℝ → Phase1.CovariantTwoTensorField n M, ∀ A : ℝ,
      0 < A → A < A₀ → K * A^2 < 1 → Phase1.IsSmoothSymmetricTensor (H A) →
      (∀ x v, |H A x v v| ≤ K * A^2 * g'.inner x v v) →
      ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) u x)) ∧
        (∀ x, ‖u x - f x‖ ≤ C * A) ∧
        (∀ x (v : TangentSpace 𝓘(ℝ, E n) x),
          ‖mvfderiv 𝓘(ℝ, E n) u x v - mvfderiv 𝓘(ℝ, E n) f x v‖^2 ≤
            (C*A)^2 * g'.inner x v v) ∧
        let F := initialCriticalGraph hn δ u b
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
        (∀ x v w, originalResidual g F x v w =
          g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w) ∧
        (∀ x v, v ≠ 0 →
          let e := originalResidual g F x v v - H A x v v
          0 < e ∧ e < η * g'.inner x v v) := by
  obtain ⟨A₀, C, hA₀, hC, happ⟩ := horizontalWitness_for_debit_family g' f hf hH2 K hK
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hρ hSmooth hBound η hη
  obtain ⟨u, hu, hi, herr, hpos, hder⟩ := happ H A hA hsmall hρ hSmooth hBound η hη
  let b' := padHeight (roomForHeight hn) b
  have hb' : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (heightRoom n)) ∞ b' :=
    (horizontalBlock (Nat.add_sub_of_le (roomForHeight hn))).contMDiff.comp hb
  have hF := initialHeightGraph_contMDiff (fullSize hn) δ hu hb'
  have hinj := initialHeightGraph_injective (fullSize hn) hδ.ne' u (padHeight_injective (roomForHeight hn) hbInj)
  have hbase' : ∀ x v w, g'.inner x v w = g.inner x v w -
      δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b' x v w := by
    intro x v w
    rw [hbase, padHeight_gram (roomForHeight hn) x ((hb x).mdifferentiableAt (by simp))]
  have he (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
      originalResidual g (initialCriticalGraph hn δ u b) x v w =
        g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w :=
    initialHeightGraph_originalResidual (fullSize hn) δ g g' hbase' x
      ((hu x).mdifferentiableAt (by simp)) ((hb' x).mdifferentiableAt (by simp)) v w
  have himm (x : M) := initialHeightGraph_mfderiv_injective (fullSize hn) δ x
    ((hu x).mdifferentiableAt (by simp)) ((hb' x).mdifferentiableAt (by simp)) (hi x)
  refine ⟨u, hu, hi, hpos, hder, hF, (hF.continuous.isClosedEmbedding hinj).isEmbedding, himm, he, ?_⟩
  intro x v hv
  dsimp only
  rw [he, sub_right_comm]
  exact herr x v hv

end HeightGraph

end CriticalEmbedding.Installation
