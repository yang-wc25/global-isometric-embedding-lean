import CriticalEmbedding.Reference.PrimitiveMetricIdentity
import CriticalEmbedding.Reference.MetricReserve
import GlobalEmbedding.Paper.ImmersionNormalRank
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import NormalPolar.ConstructionNormalEquiv
import NormalPolar.Smooth

/-! # Actual local orthonormal normal fields for the H1 primitive step

For a fixed immersion, carry orthonormal columns from a single old normal
fiber by the actual polar of the two normal projections. The resulting
fields are smooth on an explicit open neighborhood; the locally supported
Gram correction needs no extension of a normal frame outside that set.
-/

noncomputable section
open Bundle Set Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Installation
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Up to the full codimension many true columns for the very same map.
Their global formulas are used only on the open projection-gap neighborhood. -/
theorem exists_local_normal_columns (P : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) P x))
    (x : M) {k : ℕ} (hk : k ≤ N-n) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ v : Fin k → M → E N,
      (∀ i, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v i) U) ∧
      ∀ y ∈ U, (∀ i, v i y ∈ normalSpace (I := 𝓘(ℝ,E n)) P y) ∧
        Orthonormal ℝ (fun i => v i y) := by
  let K (y : M) := normalSpace (I := 𝓘(ℝ,E n)) P y
  let pr (y : M) := (K y).starProjection
  have hpr : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N →L[ℝ] E N) ∞ pr := smooth_immersion_normal_projection P hP hi
  let U := {y | ‖pr y - pr x‖ < 1}
  have hopen : IsOpen U := isOpen_lt (hpr.continuous.sub continuous_const).norm continuous_const
  have hdim : k ≤ Module.finrank ℝ (K x) := by
    simpa only [K,immersion_normal_rank P x (hi x),finrank_euclideanSpace_fin] using hk
  let indices := Fin.castLEEmb hdim
  let b (i : Fin k) := stdOrthonormalBasis ℝ (K x) (indices i)
  have hb : Orthonormal ℝ b := (stdOrthonormalBasis ℝ (K x)).orthonormal.comp indices indices.injective
  let Q (y : M) := actualPolarOperator (pr y) (pr x)
  have hQ : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N →L[ℝ] E N) ∞ Q U :=
    contMDiffOn_actualPolarOperator _ pr (fun _ => pr x) U hpr.contMDiffOn contMDiffOn_const (fun _ hy => hy)
  let v (i : Fin k) (y : M) := Q y (b i : E N)
  refine ⟨U,hopen,by simp [U],v,fun i => hQ.clm_apply contMDiffOn_const,?_⟩
  intro y hy
  let iso := actualNormalPolarEquiv (K y) (K x) hy
  have hv (i : Fin k) : v i y = (iso (b i) : E N) := by
    change actualPolarOperator _ _ (b i : E N) = _
    rw [← actualNormalPolarEquiv_operator (K y) (K x) hy]
    simp [iso,ContinuousLinearMap.comp_apply]
  refine ⟨fun i => (hv i).symm ▸ (iso (b i)).property,?_⟩
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [hv,hv]
  change inner ℝ (iso (b i)) (iso (b j)) = _
  rw [iso.inner_map_map]
  exact orthonormal_iff_ite.mp hb i j

/-- A finite cover of the whole compact source by neighborhoods carrying
the actual orthonormal columns. Empty and disconnected sources are allowed. -/
theorem exists_finite_normal_columns [CompactSpace M] (P : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) P x))
    {k : ℕ} (hk : k ≤ N-n) :
    ∃ (s : Finset M) (U : s → Set M) (v : s → Fin k → M → E N),
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v i j) (U i)) ∧
      ∀ i y, y ∈ U i → (∀ j, v i j y ∈ normalSpace (I := 𝓘(ℝ,E n)) P y) ∧
        Orthonormal ℝ (fun j => v i j y) := by
  classical
  choose U ho hcenter v hv hn using fun x => exists_local_normal_columns P hP hi x hk
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hcenter x⟩)
  refine ⟨s,fun i => U i.val,fun i => v i.val,fun i => ⟨ho _,hcenter _⟩,?_,fun i j => hv _ j,
    fun i => hn i.val⟩
  intro x hx
  obtain ⟨i,hx'⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hi,hx''⟩ := mem_iUnion.mp hx'
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx''⟩

/-- For any genuinely immersed horizontal map, each selected patch
supplies the pair before quantification over arbitrary compactly
supported amplitudes, phases, metric and accuracy. -/
theorem exists_horizontal_h1_patches [CompactSpace M] (hn : 3 ≤ n) (P : M → E (2*n-1))
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) :
    ∃ (t : Finset M) (U : t → Set M) (v : t → Fin 2 → M → E (2*n-1)),
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
        (i : t) (a φ : M → ℝ), HasCompactSupport a → tsupport a ⊆ U i →
        (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x) →
        (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) → ∀ τ > (0 : ℝ),
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
        let Z := fun f => Reference.primitiveCorrection f a φ (v i 0) (v i 1)
        (∀ f : ℝ, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (P + Z f)) ∧
        ∀ᶠ f : ℝ in atTop, ∀ x : M,
          ‖Z f x‖ < τ ∧
          (∀ w : TangentSpace 𝓘(ℝ,E n) x, ‖w‖ ≤ 1 →
            ‖mvfderiv 𝓘(ℝ,E n) (Z f) x w‖ ≤ |a x * mvfderiv 𝓘(ℝ,E n) φ x w| + τ) ∧
          ∀ v w : TangentSpace 𝓘(ℝ,E n) x, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
            |inducedMetric (I := 𝓘(ℝ,E n)) (P + Z f) x v w -
              inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
              (a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w| < τ := by
  obtain ⟨t,U,v,ho,hcov,hv,hnorm⟩ := exists_finite_normal_columns P hP hi (show 2 ≤ (2*n-1)-n by omega)
  refine ⟨t,U,v,ho,hcov,?_⟩
  intro g i a φ hK hU ha hφ τ hτ
  have reg (j : Fin 2) (x : M) (hx : x ∈ tsupport a) :=
    (hv i j).contMDiffAt ((ho i).1.mem_nhds (hU hx))
  have orth (x : M) (hx : x ∈ tsupport a) :=
    orthonormal_iff_ite.mp (hnorm i x (hU hx)).2
  have perpendicular (j : Fin 2) (x : M) (hx : x ∈ tsupport a) (w : TangentSpace 𝓘(ℝ,E n) x) :
      inner ℝ (mvfderiv 𝓘(ℝ,E n) P x w) (v i j x) = 0 :=
    (Submodule.mem_orthogonal _ _).mp ((hnorm i x (hU hx)).1 j) _ ⟨w,rfl⟩
  exact Reference.eventually_primitiveCorrection_of_compact_support g P a φ (v i 0) (v i 1) hK hP
    ha hφ (reg 0) (reg 1) (fun x hx => by simpa using orth x hx 0 0)
    (fun x hx => by simpa using orth x hx 1 1) (fun x hx => by simpa using orth x hx 0 1)
    (perpendicular 0) (perpendicular 1) hτ

private theorem quadratic_error_of_unit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X → ℝ) (hom : ∀ c : ℝ, ∀ v, D (c • v) = c^2 * D v)
    {ε : ℝ} (bound : ∀ v, ‖v‖ ≤ 1 → |D v| < ε) (w : X) : |D w| ≤ ε * ‖w‖^2 := by
  by_cases hw : w = 0
  · subst w
    have h := hom 0 (0:X)
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
    simp [h]
  let r := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hw
  let u := r⁻¹ • w
  have hu : ‖u‖ = 1 := by simp [u,r,norm_smul,hr.ne']
  have hwu : r • u = w := by simp [u,smul_smul,hr.ne']
  calc
    |D w| = r^2 * |D u| := by rw [← hwu,hom,abs_mul,abs_of_nonneg (sq_nonneg r)]
    _ ≤ ε * r^2 := by nlinarith [mul_le_mul_of_nonneg_left (bound u hu.le).le (sq_nonneg r)]

/-- A primitive correction on one of these same patches remains an
immersion and keeps a strictly positive shortness margin in the specified
metric. Its Gram error is scaled for arbitrary tangent vectors. -/
theorem exists_horizontal_h1_margin_patches [CompactSpace M] (hn : 3 ≤ n) (P : M → E (2*n-1))
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) :
    ∃ (t : Finset M) (U : t → Set M) (e : t → Fin 2 → M → E (2*n-1)),
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)),
        ∃ β > (0 : ℝ), (∀ x w, β*g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ,E n)) P x w w) ∧
        ∀ (i : t) (a φ : M → ℝ), HasCompactSupport a → tsupport a ⊆ U i →
        (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x) →
        (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) →
        ∀ κ ε : ℝ, 0 < κ → 0 < ε →
        (∀ x w, κ*g.inner x w w ≤ g.inner x w w - inducedMetric (I := 𝓘(ℝ,E n)) P x w w -
          (a x * mvfderiv 𝓘(ℝ,E n) φ x w)^2) →
        ∀ᶠ f : ℝ in atTop,
          let Z := Reference.primitiveCorrection f a φ (e i 0) (e i 1)
          let Q := P + Z
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) Q x)) ∧
          ∀ x w, ‖Z x‖ < ε ∧
            |inducedMetric (I := 𝓘(ℝ,E n)) Q x w w - inducedMetric (I := 𝓘(ℝ,E n)) P x w w -
              (a x * mvfderiv 𝓘(ℝ,E n) φ x w)^2| ≤ ε*g.inner x w w ∧
            (β/2)*g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ,E n)) Q x w w ∧
            (κ/2)*g.inner x w w ≤ g.inner x w w - inducedMetric (I := 𝓘(ℝ,E n)) Q x w w := by
  obtain ⟨t,U,e,ho,hcover,work⟩ := exists_horizontal_h1_patches hn P hP hi
  refine ⟨t,U,e,ho,hcover,?_⟩
  intro g
  obtain ⟨β,hβ,hstart⟩ := Reference.exists_uniform_immersion_gram_lower g P hP hi
  refine ⟨β,hβ,hstart,?_⟩
  intro i a φ hK hU ha hφ κ ε hκ hε hreserve
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let τ := min ε (min (β/2) (κ/2))
  have hτ : 0 < τ := lt_min hε (lt_min (half_pos hβ) (half_pos hκ))
  obtain ⟨hsmooth,hbound⟩ := work g i a φ hK hU ha hφ τ hτ
  filter_upwards [hbound] with f hf
  let Z := Reference.primitiveCorrection f a φ (e i 0) (e i 1)
  let Q := P + Z
  let G (F : M → E (2*n-1)) := inducedMetric (I := 𝓘(ℝ,E n)) F
  have estimates (x : M) (w : TangentSpace 𝓘(ℝ,E n) x) :
      |G Q x w w - G P x w w - (a x * mvfderiv 𝓘(ℝ,E n) φ x w)^2| ≤ ε*g.inner x w w ∧
      (β/2)*g.inner x w w ≤ G Q x w w ∧ (κ/2)*g.inner x w w ≤ g.inner x w w - G Q x w w := by
    let D (u : TangentSpace 𝓘(ℝ,E n) x) := G Q x u u - G P x u u - (a x * mvfderiv 𝓘(ℝ,E n) φ x u)^2
    have bd := quadratic_error_of_unit D (fun c u => by simp [D]; ring)
      (ε := τ) (fun u hu => by
        dsimp only [D]
        rw [show (a x * mvfderiv 𝓘(ℝ,E n) φ x u)^2 =
          (a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x u * mvfderiv 𝓘(ℝ,E n) φ x u by ring]
        exact (hf x).2.2 u u hu hu) w
    have normeq : ‖w‖^2 = g.inner x w w := (real_inner_self_eq_norm_sq w).symm
    rw [normeq] at bd
    have hg : 0 ≤ g.inner x w w := normeq ▸ sq_nonneg _
    have e₁ := mul_le_mul_of_nonneg_right (show τ ≤ ε from min_le_left _ _) hg
    have e₂ := mul_le_mul_of_nonneg_right (show τ ≤ β/2 from (min_le_right _ _).trans (min_le_left _ _)) hg
    have e₃ := mul_le_mul_of_nonneg_right (show τ ≤ κ/2 from (min_le_right _ _).trans (min_le_right _ _)) hg
    have lr := abs_le.mp bd
    dsimp only [D] at lr
    exact ⟨bd.trans e₁,by linarith [hstart x w,sq_nonneg (a x * mvfderiv 𝓘(ℝ,E n) φ x w)],
      by linarith [hreserve x w]⟩
  refine ⟨hsmooth f,?_,fun x w => ⟨(hf x).1.trans_le (min_le_left _ _),estimates x w⟩⟩
  intro x
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  by_contra hnz
  have hd : mvfderiv 𝓘(ℝ,E n) Q x w = 0 := hw
  have hz : G Q x w w = 0 := by change inner ℝ (mvfderiv _ Q x w) (mvfderiv _ Q x w) = 0; rw [hd]; simp
  exact (not_lt_of_ge ((estimates x w).2.1.trans_eq hz)) (mul_pos (half_pos hβ) (g.pos x w hnz))

#print axioms exists_local_normal_columns
#print axioms exists_finite_normal_columns
#print axioms exists_horizontal_h1_patches
#print axioms exists_horizontal_h1_margin_patches
end CriticalEmbedding.Installation
