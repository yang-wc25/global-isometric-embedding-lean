import CriticalEmbedding.Installation.H1PrimitiveTransport
import CriticalEmbedding.Installation.H1SimultaneousHeight

/-! # A common physical Gram estimate on the whole signed amplitude window

The rank-one primitive correction scales linearly in its signed amplitude.
Its Gram residual has linear and quadratic terms. Two opposite endpoint
evaluations retain both terms and control every intermediate amplitude with
one frequency threshold.
-/

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Installation

/-- Interpolating the two endpoints costs exactly the absolute multiplier
on the interval [-1,1]. The signed linear error is kept. -/
theorem signed_quadratic_error_bound (L B t η : ℝ) (ht : |t| ≤ 1)
    (hplus : |L+B| ≤ η) (hminus : |-L+B| ≤ η) :
    |t*L + t^2*B| ≤ |t| * η := by
  have ht' := abs_le.mp ht
  let u := t*(1+t)/2
  let v := -t*(1-t)/2
  have hu : |u| = |t| * (1+t)/2 := by simp [u,abs_mul,abs_div,abs_of_nonneg (by linarith : 0 ≤ 1+t)]
  have hv : |v| = |t| * (1-t)/2 := by simp [v,abs_mul,abs_div,abs_of_nonneg (by linarith : 0 ≤ 1-t)]
  have hsum : |u| + |v| = |t| := by rw [hu,hv]; ring
  calc
    _ = |u*(L+B)+v*(-L+B)| := by congr 1; dsimp [u,v]; ring
    _ ≤ |u*(L+B)| + |v*(-L+B)| := abs_add_le _ _
    _ = |u| * |L+B| + |v| * |-L+B| := by rw [abs_mul,abs_mul]
    _ ≤ |u| * η+|v| * η := add_le_add (mul_le_mul_of_nonneg_left hplus (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hminus (abs_nonneg _))
    _ = _ := by rw [← add_mul,hsum]

/-- Recover the homogeneous norm-product bound from the two-unit-vector
estimate, including either zero slot. -/
theorem bilinear_error_bound_from_units {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X → X → ℝ) (hscale : ∀ (c d : ℝ) (v w : X), D (c • v) (d • w) = c*d*D v w)
    (B : ℝ) (hu : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |D v w| ≤ B) (v w : X) :
    |D v w| ≤ B*‖v‖*‖w‖ := by
  by_cases hv : v = 0
  · subst v
    have hz := hscale 0 1 (0:X) w
    simp only [zero_smul,one_smul,zero_mul] at hz
    simp [hz]
  by_cases hw : w = 0
  · subst w
    have hz := hscale 1 0 v (0:X)
    simp only [zero_smul,one_smul,mul_zero,zero_mul] at hz
    simp [hz]
  let r := ‖v‖
  let s := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  have hs : 0 < s := norm_pos_iff.mpr hw
  let u := r⁻¹ • v
  let z := s⁻¹ • w
  have hu1 : ‖u‖ = 1 := by simp [u,r,norm_smul,hr.ne']
  have hz1 : ‖z‖ = 1 := by simp [z,s,norm_smul,hs.ne']
  have hr' : r • u = v := by simp [u,smul_smul,hr.ne']
  have hs' : s • z = w := by simp [z,smul_smul,hs.ne']
  have hval := hscale r s u z
  rw [hr',hs'] at hval
  calc
    |D v w| = (r*s)*|D u z| := by rw [hval,abs_mul,abs_of_nonneg (mul_nonneg hr.le hs.le)]
    _ ≤ (r*s)*B := mul_le_mul_of_nonneg_left (hu u z hu1.le hz1.le) (mul_nonneg hr.le hs.le)
    _ = _ := by dsimp [r,s]; ring

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The true mixed Gram of the updated map is a quadratic polynomial in
the signed scalar. All four appearances of the physical differential are
taken at the same base point. -/
theorem scaled_horizontal_gram_polynomial (P Z : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hZ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Z) (r d : ℝ)
    (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
    inducedMetric (I := 𝓘(ℝ,E n)) (P + fun y => r • Z y) x v w -
      inducedMetric (I := 𝓘(ℝ,E n)) P x v w - r^2*d =
    r * (inner ℝ (mvfderiv 𝓘(ℝ,E n) P x v) (mvfderiv 𝓘(ℝ,E n) Z x w) +
      inner ℝ (mvfderiv 𝓘(ℝ,E n) Z x v) (mvfderiv 𝓘(ℝ,E n) P x w)) +
    r^2 * (inducedMetric (I := 𝓘(ℝ,E n)) Z x v w - d) := by
  have hrs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (fun y => r • Z y) :=
    (r • ContinuousLinearMap.id ℝ (E N)).contMDiff.comp hZ
  have gram (A : M → E N) : inducedMetric (I := 𝓘(ℝ,E n)) A x v w =
      inner ℝ (mvfderiv 𝓘(ℝ,E n) A x v) (mvfderiv 𝓘(ℝ,E n) A x w) := rfl
  simp only [gram,
    mvfderiv_add (hP.mdifferentiableAt (by simp)) (hrs.mdifferentiableAt (by simp)),
    Reference.mvfderiv_const_scale Z r hZ,add_apply,smul_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Every signed amplitude in [-1,1] has the same sufficiently large
frequency window. Orthogonality is needed only near the supported amplitude.
The actual mixed Gram error has the additional factor |l|. -/
theorem exists_common_signed_primitive_gram [CompactSpace M] (g : Reference.Draft.Metric n M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (U : Set M) (hU : IsOpen U) (e : Fin 2 → M → E N)
    (he : ∀ i, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (e i) U)
    (hnorm : ∀ x ∈ U, (∀ i, e i x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x) ∧ Orthonormal ℝ (fun i => e i x))
    (a φ : M → ℝ) (hsub : tsupport a ⊆ U)
    (ha : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x)
    (hφ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) (η : ℝ) (hη : 0 < η) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ H ≥ (1:ℝ), ∀ f ≥ H, ∀ l : ℝ, |l| ≤ 1 →
      let Q := P + Reference.primitiveCorrection f (fun y => l*a y) φ (e 0) (e 1)
      ∀ x (v w : TangentSpace 𝓘(ℝ,E n) x), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |inducedMetric (I := 𝓘(ℝ,E n)) Q x v w - inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
          (l*a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w| ≤ |l| * η := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let scaled (r : ℝ) (x : M) := r*a x
  have sub (r : ℝ) : tsupport (scaled r) ⊆ tsupport a := tsupport_mul_subset_right
  have reg (j : Fin 2) (x : M) (hx : x ∈ tsupport a) := (he j).contMDiffAt (hU.mem_nhds (hsub hx))
  have endpoint (r : ℝ) : ∀ᶠ f : ℝ in atTop, ∀ x (v w : TangentSpace 𝓘(ℝ,E n) x),
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |inducedMetric (I := 𝓘(ℝ,E n)) (P + Reference.primitiveCorrection f (scaled r) φ (e 0) (e 1)) x v w -
          inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
          (scaled r x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w| < η := by
    have smoothA (x : M) (hx : x ∈ tsupport (scaled r)) : ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (scaled r) x :=
      (r • ContinuousLinearMap.id ℝ ℝ).contDiff.comp_contMDiffAt (ha x (sub r hx))
    have orth (x : M) (hx : x ∈ tsupport (scaled r)) := orthonormal_iff_ite.mp (hnorm x (hsub (sub r hx))).2
    have perp (j : Fin 2) (x : M) (hx : x ∈ tsupport (scaled r)) (w : TangentSpace 𝓘(ℝ,E n) x) :
        inner ℝ (mvfderiv 𝓘(ℝ,E n) P x w) (e j x) = 0 :=
      (Submodule.mem_orthogonal _ _).mp ((hnorm x (hsub (sub r hx))).1 j) _ ⟨w,rfl⟩
    have hfull := (Reference.eventually_primitiveCorrection_of_compact_support g P (scaled r) φ (e 0) (e 1)
      (HasCompactSupport.of_compactSpace _) hP smoothA (fun x hx => hφ x (sub r hx))
      (fun x hx => reg 0 x (sub r hx)) (fun x hx => reg 1 x (sub r hx))
      (fun x hx => by simpa using orth x hx 0 0) (fun x hx => by simpa using orth x hx 1 1)
      (fun x hx => by simpa using orth x hx 0 1) (perp 0) (perp 1) hη).2
    exact hfull.mono (fun _ h x => (h x).2.2)
  obtain ⟨H,hH⟩ := eventually_atTop.1 ((endpoint 1).and (endpoint (-1)))
  refine ⟨max 1 H,le_max_left _ _,?_⟩
  intro f hf l hl Q x v w hv hw
  let Z := Reference.primitiveCorrection f a φ (e 0) (e 1)
  have hZ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Z :=
    Reference.contMDiff_primitiveCorrection_of_tsupport _ _ _ _ _ ha hφ (reg 0) (reg 1)
  let G (T : M → E N) := inducedMetric (I := 𝓘(ℝ,E n)) T x v w
  let d := (a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w
  let L := inner ℝ (mvfderiv 𝓘(ℝ,E n) P x v) (mvfderiv 𝓘(ℝ,E n) Z x w) +
    inner ℝ (mvfderiv 𝓘(ℝ,E n) Z x v) (mvfderiv 𝓘(ℝ,E n) P x w)
  let B := G Z - d
  let R (r : ℝ) := G (P + Reference.primitiveCorrection f (scaled r) φ (e 0) (e 1)) - G P -
    (scaled r x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w
  have poly (r : ℝ) : R r = r*L+r^2*B := by
    dsimp only [R,scaled]
    rw [primitiveCorrection_scaled_amplitude]
    have hscalar : (r*a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w = r^2*d := by
      dsimp only [d]
      ring
    rw [hscalar]
    exact scaled_horizontal_gram_polynomial P Z hP hZ r d x v w
  obtain ⟨hpos,hneg⟩ := hH f ((le_max_right _ _).trans hf)
  have hpos' : |R 1| < η := hpos x v w hv hw
  have hneg' : |R (-1)| < η := hneg x v w hv hw
  rw [poly] at hpos' hneg'
  change |R l| ≤ _
  rw [poly]
  apply signed_quadratic_error_bound L B l η hl
  · simpa using hpos'.le
  · simpa using hneg'.le

/-- The true vertical height and its component margins precede the later
immersion and signed primitive. At a single sufficiently high frequency all
signed scales in the fixed window share the original metric, the old cover
and its transported fields. The residual is evaluated on the actual critical
graph for arbitrary tangent vectors in the reduced tangent metric. -/
theorem exists_signed_primitive_critical_graph [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M) (cb db : ℝ),
    0 < δ ∧ 0 < cb ∧ 0 < db ∧
    (∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
    ∀ (P : M → E (2*n-1)), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P →
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) →
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g'.toRiemannianMetric⟩
      ∃ (s : Finset M) (U : s → Set M) (e : s → Fin 2 → M → E (2*n-1)) (a₀ : ℝ),
        0 < a₀ ∧ (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
        ∀ (i : s) (a φ : M → ℝ), tsupport a ⊆ U i →
          (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x) →
          (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) →
          ∀ p : ℝ, 0 < p → p ≤ a₀/6 → ∃ l₀ > (0:ℝ), l₀ ≤ 1 ∧
          ∀ η > (0:ℝ), ∃ L ≥ (1:ℝ), ∀ f ≥ L, ∀ l : ℝ, |l| ≤ l₀ →
            let Q := P + Reference.primitiveCorrection f (fun y => l*a y) φ (e i 0) (e i 1)
            let F := initialCriticalGraph hn δ Q b
            ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
            Reference.Draft.heightMargins F d cb db ∧
            (∀ x, ‖Q x - P x‖ < η) ∧
            (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ p*‖w‖) ∧
            (∀ j c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (moveNormalColumn (n := n) P Q (e j c)) (U j)) ∧
            (∀ j x, x ∈ U j →
              (∀ c, moveNormalColumn (n := n) P Q (e j c) x ∈ normalSpace (I := 𝓘(ℝ,E n)) Q x) ∧
              Orthonormal ℝ (fun c => moveNormalColumn (n := n) P Q (e j c) x) ∧
              ∀ c, ‖moveNormalColumn (n := n) P Q (e j c) x - e j c x‖ ≤ 7*p/a₀) ∧
            ∀ x (v w : TangentSpace 𝓘(ℝ,E n) x),
              |originalResidual g F x v w - (g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
                (l*a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w)| ≤ |l| * η * ‖v‖ * ‖w‖ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,δ,g',cb,db,hδ,hcb,hdb,hbase,_,height⟩ := exists_fixed_height_for_horizontal_updates hn g
  refine ⟨b,δ,g',cb,db,hδ,hcb,hdb,hbase,?_⟩
  intro P hP hi
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g'.toRiemannianMetric⟩
  obtain ⟨s,U,e,ho,cov,he,hnorm,price⟩ := exists_h1_primitive_on_fixed_cover P hP hi (by omega : 2 ≤ (2*n-1)-n)
  obtain ⟨a₀,ha₀,select⟩ := price g'
  refine ⟨s,U,e,a₀,ha₀,ho,cov,?_⟩
  intro i a φ hs ha hφ p hp ht
  obtain ⟨l₀,hl₀,hl1,chooseFreq⟩ := select i a φ hs ha hφ p hp ht
  refine ⟨l₀,hl₀,hl1,?_⟩
  intro η hη
  obtain ⟨L,hL,finish⟩ := chooseFreq η hη
  obtain ⟨H,_,hgram⟩ := exists_common_signed_primitive_gram g' P hP (U i) (ho i).1 (e i)
    (he i) (hnorm i) a φ hs ha hφ η hη
  refine ⟨max L H,hL.trans (le_max_left _ _),?_⟩
  intro f hf l hl Q F
  obtain ⟨hQ,hiQ,hpos,hder,hcols,hnew⟩ := finish f ((le_max_left _ _).trans hf) l hl
  obtain ⟨hF,emb,marg,res,hiF⟩ := height Q hQ
  refine ⟨hF,emb,hiF hiQ,marg,hpos,hder,hcols,hnew,?_⟩
  intro x v w
  let D (u z : TangentSpace 𝓘(ℝ,E n) x) := originalResidual g F x u z -
    (g'.inner x u z - inducedMetric (I := 𝓘(ℝ,E n)) P x u z -
      (l*a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x u * mvfderiv 𝓘(ℝ,E n) φ x z)
  apply bilinear_error_bound_from_units D _ (|l| * η) _ v w
  · intro c d u z
    dsimp only [D]
    rw [res,res]
    simp
    ring
  intro v w hv hw
  dsimp only [D]
  have hg := hgram f ((le_max_right _ _).trans hf) l (hl.trans hl1) x v w hv hw
  rw [res]
  exact (by
    rw [show g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) Q x v w -
        (g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
        (l*a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w) =
        -(inducedMetric (I := 𝓘(ℝ,E n)) Q x v w - inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
        (l*a x)^2 * mvfderiv 𝓘(ℝ,E n) φ x v * mvfderiv 𝓘(ℝ,E n) φ x w) by ring,abs_neg]
    exact hg)

#print axioms signed_quadratic_error_bound
#print axioms bilinear_error_bound_from_units
#print axioms scaled_horizontal_gram_polynomial
#print axioms exists_common_signed_primitive_gram
#print axioms exists_signed_primitive_critical_graph
end CriticalEmbedding.Installation
