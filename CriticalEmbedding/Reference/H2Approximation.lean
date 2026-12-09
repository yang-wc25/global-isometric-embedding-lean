import GlobalEmbedding.Paper.SmoothImmersionNormalProjection
import GlobalEmbedding.Paper.ImmersionNormalRank
import GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection
import NormalPolar.ConstructionNormalEquiv
import NormalPolar.Smooth
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import GlobalEmbedding.Paper.NormalSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import CriticalEmbedding.Reference.PrimitiveMetricIdentity
import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Reference.MetricDictionary
import CriticalEmbedding.Reference.C1Approximation

/-!
# Approximation on fixed reference patches

The fixed chart-ball normal-frame construction is reused from the existing
ThirdBatch02 Ball/Chart proofs. The cover and phases precede the amplitudes;
each current immersion supplies its own actual normal pair on that same cover.
The primitive correction preserves an explicit Gram lower bound. Phases need
smoothness only on the corresponding open patch, as in the compact-support
primitive metric identity.
-/

open Set GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff InnerProductSpace

namespace CriticalEmbedding.ThirdBatch02

private noncomputable def meshTime (n j : ℕ) : ℝ := j / (n + 1 : ℝ)

private theorem meshTime_mem {n j : ℕ} (hj : j ≤ n + 1) :
    meshTime n j ∈ Icc 0 1 := by
  refine ⟨by unfold meshTime; positivity, (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr ?_⟩
  exact_mod_cast hj

/-- Uniform continuity on the compact cylinder gives one time subdivision for
all of its spatial points, including the boundary of the prescribed ball. -/
private theorem exists_radial_mesh
    {E G : Type*} [PseudoMetricSpace E] [NormedAddCommGroup G]
    {C : Set E} (hC : IsCompact C) (q : ℝ × E → G)
    (hq : ContinuousOn q (Icc (0 : ℝ) 1 ×ˢ C)) :
    ∃ n : ℕ, ∀ j ≤ n, ∀ y ∈ C,
      ‖q (meshTime n (j + 1), y) - q (meshTime n j, y)‖ < 1 / 2 := by
  have hu := (isCompact_Icc.prod hC).uniformContinuousOn_of_continuous hq
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, ?_⟩
  intro j hj y hy
  have hdiff : meshTime n (j + 1) - meshTime n j = 1 / (n + 1 : ℝ) := by
    simp only [meshTime, Nat.cast_add, Nat.cast_one]
    ring
  have hdist : dist (meshTime n (j + 1), y) (meshTime n j, y) < δ := by
    rw [Prod.dist_eq]
    change max (dist (meshTime n (j + 1)) (meshTime n j)) (dist y y) < δ
    rw [dist_self, max_eq_left dist_nonneg, Real.dist_eq, hdiff, abs_of_pos (by positivity)]
    exact hn
  simpa only [dist_eq_norm] using hd (meshTime n (j + 1), y) ⟨meshTime_mem (by omega), hy⟩
    (meshTime n j, y) ⟨meshTime_mem (by omega), hy⟩ hdist

/-- The ambient polar formula on a pair of moving subspaces restricts to an
isometry between their fibers and acts smoothly on the old columns. -/
private theorem transportNormalFamily {k : ℕ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set E) (K L : E → Submodule ℝ F)
    (hK : ContDiffOn ℝ ∞ (fun y ↦ (K y).starProjection) U)
    (hL : ContDiffOn ℝ ∞ (fun y ↦ (L y).starProjection) U)
    (hgap : ∀ y ∈ U, ‖(L y).starProjection - (K y).starProjection‖ < 1)
    (v : Fin k → E → F) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U)
    (hold : ∀ y ∈ U, (∀ i, v i y ∈ K y) ∧ Orthonormal ℝ (fun i ↦ v i y)) :
    ∃ w : Fin k → E → F, (∀ i, ContDiffOn ℝ ∞ (w i) U) ∧
      ∀ y ∈ U, (∀ i, w i y ∈ L y) ∧ Orthonormal ℝ (fun i ↦ w i y) := by
  let T (y : E) := actualPolarOperator (L y).starProjection (K y).starProjection
  have hT : ContDiffOn ℝ ∞ T U := contDiffOn_actualPolarOperator _ _ U hL hK hgap
  refine ⟨fun i y ↦ T y (v i y), fun i ↦ hT.clm_apply (hv i), ?_⟩
  intro y hy
  let iso := actualNormalPolarEquiv (L y) (K y) (hgap y hy)
  let old (i : Fin k) : K y := ⟨v i y, (hold y hy).1 i⟩
  have heq (i : Fin k) : T y (v i y) = (iso (old i) : F) := by
    change actualPolarOperator _ _ (old i : F) = _
    rw [← actualNormalPolarEquiv_operator (L y) (K y) (hgap y hy)]
    simp [iso, ContinuousLinearMap.comp_apply]
  refine ⟨?_, ?_⟩
  · intro i
    change T y (v i y) ∈ L y
    rw [heq i]
    exact (iso (old i)).property
  apply orthonormal_iff_ite.mpr
  intro i j
  change inner ℝ (T y (v i y)) (T y (v j y)) = _
  rw [heq i, heq j]
  change inner ℝ (iso (old i)) (iso (old j)) = _
  rw [iso.inner_map_map]
  exact orthonormal_iff_ite.mp (hold y hy).2 i j

/-- Transport a family of orthonormal columns for an arbitrary smooth
orthogonal projector along the same radial subdivisions on the closed ball. -/
theorem exists_smooth_normal_family_on_ball_of_projection {k : ℕ}
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (K : E → Submodule ℝ F) (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hQ : ContDiffOn ℝ ∞ (fun x ↦ (K x).starProjection) (Metric.ball c r))
    (hk : k ≤ Module.finrank ℝ (K c)) :
    ∃ e : Fin k → E → F, (∀ j, ContDiffOn ℝ ∞ (e j) (Metric.ball c s)) ∧
      ∀ x ∈ Metric.ball c s, (∀ j, e j x ∈ K x) ∧ Orthonormal ℝ (fun j ↦ e j x) := by
  classical
  let Q (x : E) := (K x).starProjection
  let H (z : ℝ × E) := c + z.1 • (z.2 - c)
  have hH : ContDiff ℝ ∞ H := by
    dsimp [H]
    fun_prop
  have hmap (t : ℝ) (ht : t ∈ Icc 0 1) (y : E) (hy : y ∈ Metric.closedBall c s) :
      H (t, y) ∈ Metric.ball c r :=
    Metric.closedBall_subset_ball hsr <|
      (convex_closedBall c s).add_smul_sub_mem (Metric.mem_closedBall_self hs.le) hy ht
  obtain ⟨n, hg⟩ := exists_radial_mesh (isCompact_closedBall c s) (Q ∘ H)
    (hQ.continuousOn.comp hH.continuous.continuousOn (fun z hz ↦ hmap z.1 hz.1 z.2 hz.2))
  let L (j : ℕ) (y : E) := K (H (meshTime n j, y))
  have hL (j : ℕ) (hj : j ≤ n + 1) :
      ContDiffOn ℝ ∞ (fun y ↦ (L j y).starProjection) (Metric.ball c s) :=
    hQ.comp (f := fun y ↦ H (meshTime n j, y))
      ((hH.comp (contDiff_const.prodMk contDiff_id)).contDiffOn)
      (fun y hy ↦ hmap _ (meshTime_mem hj) y (Metric.ball_subset_closedBall hy))
  let emb := Fin.castLEEmb hk
  let b (i : Fin k) := stdOrthonormalBasis ℝ (K c) (emb i)
  have hb : Orthonormal ℝ b := (stdOrthonormalBasis ℝ (K c)).orthonormal.comp emb emb.injective
  have frames (j : ℕ) : j ≤ n + 1 →
      ∃ v : Fin k → E → F, (∀ i, ContDiffOn ℝ ∞ (v i) (Metric.ball c s)) ∧
        ∀ y ∈ Metric.ball c s, (∀ i, v i y ∈ L j y) ∧ Orthonormal ℝ (fun i ↦ v i y) := by
    induction j with
    | zero =>
      intro _
      refine ⟨fun i _ ↦ (b i : F), fun _ ↦ contDiffOn_const, ?_⟩
      intro y _
      have heq : L 0 y = K c := by simp [L, H, meshTime]
      refine ⟨fun i ↦ heq.symm ▸ (b i).property, ?_⟩
      exact orthonormal_iff_ite.mpr fun i j ↦ orthonormal_iff_ite.mp hb i j
    | succ j ih =>
      intro hj
      obtain ⟨v, hv, hold⟩ := ih (by omega)
      apply transportNormalFamily (Metric.ball c s) (L j) (L (j + 1)) (hL j (by omega))
        (hL (j + 1) hj) _ v hv hold
      intro y hy
      exact (hg j (by omega) y (Metric.ball_subset_closedBall hy)).trans (by norm_num)
  obtain ⟨e, he, hcols⟩ := frames (n + 1) le_rfl
  refine ⟨e, he, ?_⟩
  intro y hy
  have ht : meshTime n (n + 1) = 1 := by
    simp [meshTime, (by positivity : (n : ℝ) + 1 ≠ 0)]
  have hlast : H (meshTime n (n + 1), y) = y := by
    rw [ht]
    change c + (1 : ℝ) • (y - c) = y
    rw [one_smul]
    abel
  have heq : L (n + 1) y = K y := congrArg K hlast
  simpa only [heq] using hcols y hy

/-- A smooth immersion has an orthonormal normal family of prescribed cardinality throughout
any prescribed concentric ball whose closure stays in its immersion chart. -/
private theorem exists_smooth_orthonormal_normal_family_on_ball {k : ℕ}
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (P : E → F) (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hP : ContDiffOn ℝ ∞ P (Metric.ball c r))
    (hi : ∀ x ∈ Metric.ball c r, Function.Injective (fderiv ℝ P x))
    (hdim : Module.finrank ℝ E + k ≤ Module.finrank ℝ F) :
    ∃ e : Fin k → E → F,
      (∀ j, ContDiffOn ℝ ∞ (e j) (Metric.ball c s)) ∧
      ∀ x ∈ Metric.ball c s,
        (∀ j, e j x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ) ∧
        Orthonormal ℝ (fun j ↦ e j x) := by
  classical
  let K (x : E) := (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ
  let Q (x : E) := (K x).starProjection
  have hQ : ContDiffOn ℝ ∞ Q (Metric.ball c r) :=
    smooth_normed_frame_normal_projection (fderiv ℝ P)
      (hP.fderiv_of_isOpen Metric.isOpen_ball (m := ∞) (by simp)) hi
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self (hs.trans hsr)
  have hk : k ≤ Module.finrank ℝ (K c) := by
    have h := (LinearMap.range (fderiv ℝ P c).toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ P c).toLinearMap) (hi c hc)] at h
    change k ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ P c).toLinearMap)ᗮ
    omega
  exact exists_smooth_normal_family_on_ball_of_projection K c hs hsr hQ hk

end CriticalEmbedding.ThirdBatch02

open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace

namespace CriticalEmbedding.ThirdBatch02

/-- Pull a normal family back from a prescribed coordinate ball, allowing the
coordinate model to differ from the ambient manifold model. -/
theorem exists_smooth_normal_family_on_prescribed_chart_ball
    {E E₀ M : Type*} {m k : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace M] [ChartedSpace E₀ M] [IsManifold 𝓘(ℝ, E₀) ∞ M]
    (e : OpenPartialHomeomorph M E)
    (heS : ContMDiffOn 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ e e.source)
    (heT : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E₀) ∞ e.symm e.target)
    (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hball : Metric.ball c r ⊆ e.target)
    (hdim : Module.finrank ℝ E + k ≤ m)
    (P : M → EuclideanSpace ℝ (Fin m))
    (hP : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ P)
    (hi : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) P x)) :
    ∃ b : Fin k → E → EuclideanSpace ℝ (Fin m),
      (∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball c s)) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, E₀) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (b j ∘ e)
        (e.source ∩ e ⁻¹' Metric.ball c s)) ∧
      ∀ x ∈ e.source ∩ e ⁻¹' Metric.ball c s,
        (∀ j, b j (e x) ∈ normalSpace (I := 𝓘(ℝ, E₀)) P x) ∧
        Orthonormal ℝ (fun j ↦ b j (e x)) := by
  let f := P ∘ e.symm
  have hed : e.MDifferentiable 𝓘(ℝ, E₀) 𝓘(ℝ, E) :=
    ⟨heS.mdifferentiableOn (by simp), heT.mdifferentiableOn (by simp)⟩
  have hf : ContDiffOn ℝ ∞ f (Metric.ball c r) :=
    ((hP.comp_contMDiffOn heT).contDiffOn).mono hball
  have hcoord (z : E) (hz : z ∈ e.target) :
      Function.Injective (fderiv ℝ f z) ∧
        (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ =
          normalSpace (I := 𝓘(ℝ, E₀)) P (e.symm z) := by
    let D := fderiv ℝ f z
    let C := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    let A := mvfderiv 𝓘(ℝ, E₀) P (e.symm z)
    let T := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) e.symm z
    have hA : Function.Injective A :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (P (e.symm z))).injective.comp (hi (e.symm z))
    have hT : Function.Bijective T := hed.symm.mfderiv_bijective hz
    have hchain : D.comp C.toContinuousLinearMap = A.comp T := calc
      _ = mvfderiv 𝓘(ℝ, E) f z := mvfderiv_eq_fderiv.symm
      _ = _ := mvfderiv_comp z (hP.mdifferentiable (by simp) _) (hed.mdifferentiableAt_symm hz)
    have hv (u : TangentSpace 𝓘(ℝ, E) z) : D (C u) = A (T u) :=
      DFunLike.congr_fun hchain u
    constructor
    · intro v w h
      obtain ⟨u, rfl⟩ := C.surjective v
      obtain ⟨u', rfl⟩ := C.surjective w
      exact congrArg C (hT.1 (hA ((hv u).symm.trans (h.trans (hv u')))))
    · have hr : LinearMap.range D.toLinearMap = LinearMap.range A.toLinearMap := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩
          obtain ⟨u, rfl⟩ := C.surjective v
          exact ⟨T u, (hv u).symm⟩
        · rintro ⟨v, rfl⟩
          obtain ⟨u, rfl⟩ := hT.2 v
          exact ⟨C u, hv u⟩
      change (LinearMap.range D.toLinearMap)ᗮ = (LinearMap.range A.toLinearMap)ᗮ
      rw [hr]
  obtain ⟨b, hb, hg⟩ := exists_smooth_orthonormal_normal_family_on_ball (k := k) f c hs hsr hf
    (fun z hz ↦ (hcoord z (hball hz)).1) (by simpa only [finrank_euclideanSpace_fin] using hdim)
  refine ⟨b, hb, fun j ↦ (hb j).contMDiffOn.comp' heS, ?_⟩
  intro x hx
  obtain ⟨hn, ho⟩ := hg (e x) hx.2
  have hr := (hcoord (e x) (e.map_source hx.1)).2
  rw [e.left_inv hx.1] at hr
  exact ⟨fun j ↦ hr ▸ hn j, ho⟩

/-- Pull back two actual normal columns from a prescribed ball of a fixed
maximal-atlas chart to the corresponding open patch of the immersion. -/
private theorem exists_smooth_normal_pair_on_fixed_chart_ball
    {E M : Type*} {m : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hball : Metric.ball c r ⊆ e.target)
    (hdim : Module.finrank ℝ E + 2 ≤ m)
    (P : M → EuclideanSpace ℝ (Fin m))
    (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ P)
    (hi : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) P x)) :
    ∃ b : Fin 2 → E → EuclideanSpace ℝ (Fin m),
      (∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball c s)) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (b j ∘ e)
        (e.source ∩ e ⁻¹' Metric.ball c s)) ∧
      ∀ x ∈ e.source ∩ e ⁻¹' Metric.ball c s,
        (∀ j, b j (e x) ∈ normalSpace (I := 𝓘(ℝ, E)) P x) ∧
        Orthonormal ℝ (fun j ↦ b j (e x)) :=
  exists_smooth_normal_family_on_prescribed_chart_ball e (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he) c hs hsr hball hdim P hP hi

end CriticalEmbedding.ThirdBatch02

open Bundle Filter GlobalEmbedding.Paper Manifold Set
open scoped Bundle ContDiff InnerProductSpace Topology

namespace CriticalEmbedding.Reference

open CriticalEmbedding.ThirdBatch02

theorem exists_normal_pairs_for_fixed_primitive_family
    {n m k N : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) (hdim : n + 2 ≤ m)
    (e : Fin k → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : Fin k → E n) (s r : Fin k → ℝ)
    (hball : ∀ i, 0 < s i ∧ s i < r i ∧ Metric.ball (c i) (r i) ⊆ (e i).target)
    (slot : Fin N → Fin k) (φ : Fin N → M → ℝ)
    (hφ : ∀ j, ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (φ j)
      ((e (slot j)).source ∩ (e (slot j)) ⁻¹' Metric.ball (c (slot j)) (s (slot j))))
    (P : M → E m) (hP : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) P x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let U := fun i ↦ (e i).source ∩ (e i) ⁻¹' Metric.ball (c i) (s i)
    ∃ (v : Fin k → Fin 2 → M → E m) (κ : ℝ), 0 < κ ∧
      (∀ i l, ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (v i l) (U i)) ∧
      (∀ i, ∀ x ∈ U i, (∀ l, v i l x ∈ normalSpace (I := 𝓘(ℝ, E n)) P x) ∧
        Orthonormal ℝ (fun l ↦ v i l x)) ∧
      ∀ (a : Fin N → M → ℝ), (∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (a j)) →
        (∀ j, tsupport (a j) ⊆ U (slot j)) → ∀ τ > (0 : ℝ),
        ∀ᶠ freq : ℝ in atTop, ∀ j : Fin N,
          let Z := primitiveCorrection freq (a j) (φ j) (v (slot j) 0) (v (slot j) 1)
          let Q := P + Z
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ Q ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) Q x)) ∧
          (∀ x w, κ * g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ, E n)) Q x w w) ∧
          ∀ x : M, ‖Z x‖ < τ ∧
            (∀ u : TangentSpace 𝓘(ℝ, E n) x, ‖u‖ ≤ 1 →
              ‖mvfderiv 𝓘(ℝ, E n) Z x u‖ ≤ |a j x * mvfderiv 𝓘(ℝ, E n) (φ j) x u| + τ) ∧
            ∀ u w : TangentSpace 𝓘(ℝ, E n) x, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 →
              |inducedMetric (I := 𝓘(ℝ, E n)) Q x u w -
                inducedMetric (I := 𝓘(ℝ, E n)) P x u w -
                (a j x)^2 * mvfderiv 𝓘(ℝ, E n) (φ j) x u *
                  mvfderiv 𝓘(ℝ, E n) (φ j) x w| < τ := by
  classical
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let U (i : Fin k) := (e i).source ∩ (e i) ⁻¹' Metric.ball (c i) (s i)
  have hU (i : Fin k) : IsOpen (U i) := (e i).isOpen_inter_preimage Metric.isOpen_ball
  choose b hb hfield hgeo using fun i : Fin k ↦
    exists_smooth_normal_pair_on_fixed_chart_ball (e i) (he i) (c i)
      (hball i).1 (hball i).2.1 (hball i).2.2
      (by simpa only [finrank_euclideanSpace_fin] using hdim) P hP hi
  let v (i : Fin k) (l : Fin 2) := b i l ∘ e i
  obtain ⟨β, hβ, hfloorP⟩ := exists_uniform_immersion_gram_lower g P hP hi
  have hκ : 0 < β / 2 := half_pos hβ
  refine ⟨v, β / 2, hκ, hfield, hgeo, ?_⟩
  intro a ha hsupp τ hτ
  let η := min τ (β / 2)
  have hη : 0 < η := lt_min hτ hκ
  have hητ : η ≤ τ := min_le_left _ _
  have hηκ : η ≤ β / 2 := min_le_right _ _
  apply Filter.eventually_all.mpr
  intro j
  let i := slot j
  have hcompact : HasCompactSupport (a j) := (isClosed_tsupport (a j)).isCompact
  have hsmooth (l : Fin 2) (x : M) (hx : x ∈ tsupport (a j)) :
      ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ (v i l) x :=
    (hfield i l).contMDiffAt ((hU i).mem_nhds (hsupp j hx))
  have hinner (x : M) (hx : x ∈ tsupport (a j)) (l l' : Fin 2) :
      inner ℝ (v i l x) (v i l' x) = if l = l' then 1 else 0 :=
    orthonormal_iff_ite.mp (hgeo i x (hsupp j hx)).2 l l'
  have hnormal (l : Fin 2) (x : M) (hx : x ∈ tsupport (a j))
      (w : TangentSpace 𝓘(ℝ, E n) x) :
      inner ℝ (mvfderiv 𝓘(ℝ, E n) P x w) (v i l x) = 0 :=
    (Submodule.mem_orthogonal _ _).mp ((hgeo i x (hsupp j hx)).1 l) _ ⟨w, rfl⟩
  obtain ⟨hreg, hprices⟩ := eventually_primitiveCorrection_of_compact_support g P
    (a j) (φ j) (v i 0) (v i 1) hcompact hP (fun x _ ↦ ha j x)
    (fun x hx ↦ (hφ j).contMDiffAt ((hU i).mem_nhds (hsupp j hx)))
    (hsmooth 0) (hsmooth 1) (fun x hx ↦ by simpa using hinner x hx 0 0)
    (fun x hx ↦ by simpa using hinner x hx 1 1) (fun x hx ↦ by simpa using hinner x hx 0 1)
    (hnormal 0) (hnormal 1) hη
  filter_upwards [hprices] with freq hf
  let Z := primitiveCorrection freq (a j) (φ j) (v i 0) (v i 1)
  let Q := P + Z
  have hfloor (x : M) (w : TangentSpace 𝓘(ℝ, E n) x) :
      β / 2 * g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ, E n)) Q x w w := by
    let B := inducedMetric (I := 𝓘(ℝ, E n)) Q x
    change β / 2 * g.inner x w w ≤ B w w
    by_cases hw : w = 0
    · subst w
      simp
    let R := ‖w‖
    have hR : 0 < R := norm_pos_iff.mpr hw
    let u := R⁻¹ • w
    have hu : ‖u‖ = 1 := by simp [u, R, norm_smul, hR.ne']
    have hRu : R • u = w := by simp [u, smul_smul, hR.ne']
    have hgu : g.inner x u u = 1 := by
      calc
        _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
        _ = 1 := by rw [hu, one_pow]
    let p := mvfderiv 𝓘(ℝ, E n) (φ j) x u
    have hprincipal : 0 ≤ (a j x)^2 * p * p := by nlinarith only [sq_nonneg (a j x * p)]
    have hinc := (abs_lt.mp ((hf x).2.2 u u hu.le hu.le)).1
    change -η < B u u - inducedMetric (I := 𝓘(ℝ, E n)) P x u u -
      (a j x)^2 * p * p at hinc
    have hp := hfloorP x u
    rw [hgu, mul_one] at hp
    have hunit : β / 2 ≤ B u u := by linarith
    have hscale : B w w = R^2 * B u u := calc
      _ = B (R • u) (R • u) := by rw [hRu]
      _ = _ := by simp [map_smul, smul_eq_mul, pow_two, mul_assoc]
    have hgw : g.inner x w w = R^2 := real_inner_self_eq_norm_sq w
    rw [hgw, hscale, mul_comm (β / 2)]
    exact mul_le_mul_of_nonneg_left hunit (sq_nonneg R)
  have hDQ (x : M) : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) Q x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    by_contra hne
    have hz : inducedMetric (I := 𝓘(ℝ, E n)) Q x w w = 0 := by
      simp [inducedMetric_apply, hw]
    exact (not_lt_of_ge ((hfloor x w).trans_eq hz)) (mul_pos hκ (g.pos x w hne))
  refine ⟨hreg freq, hDQ, hfloor, ?_⟩
  intro x
  obtain ⟨hpos, hder, hmetric⟩ := hf x
  exact ⟨hpos.trans_le hητ, fun w hw ↦ (hder w hw).trans (add_le_add le_rfl hητ),
    fun u w hu hw ↦ (hmetric u w hu hw).trans_le hητ⟩

/-- Perform the fixed list of primitive metric additions on successive actual
immersions. The same final map has the position, first-order, and mixed Gram
estimates. The tolerance does not alter the previously chosen charts or phases. -/
theorem exists_fixed_family_metric_correction
    {n m k N : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) (hdim : n + 2 ≤ m)
    (e : Fin k → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (c : Fin k → E n) (s r : Fin k → ℝ)
    (hball : ∀ i, 0 < s i ∧ s i < r i ∧ Metric.ball (c i) (r i) ⊆ (e i).target)
    (slot : Fin N → Fin k) (φ : Fin N → M → ℝ)
    (hφ : ∀ j, ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (φ j)
      ((e (slot j)).source ∩ (e (slot j)) ⁻¹' Metric.ball (c (slot j)) (s (slot j))))
    (a : Fin N → M → ℝ)
    (ha : ∀ j, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ (a j))
    (hsupp : ∀ j, tsupport (a j) ⊆
      (e (slot j)).source ∩ (e (slot j)) ⁻¹' Metric.ball (c (slot j)) (s (slot j)))
    (P : M → E m) (hP : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) P x))
    {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ Q : M → E m, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ Q ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) Q x)) ∧
      (∀ x, ‖Q x - P x‖ ≤ ε) ∧
      (∀ x (v : TangentSpace 𝓘(ℝ, E n) x), ‖v‖ ≤ 1 →
        ‖mvfderiv 𝓘(ℝ, E n) (Q-P) x v‖ ≤
          (∑ j, |a j x * mvfderiv 𝓘(ℝ, E n) (φ j) x v|) + ε) ∧
      ∀ x (v w : TangentSpace 𝓘(ℝ, E n) x), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |inducedMetric (I := 𝓘(ℝ, E n)) Q x v w -
          inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
          ∑ j, (a j x)^2 * mvfderiv 𝓘(ℝ, E n) (φ j) x v *
            mvfderiv 𝓘(ℝ, E n) (φ j) x w| ≤ ε := by
  classical
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have build (T : Finset (Fin N)) : ∀ ε : ℝ, 0 < ε →
      ∃ Q : M → E m, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ Q ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E m) Q x)) ∧
        (∀ x, ‖Q x - P x‖ ≤ ε) ∧
        (∀ x (v : TangentSpace 𝓘(ℝ, E n) x), ‖v‖ ≤ 1 →
          ‖mvfderiv 𝓘(ℝ, E n) (Q-P) x v‖ ≤
            (∑ j ∈ T, |a j x * mvfderiv 𝓘(ℝ, E n) (φ j) x v|) + ε) ∧
        ∀ x (v w : TangentSpace 𝓘(ℝ, E n) x), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
          |inducedMetric (I := 𝓘(ℝ, E n)) Q x v w -
            inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
            ∑ j ∈ T, (a j x)^2 * mvfderiv 𝓘(ℝ, E n) (φ j) x v *
              mvfderiv 𝓘(ℝ, E n) (φ j) x w| ≤ ε := by
    induction T using Finset.induction_on with
    | empty =>
      intro ε hε
      refine ⟨P, hP, hi, ?_, ?_, ?_⟩
      · intro x
        simpa using hε.le
      · intro x v hv
        have hz : P-P = fun _ : M => (0 : E m) := by funext y; simp
        rw [hz, mvfderiv_const]
        simpa using hε.le
      · intro x v w hv hw
        simpa using hε.le
    | @insert j T hj ih =>
      intro ε hε
      obtain ⟨Q, hQ, hQi, hposQ, hdQ, hmQ⟩ := ih (ε/2) (half_pos hε)
      obtain ⟨normal, κ, hκ, hnormal, hgeo, hstep⟩ :=
        exists_normal_pairs_for_fixed_primitive_family g hdim e he c s r hball slot φ hφ Q hQ hQi
      obtain ⟨freq, hf⟩ := (hstep a ha hsupp (ε/2) (half_pos hε)).exists
      let Z := primitiveCorrection freq (a j) (φ j) (normal (slot j) 0) (normal (slot j) 1)
      let R := Q + Z
      obtain ⟨hR, hRi, hfloor, hcost⟩ := hf j
      have hZ : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E m) ∞ Z := by
        have hz : R-Q = Z := by funext x; change Q x + Z x - Q x = Z x; abel
        rw [← hz]
        exact hR.sub hQ
      have hsplit : R-P = Z + (Q-P) := by
        funext x
        change Q x + Z x - P x = Z x + (Q x-P x)
        abel
      refine ⟨R, hR, hRi, ?_, ?_, ?_⟩
      · intro x
        calc
          ‖R x-P x‖ = ‖Z x + (Q x-P x)‖ := congrArg norm (congrFun hsplit x)
          _ ≤ ‖Z x‖ + ‖Q x-P x‖ := norm_add_le _ _
          _ ≤ ε/2 + ε/2 := add_le_add (hcost x).1.le (hposQ x)
          _ = ε := by ring
      · intro x v hv
        have hZd : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) Z x :=
          hZ.mdifferentiableAt (by simp)
        have hQPd : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E m) (Q-P) x :=
          (hQ.sub hP).mdifferentiableAt (by simp)
        rw [hsplit, mvfderiv_add hZd hQPd, ContinuousLinearMap.add_apply]
        calc
          _ ≤ ‖mvfderiv 𝓘(ℝ, E n) Z x v‖ + ‖mvfderiv 𝓘(ℝ, E n) (Q-P) x v‖ :=
            norm_add_le _ _
          _ ≤ (|a j x * mvfderiv 𝓘(ℝ, E n) (φ j) x v| + ε/2) +
              ((∑ l ∈ T, |a l x * mvfderiv 𝓘(ℝ, E n) (φ l) x v|) + ε/2) :=
            add_le_add ((hcost x).2.1 v hv) (hdQ x v hv)
          _ = _ := by rw [Finset.sum_insert hj]; ring
      · intro x v w hv hw
        rw [Finset.sum_insert hj]
        have heq :
            inducedMetric (I := 𝓘(ℝ, E n)) R x v w -
              inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
              ((a j x)^2 * mvfderiv 𝓘(ℝ, E n) (φ j) x v * mvfderiv 𝓘(ℝ, E n) (φ j) x w +
                ∑ l ∈ T, (a l x)^2 * mvfderiv 𝓘(ℝ, E n) (φ l) x v *
                  mvfderiv 𝓘(ℝ, E n) (φ l) x w) =
            (inducedMetric (I := 𝓘(ℝ, E n)) R x v w -
              inducedMetric (I := 𝓘(ℝ, E n)) Q x v w -
              (a j x)^2 * mvfderiv 𝓘(ℝ, E n) (φ j) x v * mvfderiv 𝓘(ℝ, E n) (φ j) x w) +
            (inducedMetric (I := 𝓘(ℝ, E n)) Q x v w -
              inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
              ∑ l ∈ T, (a l x)^2 * mvfderiv 𝓘(ℝ, E n) (φ l) x v *
                mvfderiv 𝓘(ℝ, E n) (φ l) x w) := by ring
        rw [heq]
        exact (abs_add_le _ _).trans
          ((add_le_add ((hcost x).2.2 v w hv hw).le (hmQ x v w hv hw)).trans_eq (by ring))
  exact build Finset.univ ε hε

end CriticalEmbedding.Reference

namespace CriticalEmbedding.Reference

private theorem correction_bound_from_unit_vectors {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → ℝ) (b : ℝ)
    (hscale : ∀ t : ℝ, ∀ v, F (t • v) = t^2 * F v)
    (hunit : ∀ v, ‖v‖ ≤ 1 → F v ≤ b) (w : X) :
    F w ≤ b * ‖w‖^2 := by
  by_cases hw : w = 0
  · subst w
    have hz : F 0 = 0 := by simpa using hscale 0 0
    simp [hz]
  let t := ‖w‖
  have ht : 0 < t := norm_pos_iff.mpr hw
  let v := t⁻¹ • w
  have hv : ‖v‖ = 1 := by simp [v, t, norm_smul, ht.ne']
  have htv : t • v = w := by simp [v, smul_smul, ht.ne']
  calc
    F w = F (t • v) := congrArg F htv.symm
    _ = t^2 * F v := hscale t v
    _ ≤ t^2 * b := mul_le_mul_of_nonneg_left (hunit v hv.le) (sq_nonneg t)
    _ = _ := mul_comm _ _

/-- A finite list of phases and supporting coordinate balls, chosen for the
metric, corrects every nearby smooth symmetric tensor on each later immersion. -/
theorem exists_fixed_metric_correction_scheme_of_dimension
    {n targetDim : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (hdim : n + 2 ≤ targetDim) (g : Draft.Metric n M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ H : Phase1.CovariantTwoTensorField n M, Phase1.IsSmoothSymmetricTensor H →
        (∀ x v, |H x v v - g.inner x v v| ≤ ρ * g.inner x v v) →
        ∀ P : M → E targetDim, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E targetDim) ∞ P →
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E targetDim) P x)) →
          ∀ σ : ℝ, 0 ≤ σ → ∀ ε : ℝ, 0 < ε →
          ∃ Q : M → E targetDim, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E targetDim) ∞ Q ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E targetDim) Q x)) ∧
            (∀ x, ‖Q x-P x‖ ≤ ε) ∧
            (∀ x v, |inducedMetric (I := 𝓘(ℝ,E n)) Q x v v -
              inducedMetric (I := 𝓘(ℝ,E n)) P x v v - σ^2 * H x v v| ≤
              ε * g.inner x v v) ∧
            ∀ x v, inducedMetric (I := 𝓘(ℝ,E n)) (Q-P) x v v ≤
              (C*σ+ε)^2 * g.inner x v v := by
  classical
  let e (p : M) := chartAt (E n) p
  have hrad (p : M) : ∃ r > (0 : ℝ), Metric.ball (e p p) r ⊆ (e p).target :=
    Metric.isOpen_iff.mp (e p).open_target _ ((e p).map_source (mem_chart_source _ _))
  choose r hr hball using hrad
  let V (p : M) := (e p).source ∩ (e p) ⁻¹' Metric.ball (e p p) (r p/2)
  have hV (p : M) : V p ∈ 𝓝 p :=
    ((e p).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source _ _, Metric.mem_ball_self (half_pos (hr p))⟩
  obtain ⟨m,c,U,φ,ρ,hρ,hchart,hdecomp⟩ := exists_fixed_positive_metric_dictionary g V hV
  let D := Real.sqrt (m : ℝ) * Real.sqrt 2
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨min 1 ρ, 1+D, lt_min zero_lt_one hρ, add_pos_of_pos_of_nonneg zero_lt_one hD, ?_⟩
  intro H hH hclose P hP hi σ hσ ε hε
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hg (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) : g.inner x v v = ‖v‖^2 :=
    real_inner_self_eq_norm_sq v
  have hgn (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) : 0 ≤ g.inner x v v := by
    rw [hg]; exact sq_nonneg _
  obtain ⟨a,ha,hrec⟩ := hdecomp H hH (fun x v ↦
    (hclose x v).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hgn x v)))
  let b (j : Fin m) (x : M) := σ * a j x
  have hb (j : Fin m) : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (b j) :=
    contMDiff_const.mul (ha j).1
  have hbs (j : Fin m) : tsupport (b j) ⊆ V (c j) := by
    have hs : tsupport (b j) ⊆ tsupport (a j) := tsupport_mul_subset_right
    exact hs.trans ((ha j).2.2.trans (fun x hx ↦ ((hchart j).2.1 hx).1))
  have hφ (j : Fin m) : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (φ j) (V (c j)) :=
    (hchart j).2.2.mono Set.inter_subset_left
  obtain ⟨Q,hQ,hQi,hpos,hdQ,hmQ⟩ := exists_fixed_family_metric_correction g
    hdim (fun j : Fin m ↦ e (c j))
    (fun j ↦ IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E n)) (n := ∞) (c j))
    (fun j ↦ e (c j) (c j)) (fun j ↦ r (c j)/2) (fun j ↦ r (c j))
    (fun j ↦ ⟨half_pos (hr _), half_lt_self (hr _), hball _⟩)
    id φ hφ b hb hbs P hP hi hε
  have hsum (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      ∑ j, (b j x)^2 * mvfderiv 𝓘(ℝ,E n) (φ j) x v * mvfderiv 𝓘(ℝ,E n) (φ j) x v =
        σ^2 * H x v v := by
    rw [hrec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [b]
    ring
  have hcost (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) (hv : ‖v‖ ≤ 1) :
      ‖mvfderiv 𝓘(ℝ,E n) (Q-P) x v‖ ≤ (1+D)*σ+ε := by
    have hHmax : H x v v ≤ 2 := by
      have hc := (abs_le.mp (hclose x v)).2
      have hc' := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) ρ) (hgn x v)
      rw [one_mul] at hc'
      rw [hg x v] at hc hc'
      have hs : ‖v‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2
      linarith
    have hprice := metric_dictionary_derivative_budget a φ H hrec x v
    rw [Fintype.card_fin] at hprice
    have htotal : (∑ j, |a j x * mvfderiv 𝓘(ℝ,E n) (φ j) x v|) ≤ D :=
      hprice.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHmax) (Real.sqrt_nonneg _))
    have hfact : (∑ j, |b j x * mvfderiv 𝓘(ℝ,E n) (φ j) x v|) =
        σ * ∑ j, |a j x * mvfderiv 𝓘(ℝ,E n) (φ j) x v| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change |(σ * a j x) * _| = _
      rw [mul_assoc, abs_mul, abs_of_nonneg hσ]
    have hd := hdQ x v hv
    rw [hfact] at hd
    have hh := mul_le_mul_of_nonneg_left htotal hσ
    nlinarith only [hd, hh, hσ]
  refine ⟨Q,hQ,hQi,hpos,?_,?_⟩
  · intro x v
    let δ (w : TangentSpace 𝓘(ℝ,E n) x) :=
      |inducedMetric (I := 𝓘(ℝ,E n)) Q x w w -
       inducedMetric (I := 𝓘(ℝ,E n)) P x w w - σ^2 * H x w w|
    have hsc (t : ℝ) (w : TangentSpace 𝓘(ℝ,E n) x) : δ (t • w) = t^2 * δ w := by
      have hQsc : inducedMetric (I := 𝓘(ℝ,E n)) Q x (t • w) (t • w) =
          t^2 * inducedMetric (I := 𝓘(ℝ,E n)) Q x w w := by
        simp [map_smul, smul_eq_mul, pow_two, mul_assoc]
      have hPsc : inducedMetric (I := 𝓘(ℝ,E n)) P x (t • w) (t • w) =
          t^2 * inducedMetric (I := 𝓘(ℝ,E n)) P x w w := by
        simp [map_smul, smul_eq_mul, pow_two, mul_assoc]
      have hHsc : H x (t • w) (t • w) = t^2 * H x w w := by
        simp [map_smul, smul_eq_mul, pow_two, mul_assoc]
      dsimp only [δ]
      rw [hQsc,hPsc,hHsc,show t^2 * inducedMetric (I := 𝓘(ℝ,E n)) Q x w w -
          t^2 * inducedMetric (I := 𝓘(ℝ,E n)) P x w w - σ^2 * (t^2 * H x w w) =
          t^2 * (inducedMetric (I := 𝓘(ℝ,E n)) Q x w w -
            inducedMetric (I := 𝓘(ℝ,E n)) P x w w - σ^2 * H x w w) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg t)]
    have hunit (w : TangentSpace 𝓘(ℝ,E n) x) (hw : ‖w‖ ≤ 1) : δ w ≤ ε := by
      have hh := hmQ x w w hw hw
      rwa [hsum] at hh
    rw [hg]
    exact correction_bound_from_unit_vectors δ ε hsc hunit v
  · intro x v
    let B := inducedMetric (I := 𝓘(ℝ,E n)) (Q-P) x
    have hsc (t : ℝ) (w : TangentSpace 𝓘(ℝ,E n) x) : B (t • w) (t • w) = t^2 * B w w := by
      simp [map_smul, smul_eq_mul, pow_two, mul_assoc]
    have hunit (w : TangentSpace 𝓘(ℝ,E n) x) (hw : ‖w‖ ≤ 1) : B w w ≤ ((1+D)*σ+ε)^2 := by
      change inner ℝ (mvfderiv 𝓘(ℝ,E n) (Q-P) x w) (mvfderiv 𝓘(ℝ,E n) (Q-P) x w) ≤ _
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hcost x w hw) _
    rw [hg]
    exact correction_bound_from_unit_vectors (fun w ↦ B w w) _ hsc hunit v

/-- Specialize the correction to the horizontal reference space. -/
theorem exists_fixed_metric_correction_scheme
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (hn : 3 ≤ n) (g : Draft.Metric n M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ H : Phase1.CovariantTwoTensorField n M, Phase1.IsSmoothSymmetricTensor H →
        (∀ x v, |H x v v - g.inner x v v| ≤ ρ * g.inner x v v) →
        ∀ P : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P →
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) →
          ∀ σ : ℝ, 0 ≤ σ → ∀ ε : ℝ, 0 < ε →
          ∃ Q : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) Q x)) ∧
            (∀ x, ‖Q x-P x‖ ≤ ε) ∧
            (∀ x v, |inducedMetric (I := 𝓘(ℝ,E n)) Q x v v -
              inducedMetric (I := 𝓘(ℝ,E n)) P x v v - σ^2 * H x v v| ≤
              ε * g.inner x v v) ∧
            ∀ x v, inducedMetric (I := 𝓘(ℝ,E n)) (Q-P) x v v ≤
              (C*σ+ε)^2 * g.inner x v v :=
  exists_fixed_metric_correction_scheme_of_dimension (by omega : n + 2 ≤ 2*n-1) g


open CriticalEmbedding.Phase1

/-- The original H2 contract for the same C¹ isometric reference map.
The constants precede the target metric and the requested final accuracy. -/
theorem approximationContract_of_c1Realizes {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [CompactSpace M] [T2Space M] (hn : 3 ≤ n) (g : Draft.Metric n M)
    {f : M → E (2*n-1)} (hf : Draft.c1Realizes g f) :
    Draft.approximationContract g f := by
  intro L₀ hL₀
  obtain ⟨ρ, K, hρ, hK, correct⟩ := exists_fixed_metric_correction_scheme hn g
  let r := min ρ 1
  have hr : 0 < r := lt_min hρ zero_lt_one
  have hrρ : r ≤ ρ := min_le_left _ _
  obtain ⟨σ₀, C₀, hσ₀, hC₀, seed⟩ :=
    exists_normalized_reference_contraction g hf (show 0 < r/4 by positivity)
  let k := Real.sqrt (1 + 4*L₀/r)
  have hkarg : 0 < 1 + 4*L₀/r :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (by norm_num) hL₀) hr.le)
  have hk : 0 < k := Real.sqrt_pos.mpr hkarg
  have hk2 : k^2 = 1 + 4*L₀/r := Real.sq_sqrt hkarg.le
  have hkr : r * (k^2-1) = 4*L₀ := by
    rw [hk2]
    field_simp [hr.ne'] <;> ring
  have hL : L₀ ≤ (r/4)*k^2 := by nlinarith only [hkr, hr.le]
  let S := C₀*k^2
  let R := K*k+1
  let C := 2*(S+R)
  have hS : 0 ≤ S := mul_nonneg hC₀.le (sq_nonneg k)
  have hR : 1 ≤ R := by dsimp [R]; linarith only [mul_nonneg hK.le hk.le]
  have hC : 0 < C := by dsimp [C]; linarith only [hS, hR]
  let A₀ := min 1 (σ₀/k)
  have hA₀ : 0 < A₀ := lt_min zero_lt_one (div_pos hσ₀ hk)
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro A hA hAA₀ t ht η hη
  have hA1 : A < 1 := lt_of_lt_of_le hAA₀ (min_le_left _ _)
  have hAs : A < σ₀/k := lt_of_lt_of_le hAA₀ (min_le_right _ _)
  have hA2 : A^2 ≤ A := by
    nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hA1.le)]
  let σ := k*A
  have hσ : 0 < σ := mul_pos hk hA
  have hσsmall : σ < σ₀ := by
    simpa only [σ, mul_comm] using (lt_div_iff₀ hk).mp hAs
  have hs : 0 < σ^2 := sq_pos_of_pos hσ
  obtain ⟨P, hP, hPi, hPmetric, hPpos, hPdiff⟩ := seed σ hσ hσsmall
  obtain ⟨B, hB, hBgram⟩ := exists_smooth_height_gram P hP
  let b := min (η/4) (r*σ^2/4)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbη : b ≤ η/4 := min_le_left _ _
  have hbr : b ≤ r*σ^2/4 := min_le_right _ _
  let ε := min (A^2) (b/2)
  have hε : 0 < ε := lt_min (sq_pos_of_pos hA) (half_pos hb)
  have hεA : ε ≤ A^2 := min_le_left _ _
  have hεb : ε ≤ b/2 := min_le_right _ _
  letI dualMod : (x : M) → Module ℝ (TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ) :=
    fun _ ↦ ContinuousLinearMap.module
  letI bilMod : (x : M) → Module ℝ
      (TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ) :=
    fun _ ↦ ContinuousLinearMap.module
  let H : CovariantTwoTensorField n M := (σ^2)⁻¹ • (t.inner - B - b • g.inner)
  have hbg : IsSmoothSymmetricTensor (b • g.inner) :=
    ⟨fun x => ⟨fun v w => by
      change b*g.inner x v w = b*g.inner x w v
      rw [g.symm x v w]⟩, g.contMDiff.const_smul_section⟩
  have hH : IsSmoothSymmetricTensor H := by
    refine ⟨fun x => ⟨fun v w => ?_⟩, ?_⟩
    · change (σ^2)⁻¹*(t.inner x v w-B x v w-b*g.inner x v w) =
        (σ^2)⁻¹*(t.inner x w v-B x w v-b*g.inner x w v)
      have hswap : B x v w = B x w v := (hB.1 x).eq v w
      rw [t.symm x v w, hswap, g.symm x v w]
    · exact ((t.contMDiff.sub_section hB.2).sub_section hbg.2).const_smul_section
  have hHprod (x : M) (v w : TangentSpace 𝓘(ℝ, E n) x) :
      σ^2*H x v w = t.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) P x v w -
        b*g.inner x v w := by
    change σ^2*((σ^2)⁻¹*(t.inner x v w-B x v w-b*g.inner x v w)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, hBgram]
  have hg (x : M) (v : TangentSpace 𝓘(ℝ, E n) x) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hHnear : ∀ x v, |H x v v - g.inner x v v| ≤ ρ*g.inner x v v := by
    intro x v
    have hsize : L₀*A^2*g.inner x v v ≤ (r/4)*σ^2*g.inner x v v := calc
      _ = L₀*(A^2*g.inner x v v) := by ring
      _ ≤ ((r/4)*k^2)*(A^2*g.inner x v v) :=
        mul_le_mul_of_nonneg_right hL (mul_nonneg (sq_nonneg A) (hg x v))
      _ = _ := by dsimp [σ]; ring
    have hbsize : b*g.inner x v v ≤ (r/4)*σ^2*g.inner x v v := by
      convert mul_le_mul_of_nonneg_right hbr (hg x v) using 1 <;> ring
    have hbnon : 0 ≤ b*g.inner x v v := mul_nonneg hb.le (hg x v)
    have hrnon : 0 ≤ r*σ^2*g.inner x v v :=
      mul_nonneg (mul_nonneg hr.le hs.le) (hg x v)
    have ht' := abs_le.mp (ht x v)
    have hp' := abs_le.mp (hPmetric x v)
    have hid := hHprod x v v
    have hclose : |H x v v-g.inner x v v| ≤ r*g.inner x v v := by
      apply abs_le.mpr
      constructor
      · apply (mul_le_mul_iff_right₀ hs).mp
        nlinarith only [hid, ht'.1, ht'.2, hp'.1, hp'.2, hsize, hbsize, hbnon, hrnon]
      · apply (mul_le_mul_iff_right₀ hs).mp
        nlinarith only [hid, ht'.1, ht'.2, hp'.1, hp'.2, hsize, hbsize, hbnon, hrnon]
    exact hclose.trans (mul_le_mul_of_nonneg_right hrρ (hg x v))
  obtain ⟨Q, hQ, hQi, hQpos, hQmetric, hQdiff⟩ :=
    correct H hH hHnear P hP hPi σ hσ.le ε hε
  refine ⟨Q, hQ, hQi, ?_, ?_, ?_⟩
  · intro x v hv
    have hgv : 0 < g.inner x v v := g.pos x v hv
    have herr := hQmetric x v
    have hid : inducedMetric (I := 𝓘(ℝ, E n)) Q x v v -
        inducedMetric (I := 𝓘(ℝ, E n)) P x v v - σ^2*H x v v =
        -(t.inner x v v - inducedMetric (I := 𝓘(ℝ, E n)) Q x v v - b*g.inner x v v) := by
      rw [hHprod]
      ring
    rw [hid, abs_neg] at herr
    have heps := mul_le_mul_of_nonneg_right hεb hgv.le
    have hsmall := mul_le_mul_of_nonneg_right hbη hgv.le
    have hbp := mul_pos hb hgv
    have hηg := mul_pos hη hgv
    have hlo := (abs_le.mp herr).1
    have hhi := (abs_le.mp herr).2
    constructor
    · nlinarith only [hlo, heps, hbp]
    · nlinarith only [hhi, heps, hsmall, hηg]
  · intro x
    have hSC : 1+S ≤ C := by dsimp [C]; linarith only [hS, hR]
    calc
      ‖Q x-f x‖ = ‖(Q x-P x)+(P x-f x)‖ := congrArg norm (by abel)
      _ ≤ ‖Q x-P x‖+‖P x-f x‖ := norm_add_le _ _
      _ ≤ ε+C₀*σ^2 := add_le_add (hQpos x) (hPpos x)
      _ ≤ (1+S)*A^2 := by dsimp [S, σ]; nlinarith only [hεA]
      _ ≤ (1+S)*A := mul_le_mul_of_nonneg_left hA2 (by linarith only [hS])
      _ ≤ C*A := mul_le_mul_of_nonneg_right hSC hA.le
  · intro x v
    have hSd : C₀*σ^2 ≤ S*A := calc
      _ = S*A^2 := by dsimp [S, σ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA2 hS
    have hRd : K*σ+ε ≤ R*A := by
      have heA : ε ≤ A := hεA.trans hA2
      calc
        _ ≤ K*σ+A := add_le_add le_rfl heA
        _ = _ := by dsimp [R, σ]; ring
    have hRn : 0 ≤ K*σ+ε := add_nonneg (mul_nonneg hK.le hσ.le) hε.le
    have hSn : 0 ≤ C₀*σ^2 := mul_nonneg hC₀.le hs.le
    have hfirst := hQdiff x v
    have hsecond := hPdiff x v
    change inner ℝ (mvfderiv 𝓘(ℝ, E n) (Q-P) x v)
      (mvfderiv 𝓘(ℝ, E n) (Q-P) x v) ≤ _ at hfirst
    change inner ℝ (mvfderiv 𝓘(ℝ, E n) (P-f) x v)
      (mvfderiv 𝓘(ℝ, E n) (P-f) x v) ≤ _ at hsecond
    rw [real_inner_self_eq_norm_sq] at hfirst hsecond
    have hfirst' := hfirst.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hRn hRd 2) (hg x v))
    have hsecond' := hsecond.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hSn hSd 2) (hg x v))
    have hsplit : Q-f = (Q-P)+(P-f) := by
      funext y
      change Q y-f y = (Q y-P y)+(P y-f y)
      abel
    have hdQP : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) (Q-P) x :=
      (hQ.sub hP).mdifferentiableAt (by simp)
    have hdPf : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) (P-f) x :=
      ((hP.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).sub hf.1).mdifferentiableAt one_ne_zero
    change inner ℝ (mvfderiv 𝓘(ℝ, E n) (Q-f) x v)
      (mvfderiv 𝓘(ℝ, E n) (Q-f) x v) ≤ _
    rw [real_inner_self_eq_norm_sq, hsplit, mvfderiv_add hdQP hdPf, ContinuousLinearMap.add_apply]
    let X := mvfderiv 𝓘(ℝ, E n) (Q-P) x v
    let Y := mvfderiv 𝓘(ℝ, E n) (P-f) x v
    have hn : ‖X+Y‖^2 ≤ 2*‖X‖^2+2*‖Y‖^2 := by
      have ht := pow_le_pow_left₀ (norm_nonneg (X+Y)) (norm_add_le X Y) 2
      nlinarith only [ht, sq_nonneg (‖X‖-‖Y‖)]
    have hcoef : 2*R^2+2*S^2 ≤ C ^ 2 := by
      have hrs : 0 ≤ R*S := mul_nonneg (le_trans zero_le_one hR) hS
      dsimp [C]
      nlinarith only [hrs, sq_nonneg R, sq_nonneg S]
    have hX : ‖X‖^2 ≤ (R*A)^2*g.inner x v v := hfirst'
    have hY : ‖Y‖^2 ≤ (S*A)^2*g.inner x v v := hsecond'
    calc
      ‖X+Y‖^2 ≤ 2*‖X‖^2+2*‖Y‖^2 := hn
      _ ≤ 2*((R*A)^2*g.inner x v v)+2*((S*A)^2*g.inner x v v) :=
        add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num))
          (mul_le_mul_of_nonneg_left hY (by norm_num))
      _ = (2*R^2+2*S^2)*(A^2*g.inner x v v) := by ring
      _ ≤ C ^ 2*(A^2*g.inner x v v) :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg A) (hg x v))
      _ = (C*A)^2*g.inner x v v := by ring

/-- A full chart of the immersion supplies all the normal basis vectors, smoothly
on any prescribed ball in its domain. The chart may be a tube crossing many
of the original normal-bundle trivializations. -/
theorem exists_normal_basis_on_smooth_tube_ball
    {n : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (i : M → E (2 * n)) (hi : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2 * n)) ∞ i)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2 * n)) i x))
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (ht' : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (hdim : Module.finrank ℝ V = n) (c : V) {R : ℝ} (hR : 0 < R) :
    ∃ b : Fin n → V → E (2 * n), (∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball c R)) ∧
      ∀ z ∈ Metric.ball c R,
        ∃ B : OrthonormalBasis (Fin n) ℝ (normalSpace (I := 𝓘(ℝ,E n)) i (tube z)),
          ∀ j, (B j : E (2 * n)) = b j z := by
  classical
  have hd : Module.finrank ℝ V + n ≤ 2 * n := by omega
  obtain ⟨b,hb,_,horth⟩ :=
    ThirdBatch02.exists_smooth_normal_family_on_prescribed_chart_ball
      tube.symm ht' ht.contMDiffOn c hR (lt_add_one R)
      (show Metric.ball c (R + 1) ⊆ tube.source by rw [hsrc]; exact subset_univ _)
      hd i hi hinj
  refine ⟨b,hb,?_⟩
  intro z hz
  have hzs : z ∈ tube.source := hsrc.symm ▸ mem_univ z
  have hz' : tube z ∈ tube.target ∩ tube.symm ⁻¹' Metric.ball c R :=
    ⟨tube.map_source hzs,by
      change tube.symm (tube z) ∈ Metric.ball c R
      rwa [tube.left_inv hzs]⟩
  obtain ⟨hm,ho⟩ := horth (tube z) hz'
  rw [tube.left_inv hzs] at hm ho
  let N := normalSpace (I := 𝓘(ℝ,E n)) i (tube z)
  let B : Fin n → N := fun j ↦ ⟨b j z,hm j⟩
  have hB : Orthonormal ℝ B :=
    orthonormal_iff_ite.mpr fun j k ↦ orthonormal_iff_ite.mp ho j k
  let L := mvfderiv 𝓘(ℝ,E n) i (tube z)
  have hL : Function.Injective L :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (i (tube z))).injective.comp (hinj _)
  have hsum := (LinearMap.range L.toLinearMap).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL] at hsum
  change Module.finrank ℝ (TangentSpace 𝓘(ℝ,E n) (tube z)) + Module.finrank ℝ N =
    Module.finrank ℝ (E (2 * n)) at hsum
  have hT := (tangentSpaceCastModel 𝓘(ℝ,E n) (tube z)).toLinearEquiv.finrank_eq
  have hN : Fintype.card (Fin n) = Module.finrank ℝ N := by
    simp only [hT,finrank_euclideanSpace_fin] at hsum
    simp only [Fintype.card_fin]
    omega
  let basis := OrthonormalBasis.mk hB (hB.linearIndependent.span_eq_top_of_card_eq_finrank' hN).ge
  refine ⟨basis,?_⟩
  intro j
  have he : basis j = B j := congrFun (OrthonormalBasis.coe_mk hB _) j
  exact congrArg Subtype.val he

/-- A replacement of the coefficient map on a tube's disk, fixed on its
outer annulus, gives an actual smooth normal section of the same immersion.
All original values outside the smaller closed disk are preserved. -/
theorem exists_subbundle_section_after_tube_replacement
    {n m k : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (K : M → Submodule ℝ (E m)) (s : M → E m) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s)
    (hsN : ∀ x, s x ∈ K x)
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (ht' : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (c : V) {r R : ℝ} (hrR : r < R)
    (b : Fin k → V → E m) (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball c R))
    (hB : ∀ z ∈ Metric.ball c R,
      ∃ B : OrthonormalBasis (Fin k) ℝ (K (tube z)),
        ∀ j, (B j : E m) = b j z)
    (g : V → E k) (hg : ContDiffOn ℝ ∞ g (Metric.ball c R))
    (agree : ∀ z ∈ Metric.ball c R, r ≤ dist z c →
      ∀ j, g z j = inner ℝ (b j z) (s (tube z))) :
    ∃ s' : M → E m, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s' ∧
      (∀ x, s' x ∈ K x) ∧
      (∀ x ∉ tube '' Metric.closedBall c r, s' x = s x) ∧
      ∀ z ∈ Metric.ball c R,
        s' (tube z) = ∑ j, g z j • b j z ∧ (s' (tube z) = 0 ↔ g z = 0) := by
  classical
  let f (z : V) : E m := ∑ j, g z j • b j z
  have hfs : ContDiffOn ℝ ∞ f (Metric.ball c R) := by
    apply ContDiffOn.sum
    intro j _
    exact (((EuclideanSpace.proj j : E k →L[ℝ] ℝ).contDiff.comp_contDiffOn hg).smul (hb j))
  have hread (z : V) (hz : z ∈ Metric.ball c R) :
      f z ∈ K (tube z) ∧
      (f z = 0 ↔ g z = 0) ∧ (r ≤ dist z c → f z = s (tube z)) := by
    obtain ⟨B,hBj⟩ := hB z hz
    let N := K (tube z)
    have he : f z = ((B.repr.symm (g z) : N) : E m) := by
      rw [← B.sum_repr_symm]
      simp [f,Submodule.coe_sum,hBj]
    refine ⟨he.symm ▸ (B.repr.symm (g z)).property,?_,?_⟩
    · rw [he]
      constructor
      · intro h
        apply B.repr.symm.injective
        apply Subtype.ext
        simpa using h
      · rintro h
        simp [h]
    · intro hr
      let v : N := ⟨s (tube z),hsN _⟩
      have hv : g z = B.repr v := by
        ext j
        rw [B.repr_apply_apply]
        change g z j = inner ℝ (B j : E m) (s (tube z))
        rw [hBj j]
        exact agree z hz hr j
      rw [he,hv,B.repr.symm_apply_apply]
  let U := tube.target ∩ tube.symm ⁻¹' Metric.ball c R
  let K₀ := tube '' Metric.closedBall c r
  have hU : IsOpen U :=
    tube.continuousOn_symm.isOpen_inter_preimage tube.open_target Metric.isOpen_ball
  have hK : IsClosed K₀ := ((isCompact_closedBall c r).image ht.continuous).isClosed
  have hKsub : K₀ ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    have hzs : z ∈ tube.source := hsrc.symm ▸ mem_univ z
    exact ⟨tube.map_source hzs,by
      change tube.symm (tube z) ∈ Metric.ball c R
      rw [tube.left_inv hzs]
      exact Metric.closedBall_subset_ball hrR hz⟩
  let s' (x : M) := if x ∈ U then f (tube.symm x) else s x
  have hfar (x : M) (hx : x ∉ K₀) : s' x = s x := by
    by_cases hu : x ∈ U
    · have ho : r ≤ dist (tube.symm x) c := le_of_not_gt (fun h ↦
        hx ⟨tube.symm x,Metric.mem_closedBall.mpr h.le,tube.right_inv hu.1⟩)
      change (if x ∈ U then _ else _) = _
      rw [if_pos hu,(hread _ hu.2).2.2 ho,tube.right_inv hu.1]
    · exact if_neg hu
  refine ⟨s',?_,?_,hfar,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · refine (((hfs.contDiffAt (Metric.isOpen_ball.mem_nhds hx.2)).contMDiffAt).comp x
        (ht'.contMDiffAt (tube.open_target.mem_nhds hx.1))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with y hy
      exact if_pos hy
    · apply (hs x).congr_of_eventuallyEq
      filter_upwards [hK.isOpen_compl.mem_nhds (fun h ↦ hx (hKsub h))] with y hy
      exact hfar y hy
  · intro x
    by_cases hx : x ∈ U
    · change (if x ∈ U then _ else _) ∈ _
      rw [if_pos hx]
      have h := (hread _ hx.2).1
      rwa [tube.right_inv hx.1] at h
    · change (if x ∈ U then _ else _) ∈ _
      rw [if_neg hx]
      exact hsN x
  · intro z hz
    have hzs : z ∈ tube.source := hsrc.symm ▸ mem_univ z
    have hzu : tube z ∈ U := ⟨tube.map_source hzs,by
      change tube.symm (tube z) ∈ Metric.ball c R
      rwa [tube.left_inv hzs]⟩
    have he : s' (tube z) = f z := by simp [s',hzu,tube.left_inv hzs]
    refine ⟨he,?_⟩
    rw [he]
    exact (hread z hz).2.1

/-- A replacement of the coefficient map on a tube's disk, fixed on its
outer annulus, gives an actual smooth normal section of the same immersion.
All original values outside the smaller closed disk are preserved. -/
theorem exists_normal_section_after_tube_replacement
    {n : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (i s : M → E (2 * n)) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2 * n)) ∞ s)
    (hsN : ∀ x, s x ∈ normalSpace (I := 𝓘(ℝ,E n)) i x)
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (ht' : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (c : V) {r R : ℝ} (hrR : r < R)
    (b : Fin n → V → E (2 * n)) (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball c R))
    (hB : ∀ z ∈ Metric.ball c R,
      ∃ B : OrthonormalBasis (Fin n) ℝ (normalSpace (I := 𝓘(ℝ,E n)) i (tube z)),
        ∀ j, (B j : E (2 * n)) = b j z)
    (g : V → E n) (hg : ContDiffOn ℝ ∞ g (Metric.ball c R))
    (agree : ∀ z ∈ Metric.ball c R, r ≤ dist z c →
      ∀ j, g z j = inner ℝ (b j z) (s (tube z))) :
    ∃ s' : M → E (2 * n), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2 * n)) ∞ s' ∧
      (∀ x, s' x ∈ normalSpace (I := 𝓘(ℝ,E n)) i x) ∧
      (∀ x ∉ tube '' Metric.closedBall c r, s' x = s x) ∧
      ∀ z ∈ Metric.ball c R,
        s' (tube z) = ∑ j, g z j • b j z ∧ (s' (tube z) = 0 ↔ g z = 0) :=
  exists_subbundle_section_after_tube_replacement (normalSpace (I := 𝓘(ℝ,E n)) i) s hs hsN
    tube hsrc ht ht' c hrR b hb hB g hg agree

/-- Removing a subspace from a containing subspace subtracts the two actual
orthogonal projectors. -/
private theorem starProjection_inf_orthogonal_of_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L K : Submodule ℝ F} (hLK : L ≤ K) :
    (K ⊓ Lᗮ).starProjection = K.starProjection - L.starProjection := by
  ext p
  change (K ⊓ Lᗮ).starProjection p = K.starProjection p - L.starProjection p
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨K.sub_mem (K.starProjection_apply_mem _) (hLK (L.starProjection_apply_mem _)),?_⟩
    have h := L.sub_starProjection_mem_orthogonal (K.starProjection p)
    have he := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hLK) p
    change L.starProjection (K.starProjection p) = L.starProjection p at he
    rwa [he] at h
  · have ha : p - K.starProjection p ∈ (K ⊓ Lᗮ)ᗮ :=
      Submodule.orthogonal_le (show K ⊓ Lᗮ ≤ K from inf_le_left) (K.sub_starProjection_mem_orthogonal p)
    have hb : L.starProjection p ∈ (K ⊓ Lᗮ)ᗮ :=
      Submodule.orthogonal_le (show K ⊓ Lᗮ ≤ Lᗮ from inf_le_right)
        (L.le_orthogonal_orthogonal (L.starProjection_apply_mem p))
    rw [show p - (K.starProjection p - L.starProjection p) =
      (p - K.starProjection p) + L.starProjection p by abel]
    exact (K ⊓ Lᗮ)ᗮ.add_mem ha hb

/-- The rank-n residual space after stabilizing the immersion and choosing
its first unit normal. -/
noncomputable def residualNormalSpace {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    (b N : M → E (2*n+1)) (x : M) : Submodule ℝ (E (2*n+1)) :=
  normalSpace (I := 𝓘(ℝ,E n)) b x ⊓ (ℝ ∙ N x)ᗮ

theorem residualNormalSpace_projection {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] (b N : M → E (2*n+1)) (x : M)
    (hv : N x ∈ normalSpace (I := 𝓘(ℝ,E n)) b x) (h1 : ‖N x‖ = 1) :
    (residualNormalSpace b N x).starProjection =
      (normalSpace (I := 𝓘(ℝ,E n)) b x).starProjection -
        InnerProductSpace.rankOne ℝ (N x) (N x) := by
  have line : (ℝ ∙ N x) ≤ normalSpace (I := 𝓘(ℝ,E n)) b x :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have proj : (ℝ ∙ N x).starProjection = InnerProductSpace.rankOne ℝ (N x) (N x) := by
    apply ContinuousLinearMap.ext
    intro w
    exact Submodule.starProjection_unit_singleton ℝ h1 w
  rw [residualNormalSpace,starProjection_inf_orthogonal_of_le line,proj]

set_option synthInstance.maxHeartbeats 200000 in
private theorem contMDiff_real_rankOne_self {F D M : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace M] [ChartedSpace D M] {N : M → F}
    (hN : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ N) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x ↦ InnerProductSpace.rankOne ℝ (N x) (N x)) := by
  let B : F →L[ℝ] (F →L[ℝ] (F →L[ℝ] F)) := InnerProductSpace.rankOne ℝ
  have hB : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F →L[ℝ] (F →L[ℝ] F)) ∞ B :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := F) (F := F →L[ℝ] (F →L[ℝ] F)) (n := ∞) B
  exact (hB.comp hN).clm_apply hN

theorem residualNormalSpace_smooth_rank {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (b N : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (hN : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ N)
    (hn : ∀ x, N x ∈ normalSpace (I := 𝓘(ℝ,E n)) b x) (h1 : ∀ x, ‖N x‖ = 1) :
    ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1) →L[ℝ] E (2*n+1)) ∞
      (fun x ↦ (residualNormalSpace b N x).starProjection) ∧
      ∀ x, Module.finrank ℝ (residualNormalSpace b N x) = n := by
  constructor
  · have eq : (fun x ↦ (residualNormalSpace b N x).starProjection) =
        (fun x ↦ (normalSpace (I := 𝓘(ℝ,E n)) b x).starProjection -
          InnerProductSpace.rankOne ℝ (N x) (N x)) :=
      funext fun x ↦ residualNormalSpace_projection b N x (hn x) (h1 x)
    rw [eq]
    exact (smooth_immersion_normal_projection b hb hi).sub (contMDiff_real_rankOne_self hN)
  · intro x
    have hν := immersion_normal_rank (I := 𝓘(ℝ,E n)) b x (hi x)
    change Module.finrank ℝ (normalSpace (I := 𝓘(ℝ,E n)) b x) =
      2*n+1 - Module.finrank ℝ (E n) at hν
    rw [finrank_euclideanSpace_fin] at hν
    have he : N x ≠ 0 := fun hz ↦ by simpa [hz] using h1 x
    have line : (ℝ ∙ N x) ≤ normalSpace (I := 𝓘(ℝ,E n)) b x :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hn x))
    have rankν : Module.finrank ℝ (normalSpace (I := 𝓘(ℝ,E n)) b x) = n+1 :=
      hν.trans (by omega)
    rw [residualNormalSpace,inf_comm]
    apply Submodule.finrank_add_inf_finrank_orthogonal' line
    rw [finrank_span_singleton he,rankν]
    omega

/-- A complete smooth orthonormal frame on a disk in the actual residual
normal bundle. No trivialization of the original normal bundle is required. -/
theorem exists_residual_normal_basis_on_tube_ball {n : ℕ} {V M : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] (b N : M → E (2*n+1))
    (hb : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ b)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) b x))
    (hN : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n+1)) ∞ N)
    (hn : ∀ x, N x ∈ normalSpace (I := 𝓘(ℝ,E n)) b x) (h1 : ∀ x, ‖N x‖ = 1)
    (tube : V → M) (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (c : V) {R : ℝ} (hR : 0 < R) :
    ∃ B : Fin n → V → E (2*n+1), (∀ j, ContDiffOn ℝ ∞ (B j) (Metric.ball c R)) ∧
      ∀ z ∈ Metric.ball c R, ∃ e : OrthonormalBasis (Fin n) ℝ (residualNormalSpace b N (tube z)),
        ∀ j, (e j : E (2*n+1)) = B j z := by
  classical
  obtain ⟨hQ,hd⟩ := residualNormalSpace_smooth_rank b N hb hi hN hn h1
  let K := fun z ↦ residualNormalSpace b N (tube z)
  obtain ⟨B,hB,hf⟩ := ThirdBatch02.exists_smooth_normal_family_on_ball_of_projection
    K c hR (lt_add_one R) (hQ.comp ht).contDiff.contDiffOn (hd (tube c)).ge
  refine ⟨B,hB,?_⟩
  intro z hz
  obtain ⟨hmem,horth⟩ := hf z hz
  let v : Fin n → K z := fun j ↦ ⟨B j z,hmem j⟩
  have ho : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun j k ↦ orthonormal_iff_ite.mp horth j k
  have card : Fintype.card (Fin n) = Module.finrank ℝ (K z) := by
    rw [Fintype.card_fin,hd (tube z)]
  let e := OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' card).ge
  refine ⟨e,?_⟩
  intro j
  have he : e j = v j := congrFun (OrthonormalBasis.coe_mk ho _) j
  exact congrArg Subtype.val he

/-- The inner-product coordinates of an actual section on the radius-three
disk extend to a smooth coefficient map on the entire tube model. Its zeros
on the disk are exactly the zeros of the original section. -/
theorem exists_smooth_subbundle_coordinates_on_tube
    {n m k : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (K : M → Submodule ℝ (E m)) (s : M → E m)
    (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s) (hsN : ∀ x, s x ∈ K x)
    (tube : V → M) (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (b : Fin k → V → E m) (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (Metric.ball 0 5))
    (hB : ∀ z ∈ Metric.ball (0:V) 5,
      ∃ B : OrthonormalBasis (Fin k) ℝ (K (tube z)), ∀ j, (B j : E m) = b j z) :
    ∃ f : V → E k, ContDiff ℝ ∞ f ∧ ∀ z, ‖z‖ ≤ 3 →
      (∀ j, f z j = inner ℝ (b j z) (s (tube z))) ∧ (f z = 0 ↔ s (tube z) = 0) := by
  classical
  let η : ContDiffBump (0:V) := ⟨3,4,by norm_num,by norm_num⟩
  let read (z : V) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
    (fun j ↦ inner ℝ (b j z) (s (tube z)))
  let f (z : V) := η z • read z
  have hread : ContDiffOn ℝ ∞ read (Metric.ball (0:V) 5) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun j ↦ (hb j).inner ℝ (hs.comp ht).contDiff.contDiffOn)
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ Metric.ball (0:V) 5
    · exact ((η.contDiff.contDiffOn.smul hread).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · have h5 : ¬ ‖z‖ < 5 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
      have h4 : 4 < ‖z‖ := (show (4:ℝ) < 5 by norm_num).trans_le (le_of_not_gt h5)
      have hnear := continuous_norm.continuousAt.eventually_const_lt h4
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hnear] with v hv
      change η v • read v = 0
      rw [η.zero_of_le_dist (by simpa [η,dist_zero_right] using hv.le),zero_smul]
  refine ⟨f,hf,?_⟩
  intro z hz
  have hin : z ∈ Metric.ball (0:V) 5 := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  obtain ⟨B,hBj⟩ := hB z hin
  let v : K (tube z) := ⟨s (tube z),hsN _⟩
  have he : f z = read z := by
    change η z • read z = read z
    rw [η.one_of_mem_closedBall (by simpa [η,Metric.mem_closedBall,dist_zero_right] using hz),one_smul]
  have hcoords : ∀ j, f z j = inner ℝ (b j z) (s (tube z)) := fun j ↦ by rw [he]; rfl
  have hv : f z = B.repr v := by
    ext j
    rw [hcoords j,B.repr_apply_apply]
    change inner ℝ (b j z) (s (tube z)) = inner ℝ (B j : E m) (s (tube z))
    rw [hBj j]
  refine ⟨hcoords,?_⟩
  rw [hv]
  change B.repr v = 0 ↔ v.val = 0
  constructor
  · intro h
    have h' := B.repr.injective (h.trans B.repr.map_zero.symm)
    exact congrArg Subtype.val h'
  · intro h
    have h' : v = 0 := Subtype.ext h
    rw [h',map_zero]

/-- At a transverse zero, the derivative of the coefficient readout is a
linear isomorphism. Terms containing derivatives of the moving frame
vanish at the zero. -/
theorem subbundle_coordinates_jet_at_zero
    {n m k : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (K : M → Submodule ℝ (E m)) (s : M → E m) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s)
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (hti : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (hdim : Module.finrank ℝ V = k) (b : Fin k → V → E m)
    (f : V → E k) (hf : ContDiff ℝ ∞ f) (z : V)
    (hb : ∀ j, ContDiffAt ℝ ∞ (b j) z)
    (B : OrthonormalBasis (Fin k) ℝ (K (tube z))) (hBj : ∀ j, (B j : E m) = b j z)
    (hread : ∀ᶠ y in 𝓝 z, ∀ j, f y j = inner ℝ (b j y) (s (tube y)))
    (hzero : s (tube z) = 0)
    (hreg : (mvfderiv 𝓘(ℝ,E n) s (tube z)).toLinearMap.range = K (tube z)) :
    Function.Bijective (fderiv ℝ f z) ∧ ∀ v, fderiv ℝ (s ∘ tube) z v =
      ∑ j, (fderiv ℝ f z v) j • b j z := by
  let u := s ∘ tube
  have hu : ContDiff ℝ ∞ u := (hs.comp ht).contDiff
  have hφ (j : Fin k) (v : V) :
      (fderiv ℝ f z v) j = inner ℝ (b j z) (fderiv ℝ u z v) := by
    let pr := (EuclideanSpace.proj j : E k →L[ℝ] ℝ)
    have h₁ := pr.hasFDerivAt.comp z ((hf.differentiable (by simp)) z).hasFDerivAt
    have h₂ := ((hb j).differentiableAt (by simp)).hasFDerivAt.inner ℝ
      ((hu.differentiable (by simp)) z).hasFDerivAt
    have germ : pr ∘ f =ᶠ[𝓝 z] (fun y ↦ inner ℝ (b j y) (u y)) :=
      hread.mono (fun y hy ↦ hy j)
    have he := h₁.fderiv.symm.trans (germ.fderiv_eq.trans h₂.fderiv)
    have hv := DFunLike.congr_fun he v
    change (fderiv ℝ f z v) j =
      inner ℝ (b j z) (fderiv ℝ u z v) + inner ℝ (fderiv ℝ (b j) z v) (s (tube z)) at hv
    simpa only [hzero,inner_zero_right,add_zero] using hv
  let C := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
  let T := mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E n) tube z
  let A := mvfderiv 𝓘(ℝ,E n) s (tube z)
  have hz : z ∈ tube.source := hsrc.symm ▸ mem_univ z
  have hd : tube.MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,E n) :=
    ⟨ht.contMDiffOn.mdifferentiableOn (by simp),hti.mdifferentiableOn (by simp)⟩
  have hchain : (fderiv ℝ u z).comp C.toContinuousLinearMap = A.comp T := calc
    _ = mvfderiv 𝓘(ℝ,V) u z := mvfderiv_eq_fderiv.symm
    _ = _ := mvfderiv_comp z (hs.mdifferentiable (by simp) _) (ht.mdifferentiable (by simp) _)
  have hone (w : K (tube z)) : ∃ v, fderiv ℝ u z v = w.val := by
    have hw : w.val ∈ A.toLinearMap.range := hreg.symm ▸ w.property
    obtain ⟨v,hv⟩ := hw
    obtain ⟨a,ha⟩ := (hd.mfderiv_bijective hz).2 v
    refine ⟨C a,?_⟩
    have he := DFunLike.congr_fun hchain a
    change fderiv ℝ u z (C a) = A (T a) at he
    exact he.trans ((congrArg A ha).trans hv)
  have hsur : Function.Surjective (fderiv ℝ f z) := by
    intro w
    obtain ⟨v,hv⟩ := hone (B.repr.symm w)
    refine ⟨v,?_⟩
    ext j
    rw [hφ,hv,← hBj j]
    change inner ℝ (B j) (B.repr.symm w) = w j
    rw [← B.repr_apply_apply,B.repr.apply_symm_apply]
  have hdim' : Module.finrank ℝ V = Module.finrank ℝ (E k) := by simpa using hdim
  refine ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f z).toLinearMap) hdim').mpr hsur,hsur⟩,?_⟩
  intro v
  have hm : fderiv ℝ u z v ∈ K (tube z) := by
    obtain ⟨a,rfl⟩ := C.surjective v
    rw [← hreg]
    exact ⟨T a,(DFunLike.congr_fun hchain a).symm⟩
  let w : K (tube z) := ⟨fderiv ℝ u z v,hm⟩
  have hec (j : Fin k) : B.repr w j = (fderiv ℝ f z v) j := by
    rw [B.repr_apply_apply]
    change inner ℝ (B j : E m) (fderiv ℝ u z v) = _
    rw [hBj]
    exact (hφ j v).symm
  have he := congrArg Subtype.val (B.sum_repr w)
  simpa [Submodule.coe_sum,hec,hBj,w] using he.symm

/-- At a transverse zero, the derivative of the coefficient readout is a
linear isomorphism. Terms containing derivatives of the moving frame
vanish at the zero. -/
theorem subbundle_coordinates_regular_at_zero
    {n m k : ℕ} {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (K : M → Submodule ℝ (E m)) (s : M → E m) (hs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E m) ∞ s)
    (tube : OpenPartialHomeomorph V M) (hsrc : tube.source = univ)
    (ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E n) ∞ tube)
    (hti : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,V) ∞ tube.symm tube.target)
    (hdim : Module.finrank ℝ V = k) (b : Fin k → V → E m)
    (f : V → E k) (hf : ContDiff ℝ ∞ f) (z : V)
    (hb : ∀ j, ContDiffAt ℝ ∞ (b j) z)
    (B : OrthonormalBasis (Fin k) ℝ (K (tube z))) (hBj : ∀ j, (B j : E m) = b j z)
    (hread : ∀ᶠ y in 𝓝 z, ∀ j, f y j = inner ℝ (b j y) (s (tube y)))
    (hzero : s (tube z) = 0)
    (hreg : (mvfderiv 𝓘(ℝ,E n) s (tube z)).toLinearMap.range = K (tube z)) :
    Function.Bijective (fderiv ℝ f z) :=
  (subbundle_coordinates_jet_at_zero K s hs tube hsrc ht hti hdim b f hf z hb B hBj
    hread hzero hreg).1

end CriticalEmbedding.Reference


