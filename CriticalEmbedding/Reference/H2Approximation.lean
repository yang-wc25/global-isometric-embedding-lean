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
private theorem transportPair
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (U : Set E) (K L : E → Submodule ℝ F)
    (hK : ContDiffOn ℝ ∞ (fun y ↦ (K y).starProjection) U)
    (hL : ContDiffOn ℝ ∞ (fun y ↦ (L y).starProjection) U)
    (hgap : ∀ y ∈ U, ‖(L y).starProjection - (K y).starProjection‖ < 1)
    (v : Fin 2 → E → F) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U)
    (hold : ∀ y ∈ U, (∀ i, v i y ∈ K y) ∧ Orthonormal ℝ (fun i ↦ v i y)) :
    ∃ w : Fin 2 → E → F, (∀ i, ContDiffOn ℝ ∞ (w i) U) ∧
      ∀ y ∈ U, (∀ i, w i y ∈ L y) ∧ Orthonormal ℝ (fun i ↦ w i y) := by
  let T (y : E) := actualPolarOperator (L y).starProjection (K y).starProjection
  have hT : ContDiffOn ℝ ∞ T U := contDiffOn_actualPolarOperator _ _ U hL hK hgap
  refine ⟨fun i y ↦ T y (v i y), fun i ↦ hT.clm_apply (hv i), ?_⟩
  intro y hy
  let iso := actualNormalPolarEquiv (L y) (K y) (hgap y hy)
  let old (i : Fin 2) : K y := ⟨v i y, (hold y hy).1 i⟩
  have heq (i : Fin 2) : T y (v i y) = (iso (old i) : F) := by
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

/-- A smooth immersion has two actual orthonormal normal columns throughout
any prescribed concentric ball whose closure stays in its immersion chart. -/
private theorem exists_smooth_orthonormal_normal_pair_on_ball
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (P : E → F) (c : E) {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hP : ContDiffOn ℝ ∞ P (Metric.ball c r))
    (hi : ∀ x ∈ Metric.ball c r, Function.Injective (fderiv ℝ P x))
    (hdim : Module.finrank ℝ E + 2 ≤ Module.finrank ℝ F) :
    ∃ e : Fin 2 → E → F,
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
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self (hs.trans hsr)
  have h2 : 2 ≤ Module.finrank ℝ (K c) := by
    have h := (LinearMap.range (fderiv ℝ P c).toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ P c).toLinearMap) (hi c hc)] at h
    change 2 ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ P c).toLinearMap)ᗮ
    omega
  let emb := Fin.castLEEmb h2
  let b (i : Fin 2) := stdOrthonormalBasis ℝ (K c) (emb i)
  have hb : Orthonormal ℝ b := (stdOrthonormalBasis ℝ (K c)).orthonormal.comp emb emb.injective
  have frames (j : ℕ) : j ≤ n + 1 →
      ∃ v : Fin 2 → E → F, (∀ i, ContDiffOn ℝ ∞ (v i) (Metric.ball c s)) ∧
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
      apply transportPair (Metric.ball c s) (L j) (L (j + 1)) (hL j (by omega))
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

end CriticalEmbedding.ThirdBatch02

open Set Manifold GlobalEmbedding.Paper
open scoped ContDiff InnerProductSpace

namespace CriticalEmbedding.ThirdBatch02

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
        Orthonormal ℝ (fun j ↦ b j (e x)) := by
  let f := P ∘ e.symm
  have heS := contMDiffOn_of_mem_maximalAtlas he
  have heT := contMDiffOn_symm_of_mem_maximalAtlas he
  have hed : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨heS.mdifferentiableOn (by simp), heT.mdifferentiableOn (by simp)⟩
  have hf : ContDiffOn ℝ ∞ f (Metric.ball c r) :=
    ((hP.comp_contMDiffOn heT).contDiffOn).mono hball
  have hcoord (z : E) (hz : z ∈ e.target) :
      Function.Injective (fderiv ℝ f z) ∧
        (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ =
          normalSpace (I := 𝓘(ℝ, E)) P (e.symm z) := by
    let D := fderiv ℝ f z
    let C := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    let A := mvfderiv 𝓘(ℝ, E) P (e.symm z)
    let T := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z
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
  obtain ⟨b, hb, hg⟩ := exists_smooth_orthonormal_normal_pair_on_ball f c hs hsr hf
    (fun z hz ↦ (hcoord z (hball hz)).1) (by simpa only [finrank_euclideanSpace_fin] using hdim)
  refine ⟨b, hb, fun j ↦ (hb j).contMDiffOn.comp' heS, ?_⟩
  intro x hx
  obtain ⟨hn, ho⟩ := hg (e x) hx.2
  have hr := (hcoord (e x) (e.map_source hx.1)).2
  rw [e.left_inv hx.1] at hr
  exact ⟨fun j ↦ hr ▸ hn j, ho⟩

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
