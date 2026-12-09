import CriticalEmbedding.Installation.H1SimultaneousHeight
import CriticalEmbedding.Installation.PolarGap
import Initialization.Geometry.CoframeFreezing

/-! # Moving a fixed normal cover along an actual small horizontal update

The prescribed metric measures the change of the two physical derivatives.
Each old normal column is moved by the same genuine polar at the same
physical point, without selecting a different chart, cover or support.
-/

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Installation

variable {n N k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- Ambient expression for carrying a column from the actual old normal fiber
to the actual new normal fiber. -/
def moveNormalColumn (P Q : M → E N) (v : M → E N) (x : M) : E N :=
  actualPolarOperator (normalSpace (I := 𝓘(ℝ,E n)) Q x).starProjection
    (normalSpace (I := 𝓘(ℝ,E n)) P x).starProjection (v x)

/-- A lower bound for the Gram form fixes the perturbation radius explicitly.
It controls the full normal projection of every subsequent differential. -/
theorem normal_gap_of_metric_gram_lower (g : Reference.Draft.Metric n M)
    (P : M → E N) {β : ℝ} (hβ : 0 < β)
    (hfloor : ∀ x w, β * g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ,E n)) P x w w) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ x w, Real.sqrt β * ‖w‖ ≤ ‖mvfderiv 𝓘(ℝ,E n) P x w‖) ∧
      ∀ (Q : M → E N) (τ : ℝ), 0 ≤ τ → τ ≤ Real.sqrt β / 6 →
        (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ τ*‖w‖) →
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q x)) ∧
        ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) Q x).starProjection -
          (normalSpace (I := 𝓘(ℝ,E n)) P x).starProjection‖ ≤ 3*τ / Real.sqrt β := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let a := Real.sqrt β
  have ha : 0 < a := Real.sqrt_pos.mpr hβ
  have hA (x : M) (w : TangentSpace 𝓘(ℝ,E n) x) : a*‖w‖ ≤ ‖mvfderiv 𝓘(ℝ,E n) P x w‖ := by
    apply (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg w)) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hβ.le,← real_inner_self_eq_norm_sq]
    rw [← real_inner_self_eq_norm_sq]
    exact hfloor x w
  refine ⟨hA,?_⟩
  intro Q τ hτ hsmall hdiff
  change τ ≤ a/6 at hsmall
  have point (x : M) :
      Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q x) ∧
      ‖(normalSpace (I := 𝓘(ℝ,E n)) Q x).starProjection -
        (normalSpace (I := 𝓘(ℝ,E n)) P x).starProjection‖ ≤ 3*τ/a := by
    let A := mvfderiv 𝓘(ℝ,E n) P x
    let B := mvfderiv 𝓘(ℝ,E n) Q x
    let D := B-A
    have hD : ‖D‖ ≤ τ := D.opNorm_le_bound hτ (hdiff x)
    have hclose : (1:ℝ)*‖D‖ ≤ a/2 := by linarith
    have heq : A+(1:ℝ) • D = B := by simp [D]
    have hB := PolarGap.perturbed_frame_lower A D a 1 (by norm_num) (hA x) hclose
    rw [heq] at hB
    have hg := PolarGap.normal_projection_gap A D a 1 ha (by norm_num) (hA x) hclose
    rw [heq,one_mul] at hg
    refine ⟨?_,?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro w hw
      by_contra hnw
      have hz : B w = 0 := hw
      have h := hB w
      rw [hz,norm_zero] at h
      exact (not_lt_of_ge h) (mul_pos (half_pos ha) (norm_pos_iff.mpr hnw))
    · change ‖(PolarGap.firstJetNormal B).starProjection - (PolarGap.firstJetNormal A).starProjection‖ ≤ _
      calc
        _ ≤ ‖D‖*(3/a) := hg
        _ ≤ τ*(3/a) := mul_le_mul_of_nonneg_right hD (by positivity)
        _ = _ := by ring
  exact ⟨fun x => (point x).1,fun x => (point x).2⟩

/-- A quantitative physical differential estimate supplies immersion and the
projection gap for the new map. The floor is chosen from the independently
prescribed metric and old immersion before the later map or tolerance. -/
theorem exists_metric_normal_gap_radius [CompactSpace M] (g : Reference.Draft.Metric n M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) P x)) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ a > (0:ℝ), (∀ x w, a*‖w‖ ≤ ‖mvfderiv 𝓘(ℝ,E n) P x w‖) ∧
      ∀ (Q : M → E N) (τ : ℝ), 0 ≤ τ → τ ≤ a/6 →
        (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ τ*‖w‖) →
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q x)) ∧
        ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) Q x).starProjection -
          (normalSpace (I := 𝓘(ℝ,E n)) P x).starProjection‖ ≤ 3*τ/a := by
  obtain ⟨β,hβ,hfloor⟩ := Reference.exists_uniform_immersion_gram_lower g P hP hi
  exact ⟨Real.sqrt β, Real.sqrt_pos.mpr hβ, normal_gap_of_metric_gram_lower g P hβ hfloor⟩

/-- The height fixes the same differential radius for every smooth horizontal
placement. A subsequent perturbation of the full graph has a quantitative
normal-projection bound even when the horizontal placement has singular
differential. The two metric identities refer to this same height and graph. -/
theorem exists_fixed_height_normal_gap_radius [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M) (cb db a : ℝ),
      0 < δ ∧ 0 < cb ∧ 0 < db ∧ 0 < a ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      ∀ Q : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q →
        let F := initialCriticalGraph hn δ Q b
        ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
        Reference.Draft.heightMargins F d cb db ∧
        (∀ x v w, originalResidual g F x v w =
          g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) Q x v w) ∧
        (∀ x w, a * ‖w‖ ≤ ‖mvfderiv 𝓘(ℝ,E n) F x w‖) ∧
        ∀ (G : M → E (criticalDim n)) (τ : ℝ), 0 ≤ τ → τ ≤ a/6 →
          (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) G x w - mvfderiv 𝓘(ℝ,E n) F x w‖ ≤ τ*‖w‖) →
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) G x)) ∧
          ∀ x, ‖(normalSpace (I := 𝓘(ℝ,E n)) G x).starProjection -
            (normalSpace (I := 𝓘(ℝ,E n)) F x).starProjection‖ ≤ 3*τ/a := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,δ,g',cb,db,β,hδ,hcb,hdb,hβ,hbase,hhalf,graph⟩ :=
    exists_fixed_height_with_uniform_gram_lower hn g
  refine ⟨b,δ,g',cb,db,Real.sqrt β,hδ,hcb,hdb,Real.sqrt_pos.mpr hβ,hbase,hhalf,?_⟩
  intro Q hQ F
  obtain ⟨hF,closed,height,residual,floor,_⟩ := graph Q hQ
  exact ⟨hF,closed,height,residual,normal_gap_of_metric_gram_lower g F hβ floor⟩

/-- The complete physical derivative change from the original map is at
most the sum of the actual step bounds. This permits transport directly from
the original frame through one polar for every later partial stage. -/
theorem derivative_displacement_of_stage_bounds (g : Reference.Draft.Metric n M)
    (P : ℕ → M → E N) (τ : ℕ → ℝ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ j x w, ‖mvfderiv 𝓘(ℝ,E n) (P (j+1)) x w - mvfderiv 𝓘(ℝ,E n) (P j) x w‖ ≤ τ j*‖w‖) →
    ∀ r x w, ‖mvfderiv 𝓘(ℝ,E n) (P r) x w - mvfderiv 𝓘(ℝ,E n) (P 0) x w‖ ≤
      (∑ j ∈ Finset.range r, τ j)*‖w‖ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h r x w
  let Y (j : ℕ) := mvfderiv 𝓘(ℝ,E n) (P j) x w
  change ‖Y r - Y 0‖ ≤ _
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      ‖Y (r+1) - Y 0‖ = ‖(Y (r+1) - Y r) + (Y r - Y 0)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Y (r+1) - Y r‖ + ‖Y r - Y 0‖ := norm_add_le _ _
      _ ≤ τ r*‖w‖ + (∑ j ∈ Finset.range r, τ j)*‖w‖ := add_le_add (h r x w) ih
      _ = _ := by rw [Finset.sum_range_succ,add_mul,add_comm]

/-- Smooth transported columns on the entire old patch; orthonormality holds
in the true new normal fiber. Their displacement is controlled pointwise by
the distance of the two genuine projections. -/
theorem moveNormalColumn_smooth_orthonormal (P Q : M → E N) (U : Set M)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hQ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q)
    (hiP : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) P x))
    (hiQ : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q x))
    (v : Fin k → M → E N) (hv : ∀ j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v j) U)
    (hcols : ∀ x ∈ U, (∀ j, v j x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x) ∧ Orthonormal ℝ (fun j => v j x))
    (hgap : ∀ x ∈ U, ‖(normalSpace (I := 𝓘(ℝ,E n)) Q x).starProjection -
          (normalSpace (I := 𝓘(ℝ,E n)) P x).starProjection‖ ≤ (1/2:ℝ)) :
    (∀ j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (moveNormalColumn (n := n) P Q (v j)) U) ∧
    ∀ x ∈ U, (∀ j, moveNormalColumn (n := n) P Q (v j) x ∈ normalSpace (I := 𝓘(ℝ,E n)) Q x) ∧
      Orthonormal ℝ (fun j => moveNormalColumn (n := n) P Q (v j) x) ∧
      ∀ j, ‖moveNormalColumn (n := n) P Q (v j) x - v j x‖ ≤ (7/3:ℝ)*
        ‖(normalSpace (I := 𝓘(ℝ,E n)) Q x).starProjection -
          (normalSpace (I := 𝓘(ℝ,E n)) P x).starProjection‖ := by
  let K (x : M) := normalSpace (I := 𝓘(ℝ,E n)) P x
  let L (x : M) := normalSpace (I := 𝓘(ℝ,E n)) Q x
  let R (x : M) := actualPolarOperator (L x).starProjection (K x).starProjection
  have hs : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N →L[ℝ] E N) ∞ R U :=
    contMDiffOn_actualPolarOperator _ _ _ U (smooth_immersion_normal_projection Q hQ hiQ).contMDiffOn
      (smooth_immersion_normal_projection P hP hiP).contMDiffOn
      (fun x hx => (hgap x hx).trans_lt (by norm_num))
  refine ⟨fun j => hs.clm_apply (hv j),?_⟩
  intro x hx
  have hlt := (hgap x hx).trans_lt (by norm_num : (1/2:ℝ)<1)
  let T := actualNormalPolarEquiv (L x) (K x) hlt
  let old (j : Fin k) : K x := ⟨v j x,(hcols x hx).1 j⟩
  have happ (j : Fin k) : moveNormalColumn (n := n) P Q (v j) x = (T (old j) : E N) := by
    change actualPolarOperator (L x).starProjection (K x).starProjection (old j : E N) = _
    rw [← actualNormalPolarEquiv_operator (L x) (K x) hlt]
    simp [T,ContinuousLinearMap.comp_apply]
  refine ⟨fun j => (happ j).symm ▸ (T (old j)).property,?_,?_⟩
  · apply orthonormal_iff_ite.mpr
    intro i j
    rw [happ,happ]
    change inner ℝ (T (old i)) (T (old j)) = _
    rw [T.inner_map_map]
    exact orthonormal_iff_ite.mp (hcols x hx).2 i j
  · intro j
    have hpr : (K x).starProjection (v j x) = v j x := by
      exact Submodule.starProjection_eq_self_iff.mpr ((hcols x hx).1 j)
    have hop := PolarGap.forward_polar_gap (K x) (L x) (hgap x hx)
    calc
      _ = ‖(R x - (K x).starProjection) (v j x)‖ := by
        rw [sub_apply,hpr]
        rfl
      _ ≤ ‖R x - (K x).starProjection‖ * ‖v j x‖ := (R x - (K x).starProjection).le_opNorm _
      _ ≤ _ := by rw [(hcols x hx).2.norm_eq_one j,mul_one]; exact hop

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- Once the actual columns are fixed, every selected finite set of genuine
chart buffers has a common price for all their derivatives up to the requested
order. Both the menu and any block may be empty. -/
theorem exists_column_compact_chart_budget {ι : Type*} (U : ι → Set M)
    (hU : ∀ i, IsOpen (U i)) (v : ι → Fin k → M → E N)
    (hv : ∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v i j) (U i))
    {m : ℕ} (slot : Fin m → ι) (e : Fin m → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (K : Fin m → Set (E n)) (hK : ∀ i, IsCompact (K i))
    (hsub : ∀ i z, z ∈ K i → z ∈ (e i).target ∧ (e i).symm z ∈ U (slot i))
    (J : ℕ) : ∃ C > (0:ℝ), ∀ i j ℓ, ℓ ≤ J → ∀ z ∈ K i,
      ‖iteratedFDeriv ℝ ℓ ((v (slot i) j) ∘ ((e i).symm : E n → M)) z‖ ≤ C := by
  classical
  let O (i : Fin m) := (e i).target ∩ (e i).symm ⁻¹' U (slot i)
  have hlocal (i : Fin m) (j : Fin k) :
      ContDiffOn ℝ ∞ ((v (slot i) j) ∘ ((e i).symm : E n → M)) (O i) := by
    intro z hz
    have h := (hv (slot i) j).contMDiffAt ((hU (slot i)).mem_nhds hz.2)
    exact (h.comp z (contMDiffAt_symm_of_mem_maximalAtlas (he i) hz.1)).contDiffAt.contDiffWithinAt
  have prices (i : Fin m) (j : Fin k) := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    (hK i) ((e i).isOpen_inter_preimage_symm (hU (slot i))) (hsub i) _ (hlocal i j)
  choose B hB hbd using prices
  let C := ∑ i, ∑ j, ∑ ℓ ∈ Finset.range (J+1), B i j ℓ
  have hinner (i : Fin m) (j : Fin k) := Finset.sum_nonneg (s := Finset.range (J+1)) (fun ℓ _ => hB i j ℓ)
  have hrow (i : Fin m) := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hinner i j)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hrow i)
  refine ⟨C+1,by linarith,?_⟩
  intro i j ℓ hℓ z hz
  calc
    _ ≤ B i j ℓ := hbd i j ℓ z hz
    _ ≤ ∑ r ∈ Finset.range (J+1), B i j r :=
      Finset.single_le_sum (fun r _ => hB i j r) (Finset.mem_range.mpr (by omega))
    _ ≤ ∑ l, ∑ r ∈ Finset.range (J+1), B i l r :=
      Finset.single_le_sum (fun l _ => hinner i l) (Finset.mem_univ j)
    _ ≤ C := Finset.single_le_sum (fun i _ => hrow i) (Finset.mem_univ i)
    _ ≤ C+1 := by linarith

/-- The same finite open cover and old columns are used for every sufficiently
small later actual update. The a priori threshold controls the true normal
spaces and all column values. Chart derivative budgets are subsequently
obtained on the selected physical compact sets for those same columns. -/
theorem exists_fixed_cover_normal_transport [CompactSpace M] (P : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) P x)) (hk : k ≤ N-n) :
    ∃ (s : Finset M) (U : s → Set M) (v : s → Fin k → M → E N),
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v i j) (U i)) ∧
      (∀ i x, x ∈ U i → (∀ j, v i j x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x) ∧
        Orthonormal ℝ (fun j => v i j x)) ∧
      ∀ g : Reference.Draft.Metric n M,
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
        ∃ a > (0:ℝ), ∀ (Q : M → E N), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q →
          ∀ τ : ℝ, 0 ≤ τ → τ ≤ a/6 →
          (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ τ*‖w‖) →
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q x)) ∧
          (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (moveNormalColumn (n := n) P Q (v i j)) (U i)) ∧
          (∀ i x, x ∈ U i →
            (∀ j, moveNormalColumn (n := n) P Q (v i j) x ∈ normalSpace (I := 𝓘(ℝ,E n)) Q x) ∧
            Orthonormal ℝ (fun j => moveNormalColumn (n := n) P Q (v i j) x) ∧
            ∀ j, ‖moveNormalColumn (n := n) P Q (v i j) x - v i j x‖ ≤ 7*τ/a) ∧
          ∀ (m : ℕ) (slot : Fin m → s) (e : Fin m → OpenPartialHomeomorph M (E n)),
            (∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) →
            ∀ K : Fin m → Set (E n), (∀ i, IsCompact (K i)) →
            (∀ i z, z ∈ K i → z ∈ (e i).target ∧ (e i).symm z ∈ U (slot i)) →
            ∀ J : ℕ, ∃ C > (0:ℝ), ∀ i j ℓ, ℓ ≤ J → ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ ℓ ((moveNormalColumn (n := n) P Q (v (slot i) j)) ∘ ((e i).symm : E n → M)) z‖ ≤ C := by
  obtain ⟨s,U,v,ho,hcover,hv,hcols⟩ := exists_finite_normal_columns P hP hi hk
  refine ⟨s,U,v,ho,hcover,hv,hcols,?_⟩
  intro g
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨a,ha,_,control⟩ := exists_metric_normal_gap_radius g P hP hi
  refine ⟨a,ha,?_⟩
  intro Q hQ τ hτ ht hdiff
  obtain ⟨hiQ,gap⟩ := control Q τ hτ ht hdiff
  have hhalf : 3*τ/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  have moved (i : s) := moveNormalColumn_smooth_orthonormal P Q (U i) hP hQ hi hiQ
    (v i) (hv i) (hcols i) (fun x _ => (gap x).trans hhalf)
  refine ⟨hiQ,fun i => (moved i).1,?_,?_⟩
  · intro i x hx
    obtain ⟨hmem,horth,hb⟩ := (moved i).2 x hx
    refine ⟨hmem,horth,fun j => (hb j).trans ?_⟩
    calc
      _ ≤ (7/3:ℝ)*(3*τ/a) := mul_le_mul_of_nonneg_left (gap x) (by norm_num)
      _ = _ := by ring
  · intro m slot e he K hK hsub J
    exact exists_column_compact_chart_budget U (fun i => (ho i).1)
      (fun i j => moveNormalColumn (n := n) P Q (v i j)) (fun i => (moved i).1) slot e he K hK hsub J

#print axioms normal_gap_of_metric_gram_lower
#print axioms exists_metric_normal_gap_radius
#print axioms exists_fixed_height_normal_gap_radius
#print axioms derivative_displacement_of_stage_bounds
#print axioms moveNormalColumn_smooth_orthonormal
#print axioms exists_column_compact_chart_budget
#print axioms exists_fixed_cover_normal_transport
end CriticalEmbedding.Installation
