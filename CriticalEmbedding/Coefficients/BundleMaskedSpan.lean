import CriticalEmbedding.Coefficients.MaskedSpan
import CriticalEmbedding.Stress.BundleKernelEstimates
import Mathlib.Topology.VectorBundle.FiniteDimensional

/-! Uniform named-score bounds on the actual finite rank material bundle.
The source norm is the actual Riemannian norm. Each local model is used
only near its anchor, and the estimates are glued over the compact mark. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Bundle Set Filter Metric
open scoped Topology BigOperators Classical

variable {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A map with trivial kernel on a finite-dimensional source stays
bounded below on one operator-norm neighborhood. The target need not have
the same dimension. -/
theorem eventually_lower_bound_of_injective (F : S →L[ℝ] T) (hinj : Function.Injective F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ G in 𝓝 F, ∀ v, c * ‖v‖ ≤ ‖G v‖ := by
  have hpos (x : S) (hx : x ∈ sphere (0 : S) 1) : 0 < ‖F x‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h := mem_sphere_zero_iff_norm.mp hx
    rw [hinj (hz.trans (map_zero F).symm), norm_zero] at h
    norm_num at h
  obtain ⟨c, hc, hfloor⟩ := (isCompact_sphere (0 : S) 1).exists_forall_le'
    F.continuous.norm.continuousOn hpos
  have hinit (v : S) : c * ‖v‖ ≤ ‖F v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hn := norm_ne_zero_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
    calc
      _ ≤ ‖F u‖ * ‖v‖ := mul_le_mul_of_nonneg_right
        (hfloor u (mem_sphere_zero_iff_norm.mpr hu)) (norm_nonneg _)
      _ = ‖F v‖ := by
        rw [show u = ‖v‖⁻¹ • v from rfl, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        field_simp [hn]
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [ball_mem_nhds F (half_pos hc)] with G hG
  intro v
  have hd : ‖G - F‖ < c/2 := by simpa only [mem_ball, dist_eq_norm] using hG
  have htriangle : ‖F v‖ ≤ ‖G v‖ + ‖(G-F) v‖ := by
    calc
      _ = ‖G v + (F v - G v)‖ := by congr 1; abel
      _ ≤ ‖G v‖ + ‖F v - G v‖ := norm_add_le _ _
      _ = _ := by rw [ContinuousLinearMap.sub_apply, norm_sub_rev (F v) (G v)]
  have he := ((G-F).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
  linarith [hinit v]

section ActualBundle

variable {P K S T : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {V H : P × K → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [∀ z, NormedAddCommGroup (H z)] [∀ z, InnerProductSpace ℝ (H z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace T H)] [FiberBundle T H] [VectorBundle ℝ T H]
  [IsContinuousRiemannianBundle S V] [IsContinuousRiemannianBundle T H]

/-- An actual Hom-section, injective at every initial mark, has one lower
bound near the whole compact slice. Finite chart coordinate distortions are
charged in both directions; no global frame or constant kernel is used. -/
theorem uniform_injective_bundle_bound
    (F : (z : P × K) → V z →L[ℝ] H z) (p₀ : P)
    (hF : ∀ k, ContinuousAt (fun z => TotalSpace.mk' (S →L[ℝ] T) z (F z)) (p₀, k))
    (hinj : ∀ k, Function.Injective (F (p₀, k))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (v : V (p,k)), ‖v‖ ≤ L * ‖F (p,k) v‖ := by
  let good (L : ℝ) (z : P × K) := ∀ v : V z, ‖v‖ ≤ L * ‖F z v‖
  have enlarge {a b : ℝ} {z : P × K} (h : a ≤ b) (hg : good a z) : good b z :=
    fun v => (hg v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hlocal (k : K) : ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 (p₀,k), good L z := by
    let z₀ := (p₀, k)
    let Fm (z : P × K) := ContinuousLinearMap.inCoordinates S V T H z₀ z z₀ z (F z)
    have hcont : ContinuousAt Fm z₀ := by
      have h := hF k
      simp only [continuousAt_hom_bundle] at h
      exact h.2
    let eV := trivializationAt S V z₀
    let eH := trivializationAt T H z₀
    have hm (z : P × K) (hz : z ∈ eV.baseSet) (hz' : z ∈ eH.baseSet) (v : V z) :
        Fm z (eV.continuousLinearEquivAt ℝ z hz v) = eH.continuousLinearEquivAt ℝ z hz' (F z v) := by
      dsimp only [Fm]
      rw [ContinuousLinearMap.inCoordinates_eq hz hz']
      change (eH ⟨z, F z (eV.symm z (eV ⟨z,v⟩).2)⟩).2 = (eH ⟨z, F z v⟩).2
      rw [eV.symm_apply_apply_mk hz]
    have hzv := mem_baseSet_trivializationAt S V z₀
    have hzh := mem_baseSet_trivializationAt T H z₀
    have hmodel : Function.Injective (Fm z₀) := by
      intro u v huv
      obtain ⟨a, rfl⟩ := (eV.continuousLinearEquivAt ℝ z₀ hzv).surjective u
      obtain ⟨b, rfl⟩ := (eV.continuousLinearEquivAt ℝ z₀ hzv).surjective v
      rw [hm z₀ hzv hzh, hm z₀ hzv hzh] at huv
      exact congrArg _ (hinj k ((eH.continuousLinearEquivAt ℝ z₀ hzh).injective huv))
    obtain ⟨c, hc, hnear⟩ := eventually_lower_bound_of_injective (Fm z₀) hmodel
    obtain ⟨a, ha, hVa⟩ := eventually_norm_symmL_trivializationAt_lt S V z₀
    obtain ⟨b, hb, hHb⟩ := eventually_norm_trivializationAt_lt T H z₀
    refine ⟨a*b/c, div_pos (mul_pos ha hb) hc, ?_⟩
    filter_upwards [hcont.tendsto hnear, eV.open_baseSet.mem_nhds hzv,
      eH.open_baseSet.mem_nhds hzh, hVa, hHb] with z hbound hv hh hVa' hHb'
    intro v
    let s := eV.continuousLinearEquivAt ℝ z hv
    let t := eH.continuousLinearEquivAt ℝ z hh
    have hsn : ‖s.symm.toContinuousLinearMap‖ ≤ a := by
      rw [show s = eV.continuousLinearEquivAt ℝ z hv from rfl, eV.symm_continuousLinearEquivAt_eq' hv]
      exact hVa'.le
    have htn : ‖t.toContinuousLinearMap‖ ≤ b := by
      rw [show t = eH.continuousLinearEquivAt ℝ z hh from rfl, eH.coe_continuousLinearEquivAt_eq' hh]
      exact hHb'.le
    have hx : ‖v‖ ≤ a * ‖s v‖ := by
      calc
        _ = ‖s.symm (s v)‖ := by rw [s.symm_apply_apply]
        _ ≤ _ := (s.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hsn (norm_nonneg _))
    have hy : c * ‖s v‖ ≤ b * ‖F z v‖ := by
      calc
        _ ≤ ‖Fm z (s v)‖ := hbound _
        _ = ‖t (F z v)‖ := congrArg norm (hm z hv hh v)
        _ ≤ _ := (t.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right htn (norm_nonneg _))
    calc
      ‖v‖ ≤ (a*b*‖F z v‖)/c := (le_div_iff₀ hc).mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hx hc.le, mul_le_mul_of_nonneg_left hy ha.le])
      _ = _ := by ring
  let works (s : Set K) := ∃ L : ℝ, 0 < L ∧ ∀ᶠ p in 𝓝 p₀, ∀ k ∈ s, good L (p,k)
  have hall : works (univ : Set K) := by
    refine isCompact_univ.induction_on (p := works) ?_ ?_ ?_ ?_
    · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ h => False.elim h⟩
    · rintro s t hst ⟨L, hL, h⟩
      exact ⟨L, hL, h.mono fun p hp k hk => hp k (hst hk)⟩
    · rintro s t ⟨L, hL, hs⟩ ⟨R, _, ht⟩
      refine ⟨max L R, hL.trans_le (le_max_left _ _), ?_⟩
      filter_upwards [hs, ht] with p h1 h2
      rintro k (hk | hk)
      · exact enlarge (le_max_left _ _) (h1 k hk)
      · exact enlarge (le_max_right _ _) (h2 k hk)
    · intro k _
      obtain ⟨L, hL, h⟩ := hlocal k
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp h
      refine ⟨v, mem_nhdsWithin_of_mem_nhds hv, L, hL, ?_⟩
      filter_upwards [hu] with p hp
      exact fun j hj => huv ⟨hp, hj⟩
  obtain ⟨L, hL, h⟩ := hall
  exact ⟨L, hL, h.mono fun p hp k => hp k (mem_univ k)⟩

end ActualBundle

section JointNamedMap

variable {J V : Type*} [Fintype J] [DecidableEq J] {q : ℕ}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Place all held readings and the nominated masked readings in disjoint
Euclidean coordinates. Its value on the held kernel has squared norm
exactly equal to the original named score sum. -/
def heldMaskedReadout (B : V →L[ℝ] (Fin q → ℝ)) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (s : Finset J) : V →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ J) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ⊕ J => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim (fun i => (ContinuousLinearMap.proj i).comp B)
      (fun j => if j ∈ s then mask j • row j else 0)))

@[simp] theorem heldMaskedReadout_held (B : V →L[ℝ] (Fin q → ℝ)) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (s : Finset J) (v : V) (i : Fin q) :
    heldMaskedReadout B row mask s v (Sum.inl i) = B v i := rfl

@[simp] theorem heldMaskedReadout_optional (B : V →L[ℝ] (Fin q → ℝ)) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (s : Finset J) (v : V) (j : J) :
    heldMaskedReadout B row mask s v (Sum.inr j) = if j ∈ s then mask j * row j v else 0 := by
  by_cases hj : j ∈ s <;> simp [heldMaskedReadout, hj]

theorem heldMaskedReadout_norm_sq (B : V →L[ℝ] (Fin q → ℝ)) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (s : Finset J) (v : V) (hv : B v = 0) :
    ‖heldMaskedReadout B row mask s v‖ ^ 2 = ∑ j ∈ s, (mask j * row j v)^2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp [hv]

theorem heldMaskedReadout_injective (B : V →L[ℝ] (Fin q → ℝ)) (row : J → V →L[ℝ] ℝ)
    (mask : J → ℝ) (s : Finset J) (k d : ℕ) (hsize : k+d ≤ s.card)
    (hloss : (s.filter fun j => mask j = 0).card ≤ d)
    (hdetect : ∀ v : V, B v = 0 → v ≠ 0 →
      ∀ t : Finset J, t ⊆ s → t.card = k → ∃ i ∈ t, row i v ≠ 0) :
    Function.Injective (heldMaskedReadout B row mask s) := by
  intro x y hxy
  let v := x-y
  have hz : heldMaskedReadout B row mask s v = 0 := by rw [show v = x-y from rfl, map_sub, hxy, sub_self]
  have hb : B v = 0 := funext fun i => congrArg (fun t : EuclideanSpace ℝ (Fin q ⊕ J) => t (Sum.inl i)) hz
  by_contra h
  have hp := Continuation.maskedSquareSum_pos s mask (fun j => row j v) k d hsize hloss
    (hdetect v hb (fun hv => h (sub_eq_zero.mp hv)))
  rw [← heldMaskedReadout_norm_sq B row mask s v hb, hz, norm_zero] at hp
  norm_num at hp

end JointNamedMap

section MaskedBundle

variable {P K S J : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype J] [DecidableEq J] {q : ℕ} {V : P × K → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [IsContinuousRiemannianBundle S V]

/-- Uniform C05 lower bound measured in the actual fiber inner products
of a possibly nontrivial bundle. Only the zero-coupling tests use the
erasure hypotheses. Every subsequent marked kernel, score and mask is
the actual field at the new coupling. -/
theorem compact_bundle_masked_scores
    (B : (z : P × K) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : P × K) → J → V z →L[ℝ] ℝ) (mask : P × K → J → ℝ) (p₀ : P)
    (raw loss m : ℕ) (hbudget : raw + loss ≤ m)
    (hcont : ∀ s : Finset J, s.card = m → ∀ k : K,
      ContinuousAt (fun z : P × K =>
        (TotalSpace.mk' (S →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ J))
          z (heldMaskedReadout (B z) (row z) (mask z) s) :
          TotalSpace (S →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ J))
            (fun z => V z →L[ℝ] Bundle.Trivial (P × K) (EuclideanSpace ℝ (Fin q ⊕ J)) z))) (p₀,k))
    (hloss : ∀ k, (Finset.univ.filter fun i => mask (p₀,k) i = 0).card ≤ loss)
    (hraw : ∀ k (v : V (p₀,k)), B (p₀,k) v = 0 → v ≠ 0 →
      ∀ t : Finset J, t.card = raw → ∃ i ∈ t, row (p₀,k) i v ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ p in 𝓝 p₀, ∀ s : Finset J, s.card = m → ∀ k (v : V (p,k)),
      B (p,k) v = 0 → κ * ‖v‖^2 ≤ ∑ i ∈ s, (mask (p,k) i * row (p,k) i v)^2 := by
  classical
  let Lists := {s : Finset J // s.card = m}
  have each (t : Lists) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in 𝓝 p₀, ∀ k (v : V (p,k)), B (p,k) v = 0 →
      c * ‖v‖^2 ≤ ∑ i ∈ t.val, (mask (p,k) i * row (p,k) i v)^2 := by
    let F (z : P × K) := heldMaskedReadout (B z) (row z) (mask z) t.val
    have hi (k : K) : Function.Injective (F (p₀,k)) := by
      apply heldMaskedReadout_injective _ _ _ _ raw loss (by simpa only [t.property] using hbudget)
      · apply le_trans (Finset.card_le_card ?_) (hloss k)
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro v hv hv' s _ hs
        exact hraw k v hv hv' s hs
    obtain ⟨L, hL, hnear⟩ := uniform_injective_bundle_bound (S := S)
      (T := EuclideanSpace ℝ (Fin q ⊕ J))
      (H := Bundle.Trivial (P × K) (EuclideanSpace ℝ (Fin q ⊕ J)))
      F p₀ (hcont t.val t.property) hi
    refine ⟨(L⁻¹)^2, sq_pos_of_pos (inv_pos.mpr hL), ?_⟩
    filter_upwards [hnear] with p hp
    intro k v hv
    have h : L⁻¹ * ‖v‖ ≤ ‖F (p,k) v‖ := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] using
        (mul_le_mul_of_nonneg_left (hp k v) (inv_nonneg.mpr hL.le))
    calc
      _ = (L⁻¹ * ‖v‖)^2 := (mul_pow _ _ _).symm
      _ ≤ ‖F (p,k) v‖^2 := (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hL.le)
        (norm_nonneg _)) (norm_nonneg _)).mpr h
      _ = _ := heldMaskedReadout_norm_sq _ _ _ _ _ hv
  choose c hc hnear using each
  obtain ⟨κ, hκ, hsmall⟩ := Continuation.finitePositiveLowerBounds c hc
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [eventually_all.mpr hnear] with p hp
  intro s hs k v hv
  exact (mul_le_mul_of_nonneg_right (hsmall ⟨s,hs⟩) (sq_nonneg _)).trans
    (hp ⟨s,hs⟩ k v hv)

end MaskedBundle


/-- The spatial deletion test in the material fiber at x. No global
identification between distinct fibers appears in its statement. -/
def FiberRawDeletionExclusion {M J : Type*} {q : ℕ} {W : M → Type*}
    [∀ x, Zero (W x)] (old : (x : M) → Fin q → W x → ℝ)
    (opt : (x : M) → J → W x → ℝ) (erasedBudget rawSize : ℕ) : Prop :=
  ∀ x (e : Finset (Fin q)), e.card ≤ erasedBudget → ∀ s : Finset J, s.card = rawSize →
    ∀ w : W x, (∀ i ∉ e, old x i w = 0) → (∀ i ∈ s, opt x i w = 0) → w = 0

/-- The chart-level raw election transports to the material fibers using
only a frame over the corresponding chart. Readings may be multiplied
by different nonzero factors on different charts. -/
theorem fiberRawDeletion_of_charts {M J T : Type*} {q : ℕ} {W : M → Type*}
    [∀ x, Zero (W x)] {X V : T → Type*} [∀ c, Zero (V c)]
    (atPoint : ∀ c, X c → M) (cover : ∀ x, ∃ c y, atPoint c y = x)
    (inFrame : ∀ c y, W (atPoint c y) → V c)
    (hinj : ∀ c y w, inFrame c y w = 0 → w = 0)
    (old : ∀ x, Fin q → W x → ℝ) (opt : ∀ x, J → W x → ℝ)
    (localOld : ∀ c, X c → Fin q → V c → ℝ) (localOpt : ∀ c, X c → J → V c → ℝ)
    (hold : ∀ c y j w, old (atPoint c y) j w = 0 → localOld c y j (inFrame c y w) = 0)
    (hopt : ∀ c y j w, opt (atPoint c y) j w = 0 → localOpt c y j (inFrame c y w) = 0)
    (erasedBudget rawSize : ℕ)
    (hlocal : ∀ c, RawDeletionExclusion (localOld c) (localOpt c) erasedBudget rawSize) :
    FiberRawDeletionExclusion old opt erasedBudget rawSize := by
  intro x e he s hs
  obtain ⟨c, y, rfl⟩ := cover x
  intro w hw ho
  exact hinj c y w (hlocal c y e he s hs _ (fun j hj => hold c y j w (hw j hj))
    (fun j hj => hopt c y j w (ho j hj)))

section PhysicalBundle

variable {M K S J Site : Type*} [TopologicalSpace M] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype J] [DecidableEq J] [Fintype Site] {q n b l : ℕ}
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  {V : ℝ × K → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [IsContinuousRiemannianBundle S V]

/-- The actual master table supplies the raw-kernel test at coupling zero
in the material fibers. The resulting single positive interval works in
the true Riemannian norm on the nontrivial coupled source bundle. -/
theorem actual_master_bundle_masked_window
    (foot : K → M) (toMaterial : ∀ k, V (0,k) ≃ₗ[ℝ] W (foot k))
    (target : Site → Fin q) (χ : Site → M → ℝ)
    (pair : ∀ x, Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (W x →ₗ[ℝ] ℝ))
    (old : M → Fin q → Matrix (Fin n) (Fin n) ℝ) (optional : ∀ x, J → W x →ₗ[ℝ] ℝ)
    (receiver : Fin q → Fin 2) (diag : K → Fin q → ℝ) (hdiag : ∀ k j, diag k j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin b) (Fin l) ℝ) (detector : Fin q → Fin l → ℝ)
    (harmonic : K → Fin 2 → Fin b → Matrix (Fin n) (Fin n) ℝ)
    (B : (z : ℝ × K) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × K) → J → V z →L[ℝ] ℝ) (mask : ℝ × K → J → ℝ)
    (maxErased raw loss m : ℕ) (hbudget : raw + loss ≤ m) (hcount : m ≤ Fintype.card J)
    (hraw : FiberRawDeletionExclusion (fun x j v => pair x (old x j) v)
      (fun x j v => optional x j v) maxErased raw)
    (hsites : ∀ x, (Incidence.activeSiteNames χ x).card ≤ maxErased)
    (hmaster : ∀ k v j, B (0,k) v j = pair (foot k)
      (Incidence.masterRows (old (foot k)) receiver (diag k)
        (fun i => Incidence.siteAmplitude target χ i (foot k)) δ code detector (harmonic k) j)
      (toMaterial k v))
    (hopt : ∀ k i v, row (0,k) i v = optional (foot k) i (toMaterial k v))
    (hloss : ∀ k, (Finset.univ.filter fun i => mask (0,k) i = 0).card ≤ loss)
    (hcont : ∀ s : Finset J, s.card = m → ∀ k : K,
      ContinuousAt (fun z : ℝ × K =>
        (TotalSpace.mk' (S →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ J))
          z (heldMaskedReadout (B z) (row z) (mask z) s) :
          TotalSpace (S →L[ℝ] EuclideanSpace ℝ (Fin q ⊕ J))
            (fun z => V z →L[ℝ] Bundle.Trivial (ℝ × K) (EuclideanSpace ℝ (Fin q ⊕ J)) z))) (0,k)) :
    letI : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ S V z
    ∃ κ a : ℝ, 0 < κ ∧ 0 < a ∧ ∀ ε : ℝ, |ε| ≤ a → ∀ k : K,
      let z := (ε,k)
      (∀ s : Finset J, s.card = m → ∀ v : V z, B z v = 0 →
        κ * ‖v‖^2 ≤ ∑ i ∈ s, (mask z i * row z i v)^2) ∧
      (∀ s : Finset J, m ≤ s.card → Submodule.span ℝ (Set.range
        fun i : s => maskedRestriction (B z) (row z) (mask z) i.val) = ⊤) ∧
      ∀ s : Finset J, s.card ≤ m →
        Continuation.CompletedListFloor (maskedRestriction (B z) (row z) (mask z)) s m κ ∧
        Module.finrank ℝ (B z).toLinearMap.ker + s.card - m ≤
          Module.finrank ℝ (Stress.markedRowSpan (maskedRestriction (B z) (row z) (mask z)) s) := by
  classical
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z => VectorBundle.finiteDimensional ℝ S V z
  obtain ⟨κ, hκ, hnear⟩ := compact_bundle_masked_scores (S := S) B row mask 0
    raw loss m hbudget hcont hloss (by
      intro k v hv hne s hs
      let e := (Incidence.activeSiteNames χ (foot k)).image target
      have he : e.card ≤ maxErased := Finset.card_image_le.trans (hsites (foot k))
      by_contra hall
      apply hne
      apply (toMaterial k).injective
      rw [map_zero]
      apply hraw (foot k) e he s hs
      · intro j hj
        have hz := siteAmplitude_eq_zero_off_targets target χ (foot k) j hj
        have heq := (hmaster k v j).symm.trans (congrFun hv j)
        have hprod : diag k j * pair (foot k) (old (foot k) j) (toMaterial k v) = 0 := by
          simpa [Incidence.masterRows, hz] using heq
        exact (mul_eq_zero.mp hprod).resolve_left (hdiag k j)
      · intro i hi
        by_contra h
        exact hall ⟨i, hi, (hopt k i v).trans_ne h⟩)
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨κ, a/2, hκ, half_pos ha, ?_⟩
  intro ε hε k
  have hε' : dist ε 0 < a := by
    simpa only [Real.dist_eq, sub_zero] using hε.trans_lt (half_lt_self ha)
  have hfixed (s : Finset J) (hs : s.card = m) := hball hε' s hs k
  exact ⟨hfixed, masked_activation_and_completion _ _ _ m hcount κ hκ hfixed⟩

end PhysicalBundle

end CriticalEmbedding.Coefficients
