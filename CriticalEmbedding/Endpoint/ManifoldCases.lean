import CriticalEmbedding.Endpoint.InterfaceChecks
import CriticalEmbedding.Foundations.Phase1.BundleSmooth
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Order.Compact

/-!
# Empty sources and assembly on open connected components

For a compact smooth source the quotient by connected components is finite
and discrete. The pullback of the given metric under the inclusion of an open
component is a smooth metric on its own tangent bundle. Maps realizing these
metrics glue to one smooth immersion. Explicit translations in an existing
coordinate separate the component images without changing any differential.
-/

noncomputable section

open Set Filter Manifold Bundle Topology TopologicalSpace
open scoped ContDiff

namespace CriticalEmbedding.Endpoint

universe u

variable {n N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "IN" => 𝓘(ℝ, E N)
local notation "IC" => 𝓘(ℝ, E (criticalDim n))

/-- The pointwise witness required by the public target at the original
critical dimension. Every clause refers to the displayed map. -/
abbrev PrescribedMetricWitness
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → E (criticalDim n)) : Prop :=
  ContMDiff IM IC ∞ F ∧ IsEmbedding F ∧
    (∀ x : M, Function.Injective (mfderiv IM IC F x)) ∧
    GlobalEmbedding.Paper.inducedMetric (I := IM) F = fun x ↦ (g.inner x).toLinearMap₁₂

section OpenMetric

/-- The derivative of an open inclusion has a continuous linear inverse on
both sides. A local inverse suffices, even for an open set that is not closed. -/
private theorem openInclusion_inverse (U : Opens M) (x : U) :
    ∃ L : TangentSpace IM (x : M) →L[ℝ] TangentSpace IM x,
      Function.LeftInverse L (mfderiv IM IM (Subtype.val : U → M) x) ∧
      Function.RightInverse L (mfderiv IM IM (Subtype.val : U → M) x) := by
  classical
  let ι : U → M := Subtype.val
  let r : M → U := fun y ↦ if h : y ∈ U then ⟨y, h⟩ else x
  have hrι (z : U) : r (ι z) = z := by simp [r, ι, z.property]
  have hlocal : ι ∘ r =ᶠ[𝓝 (ι x)] id := by
    filter_upwards [U.isOpen.mem_nhds x.property] with y hy
    have hyU : y ∈ U := hy
    have selected : r y = (⟨y, hyU⟩ : U) := by
      dsimp only [r]
      rw [dif_pos hyU]
    exact congrArg (Subtype.val : U → M) selected
  have hι : ContMDiff IM IM ∞ ι := contMDiff_subtype_val
  have hr : ContMDiffAt IM IM ∞ r (ι x) :=
    (ContMDiffAt.subtypeVal_comp_iff (I := IM) (I' := IM) U r (ι x)).mp
      (contMDiffAt_id.congr_of_eventuallyEq hlocal)
  have hDr := hr.mdifferentiableAt (by simp)
  refine ⟨mfderiv IM IM r (ι x), ?_, ?_⟩
  · intro v
    have h := mfderiv_comp_apply x hDr ((hι x).mdifferentiableAt (by simp)) v
    rw [show r ∘ ι = id from funext hrι, mfderiv_id] at h
    exact h.symm
  · intro v
    have h := mfderiv_comp_apply_of_eq (ι x)
      ((hι x).mdifferentiableAt (by simp)) hDr (hrι x) v
    have hId := (hasMFDerivAt_id (I := IM) (ι x)).congr_of_eventuallyEq_abuse hlocal
    rw [hId.mfderiv] at h
    change v = mfderiv IM IM ι x (mfderiv IM IM r (ι x) v) at h
    exact h.symm

/-- Restrict the prescribed metric to the tangent bundle of an open submanifold.
Both arguments are transported by the actual differential of its inclusion. -/
def openSubmanifoldMetric (U : Opens M)
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _)) :
    ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : U → Type _) := by
  let ι : U → M := Subtype.val
  let D := fun x : U ↦ mfderiv IM IM ι x
  let b : (x : U) → TangentSpace IM x →L[ℝ] TangentSpace IM x →L[ℝ] ℝ := fun x ↦ by
    letI : IsNormableSpace ℝ (TangentSpace IM (ι x)) := inferInstanceAs (IsNormableSpace ℝ (E n))
    letI : IsNormableSpace ℝ (TangentSpace IM x) := inferInstanceAs (IsNormableSpace ℝ (E n))
    exact (g.inner (ι x)).bilinearComp (D x) (D x)
  refine {
    inner := b
    symm := fun x v w ↦ g.symm (ι x) (D x v) (D x w)
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro x v hv
    obtain ⟨L, hL, _⟩ := openInclusion_inverse (n := n) U x
    apply g.pos (ι x) (D x v)
    intro hz
    exact hv (hL.injective (hz.trans (D x).map_zero.symm))
  · intro x
    obtain ⟨L, hL, _⟩ := openInclusion_inverse (n := n) U x
    apply ((g.isVonNBounded (ι x)).image L).subset
    intro v hv
    exact ⟨D x v, hv, hL v⟩
  · intro x
    apply Phase1.contMDiffAt_bilinear_bundle_of_chart_evaluations
      (F := (TangentSpace IM : U → Type _)) b x
    intro v w
    let e := trivializationAt (E n) (TangentSpace IM : U → Type _) x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    have hι : ContMDiff IM IM ∞ ι := contMDiff_subtype_val
    have hT : ContMDiff ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n)) ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n)) ∞
        (tangentMap IM IM ι) := hι.contMDiff_tangentMap (by simp)
    have hvec (v : E n) : ContMDiffAt IM ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n)) ∞
        (fun y : U ↦ TotalSpace.mk' (E n) (E := (TangentSpace IM : M → Type _))
          (ι y) (D y (e.symmL ℝ y v))) x :=
      (hT _).comp x (Phase1.contMDiffAt_inverse_frame_vector (IB := IM) e hx v)
    have hs : ContMDiffAt IM ((𝓘(ℝ, E n)).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : U ↦ TotalSpace.mk' ℝ (E := fun _ : M ↦ ℝ) (ι y)
          (g.inner (ι y) (D y (e.symmL ℝ y v)) (D y (e.symmL ℝ y w)))) x :=
      ContMDiffAt.clm_bundle_apply₂ (F₁ := E n) (F₂ := E n)
        ((g.contMDiff (ι x)).comp x (hι x)) (hvec v) (hvec w)
    apply ((contMDiffAt_totalSpace.mp hs).2).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change g.inner (ι y) (D y (e.symm y v)) (D y (e.symm y w)) =
      g.inner (ι y) (D y (e.symmL ℝ y v)) (D y (e.symmL ℝ y w))
    rw [e.symmL_apply hy, e.symmL_apply hy]

theorem openSubmanifoldMetric_apply (U : Opens M)
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (x : U) (v w : TangentSpace IM x) :
    (openSubmanifoldMetric U g).inner x v w =
      g.inner (x : M) (mfderiv IM IM (Subtype.val : U → M) x v)
        (mfderiv IM IM (Subtype.val : U → M) x w) := rfl

end OpenMetric

section Components

variable {X : Type u} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- An open component, indexed by the component itself and without a choice
of base point. -/
def openComponent (c : ConnectedComponents X) : Opens X :=
  ⟨ConnectedComponents.mk ⁻¹' {c},
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

private theorem component_connected (c : ConnectedComponents X) :
    ConnectedSpace (openComponent c) := by
  apply isConnected_iff_connectedSpace.mp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change IsConnected (ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents X)})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

private theorem component_compact [CompactSpace X] (c : ConnectedComponents X) :
    CompactSpace (openComponent c) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact (ConnectedComponents.mk ⁻¹' {c})
  exact ((isClosed_singleton (x := c)).preimage ConnectedComponents.continuous_coe).isCompact

/-- Piecewise evaluation on the actual subtype of the component containing
the argument. The reindexing appearing in its restriction is proof-irrelevant. -/
def componentAssembly {Y : Type*}
    (f : (c : ConnectedComponents X) → openComponent c → Y) (x : X) : Y :=
  f (x : ConnectedComponents X) ⟨x, rfl⟩

private theorem componentAssembly_restrict {Y : Type*}
    (f : (c : ConnectedComponents X) → openComponent c → Y) (c : ConnectedComponents X) :
    componentAssembly f ∘ (Subtype.val : openComponent c → X) = f c := by
  funext z
  obtain ⟨x, hx⟩ := z
  change (x : ConnectedComponents X) = c at hx
  subst c
  rfl

end Components

section SmoothAssembly

variable [LocallyConnectedSpace M]

private theorem smooth_componentAssembly
    (f : (c : ConnectedComponents M) → openComponent c → E N)
    (h : ∀ c, ContMDiff IM IN ∞ (f c)) :
    ContMDiff IM IN ∞ (componentAssembly f) := by
  intro x
  let c : ConnectedComponents M := x
  let z : openComponent c := ⟨x, rfl⟩
  apply (contMDiffAt_subtype_iff (U := openComponent c) (x := z)).mp
  change ContMDiffAt IM IN ∞ (componentAssembly f ∘ Subtype.val) z
  rw [componentAssembly_restrict]
  exact h c z

/-- The Gram equation on each open component, with its genuine restricted
metric, gives the equation on the full tangent space of the glued map. -/
theorem inducedMetric_componentAssembly
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (f : (c : ConnectedComponents M) → openComponent c → E N)
    (hs : ∀ c, ContMDiff IM IN ∞ (f c))
    (hg : ∀ c, GlobalEmbedding.Paper.inducedMetric (I := IM) (f c) =
      fun z ↦ ((openSubmanifoldMetric (openComponent c) g).inner z).toLinearMap₁₂) :
    GlobalEmbedding.Paper.inducedMetric (I := IM) (componentAssembly f) =
      fun x ↦ (g.inner x).toLinearMap₁₂ := by
  have hF := smooth_componentAssembly f hs
  funext x
  apply LinearMap.BilinForm.ext
  intro v w
  let c : ConnectedComponents M := x
  let U := openComponent c
  let z : U := ⟨x, rfl⟩
  let ι : U → M := Subtype.val
  have hι : ContMDiff IM IM ∞ ι := contMDiff_subtype_val
  obtain ⟨L, _, hL⟩ := openInclusion_inverse (n := n) U z
  have hD (a : TangentSpace IM z) : mvfderiv IM (f c) z a =
      mvfderiv IM (componentAssembly f) x (mfderiv IM IM ι z a) := by
    rw [← componentAssembly_restrict f c]
    exact mvfderiv_comp_apply z ((hF x).mdifferentiableAt (by simp))
      ((hι z).mdifferentiableAt (by simp)) a
  have h := congrArg
    (fun B : (p : U) → LinearMap.BilinForm ℝ (TangentSpace IM p) ↦ B z (L v) (L w)) (hg c)
  change inner ℝ (mvfderiv IM (f c) z (L v)) (mvfderiv IM (f c) z (L w)) =
    (openSubmanifoldMetric U g).inner z (L v) (L w) at h
  rw [hD, hD, openSubmanifoldMetric_apply] at h
  have hv : mfderiv IM IM ι z (L v) = v := hL v
  have hw : mfderiv IM IM ι z (L w) = w := hL w
  change inner ℝ (mvfderiv IM (componentAssembly f) x (mfderiv IM IM ι z (L v)))
    (mvfderiv IM (componentAssembly f) x (mfderiv IM IM ι z (L w))) =
      g.inner x (mfderiv IM IM ι z (L v)) (mfderiv IM IM ι z (L w)) at h
  rw [hv, hw] at h
  exact h

end SmoothAssembly

section Translations

variable [CompactSpace M] [LocallyConnectedSpace M]

/-- Translate each component along one coordinate of the existing Euclidean
target. Compactness bounds the projection of the assembled image. Consecutive
component images in this coordinate are separated by at least one unit. -/
theorem exists_separating_component_translations
    (j : Fin N) (F : M → E N) (hs : ContMDiff IM IN ∞ F)
    (hi : ∀ x y : M, (x : ConnectedComponents M) = (y : ConnectedComponents M) →
      F x = F y → x = y) :
    ∃ a : ConnectedComponents M → E N,
      let G := fun x : M ↦ F x + a (x : ConnectedComponents M)
      ContMDiff IM IN ∞ G ∧ Function.Injective G ∧
        ∀ x : M, mvfderiv IM G x = mvfderiv IM F x := by
  classical
  let Q := ConnectedComponents M
  let q : M → Q := ConnectedComponents.mk
  letI : Fintype Q := Fintype.ofFinite Q
  let k : Q → ℕ := fun c ↦ (Fintype.equivFin Q c).val
  have hk : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin Q).injective
  have hc : Continuous (fun x : M ↦ |F x j|) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hs.continuous).abs
  obtain ⟨b, hb⟩ := (isCompact_range hc).bddAbove
  let R := max b 0
  have hR : 0 ≤ R := le_max_right _ _
  have bound (x : M) : -R ≤ F x j ∧ F x j ≤ R :=
    abs_le.mp ((hb (mem_range_self x)).trans (le_max_left _ _))
  let d := 2 * R + 1
  have hd : 0 ≤ d := by dsimp [d]; linarith
  let a : Q → E N := fun c ↦ EuclideanSpace.single j ((k c : ℝ) * d)
  let A : M → E N := a ∘ q
  have hlocal (x : M) : A =ᶠ[𝓝 x] fun _ ↦ A x := by
    have hU : q ⁻¹' {q x} ∈ 𝓝 x := (openComponent (q x)).isOpen.mem_nhds (show q x = q x from rfl)
    filter_upwards [hU] with y hy
    exact congrArg a (show q y = q x from hy)
  have hA : ContMDiff IM IN ∞ A := fun x ↦ contMDiffAt_const.congr_of_eventuallyEq (hlocal x)
  have hDA (x : M) : mvfderiv IM A x = 0 := by
    have h := (hasMFDerivAt_const (I := IM) (I' := IN) (A x) x).congr_of_eventuallyEq_abuse
      (hlocal x)
    simp only [mvfderiv, h.mfderiv, ContinuousLinearMap.comp_zero]
  have project (x : M) : (F x + A x) j = F x j + (k (q x) : ℝ) * d := by
    simp [A, a, PiLp.add_apply, EuclideanSpace.single]
  have ordered (x y : M) (hxy : k (q x) < k (q y)) : (F x + A x) j < (F y + A y) j := by
    have hnat : k (q x) + 1 ≤ k (q y) := hxy
    have hr : (k (q x) : ℝ) + 1 ≤ (k (q y) : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hr hd
    rw [project, project]
    rw [add_mul, one_mul] at hmul
    linarith [(bound x).2, (bound y).1, show d = 2 * R + 1 from rfl]
  refine ⟨a, hs.add hA, ?_, ?_⟩
  · intro x y heq
    change F x + A x = F y + A y at heq
    by_cases hc : q x = q y
    · apply hi x y hc
      have ha : A x = A y := congrArg a hc
      rw [ha] at heq
      exact add_right_cancel heq
    · have hne : k (q x) ≠ k (q y) := fun h ↦ hc (hk h)
      have hv := congrArg (fun v : E N ↦ v j) heq
      rcases lt_or_gt_of_ne hne with h | h
      · exact ((ordered x y h).ne hv).elim
      · exact ((ordered y x h).ne hv.symm).elim
  · intro x
    change mvfderiv IM (F + A) x = mvfderiv IM F x
    rw [mvfderiv_add ((hs x).mdifferentiableAt (by simp)) ((hA x).mdifferentiableAt (by simp)),
      hDA, add_zero]

/-- Given the maps on the actual open components, pick translations and
exhibit the formula for the single global endpoint, with its exact metric. -/
theorem assemble_component_witnesses (j : Fin (criticalDim n))
    (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (f : (c : ConnectedComponents M) → openComponent c → E (criticalDim n))
    (hs : ∀ c, ContMDiff IM IC ∞ (f c))
    (hi : ∀ c, Function.Injective (f c))
    (hg : ∀ c, GlobalEmbedding.Paper.inducedMetric (I := IM) (f c) =
      fun z ↦ ((openSubmanifoldMetric (openComponent c) g).inner z).toLinearMap₁₂) :
    ∃ a : ConnectedComponents M → E (criticalDim n),
      PrescribedMetricWitness g
        (fun x : M ↦ f (x : ConnectedComponents M) ⟨x, rfl⟩ + a (x : ConnectedComponents M)) := by
  let F := componentAssembly f
  have hF := smooth_componentAssembly f hs
  have hFi (x y : M) (hxy : (x : ConnectedComponents M) = (y : ConnectedComponents M))
      (heq : F x = F y) : x = y := by
    let c : ConnectedComponents M := y
    let u : openComponent c := ⟨x, hxy⟩
    let v : openComponent c := ⟨y, rfl⟩
    have hx : F x = f c u := congrFun (componentAssembly_restrict f c) u
    have hy : F y = f c v := congrFun (componentAssembly_restrict f c) v
    exact congrArg Subtype.val (hi c (hx.symm.trans (heq.trans hy)))
  obtain ⟨a, hG, hiG, hD⟩ := exists_separating_component_translations j F hF hFi
  have hGram := inducedMetric_componentAssembly g f hs hg
  refine ⟨a, sameMap_conclusion g _ hG hiG ?_⟩
  funext x
  apply LinearMap.BilinForm.ext
  intro v w
  change inner ℝ (mvfderiv IM (fun y : M ↦ F y + a (y : ConnectedComponents M)) x v)
    (mvfderiv IM (fun y : M ↦ F y + a (y : ConnectedComponents M)) x w) = g.inner x v w
  rw [hD x]
  exact congrArg (fun B : (z : M) → LinearMap.BilinForm ℝ (TangentSpace IM z) ↦ B x v w) hGram

end Translations

/-- The connected-source version of the public dimension statement. A
connected space is inhabited, including for the zero-dimensional model. -/
def PrescribedMetricAtConnected (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [ConnectedSpace M],
    ∀ g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
      (TangentSpace 𝓘(ℝ, E n) : M → Type _),
      ∃ F : M → E (criticalDim n), PrescribedMetricWitness g F

/-- At a positive ambient dimension, the connected theorem suffices at the
same dimension. No threshold can depend on the number of components. -/
theorem prescribedMetricAt_iff_connected (hn : 0 < criticalDim n) :
    PrescribedMetricAt.{u} n ↔ PrescribedMetricAtConnected.{u} n := by
  constructor
  · intro h M _ _ _ _ _ _ _ g
    exact h M g
  · intro h M _ _ _ _ _ _ g
    cases isEmpty_or_nonempty M with
    | inl hempty =>
      letI := hempty
      exact exists_witness_of_isEmpty g
    | inr hM =>
      letI : Nonempty M := hM
      letI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (E n) M
      have hpart (c : ConnectedComponents M) :
          ∃ f : openComponent c → E (criticalDim n),
            PrescribedMetricWitness (openSubmanifoldMetric (openComponent c) g) f := by
        letI := component_connected c
        letI := component_compact c
        exact h (openComponent c) _
      choose f hf using hpart
      obtain ⟨a, ha⟩ := assemble_component_witnesses ⟨0, hn⟩ g f
        (fun c ↦ (hf c).1) (fun c ↦ (hf c).2.1.injective) (fun c ↦ (hf c).2.2.2)
      exact ⟨_, ha⟩

/-- The outer threshold is chosen before any source. A connected proof is
used only at dimensions at least one, where an existing coordinate can
separate components. The empty source is already covered at every dimension. -/
theorem prescribedMetricTarget_iff_connected_tail :
    PrescribedMetricTarget.{u} ↔ ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n → PrescribedMetricAtConnected.{u} n := by
  constructor
  · rintro ⟨n₀, h⟩
    refine ⟨n₀, ?_⟩
    intro n hn M _ _ _ _ _ _ _ g
    exact h n hn M g
  · rintro ⟨n₀, h⟩
    refine ⟨max 1 n₀, ?_⟩
    intro n hn
    obtain ⟨hnpos, hn₀⟩ := max_le_iff.mp hn
    have hdim : 0 < criticalDim n := by
      have hmul := Nat.mul_le_mul hnpos (show 2 ≤ n + 1 by omega)
      unfold criticalDim
      omega
    exact (prescribedMetricAt_iff_connected hdim).mpr (h n hn₀)

end CriticalEmbedding.Endpoint
