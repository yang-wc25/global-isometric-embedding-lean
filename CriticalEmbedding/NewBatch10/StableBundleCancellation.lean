import CriticalEmbedding.NewBatch10.StableBundleRestriction
import CriticalEmbedding.NewBatch02.TwoColumnCancellation
import CriticalEmbedding.NewBatch10.TwoProjectedStableEquiv
import CriticalEmbedding.NewBatch10.SmoothBundleTrivialization

/-!
# The whole complementary bundle in the same critical coordinates

An ordinary stable trivialization induces a linear equivalence on its entire
left summand after projection. B02's coordinates turn that same equivalence
into a fixed Euclidean target. The full forward evaluation, including the
auxiliary summand, supplies the smooth total-space trivialization.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff
open CriticalEmbedding.NewBatch02

namespace CriticalEmbedding.NewBatch10

variable {n N r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "P" => (ℝ × ℝ)

/-- B02's adjoint coordinates, restricted to their actual common perpendicular,
with the very same synthesis map as inverse. -/
def complementCoordinateEquiv {a b : M → E N}
    (c : TwoColumnCoordinates (n := n) r a b) (x : M) :
    ((ℝ ∙ a x)ᗮ ⊓ (ℝ ∙ b x)ᗮ : Submodule ℝ (E N)) ≃ₗ[ℝ] E r := by
  let K := (ℝ ∙ a x)ᗮ ⊓ (ℝ ∙ b x)ᗮ
  let forward : K →ₗ[ℝ] E r := (c.synthesis x).adjoint.toLinearMap.comp K.subtype
  let backward : E r →ₗ[ℝ] K := (c.synthesis x).toLinearMap.codRestrict K
    (fun v ↦ (c.range_synthesis x).le ⟨v, rfl⟩)
  refine { forward with invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro v
    apply Subtype.ext
    exact c.reconstruct x (v : E N)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2.1)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2.2)
  · intro v
    exact congrArg (fun f : E r →L[ℝ] E r ↦ f v) (c.analysis_synthesis x)

@[simp] theorem complementCoordinateEquiv_apply {a b : M → E N}
    (c : TwoColumnCoordinates (n := n) r a b) (x : M)
    (v : ((ℝ ∙ a x)ᗮ ⊓ (ℝ ∙ b x)ᗮ : Submodule ℝ (E N))) :
    complementCoordinateEquiv c x v = (c.synthesis x).adjoint (v : E N) := rfl

@[simp] theorem complementCoordinateEquiv_symm_apply {a b : M → E N}
    (c : TwoColumnCoordinates (n := n) r a b) (x : M) (v : E r) :
    ((complementCoordinateEquiv c x).symm v : E N) = c.synthesis x v := rfl

/-- Cancel the two named lines on the entire original left factor. No norm or
global frame on that source factor is needed for this fiberwise equivalence. -/
def cancelledStableLinearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : (W × P) ≃ₗ[ℝ] E N) {a b : M → E N}
    (c : TwoColumnCoordinates (n := n) r a b) (x : M)
    (ha : ‖a x‖ = 1) (hb : ‖b x‖ = 1) (hab : inner ℝ (a x) (b x) = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} =
      Submodule.span ℝ {a x, b x}) : W ≃ₗ[ℝ] E r :=
  (twoProjectedStableLinearEquiv e (a x) (b x) ha hb hab hspan).trans
    (complementCoordinateEquiv c x)

@[simp] theorem cancelledStableLinearEquiv_apply {W : Type*} [AddCommGroup W] [Module ℝ W]
    (e : (W × P) ≃ₗ[ℝ] E N) {a b : M → E N}
    (c : TwoColumnCoordinates (n := n) r a b) (x : M)
    (ha : ‖a x‖ = 1) (hb : ‖b x‖ = 1) (hab : inner ℝ (a x) (b x) = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} =
      Submodule.span ℝ {a x, b x}) (w : W) :
    cancelledStableLinearEquiv e c x ha hb hab hspan w =
      (c.synthesis x).adjoint (twoNormalProjection (a x) (b x) (e (w, 0))) := rfl

@[simp] theorem cancelledStableLinearEquiv_symm_apply {W : Type*}
    [AddCommGroup W] [Module ℝ W] (e : (W × P) ≃ₗ[ℝ] E N) {a b : M → E N}
    (c : TwoColumnCoordinates (n := n) r a b) (x : M)
    (ha : ‖a x‖ = 1) (hb : ‖b x‖ = 1) (hab : inner ℝ (a x) (b x) = 0)
    (hspan : Submodule.span ℝ {e (0, (1, 0)), e (0, (0, 1))} =
      Submodule.span ℝ {a x, b x}) (v : E r) :
    (cancelledStableLinearEquiv e c x ha hb hab hspan).symm v =
      (e.symm (c.synthesis x v)).1 := rfl

section WholeBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : M → Type*} [∀ x, AddCommGroup (H x)] [∀ x, Module ℝ (H x)]
  [∀ x, TopologicalSpace (H x)] [TopologicalSpace (TotalSpace F H)]
  [FiberBundle F H]

omit [∀ x, Module ℝ (H x)] in
/-- The actual left-factor inclusion into a stabilized bundle is smooth,
without a choice of a global frame on the left bundle. -/
theorem contMDiff_stableLeftInclusion :
    ContMDiff ((IM).prod 𝓘(ℝ, F)) ((IM).prod 𝓘(ℝ, F × P)) ∞
      (fun z : TotalSpace F H ↦
        (⟨z.proj, (z.2, 0)⟩ : TotalSpace (F × P) (H ×ᵇ Bundle.Trivial M P))) := by
  intro z
  have hid : ContMDiffAt ((IM).prod 𝓘(ℝ, F)) ((IM).prod 𝓘(ℝ, F)) ∞
      (id : TotalSpace F H → TotalSpace F H) z := contMDiffAt_id
  have hf := (Bundle.contMDiffAt_totalSpace.mp hid).2
  exact Bundle.contMDiffAt_totalSpace.mpr
    ⟨Bundle.contMDiff_proj H z, hf.prodMk_space (contMDiffAt_const (c := (0 : P)))⟩

/-- Smoothness of the original full stable evaluation gives smoothness of the
same cancelled family on the actual left bundle's total space. -/
theorem contMDiff_cancelledStableLinearEquiv
    (e : (x : M) → (H x × P) ≃ₗ[ℝ] E N)
    (he : ContMDiff ((IM).prod 𝓘(ℝ, F × P)) 𝓘(ℝ, E N) ∞
      (fun z : TotalSpace (F × P) (H ×ᵇ Bundle.Trivial M P) ↦ e z.proj z.2))
    {a b : M → E N} (c : TwoColumnCoordinates (n := n) r a b)
    (ha : ContMDiff IM 𝓘(ℝ, E N) ∞ a) (hb : ContMDiff IM 𝓘(ℝ, E N) ∞ b)
    (hu : ∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0)
    (hspan : ∀ x, Submodule.span ℝ {e x (0, (1, 0)), e x (0, (0, 1))} =
      Submodule.span ℝ {a x, b x}) :
    ContMDiff ((IM).prod 𝓘(ℝ, F)) 𝓘(ℝ, E r) ∞
      (fun z : TotalSpace F H ↦ cancelledStableLinearEquiv (e z.proj) c z.proj
        (hu z.proj).1 (hu z.proj).2.1 (hu z.proj).2.2 (hspan z.proj) z.2) := by
  have he₀ : ContMDiff ((IM).prod 𝓘(ℝ, F)) 𝓘(ℝ, E N) ∞
      (fun z : TotalSpace F H ↦ e z.proj (z.2, 0)) :=
    he.comp (contMDiff_stableLeftInclusion (n := n) (F := F) (H := H))
  have hq := ((contMDiff_twoNormalProjection a b ha hb).comp (Bundle.contMDiff_proj H)).clm_apply he₀
  exact (c.smooth_analysis.comp (Bundle.contMDiff_proj H)).clm_apply hq

end WholeBundle

/-- Full cancellation of the original stable tangent-plus-auxiliary bundle.
The result has a smooth inverse and explicit same-map formulas in both directions. -/
theorem exists_critical_stable_bundle_trivialization
    [IsManifold IM ∞ M] [CompactSpace M] (hn : 2 ≤ n)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (U : M → Type*) [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F U)]
    [FiberBundle F U] [VectorBundle ℝ F U]
    (e : (x : M) → ((TangentSpace IM x × U x) × P) ≃ₗ[ℝ] E (2 * n + 1))
    (he : ContMDiff ((IM).prod 𝓘(ℝ, (E n × F) × P)) 𝓘(ℝ, E (2 * n + 1)) ∞
      (fun z : TotalSpace ((E n × F) × P)
        (((TangentSpace IM : M → Type _) ×ᵇ U) ×ᵇ Bundle.Trivial M P) ↦ e z.proj z.2)) :
    ∃ (a b : M → E (2 * n + 1))
      (c : TwoColumnCoordinates (n := n) (2 * n - 1) a b)
      (d : Diffeomorph ((IM).prod 𝓘(ℝ, E n × F)) ((IM).prod 𝓘(ℝ, E (2 * n - 1)))
        (TotalSpace (E n × F) ((TangentSpace IM : M → Type _) ×ᵇ U))
        (M × E (2 * n - 1)) ∞),
      ContMDiff IM 𝓘(ℝ, E (2 * n + 1)) ∞ a ∧
      ContMDiff IM 𝓘(ℝ, E (2 * n + 1)) ∞ b ∧
      (∀ x, ‖a x‖ = 1 ∧ ‖b x‖ = 1 ∧ inner ℝ (a x) (b x) = 0) ∧
      (∀ x, Submodule.span ℝ {e x (0, (1, 0)), e x (0, (0, 1))} =
        Submodule.span ℝ {a x, b x}) ∧
      (∀ z, d z = (z.proj, (c.synthesis z.proj).adjoint
        (twoNormalProjection (a z.proj) (b z.proj) (e z.proj (z.2, 0))))) ∧
      (∀ z, d.symm z = TotalSpace.mk' (E n × F) z.1
        ((e z.1).symm (c.synthesis z.1 z.2)).1) := by
  obtain ⟨a, b, A, ha, hb, hu, hspan, hA, hproj, hinj, hperp⟩ :=
    exists_orthogonal_tangent_data_of_stable_trivialization e
      (contMDiff_stableTangentRestriction_of_full (n := n) F U e he)
  obtain ⟨c⟩ := exists_critical_two_column_coordinates hn a b ha hb
    (fun x ↦ (hu x).1) (fun x ↦ (hu x).2.1) (fun x ↦ (hu x).2.2)
  let D (x : M) := cancelledStableLinearEquiv (e x) c x
    (hu x).1 (hu x).2.1 (hu x).2.2 (hspan x)
  have hD := contMDiff_cancelledStableLinearEquiv e he c ha hb hu hspan
  refine ⟨a, b, c, smoothBundleTrivialization (I := IM) D hD,
    ha, hb, hu, hspan, ?_, ?_⟩
  · intro z
    rfl
  · intro z
    rfl

#print axioms complementCoordinateEquiv
#print axioms complementCoordinateEquiv_apply
#print axioms complementCoordinateEquiv_symm_apply
#print axioms cancelledStableLinearEquiv
#print axioms cancelledStableLinearEquiv_apply
#print axioms cancelledStableLinearEquiv_symm_apply
#print axioms contMDiff_stableLeftInclusion
#print axioms contMDiff_cancelledStableLinearEquiv
#print axioms exists_critical_stable_bundle_trivialization

end CriticalEmbedding.NewBatch10
