import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.Complex.Basic

/-! # A split bundle and its kernel complement give the trivial total space

The direct sum is modeled over each base point by a vector in the original
fiber and a vector in the kernel of the retraction. It inherits its topology
from the total space times the fixed ambient vector space.
-/

namespace CriticalEmbedding.SignedPencils.P02

open Bundle

variable {B F W : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [TopologicalSpace (TotalSpace F E)] (J : ∀ b, E b →ₗ[ℂ] W) (L : ∀ b, W →ₗ[ℂ] E b)

abbrev splitBundleTotalSpace := {z : TotalSpace F E × W // L z.1.proj z.2 = 0}

private def splitToKernel (h : ∀ b, (L b).comp (J b) = LinearMap.id) (z : B × W) :
    splitBundleTotalSpace (F := F) L :=
  ⟨(TotalSpace.mk' F z.1 (L z.1 z.2), z.2 - J z.1 (L z.1 z.2)), by
    change L z.1 (z.2 - J z.1 (L z.1 z.2)) = 0
    rw [map_sub, show L z.1 (J z.1 (L z.1 z.2)) = L z.1 z.2 from LinearMap.congr_fun (h z.1) _,
      sub_self]⟩

private def splitFromKernel (z : splitBundleTotalSpace (F := F) L) : B × W :=
  (z.val.1.proj, J z.val.1.proj z.val.1.2 + z.val.2)

/-- Decompose each vector of the trivial bundle into its given fiber component
and its complementary component. The inverse is addition after embedding. -/
def splitBundleHomeomorph
    (hJ : Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' F z.1 (L z.1 z.2)))
    (h : ∀ b, (L b).comp (J b) = LinearMap.id) :
    (B × W) ≃ₜ splitBundleTotalSpace (F := F) L where
  toFun := splitToKernel J L h
  invFun := splitFromKernel J L
  left_inv z := by
    apply Prod.ext
    · rfl
    · change J z.1 (L z.1 z.2) + (z.2 - J z.1 (L z.1 z.2)) = z.2
      abel
  right_inv := by
    rintro ⟨⟨⟨b, v⟩, k⟩, hk⟩
    change L b k = 0 at hk
    have hv : L b (J b v + k) = v := by
      rw [map_add, hk, add_zero]
      exact LinearMap.congr_fun (h b) v
    apply Subtype.ext
    apply Prod.ext
    · change TotalSpace.mk' F b (L b (J b v + k)) = TotalSpace.mk' F b v
      rw [hv]
    · change J b v + k - J b (L b (J b v + k)) = k
      rw [hv]
      abel
  continuous_toFun := (hL.prodMk (continuous_snd.sub (hJ.snd.comp hL))).subtype_mk _
  continuous_invFun :=
    ((hJ.fst.comp continuous_fst).prodMk ((hJ.snd.comp continuous_fst).add continuous_snd)).comp
      continuous_subtype_val

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.splitBundleHomeomorph
