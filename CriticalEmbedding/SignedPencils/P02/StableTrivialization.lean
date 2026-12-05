import CriticalEmbedding.SignedPencils.P02.BundleComplement
import CriticalEmbedding.SignedPencils.P02.BundleStabilizer

/-! # From a common auxiliary bundle to a common finite trivial bundle

On a compact Hausdorff base, an isomorphism obtained by adding a complex
vector bundle of fixed finite rank yields an isomorphism obtained by adding
a finite-dimensional trivial complex bundle. Both directions are continuous
on the actual total spaces.
-/

namespace CriticalEmbedding.SignedPencils.P02

open Bundle
open scoped Bundle

variable {B FX FY FA : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace FX] [TopologicalSpace FY] [NormedAddCommGroup FA] [NormedSpace ℂ FA]
    {X Y A : B → Type*}
    [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, AddCommGroup (Y b)] [∀ b, Module ℂ (Y b)]
    [∀ b, AddCommGroup (A b)] [∀ b, Module ℂ (A b)]
    [∀ b, TopologicalSpace (X b)] [∀ b, TopologicalSpace (Y b)] [∀ b, TopologicalSpace (A b)]
    [TopologicalSpace (TotalSpace FX X)] [TopologicalSpace (TotalSpace FY Y)]
    [TopologicalSpace (TotalSpace FA A)]
    [FiberBundle FX X] [FiberBundle FY Y] [FiberBundle FA A] [VectorBundle ℂ FA A]

theorem common_stabilizer_to_finite_trivial [FiniteDimensional ℂ FA]
    (S : ∀ b, (X b × A b) ≃ₗ[ℂ] (Y b × A b))
    (hS : Continuous (fun z : TotalSpace (FX × FA) (X ×ᵇ A) =>
      TotalSpace.mk' (FY × FA) z.proj (S z.proj z.2) : _ → TotalSpace (FY × FA) (Y ×ᵇ A)))
    (hSi : Continuous (fun z : TotalSpace (FY × FA) (Y ×ᵇ A) =>
      TotalSpace.mk' (FX × FA) z.proj ((S z.proj).symm z.2) : _ → TotalSpace (FX × FA) (X ×ᵇ A))) :
    ∃ s : Finset B, FiniteDimensional ℂ (s → FA) ∧
      ∃ T : ∀ b, (X b × (s → FA)) ≃ₗ[ℂ] (Y b × (s → FA)),
        Continuous (fun z : TotalSpace FX X × (s → FA) =>
          let v := T z.1.proj (z.1.2, z.2)
          (TotalSpace.mk' FY z.1.proj v.1, v.2)) ∧
        Continuous (fun z : TotalSpace FY Y × (s → FA) =>
          let v := (T z.1.proj).symm (z.1.2, z.2)
          (TotalSpace.mk' FX z.1.proj v.1, v.2)) := by
  obtain ⟨s,J,L,hJ,hL,h⟩ := exists_finite_trivial_splitting (F := FA) (E := A)
  exact ⟨s, inferInstance, fun b => stabilizedLinearEquiv (J b) (L b) (h b) (S b),
    continuous_stabilizedLinearMap J L (fun b => (S b).toLinearMap) hJ hL hS,
    continuous_stabilizedLinearMap J L (fun b => (S b).symm.toLinearMap) hJ hL hSi⟩

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.common_stabilizer_to_finite_trivial
