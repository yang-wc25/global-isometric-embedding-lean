import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Complex.Basic

/-! # Replacing a common bundle stabilizer by a finite trivial summand

Given an actual isomorphism after addition of an auxiliary bundle, a split
embedding of the auxiliary bundle into a fixed vector space supplies an
isomorphism after addition of that fixed vector space. The residual component
of each ambient vector is carried along unchanged.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Bundle
open scoped Bundle

variable {W A X Y : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def stabilizedLinearMap (J : A →ₗ[ℂ] W) (L : W →ₗ[ℂ] A) (T : X × A →ₗ[ℂ] Y × A) :
    X × W →ₗ[ℂ] Y × W :=
  let i := T.comp ((LinearMap.id : X →ₗ[ℂ] X).prodMap L)
  let w := LinearMap.snd ℂ X W
  ((LinearMap.fst ℂ Y A).comp i).prod
    ((J.comp ((LinearMap.snd ℂ Y A).comp i)) + (w - J.comp (L.comp w)))

theorem stabilizedLinearMap_apply (J : A →ₗ[ℂ] W) (L : W →ₗ[ℂ] A) (T : X × A →ₗ[ℂ] Y × A)
    (x : X) (w : W) :
    stabilizedLinearMap J L T (x,w) =
      ((T (x, L w)).1, J (T (x, L w)).2 + (w - J (L w))) := rfl

private theorem stabilizedLinearMap_leftInverse (J : A →ₗ[ℂ] W) (L : W →ₗ[ℂ] A)
    (h : L.comp J = LinearMap.id) (S : (X × A) ≃ₗ[ℂ] (Y × A)) :
    Function.LeftInverse (stabilizedLinearMap J L S.symm.toLinearMap) (stabilizedLinearMap J L S.toLinearMap) := by
  rintro ⟨x,w⟩
  let z := S (x,L w)
  have hL (a : A) : L (J a) = a := LinearMap.congr_fun h a
  have hu : L (J z.2 + (w - J (L w))) = z.2 := by rw [map_add, map_sub, hL, hL, sub_self, add_zero]
  have hv : S.symm (z.1, z.2) = (x,L w) := S.symm_apply_apply _
  change ((S.symm (z.1, L (J z.2 + (w - J (L w))))).1,
    J (S.symm (z.1, L (J z.2 + (w - J (L w))))).2 +
      (J z.2 + (w - J (L w)) - J (L (J z.2 + (w - J (L w)))))) = (x,w)
  rw [hu, hv]
  apply Prod.ext
  · rfl
  · dsimp
    abel

/-- Each fiber gets a linear equivalence after replacing the auxiliary
summand by the entire fixed ambient space. -/
def stabilizedLinearEquiv (J : A →ₗ[ℂ] W) (L : W →ₗ[ℂ] A) (h : L.comp J = LinearMap.id)
    (S : (X × A) ≃ₗ[ℂ] (Y × A)) : (X × W) ≃ₗ[ℂ] (Y × W) :=
  LinearEquiv.ofLinearMap (stabilizedLinearMap J L S.toLinearMap) (stabilizedLinearMap J L S.symm.toLinearMap)
    (LinearMap.ext (stabilizedLinearMap_leftInverse J L h S.symm))
    (LinearMap.ext (stabilizedLinearMap_leftInverse J L h S))

section Continuity

variable {B FX FY FA : Type*} [TopologicalSpace B] [TopologicalSpace FX] [TopologicalSpace FY]
    [TopologicalSpace FA] {X Y A : B → Type*}
    [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, AddCommGroup (Y b)] [∀ b, Module ℂ (Y b)]
    [∀ b, AddCommGroup (A b)] [∀ b, Module ℂ (A b)]
    [∀ b, TopologicalSpace (X b)] [TopologicalSpace (TotalSpace FX X)] [FiberBundle FX X]
    [TopologicalSpace (TotalSpace FY Y)] [TopologicalSpace (TotalSpace FA A)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (J : ∀ b, A b →ₗ[ℂ] W) (L : ∀ b, W →ₗ[ℂ] A b)

omit [TopologicalSpace FY] [TopologicalSpace FA] in
theorem continuous_stabilizedLinearMap (T : ∀ b, X b × A b →ₗ[ℂ] Y b × A b)
    (hJ : Continuous (fun z : TotalSpace FA A => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' FA z.1 (L z.1 z.2)))
    (hT : Continuous (fun z : TotalSpace (FX × FA) (X ×ᵇ A) =>
      TotalSpace.mk' (FY × FA) z.proj (T z.proj z.2) : _ → TotalSpace (FY × FA) (Y ×ᵇ A))) :
    Continuous (fun z : TotalSpace FX X × W =>
      let u := stabilizedLinearMap (J z.1.proj) (L z.1.proj) (T z.1.proj) (z.1.2,z.2)
      (TotalSpace.mk' FY z.1.proj u.1, u.2)) := by
  have hb : Continuous (fun z : TotalSpace FX X × W => z.1.proj) :=
    (FiberBundle.continuous_proj FX X).comp continuous_fst
  have ha := hL.comp (hb.prodMk continuous_snd)
  have hi : Continuous (fun z : TotalSpace FX X × W =>
      TotalSpace.mk' (FX × FA) z.1.proj (z.1.2, L z.1.proj z.2) :
      _ → TotalSpace (FX × FA) (X ×ᵇ A)) :=
    (FiberBundle.Prod.isInducing_diag FX X FA A).continuous_iff.mpr (continuous_fst.prodMk ha)
  have ho := (FiberBundle.Prod.isInducing_diag FY Y FA A).continuous.comp (hT.comp hi)
  exact ho.fst.prodMk ((hJ.snd.comp ho.snd).add (continuous_snd.sub (hJ.snd.comp ha)))

end Continuity
end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.stabilizedLinearEquiv
#print axioms CriticalEmbedding.SignedPencils.P02.continuous_stabilizedLinearMap
