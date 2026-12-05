import CriticalEmbedding.SignedPencils.P02.BundleComplement
import CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

/-! # Realizing geometric vector bundles and their isomorphisms by complex projections

For a split embedding of a bundle, its range projection is the concrete
finite-dimensional projection model. A true bundle isomorphism induces
mutually inverse supported operators between two such models. In particular
the result applies to two choices of the partition of unity for the same
bundle.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Bundle

universe u v
variable {B : Type u} [TopologicalSpace B]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E D : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, AddCommGroup (D b)] [∀ b, Module ℂ (D b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (D b)] [TopologicalSpace (TotalSpace G D)]
    [FiberBundle F E] [VectorBundle ℂ F E] [FiberBundle G D] [VectorBundle ℂ G D]
    {W Z : Type v} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]

def bundleProjectorModel (J : ∀ b, E b →ₗ[ℂ] W) (L : ∀ b, W →ₗ[ℂ] E b)
    (hJ : Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' F z.1 (L z.1 z.2)))
    (h : ∀ b, (L b).comp (J b) = LinearMap.id) : FiniteProjectorBundle.{u,v} B where
  space := W
  projection := splittingProjector J L
  continuous_projection := continuous_splittingProjector J L hJ hL
  idempotent := splittingProjector_isIdempotent J L h

def bundleEquivProjectorIso
    (J : ∀ b, E b →ₗ[ℂ] W) (L : ∀ b, W →ₗ[ℂ] E b)
    (hJ : Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' F z.1 (L z.1 z.2)))
    (h : ∀ b, (L b).comp (J b) = LinearMap.id)
    (K : ∀ b, D b →ₗ[ℂ] Z) (M : ∀ b, Z →ₗ[ℂ] D b)
    (hK : Continuous (fun z : TotalSpace G D => (z.proj, K z.proj z.2)))
    (hM : Continuous (fun z : B × Z => TotalSpace.mk' G z.1 (M z.1 z.2)))
    (hm : ∀ b, (M b).comp (K b) = LinearMap.id)
    (S : ∀ b, E b ≃ₗ[ℂ] D b)
    (hS : Continuous (fun z : TotalSpace F E => TotalSpace.mk' G z.proj (S z.proj z.2)))
    (hSi : Continuous (fun z : TotalSpace G D => TotalSpace.mk' F z.proj ((S z.proj).symm z.2))) :
    FiniteProjectorBundle.Iso (bundleProjectorModel J L hJ hL h) (bundleProjectorModel K M hK hM hm) where
  forward b := ((K b).comp ((S b).toLinearMap.comp (L b))).toContinuousLinearMap
  backward b := ((J b).comp ((S b).symm.toLinearMap.comp (M b))).toContinuousLinearMap
  continuous_forward := continuous_clm_apply.mpr fun w =>
    (hK.snd.comp (hS.comp hL)).comp (continuous_id.prodMk (continuous_const (y := w)))
  continuous_backward := continuous_clm_apply.mpr fun z =>
    (hJ.snd.comp (hSi.comp hM)).comp (continuous_id.prodMk (continuous_const (y := z)))
  left_inv b := by
    apply ContinuousLinearMap.ext
    intro w
    change J b ((S b).symm (M b (K b (S b (L b w))))) = J b (L b w)
    rw [show M b (K b (S b (L b w))) = S b (L b w) from LinearMap.congr_fun (hm b) _, (S b).symm_apply_apply]
  right_inv b := by
    apply ContinuousLinearMap.ext
    intro z
    change K b (S b (L b (J b ((S b).symm (M b z))))) = K b (M b z)
    rw [show L b (J b ((S b).symm (M b z))) = (S b).symm (M b z) from LinearMap.congr_fun (h b) _,
      (S b).apply_symm_apply]
  source_support b := by
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (fun v => K b (S b v)) (LinearMap.congr_fun (h b) (L b w))
  target_support b := by
    apply ContinuousLinearMap.ext
    intro z
    exact congrArg (fun v => J b ((S b).symm v)) (LinearMap.congr_fun (hm b) (M b z))

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.bundleProjectorModel
#print axioms CriticalEmbedding.SignedPencils.P02.bundleEquivProjectorIso
