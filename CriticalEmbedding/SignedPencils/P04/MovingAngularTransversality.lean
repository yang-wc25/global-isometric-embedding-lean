import CriticalEmbedding.SignedPencils.P04.PhysicalShapeContinuation
import CriticalEmbedding.SignedPencils.P03.TransverseSignedDescent

/-! # The angular Schur differential on the true moving stress fiber

Changing the shape changes the Euclidean realization of the angular pencil
and its complete family of derivatives. The kernel graph gives an invertible
dual pullback between those fibers. Orbit decomposition passes angular
transversality through this ordinary linear equivalence, without requiring
the pullback to preserve orthogonal projections.
-/

noncomputable section
open Module Filter Set Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P03
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {X H W P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A change of target coordinates transfers the angular normal onto
condition even when the two Euclidean normal projections differ. -/
theorem angular_normal_of_target_pullback (B : X →L[ℝ] H) (B' : X →L[ℝ] W)
    (D : P →L[ℝ] X →L[ℝ] H) (D' : P →L[ℝ] X →L[ℝ] W) (E : H ≃L[ℝ] W)
    (hB : B' = E.toContinuousLinearMap.comp B) (hD : ∀ p, D' p = E.toContinuousLinearMap.comp (D p))
    (honto : Function.Surjective ((rankQNormalBlock B').comp D')) :
    Function.Surjective ((rankQNormalBlock B).comp D) := by
  apply (angular_normal_surjective_iff_decomposition B D).mpr
  intro F
  obtain ⟨p,U,A,he⟩ := (angular_normal_surjective_iff_decomposition B' D').mp honto
    (E.toContinuousLinearMap.comp F)
  refine ⟨p,E.symm.toContinuousLinearMap.comp (U.comp E.toContinuousLinearMap),A,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hx := DFunLike.congr_fun he x
  rw [hB,hD] at hx
  apply E.injective
  change E ((D p) x + E.symm (U (E (B x))) + B (A x)) = E (F x)
  simpa only [map_add,ContinuousLinearEquiv.apply_symm_apply] using
    (show E (D p x) + U (E (B x)) + E (B (A x)) = E (F x) from hx)

variable {V S N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

private abbrev normedAngularHom (U Z : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] := U →L[ℝ] Z

/-- The linear map in the *entire* angular variable, on the reference
stress fiber of the shape graph. -/
def pulledAngularFamily (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N) :
    normedAngularHom (StrongDual ℝ V) (normedAngularHom (StrongDual ℝ V) C₀.ker) :=
  let pull := (ContinuousLinearMap.compL ℝ C₀.ker S ℝ).flip (rankQKernelGraph C₀ C)
  let sharp := (InnerProductSpace.toDual ℝ C₀.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ V) (StrongDual ℝ S) C₀.ker)
    (sharp.comp pull)).comp (ambientMixedAngularPencil j)

theorem pulledAngularFamily_apply (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (ξ : StrongDual ℝ V) : pulledAngularFamily j C₀ C ξ = shapeTrivializedPencil j C₀ C ξ := by
  ext β
  rfl

private theorem smooth_angular_operator {A U Z : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : A → U →L[ℝ] Z) (a : A) (eval : ∀ v, ContDiffAt ℝ ∞ (fun x => f x v) a) :
    ContDiffAt ℝ ∞ f a := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  exact fun v => (eval v).contDiffWithinAt

theorem pulledAngularFamily_smooth (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (hp : (rankQBlockA C₀ C).IsInvertible) : ContDiffAt ℝ ∞ (pulledAngularFamily j C₀) C := by
  apply smooth_angular_operator (U := StrongDual ℝ V) (Z := StrongDual ℝ V →L[ℝ] C₀.ker)
  intro ξ
  simp only [pulledAngularFamily_apply]
  exact ContDiffAt.comp (f := fun B : S →L[ℝ] N => (B,ξ))
    (g := fun p => shapeTrivializedPencil j C₀ p.1 p.2) C
    (shapeTrivializedPencil_smooth j C₀ C hp ξ) (contDiffAt_id.prodMk contDiffAt_const)

/-- Each true pencil is related to the pulled pencil by the same
invertible Riesz pullback for *every* angle at this shape. -/
theorem exists_actual_stress_pullback (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ C : S →L[ℝ] N)
    (hC : Function.Surjective C₀) (hp : (rankQBlockA C₀ C).IsInvertible) :
    ∃ E : C.ker ≃L[ℝ] C₀.ker, ∀ ξ : StrongDual ℝ V,
      pulledAngularFamily j C₀ C ξ = E.toContinuousLinearMap.comp (mixedStressRieszPencil j C ξ) := by
  have him := shape_kernel_graph_range C₀ C hC hp
  let G := (rankQKernelGraph C₀ C).codRestrict C.ker (fun k => him ▸ ⟨k,rfl⟩)
  let U := (rankQKernelProjection C₀).comp C.ker.subtypeL
  have hUG (k : C₀.ker) : U (G k) = k := rankQKernelProjection_graph C₀ C k
  have hGU (q : C.ker) : G (U q) = q := Subtype.ext (rankQKernelGraph_projection_of_mem_ker C₀ C hp q q.property)
  let sharp₀ := (InnerProductSpace.toDual ℝ C₀.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let sharp := (InnerProductSpace.toDual ℝ C.ker).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let flat₀ := (InnerProductSpace.toDual ℝ C₀.ker).toContinuousLinearEquiv.toContinuousLinearMap
  let flat := (InnerProductSpace.toDual ℝ C.ker).toContinuousLinearEquiv.toContinuousLinearMap
  let pull := sharp₀.comp (((ContinuousLinearMap.compL ℝ C₀.ker C.ker ℝ).flip G).comp flat)
  let push := sharp.comp (((ContinuousLinearMap.compL ℝ C.ker C₀.ker ℝ).flip U).comp flat₀)
  have hread (q : C.ker) (k : C₀.ker) : ⟪pull q,k⟫_ℝ = ⟪q,G k⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  have hwrite (k : C₀.ker) (q : C.ker) : ⟪push k,q⟫_ℝ = ⟪k,U q⟫_ℝ :=
    InnerProductSpace.toDual_symm_apply
  have left (q : C.ker) : push (pull q) = q := by
    apply (InnerProductSpace.toDual ℝ C.ker).injective
    ext w
    change ⟪push (pull q),w⟫_ℝ = ⟪q,w⟫_ℝ
    rw [hwrite,hread,hGU]
  have right (k : C₀.ker) : pull (push k) = k := by
    apply (InnerProductSpace.toDual ℝ C₀.ker).injective
    ext w
    change ⟪pull (push k),w⟫_ℝ = ⟪k,w⟫_ℝ
    rw [hread,hwrite,hUG]
  let E := (LinearEquiv.ofBijective pull.toLinearMap
    ⟨(show Function.LeftInverse push pull from left).injective,fun k => ⟨push k,right k⟩⟩).toContinuousLinearEquiv
  refine ⟨E,?_⟩
  intro ξ
  apply ContinuousLinearMap.ext
  intro β
  apply (InnerProductSpace.toDual ℝ C₀.ker).injective
  ext k
  change ⟪pulledAngularFamily j C₀ C ξ β,k⟫_ℝ = ⟪pull (mixedStressRieszPencil j C ξ β),k⟫_ℝ
  rw [pulledAngularFamily_apply,shapeTrivializedPencil_read,hread]
  exact (show ⟪mixedStressRieszPencil j C ξ β,G k⟫_ℝ = mixedStressCovector j ξ β (G k : S) from
    InnerProductSpace.toDual_symm_apply).symm

/-- The *actual* Schur normal on the nearby kernel/cokernel is onto both
on the nominated slice and in the full angular variable. The shape and
angular label vary jointly and require no constant-rank assumption. -/
theorem eventually_actual_shape_angular_transverse (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (hC : Function.Surjective C₀) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D))) :
    ∀ᶠ z : (S →L[ℝ] N) × StrongDual ℝ V in 𝓝 (C₀,u),
      let B := mixedStressRieszPencil j z.1 z.2
      Function.Surjective ((rankQNormalBlock B).comp ((mixedStressRieszPencil j z.1).comp D)) ∧
      Function.Surjective ((rankQNormalBlock B).comp (mixedStressRieszPencil j z.1)) := by
  let A := pulledAngularFamily j C₀
  have hi : (rankQBlockA C₀ C₀).IsInvertible := by rw [rankQBlockA_self]; exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hp := (((rankQBlockA_contDiff C₀).continuous.comp continuous_fst).continuousAt (x := (C₀,u))).eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi)
  have hbase : A C₀ = mixedStressRieszPencil j C₀ := by
    apply ContinuousLinearMap.ext
    intro ξ
    exact (pulledAngularFamily_apply j C₀ C₀ ξ).trans (shapeTrivializedPencil_self j C₀ ξ)
  let F := fun z : (S →L[ℝ] N) × StrongDual ℝ V => (A z.1 z.2,(A z.1).comp D)
  have hs : ContinuousAt (fun z : (S →L[ℝ] N) × StrongDual ℝ V => A z.1) (C₀,u) :=
    (ContDiffAt.comp (f := (Prod.fst : (S →L[ℝ] N) × StrongDual ℝ V → (S →L[ℝ] N)))
      (g := A) (C₀,u) (pulledAngularFamily_smooth j C₀ C₀ hi) contDiffAt_fst).continuousAt
  have hc : ContinuousAt F (C₀,u) := (hs.clm_apply continuousAt_snd).prodMk (hs.clm_comp continuousAt_const)
  have base : F (C₀,u) ∈ {z | Function.Surjective ((rankQNormalBlock z.1).comp z.2)} := by
    change Function.Surjective ((rankQNormalBlock (A C₀ u)).comp ((A C₀).comp D))
    rw [hbase]
    exact hn
  have hu := hc.eventually (isOpen_surjective_angular_normal_pair.mem_nhds base)
  filter_upwards [hp,hu] with z hz hn'
  obtain ⟨E,hE⟩ := exists_actual_stress_pullback j C₀ z.1 hC hz
  have hout := angular_normal_of_target_pullback (mixedStressRieszPencil j z.1 z.2) (A z.1 z.2)
    ((mixedStressRieszPencil j z.1).comp D) ((A z.1).comp D) E (hE z.2) (fun p => hE (D p)) hn'
  exact ⟨hout,fun M => by obtain ⟨p,hp⟩ := hout M; exact ⟨D p,hp⟩⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_actual_stress_pullback
#print axioms CriticalEmbedding.SignedPencils.P04.eventually_actual_shape_angular_transverse
