import CriticalEmbedding.NewBatch05.BundleTransport
import CriticalEmbedding.NewBatch10.ProjectedStableInverse
import Mathlib.Topology.VectorBundle.Constructions

/-! # Removing one named line from a bundle isomorphism

The stabilized source and target can both be nontrivial. B10's projected
continuous linear equivalence supplies each fiber map. The same formula
acts continuously on the total spaces, with inverse obtained by reading
the first coordinate in the original stable splitting.
-/

noncomputable section
open Bundle InnerProductSpace
open CriticalEmbedding.NewBatch10

namespace CriticalEmbedding.NewBatch05

variable {B S F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U V : B → Type*}
  [∀ x, NormedAddCommGroup (U x)] [∀ x, NormedSpace ℝ (U x)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace S U)] [FiberBundle S U] [VectorBundle ℝ S U]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]

local notation "Stable" => U ×ᵇ Bundle.Trivial B ℝ
local notation "ST" => TotalSpace (S × ℝ) Stable

/-- Cancel the trivial source line against the chosen target unit. The
stable isomorphism need only be linear. Both directions of the resulting
homeomorphism use the same continuous linear equivalence on each fiber. -/
theorem exists_named_line_cancellation
    (J : (x : B) → (U x × ℝ) ≃L[ℝ] V x)
    (hJ : Continuous (fun z : ST => TotalSpace.mk' F z.proj (J z.proj z.snd)))
    (hJi : Continuous (fun z : TotalSpace F V =>
      TotalSpace.mk' (S × ℝ) (E := Stable) z.proj ((J z.proj).symm z.snd)))
    (k : (x : B) → V x) (Q : (x : B) → V x ≃ₗᵢ[ℝ] V x)
    (hQ : Continuous (fun z : TotalSpace F V => TotalSpace.mk' F z.proj (Q z.proj z.snd)))
    (hQi : Continuous (fun z : TotalSpace F V =>
      TotalSpace.mk' F z.proj ((Q z.proj).symm z.snd)))
    (hsend : ∀ x, Q x (‖J x (0, 1)‖⁻¹ • J x (0, 1)) = k x) :
    ∃ C : (x : B) → U x ≃L[ℝ] (ℝ ∙ k x)ᗮ,
      ∃ Ψ : TotalSpace S U ≃ₜ OrthogonalTotalSpace (F := F) k,
        (∀ x w, (C x w : V x) = unitNormalProjection (k x) (Q x (J x (w, 0)))) ∧
        (∀ x (z : (ℝ ∙ k x)ᗮ), (C x).symm z = ((J x).symm ((Q x).symm z)).1) ∧
        (∀ z, (Ψ z).val = TotalSpace.mk' F z.proj (C z.proj z.snd : V z.proj)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' S z.val.proj ((C z.val.proj).symm
          ⟨z.val.snd, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr z.property⟩) := by
  let e (x : B) : V x := J x (0, 1)
  have he (x : B) : e x ≠ 0 := by
    intro hz
    have hp : ((0, 1) : U x × ℝ) = 0 :=
      (J x).injective (hz.trans (map_zero (J x)).symm)
    exact one_ne_zero (congrArg Prod.snd hp)
  let L (x : B) := (J x).trans (Q x).toContinuousLinearEquiv
  have hunit (x : B) : ‖k x‖ = 1 := by
    rw [← hsend x, (Q x).norm_map]
    exact norm_smul_inv_norm (𝕜 := ℝ) (he x)
  have hline (x : B) : ℝ ∙ k x = ℝ ∙ (L x (0, 1)) := by
    rw [← hsend x, map_smul]
    exact Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (he x)))) _
  let C (x : B) := projectedStableContinuousEquiv (L x) (k x) (hunit x) (hline x)
  have hCf (x : B) (w : U x) :
      (C x w : V x) = unitNormalProjection (k x) (Q x (J x (w, 0))) := rfl
  have hCi (x : B) (y : (ℝ ∙ k x)ᗮ) :
      (C x).symm y = ((J x).symm ((Q x).symm y)).1 :=
    projectedStableContinuousEquiv_symm_apply (L x) (k x) (hunit x) (hline x) y
  have diag := FiberBundle.Prod.isInducing_diag S U ℝ (Bundle.Trivial B ℝ)
  have hbase := FiberBundle.continuous_proj S U
  have haxis : Continuous (fun x : B => TotalSpace.mk' (S × ℝ) (E := Stable) x (0, 1)) :=
    diag.continuous_iff.mpr ((Bundle.Trivialization.continuous_zeroSection (F := S) (E := U) ℝ).prodMk
      ((Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))))
  have hecont : Continuous (fun x => TotalSpace.mk' F x (e x)) := hJ.comp haxis
  have hn : Continuous (fun x => ‖e x‖) := by
    simp only [norm_eq_sqrt_real_inner]
    exact (hecont.inner_bundle hecont).sqrt
  have hk : Continuous (fun x => TotalSpace.mk' F x (k x)) := by
    apply (hQ.comp (continuous_bundle_smul
      (hn.inv₀ (fun x => norm_ne_zero_iff.mpr (he x))) hecont)).congr
    intro x
    exact congrArg (TotalSpace.mk' F x) (hsend x)
  have hincl : Continuous (fun z : TotalSpace S U =>
      TotalSpace.mk' (S × ℝ) (E := Stable) z.proj (z.snd, 0)) :=
    diag.continuous_iff.mpr (continuous_id.prodMk
      ((Bundle.Trivial.homeomorphProd B ℝ).symm.continuous.comp
        (hbase.prodMk (continuous_const (y := (0 : ℝ))))))
  have hleft : Continuous (fun z : TotalSpace S U =>
      TotalSpace.mk' F z.proj (Q z.proj (J z.proj (z.snd, 0)))) := hQ.comp (hJ.comp hincl)
  have hker : Continuous (fun z : TotalSpace S U =>
      TotalSpace.mk' F z.proj (C z.proj z.snd : V z.proj)) := by
    have hks : Continuous (fun z : TotalSpace S U => TotalSpace.mk' F z.proj (k z.proj)) :=
      hk.comp hbase
    simpa only [hCf, unitNormalProjection, sub_apply,
      ContinuousLinearMap.id_apply, rankOne_apply] using
      continuous_bundle_sub hleft (continuous_bundle_smul (hks.inner_bundle hleft) hks)
  have hinv : Continuous (fun z : TotalSpace F V => TotalSpace.mk' S z.proj
      (((J z.proj).symm ((Q z.proj).symm z.snd)).1)) :=
    (continuous_fst.comp diag.continuous).comp (hJi.comp hQi)
  let Ψ : TotalSpace S U ≃ₜ OrthogonalTotalSpace (F := F) k := {
    toFun := fun z => ⟨TotalSpace.mk' F z.proj (C z.proj z.snd : V z.proj),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (C z.proj z.snd).property⟩
    invFun := fun z => TotalSpace.mk' S z.val.proj ((C z.val.proj).symm
      ⟨z.val.snd, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr z.property⟩)
    left_inv := by
      rintro ⟨x,w⟩
      change TotalSpace.mk' S x ((C x).symm (C x w)) = TotalSpace.mk' S x w
      rw [(C x).symm_apply_apply]
    right_inv := by
      rintro ⟨⟨x,y⟩,hy⟩
      let v : (ℝ ∙ k x)ᗮ := ⟨y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy⟩
      apply Subtype.ext
      exact congrArg (fun t : (ℝ ∙ k x)ᗮ => TotalSpace.mk' F x (t : V x))
        ((C x).apply_symm_apply v)
    continuous_toFun := hker.subtype_mk _
    continuous_invFun := by
      apply (hinv.comp continuous_subtype_val).congr
      intro z
      exact congrArg (TotalSpace.mk' S z.val.proj)
        (hCi z.val.proj ⟨z.val.snd, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr z.property⟩).symm }
  exact ⟨C, Ψ, hCf, hCi, fun _ => rfl, fun _ => rfl⟩

end CriticalEmbedding.NewBatch05
