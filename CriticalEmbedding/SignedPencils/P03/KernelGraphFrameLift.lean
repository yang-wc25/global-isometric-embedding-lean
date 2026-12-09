import CriticalEmbedding.SignedPencils.P03.JointSchurIncidenceDifferential
import Mathlib.MeasureTheory.Measure.Prod

/-! # Adding and removing a basis of the true kernel graph

An invertible frame change supplies the vertical directions of the
ordered frame bundle. The underlying subspace is exactly the original
kernel graph for every invertible change. Fubini removes this auxiliary
parameter from the final full-measure statement about physical rotations.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module MeasureTheory Set Filter Topology
open scoped ContDiff

variable {K Y Q : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def joinKernelFrame :
    ((K →L[ℝ] K) × (K →L[ℝ] Y)) ≃L[ℝ] (K →L[ℝ] (K × Y)) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => z.1.prod z.2
    invFun := fun F => ((ContinuousLinearMap.fst ℝ K Y).comp F,(ContinuousLinearMap.snd ℝ K Y).comp F)
    left_inv := fun z => Prod.ext (ContinuousLinearMap.ext fun _ => rfl) (ContinuousLinearMap.ext fun _ => rfl)
    right_inv := fun F => ContinuousLinearMap.ext (fun _ => Prod.ext rfl rfl)
    map_add' := fun f g => ContinuousLinearMap.ext (fun _ => Prod.ext rfl rfl)
    map_smul' := fun c f => ContinuousLinearMap.ext (fun _ => Prod.ext rfl rfl) }

def liftedKernelGraphFrame (T : K →L[ℝ] Y) (g : K →L[ℝ] K) : K →L[ℝ] (K × Y) :=
  g.prod (T.comp g)

theorem liftedKernelGraphFrame_range (T : K →L[ℝ] Y) (g : K →L[ℝ] K) (hg : Function.Surjective g) :
    (liftedKernelGraphFrame T g).range = ((ContinuousLinearMap.id ℝ K).prod T).range := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨g v,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := hg v
    exact ⟨x,rfl⟩

/-- A submersive original parameter-to-kernel-graph readout lifts to a
submersive ordered-frame readout at every invertible gauge. Both the
physical directions and the frame-change directions are exhibited. -/
theorem liftedKernelGraphFrame_parameter_submersion (f : Q → (K →L[ℝ] Y))
    (q : Q) (hf : DifferentiableAt ℝ f q) (hs : Function.Surjective (fderiv ℝ f q))
    (g : K →L[ℝ] K) (hg : g.IsInvertible) :
    Function.Surjective (fderiv ℝ (fun z : Q × (K →L[ℝ] K) => liftedKernelGraphFrame (f z.1) z.2) (q,g)) := by
  let F := ContinuousLinearMap.fst ℝ Q (K →L[ℝ] K)
  let S := ContinuousLinearMap.snd ℝ Q (K →L[ℝ] K)
  let d := fderiv ℝ f q
  have h := S.hasFDerivAt.prodMk ((hf.hasFDerivAt.comp (q,g) F.hasFDerivAt).clm_comp S.hasFDerivAt)
  let j := joinKernelFrame (K := K) (Y := Y)
  have hd := j.hasFDerivAt.comp (q,g) h
  change Function.Surjective (fderiv ℝ
    (j ∘ (fun z : Q × (K →L[ℝ] K) => (S z,((f ∘ F) z).comp (S z)))) (q,g))
  rw [hd.fderiv]
  intro T
  let a := (j.symm T).1
  let b := (j.symm T).2
  obtain ⟨e,he⟩ := hg
  have hg' : (e : K →L[ℝ] K) = g := he
  obtain ⟨x,hx⟩ := hs ((b-(f q).comp a).comp e.symm.toContinuousLinearMap)
  refine ⟨(x,a),?_⟩
  apply j.symm.injective
  change j.symm (j (a, (f q).comp a + (d x).comp g)) = j.symm T
  rw [j.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change (f q).comp a + (d x).comp g = b
    rw [show d x = _ from hx,← hg']
    ext v
    change f q (a v) + ((b-(f q).comp a) (e.symm (e v))) = b v
    rw [e.symm_apply_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply]
    abel

/-- Only the added base-change coordinates carry the square-dimensional
cost of passing from a kernel graph to ordered frames. -/
theorem kernelFrameGauge_finrank :
    finrank ℝ (K →L[ℝ] K) = finrank ℝ K * finrank ℝ K := by
  let e : (K →ₗ[ℝ] K) ≃ₗ[ℝ] (K →L[ℝ] K) := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq,Module.finrank_linearMap]

/-- For almost every original parameter, all material marks have the
claimed intrinsic property, even when its failing set is not measurable.
A full-measure statement in the enlarged parameter suffices. -/
theorem ae_kernelGraph_after_removing_gauge {Raw M : Type*} [MeasurableSpace Raw] (μ : Measure Raw)
    (T : Raw → M → (K →L[ℝ] Y)) (good : Raw → M → Submodule ℝ (K × Y) → Prop)
    (h : let e := (finBasis ℝ (K →L[ℝ] K)).equivFun.toContinuousLinearEquiv
      ∀ᵐ z : Raw × (Fin (finrank ℝ (K →L[ℝ] K)) → ℝ) ∂μ.prod volume,
        (e.symm z.2).IsInvertible → ∀ m,
          good z.1 m (liftedKernelGraphFrame (T z.1 m) (e.symm z.2)).range) :
    ∀ᵐ q ∂μ, ∀ m, good q m ((ContinuousLinearMap.id ℝ K).prod (T q m)).range := by
  let e := (finBasis ℝ (K →L[ℝ] K)).equivFun.toContinuousLinearEquiv
  let O := {z | (e.symm z).IsInvertible}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage e.symm.continuous
  have hn : O.Nonempty := by
    refine ⟨e (ContinuousLinearMap.id ℝ K),?_⟩
    change (e.symm (e (ContinuousLinearMap.id ℝ K))).IsInvertible
    rw [e.symm_apply_apply]
    exact ⟨ContinuousLinearEquiv.refl ℝ K,rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h] with q hq
  obtain ⟨z,hz,hmark⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hO.measure_pos volume hn).ne' (ae_restrict_of_ae hq)
  have hg : (e.symm z).IsInvertible := hz
  obtain ⟨A,hA⟩ := hg
  have hs : Function.Surjective (e.symm z) := by rw [← hA]; exact A.surjective
  intro m
  have measured : good q m (liftedKernelGraphFrame (T q m) (e.symm z)).range := hmark hz m
  rw [liftedKernelGraphFrame_range _ _ hs] at measured
  exact measured

end CriticalEmbedding.SignedPencils.P03
