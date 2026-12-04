module

public import CriticalEmbedding.Coefficients.Continuation.ScalarJetParameter
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Actual value and spatial first derivatives in an open material chart as a
jointly smooth field of the named Whitney perturbation parameters and the mark. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped ContDiff

variable {X V N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype N]

/-- Entries record the value and the true spatial derivative of one named
affine perturbation, using its own constant and functional. -/
noncomputable def chartNamedScalarJets (b : X → V)
    (z : (N → ℝ × (V →L[ℝ] ℝ)) × X) (i : N) : ℝ × (X →L[ℝ] ℝ) :=
  ((z.1 i).1 + (z.1 i).2 (b z.2),
    fderiv ℝ (fun y => (z.1 i).1 + (z.1 i).2 (b y)) z.2)

/-- The closed formula is valid under differentiability only at the tested mark. -/
theorem chartNamedScalarJets_apply (b : X → V) (θ : N → ℝ × (V →L[ℝ] ℝ))
    (x : X) (i : N) (hb : DifferentiableAt ℝ b x) :
    chartNamedScalarJets b (θ, x) i =
      ((θ i).1 + (θ i).2 (b x), (θ i).2.comp (fderiv ℝ b x)) := by
  let L := (θ i).2
  let c := (θ i).1
  have ha : HasFDerivAt (fun v : V => c + L v) L (b x) := L.hasFDerivAt.const_add c
  exact Prod.ext rfl (ha.comp x hb.hasFDerivAt).fderiv

/-- The genuine named jet family is jointly smooth on the supplied open
material coordinate chart. The Whitney representative needs no extension. -/
theorem contDiffOn_chartNamedScalarJets (b : X → V) (U : Set X) (hU : IsOpen U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (chartNamedScalarJets (N := N) b) (univ ×ˢ U) := by
  let S : Set ((N → ℝ × (V →L[ℝ] ℝ)) × X) := univ ×ˢ U
  have hb' : ContDiffOn ℝ ∞ (fun z => b z.2) S :=
    hb.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ b z.2) S :=
    (hb.fderiv_of_isOpen hU (by simp)).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply contDiffOn_pi.mpr
  intro i
  have ht : ContDiffOn ℝ ∞ (fun z => z.1 i) S :=
    ((contDiff_apply ℝ _ i).comp contDiff_fst).contDiffOn
  have hL := ht.snd
  apply ((ht.fst.add (hL.clm_apply hb')).prodMk (hL.clm_comp hd)).congr
  intro z hz
  exact chartNamedScalarJets_apply b z.1 z.2 i
    ((hb.contDiffAt (hU.mem_nhds hz.2)).differentiableAt (by simp))

/-- The parameter derivative of the genuine jet within a chart is onto at
every parameter. Only differentiability at the mark is needed for this fiber. -/
theorem surjective_fderiv_chartNamedScalarJets_fixed [FiniteDimensional ℝ V]
    (b : X → V) (x : X) (hb : DifferentiableAt ℝ b x)
    (hi : Function.Injective (fderiv ℝ b x)) (θ : N → ℝ × (V →L[ℝ] ℝ)) :
    Function.Surjective (fderiv ℝ (fun t => chartNamedScalarJets b (t, x)) θ) := by
  let D := fderiv ℝ b x
  let pr := ContinuousLinearMap.snd ℝ ℝ (V →L[ℝ] ℝ)
  let B : (ℝ × (V →L[ℝ] ℝ)) →L[ℝ] ℝ × (X →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ (V →L[ℝ] ℝ)) +
      (ContinuousLinearMap.apply ℝ ℝ (b x)).comp pr).prod
      ((ContinuousLinearMap.precomp ℝ D).comp pr)
  let Q : (N → ℝ × (V →L[ℝ] ℝ)) →L[ℝ] (N → ℝ × (X →L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi fun i => B.comp (ContinuousLinearMap.proj i)
  have heq : (fun t => chartNamedScalarJets b (t, x)) = Q := by
    funext t i
    exact chartNamedScalarJets_apply b t x i hb
  rw [heq, Q.fderiv]
  intro t
  choose l hl using fun i => LinearMap.dualMap_surjective_of_injective
    (f := D.toLinearMap) hi (t i).2.toLinearMap
  let L (i : N) : V →L[ℝ] ℝ := (l i).toContinuousLinearMap
  refine ⟨fun i => ((t i).1 - L i (b x), L i), ?_⟩
  funext i
  apply Prod.ext
  · exact sub_add_cancel _ _
  · ext v
    exact congrArg (fun a : Module.Dual ℝ X => a v) (hl i)

/-- When the ancillary observation depends on the spatial mark alone, a
parameter direction realizes every desired full named-jet variation and
simultaneously fixes that observation to first order. -/
theorem chartNamedScalarJets_lift_preserving_mark [FiniteDimensional ℝ V]
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (anc : X → A)
    (b : X → V) (U : Set X) (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b U)
    (x : X) (hx : x ∈ U) (ha : DifferentiableAt ℝ anc x) (hi : Function.Injective (fderiv ℝ b x))
    (θ : N → ℝ × (V →L[ℝ] ℝ)) (target : N → ℝ × (X →L[ℝ] ℝ)) :
    ∃ v : N → ℝ × (V →L[ℝ] ℝ),
      fderiv ℝ (fun z : (N → ℝ × (V →L[ℝ] ℝ)) × X => anc z.2) (θ, x) (v, 0) = 0 ∧
      fderiv ℝ (chartNamedScalarJets b) (θ, x) (v, 0) = target := by
  have hJ : DifferentiableAt ℝ (chartNamedScalarJets (N := N) b) (θ, x) :=
    ((contDiffOn_chartNamedScalarJets (N := N) b U hU hb).contDiffAt
    ((isOpen_univ.prod hU).mem_nhds (show (θ, x) ∈ univ ×ˢ U from ⟨mem_univ _, hx⟩)))
    |>.differentiableAt (by simp)
  have hB := (hb.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨v, hv⟩ := surjective_fderiv_chartNamedScalarJets_fixed b x hB hi θ target
  have hfreeze := (hJ.hasFDerivAt.comp θ (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ x)).fderiv
  have hsnd : HasFDerivAt (@Prod.snd (N → ℝ × (V →L[ℝ] ℝ)) X)
      (ContinuousLinearMap.snd ℝ (N → ℝ × (V →L[ℝ] ℝ)) X) (θ, x) := hasFDerivAt_snd
  have hanc := (ha.hasFDerivAt.comp (θ, x) hsnd).fderiv
  refine ⟨v, ?_, (DFunLike.congr_fun hfreeze v).symm.trans hv⟩
  calc
    _ = fderiv ℝ anc x 0 := DFunLike.congr_fun hanc (v, 0)
    _ = 0 := map_zero _

#print axioms chartNamedScalarJets_apply
#print axioms contDiffOn_chartNamedScalarJets
#print axioms surjective_fderiv_chartNamedScalarJets_fixed
#print axioms chartNamedScalarJets_lift_preserving_mark

end CriticalEmbedding.Coefficients.Continuation
