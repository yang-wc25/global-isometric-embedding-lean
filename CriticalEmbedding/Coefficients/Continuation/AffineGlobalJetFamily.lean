import CriticalEmbedding.Coefficients.Continuation.GlobalJetAtlasChartRank
import CriticalEmbedding.Incidence.JointJetFamily
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Perturb a given tuple of smooth scalar functions by the fixed finite
chart-polynomial family, retaining its original parameter and material points. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Manifold CriticalEmbedding.Incidence
open scoped ContDiff Topology AtlasParameterInstances

variable {E H M N X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype N] [T2Space M] [IsManifold I ∞ M] [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def affineGlobalField (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (p : FiniteJetParameters A N) (i : N) (x : M) : ℝ :=
  f₀ i x + finiteJetField A p i x

theorem affineGlobalField_joint_contMDiff (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (i : N) :
    ContMDiff ((𝓘(ℝ, FiniteJetParameters A N)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : FiniteJetParameters A N × M => affineGlobalField A f₀ z.1 i z.2) :=
  ((hf i).comp contMDiff_snd).add (finiteJetField_joint_contMDiff A i)

noncomputable def baseFieldChartJets (f₀ : N → M → ℝ) (base : X → M) (x : X) (i : N) :
    ℝ × (X →L[ℝ] ℝ) := (f₀ i (base x), fderiv ℝ (f₀ i ∘ base) x)

noncomputable def affineGlobalChartJets (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ) (base : X → M)
    (z : FiniteJetParameters A N × X) (i : N) : ℝ × (X →L[ℝ] ℝ) :=
  (affineGlobalField A f₀ z.1 i (base z.2), fderiv ℝ (affineGlobalField A f₀ z.1 i ∘ base) z.2)

/-- Split the true first derivatives of the actual fields in the supplied
material coordinate chart, keeping the same global perturbation parameter. -/
theorem affineGlobalChartJets_eq_add (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (base : X → M) (U : Set X) (hU : IsOpen U)
    (hb : ContMDiffOn 𝓘(ℝ, X) I ∞ base U) (p : FiniteJetParameters A N) (x : X) (hx : x ∈ U) :
    affineGlobalChartJets A f₀ base (p, x) = baseFieldChartJets f₀ base x + globalAtlasChartJets A base (p, x) := by
  funext i
  have h₀ : DifferentiableAt ℝ (f₀ i ∘ base) x :=
    (((hf i).comp_contMDiffOn hb).contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hpert : DifferentiableAt ℝ (finiteJetField A p i ∘ base) x :=
    (((finiteJetField_contMDiff A p i).comp_contMDiffOn hb).contDiffOn.contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  apply Prod.ext
  · rfl
  exact fderiv_fun_add h₀ hpert

/-- Joint chart regularity up to all orders for the original nonzero base tuple. -/
theorem contDiffOn_affineGlobalChartJets (A : FiniteJetAtlas I M) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (base : X → M) (U : Set X) (hU : IsOpen U)
    (hb : ContMDiffOn 𝓘(ℝ, X) I ∞ base U) :
    ContDiffOn ℝ ∞ (affineGlobalChartJets A f₀ base) (univ ×ˢ U) := by
  have hbase : ContDiffOn ℝ ∞ (baseFieldChartJets f₀ base) U := by
    apply contDiffOn_pi.mpr
    intro i
    have h := ((hf i).comp_contMDiffOn hb).contDiffOn
    exact h.prodMk (h.fderiv_of_isOpen hU (by simp))
  have hs : ContDiffOn ℝ ∞ (fun z : FiniteJetParameters A N × X => baseFieldChartJets f₀ base z.2)
      (univ ×ˢ U) := hbase.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  apply (hs.add (contDiffOn_globalAtlasChartJets A base U hU hb)).congr
  intro z hz
  exact affineGlobalChartJets_eq_add A f₀ hf base U hU hb z.1 z.2 hz.2

/-- Every parameter remains submersive for the true affine chart jets at every
material point in the chart. -/
theorem surjective_fderiv_affineGlobalChartJets [I.Boundaryless] (A : FiniteJetAtlas I M)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (c x : M)
    (hx : x ∈ (extChartAt I c).source) (p : FiniteJetParameters A N) :
    Function.Surjective (fderiv ℝ (fun q : FiniteJetParameters A N =>
      affineGlobalChartJets A f₀ (extChartAt I c).symm (q, extChartAt I c x)) p) := by
  let e := extChartAt I c
  let h := baseFieldChartJets f₀ e.symm (e x)
  have hfun : (fun q : FiniteJetParameters A N => affineGlobalChartJets A f₀ e.symm (q, e x)) =
      (fun q => h + globalAtlasChartJets A e.symm (q, e x)) := by
    funext q
    exact affineGlobalChartJets_eq_add A f₀ hf e.symm e.target (isOpen_extChartAt_target (I := I) c)
      (contMDiffOn_extChartAt_symm c) q (e x) (e.map_source hx)
  change Function.Surjective (fderiv ℝ (fun q => affineGlobalChartJets A f₀ e.symm (q, e x)) p)
  rw [hfun, fderiv_const_add]
  exact surjective_fderiv_globalAtlasChartJets A c x hx p

#print axioms affineGlobalField_joint_contMDiff
#print axioms affineGlobalChartJets_eq_add
#print axioms contDiffOn_affineGlobalChartJets
#print axioms surjective_fderiv_affineGlobalChartJets

end CriticalEmbedding.Coefficients.Continuation
