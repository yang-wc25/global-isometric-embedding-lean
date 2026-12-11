import CriticalEmbedding.Coefficients.ContinuousProjectorTangent

/-!
# The true tangent on overlaps of original projector charts

The change of angular coordinates is a locally constant translation.
The projective part can be read without a normalized representative:
differentiate the recorded projector on an ambient probe, then take
the class modulo its recorded line. The term involving the derivative
of the normalizing factor lies in that line. These readings prove that
the two chart tangent isomorphisms intertwine the true chart change,
also when the ambient bases and pivots are different.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Set Filter Module Incidence.FundedGraph
open scoped Classical Topology ContDiff

variable {n h : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (b : Basis (Fin h) ℝ E) (j : Fin h)
local notation "Mod" => ProjectorModel n h
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Marks" => ProjectiveMark (E := E) A

def projectorEvaluation (x : E) (u : Mod) : E := markProjector A (chartMark A b j u) x

theorem projectorEvaluation_smooth (x : E) : ContDiff ℝ ∞ (projectorEvaluation A b j x) :=
  (ContinuousLinearMap.apply ℝ E x).contDiff.comp
    (contDiff_fst.comp (contDiff_snd.comp (liftedMarkRecord_smooth A b j)))

theorem lift_angle_derivative (k v : Mod) : (fderiv ℝ (normalizedMarkLift (n := n) b j) k v).1=v.1 := by
  let lift := normalizedMarkLift (n := n) b j
  let fst := ContinuousLinearMap.fst ℝ Ang E
  let fst' := ContinuousLinearMap.fst ℝ Ang (Fin (h-1) → ℝ)
  have dl := ((normalizedMarkLift_smooth (n := n) b j).differentiable (by simp) k).hasFDerivAt
  have id : fst ∘ lift=fst' := rfl
  have eq : fst.comp (fderiv ℝ lift k)=fst' := (fst.hasFDerivAt.comp k dl).unique
    (show HasFDerivAt (fst ∘ lift) fst' k by rw [id]; exact fst'.hasFDerivAt)
  exact DFunLike.congr_fun eq v

theorem tangent_record_derivative (k v : Mod) (x : E) :
    (chartTangentEquiv A b j k v).2 (projectedLine A (chartMark A b j k) x)=
      (markLine A (chartMark A b j k)).mkQ (fderiv ℝ (projectorEvaluation A b j x) k v) := by
  let mark := chartMark A b j k
  let L := markLine A mark
  let f := projectorEvaluation A b j x
  let l (p : Mod) := chartLeft b j p.2
  let c (p : Mod) := b.repr (f p) j
  have eqn : f=c • l := by
    funext u
    exact congrArg Subtype.val (line_with_pivot A b j u (projectedLine A (chartMark A b j u) x))
  have dc : DifferentiableAt ℝ c k :=
    (b.coord j).toContinuousLinearMap.differentiableAt.comp k
      ((projectorEvaluation_smooth A b j x).differentiable (by simp) k)
  let lift := normalizedMarkLift (n := n) b j
  let sndL := ContinuousLinearMap.snd ℝ Ang E
  have dl : HasFDerivAt l (sndL.comp (fderiv ℝ lift k)) k :=
    sndL.hasFDerivAt.comp k (((normalizedMarkLift_smooth (n := n) b j).differentiable (by simp) k).hasFDerivAt)
  have df : fderiv ℝ f k=c k • (sndL.comp (fderiv ℝ lift k))+(fderiv ℝ c k).smulRight (l k) := by
    simpa only [← eqn] using (dc.hasFDerivAt.smul dl).fderiv
  have kill : L.mkQ (l k)=0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (chartLeftElement A b j k).property
  rw [line_with_pivot A b j k (projectedLine A mark x),map_smul,tangentFrame_left]
  change c k • L.mkQ (fderiv ℝ lift k v).2=L.mkQ (fderiv ℝ f k v)
  rw [df]
  change _=L.mkQ (c k • (fderiv ℝ lift k v).2+(fderiv ℝ c k v) • l k)
  rw [map_add,map_smul,map_smul,kill,smul_zero,add_zero]

/-- This formulation permits the two charts to place the same
tangent in the very same marked fiber, without identifying line
subspaces by an arbitrary linear isomorphism. -/
def tangentAtRecord (k : Mod) (m : Marks) (eq : chartMark A b j k=m) :
    Mod ≃ₗ[ℝ] tangentFiber A m := eq ▸ chartTangentEquiv A b j k

theorem tangentAtRecord_angle (k : Mod) (m : Marks) (eq : chartMark A b j k=m) (v : Mod) :
    (tangentAtRecord A b j k m eq v).1=v.1 := by
  subst m
  exact (tangentFrame_angle A b j k v).trans (lift_angle_derivative b j k v)

theorem tangentAtRecord_probe (k : Mod) (m : Marks) (eq : chartMark A b j k=m) (v : Mod) (x : E) :
    (tangentAtRecord A b j k m eq v).2 (projectedLine A m x)=
      (markLine A m).mkQ (fderiv ℝ (projectorEvaluation A b j x) k v) := by
  subst m
  exact tangent_record_derivative A b j k v x

theorem angular_read_derivative (cut x : ℝ) (ok : (x:Real.Angle)∈(projectorAngleWindow cut).target) :
    HasFDerivAt (fun u : ℝ => (projectorAngleWindow cut).symm (u:Real.Angle))
      (ContinuousLinearMap.id ℝ ℝ) x := by
  let w := projectorAngleWindow cut
  let z := w.symm (x:Real.Angle)
  let c := z-x
  have zx : (z:Real.Angle)=(x:Real.Angle) := w.right_inv ok
  have moved : x+c=z := by dsimp [c]; ring
  have hnear : ∀ᶠ u in 𝓝 x,u+c∈w.source := (continuous_id.add continuous_const).continuousAt
    (show w.source∈𝓝 (x+c) by rw [moved]; exact w.open_source.mem_nhds (w.map_target ok))
  have eq : (fun u : ℝ => w.symm (u:Real.Angle))=ᶠ[𝓝 x] (fun u => u+c) := by
    filter_upwards [hnear] with u hu
    have proj : ((u+c:ℝ):Real.Angle)=(u:Real.Angle) := by
      dsimp only [c]
      rw [Real.Angle.coe_add,Real.Angle.coe_sub,zx,sub_self,add_zero]
    exact (congrArg w.symm proj).symm.trans (w.left_inv hu)
  exact ((hasFDerivAt_id x).add_const c).congr_of_eventuallyEq eq

variable (b' : Basis (Fin h) ℝ E) (d' : ProjectorChartIndex n h E)

/-- Transition between charts with independently chosen ambient bases. -/
def switchChart (u : Mod) : Mod := chartMarkInverse A b' d' (chartMark A b j u)

local notation "switch" => switchChart A b j b' d'
local notation:max "record₁" u:arg => chartMark A b j u
local notation:max "record₂" u:arg => chartMark A b' (ProjectorChartIndex.pivot d') u

theorem switchChart_records (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') :
    record₂ (switch k)=record₁ k := chartMark_right_inv A b' d' _ valid

theorem switchChart_records_near (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') :
    ∀ᶠ u in 𝓝 k,record₂ (switch u)=record₁ u := by
  have hnear : ∀ᶠ u in 𝓝 k, record₁ u ∈ chartMarkTarget A b' d' :=
    (chartMark_continuous A b j).continuousAt.preimage_mem_nhds
      ((originalProjectorChart A b' d').open_target.mem_nhds valid)
  exact hnear.mono fun u hu => switchChart_records A b j b' d' u hu

theorem switchChart_smoothAt (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') :
    ContDiffAt ℝ ∞ switch k := by
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have hc : ContDiff ℝ ∞ (fun p : ProjectorModel n h => p.1 i) :=
      (contDiff_apply ℝ (fun _ : Fin (n/20) => ℝ) i).comp contDiff_fst
    have composed := (angleWindow_transition_smoothAt (d'.cut i) (k.1 i) (valid.1 i)).comp
      (f := fun p : ProjectorModel n h => p.1 i) k hc.contDiffAt
    exact composed
  · have sm : ContDiff ℝ ∞ (fun p : ProjectorModel n h => (liftedMarkRecord A b j p).2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (liftedMarkRecord_smooth A b j))
    have composed := (projectorInverseSlots_smoothAt b' d'.pivot d'.probe
      (liftedMarkRecord A b j k).2.1 valid.2).comp
      (f := fun p : ProjectorModel n h => (liftedMarkRecord A b j p).2.1) k sm.contDiffAt
    exact composed

theorem switchChart_angle (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') (v : Mod) :
    (fderiv ℝ switch k v).1=v.1 := by
  have ds := ((switchChart_smoothAt A b j b' d' k valid).differentiableAt (by simp)).hasFDerivAt
  funext i
  let read : Mod →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n/20) => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ Ang (Fin (h-1) → ℝ))
  have dc := (angular_read_derivative (d'.cut i) (k.1 i) (valid.1 i)).comp k read.hasFDerivAt
  have both : HasFDerivAt (read ∘ switch) ((ContinuousLinearMap.id ℝ ℝ).comp read) k := dc
  exact DFunLike.congr_fun ((read.hasFDerivAt.comp k ds).unique both) v

theorem switchChart_tangent (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') (v : Mod) :
    tangentAtRecord A b' d'.pivot (switch k) (record₁ k) (switchChart_records A b j b' d' k valid)
      (fderiv ℝ switch k v)=chartTangentEquiv A b j k v := by
  let k' := switch k
  let m := record₁ k
  let eq := switchChart_records A b j b' d' k valid
  let «D» := fderiv ℝ switch k
  refine Prod.ext ?_ ?_
  · rw [tangentAtRecord_angle,tangentFrame_angle,lift_angle_derivative,switchChart_angle A b j b' d' k valid]
  · apply LinearMap.ext
    intro l
    obtain ⟨x,rfl⟩ := projectedLine_surj A m l
    rw [tangentAtRecord_probe,tangent_record_derivative]
    apply congrArg (markLine A m).mkQ
    let F := projectorEvaluation A b j x
    let G := projectorEvaluation A b' d'.pivot x
    have hnear : (G ∘ switch)=ᶠ[𝓝 k] F := (switchChart_records_near A b j b' d' k valid).mono
      fun u eq' => congrArg (fun r : Marks => markProjector A r x) eq'
    have dS := ((switchChart_smoothAt A b j b' d' k valid).differentiableAt (by simp)).hasFDerivAt
    have dG := ((projectorEvaluation_smooth A b' d'.pivot x).differentiable (by simp) k').hasFDerivAt
    have dF := ((projectorEvaluation_smooth A b j x).differentiable (by simp) k).hasFDerivAt
    exact DFunLike.congr_fun ((dG.comp k dS).unique (dF.congr_of_eventuallyEq hnear)) v

/-- The computed tangent change is bijective, with both genuine chart
tangent isomorphisms as factors. -/
def switchChartDerivative (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') : Mod ≃L[ℝ] Mod :=
  ((chartTangentEquiv A b j k).trans
    (tangentAtRecord A b' d'.pivot (switch k) (record₁ k) (switchChart_records A b j b' d' k valid)).symm).toContinuousLinearEquiv

theorem switchChartDerivative_apply (k : Mod) (valid : record₁ k∈chartMarkTarget A b' d') (v : Mod) :
    switchChartDerivative A b j b' d' k valid v=fderiv ℝ switch k v := by
  let g := tangentAtRecord A b' d'.pivot (switch k) (record₁ k) (switchChart_records A b j b' d' k valid)
  apply g.injective
  change g (g.symm (chartTangentEquiv A b j k v))=_
  rw [g.apply_symm_apply]
  exact (switchChart_tangent A b j b' d' k valid v).symm

#print axioms tangent_record_derivative
#print axioms switchChart_tangent
#print axioms switchChartDerivative_apply

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
