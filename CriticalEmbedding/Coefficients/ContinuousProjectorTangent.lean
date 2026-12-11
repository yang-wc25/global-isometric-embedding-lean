import CriticalEmbedding.Coefficients.ProjectorMarkedCoordinates

/-!
# Moving ambient coordinates of the true projective tangent frame

At a normalized representative the pivot coordinate equals one. This
computes every ambient reading of a tangent frame vector by the actual
derivative of the normalized lift and the original projector. Thus the
frame varies continuously on its entire mark chart.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Function Module IncidenceOrientation Incidence.FundedGraph
open scoped Topology ContDiff Classical

variable {n h : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (b : Basis (Fin h) ℝ E) (j : Fin h) (k : ProjectorModel n h)
local notation "M₀" => chartMark A b j k
local notation "L₀" => markLine A M₀
local notation "left₀" => chartLeft b j (Prod.snd k)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Dl" => fderiv ℝ (normalizedMarkLift (n := n) b j) k

def chartLeftElement : L₀ :=
  ⟨left₀,by rw [chartMark_line]; exact Submodule.mem_span_singleton_self _⟩

theorem line_with_pivot (r : L₀) : r=b.repr r.val j • chartLeftElement A b j k := by
  have mem : r.val∈Submodule.span ℝ {left₀} := chartMark_line A b j k ▸ r.property
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp mem
  have coord := congrArg (fun v : E => b.repr v j) hs
  have norm : b.repr left₀ j=1 := projectiveLeftChart_coeff b j _
  have who : s=b.repr r.val j := by simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul,norm,mul_one] using coord
  apply Subtype.ext
  change r.val=b.repr r.val j • left₀
  exact hs.symm.trans (congrArg (fun t : ℝ => t • left₀) who)

theorem tangentFrame_left (v : ProjectorModel n h) :
    (chartTangentEquiv A b j k v).2 (chartLeftElement A b j k)=(L₀).mkQ (Dl v).2 := by
  have read := congrArg Prod.snd (chartTangent_coordinates A b j k v)
  let e := lineCoordinate L₀ left₀ (chartLeft_ne b j k.2) (chartMark_line A b j k)
  have unit : e.symm 1=chartLeftElement A b j k := Subtype.ext (lineCoordinate_unit L₀ left₀ _ _)
  change (chartTangentEquiv A b j k v).2 (e.symm 1)=(L₀).mkQ (Dl v).2 at read
  rwa [unit] at read

theorem tangentFrame_angle (v : ProjectorModel n h) :
    (chartTangentEquiv A b j k v).1=(Dl v).1 :=
  congrArg Prod.fst (chartTangent_coordinates A b j k v)

theorem tangentFrame_read (v : ProjectorModel n h) (i t : Fin h) :
    (tangentProbe A b M₀ (chartTangentEquiv A b j k v)).2 i t=
      (b.repr (markProjector A M₀ (b i)) j) *
        b.repr ((Dl v).2-markProjector A M₀ (Dl v).2) t := by
  let tangent := chartTangentEquiv A b j k v
  change b.repr (quotientLift A M₀ (tangent.2 (projectedLine A M₀ (b i)))) t=_
  rw [line_with_pivot A b j k (projectedLine A M₀ (b i)),map_smul,tangentFrame_left,
    map_smul,quotientLift_mk,map_smul,Finsupp.smul_apply,smul_eq_mul] <;> rfl

theorem tangentFrame_continuous (v : ProjectorModel n h) :
    Continuous (fun u : ProjectorModel n h => tangentProbe A b (chartMark A b j u) (chartTangentEquiv A b j u v)) := by
  let lift := normalizedMarkLift (n := n) b j
  have d : Continuous (fun u => fderiv ℝ lift u v) :=
    ((normalizedMarkLift_smooth (n := n) b j).continuous_fderiv (by simp)).clm_apply continuous_const
  have P : Continuous fun u => markProjector A (chartMark A b j u) :=
    (markProjector_continuous (E := E) A).comp (chartMark_continuous A b j)
  apply Continuous.prodMk
  · exact d.fst.congr (fun u => (tangentFrame_angle A b j u v).symm)
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro t
    have c := (b.coord j).toContinuousLinearMap.continuous.comp (P.clm_apply (continuous_const (y := b i)))
    have g := (b.coord t).toContinuousLinearMap.continuous.comp (d.snd.sub (P.clm_apply d.snd))
    exact (c.mul g).congr (fun u => (tangentFrame_read A b j u v i t).symm)

#print axioms tangentFrame_read
#print axioms tangentFrame_continuous

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
