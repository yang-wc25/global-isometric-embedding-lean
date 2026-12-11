import CriticalEmbedding.Coefficients.ResidualSliceCostalk
import CriticalEmbedding.Coefficients.MarkedSplittingChange

/-!
# Relative integral generators under a change of ambient parameters

A transverse map between two different parameter spaces need not preserve the
chosen residual or its target vector space. Pull the actual second residual
back to the first parameter space. Its derivative factors through the first
residual derivative by the specified normal isomorphism. This constructs a
third residual chart and computes the induced map of integral generators.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.TransverseResidualCostalk

open Set Function Filter CategoryTheory
open FlagStarRows.ClosedIncidence NormalHomologyCostalk CostalkMapGerms
open ResidualHomologyPatch LocalRelativeHomology
open scoped Classical Topology ContDiff

variable {P Q V W : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {a : P} {b : Q} {F : P → V} {K : Q → W} {U : Set P} {U' : Set Q}
  (A : ResidualCoordinates F a U) (B : ResidualCoordinates K b U')
  {G : Set P} {H : Set Q}
  (ga : ∀ p∈A.chart.source,p∈G ↔ (A.chart p).2≠0)
  (hb : ∀ q∈B.chart.source,q∈H ↔ (B.chart q).2≠0)
  (f : Germ G H a b)

include A in
theorem residual_derivative_onto : Surjective (fderiv ℝ F a) := by
  intro v
  let t : ResidualChartTransition.Product F a := (0,v)
  refine ⟨fderiv ℝ A.chart.symm 0 t,?_⟩
  exact (MarkedSplittingChange.chart_derivative A _).symm.trans
    (congrArg Prod.snd (MarkedSplittingChange.chart_inverse_derivative A t))

theorem residual_smooth : ContDiffOn ℝ ∞ F A.chart.source := by
  have s : ContDiffOn ℝ ∞ (Prod.snd ∘ A.chart) A.chart.source :=
    contDiff_snd.contDiffOn.comp A.to_smooth (mapsTo_univ _ _)
  exact s.congr (fun p _ => (A.normal_coordinate p).symm)

variable (D : V ≃L[ℝ] W)
  (intertwines : ∀ v,D (fderiv ℝ F a v)=fderiv ℝ (K ∘ f.f) a v)
  (reflects : ∀ᶠ p in 𝓝 a,f.f p∈H ↔ p∈G)
  {O : Set P} (op : IsOpen O) (here : a∈O)
  (smooth : ContDiffOn ℝ ∞ f.f O)

include A B hb D intertwines reflects op here smooth in
/-- The extra chart uses the pulled-back physical residual. Its construction
requires neither the same number of ambient variables nor invertibility on
the ambient variables. -/
theorem exists_pulled_chart : ∃ (N : Set P) (C : ResidualCoordinates (K ∘ f.f) a N),
    ∀ p∈C.chart.source,p∈G ↔ (C.chart p).2≠0 := by
  have onto : Surjective (fderiv ℝ (K ∘ f.f) a) := by
    intro w
    obtain ⟨v,hv⟩ := residual_derivative_onto A (D.symm w)
    exact ⟨v,(intertwines v).symm.trans ((congrArg D hv).trans (D.apply_symm_apply w))⟩
  have hnear := f.tendsto (B.chart.open_source.mem_nhds B.center)
  obtain ⟨N,sub,openN,centerN⟩ := mem_nhds_iff.mp
    (inter_mem (op.mem_nhds here) (inter_mem hnear reflects))
  have into : MapsTo f.f N B.chart.source := fun p hp => (sub hp).2.1
  have sm := (residual_smooth B).comp (smooth.mono (fun p hp => (sub hp).1)) into
  have zero : (K ∘ f.f) a=0 := by
    change K (f.f a)=0
    rw [f.center,← B.normal_coordinate b,B.at_center]
  obtain ⟨C⟩ := residualCoordinates (K ∘ f.f) a N openN centerN sm zero onto
  refine ⟨N,C,?_⟩
  intro p hp
  have hn := C.source_le hp
  rw [C.normal_coordinate]
  change p∈G ↔ K (f.f p)≠0
  rw [← B.normal_coordinate]
  exact (sub hn).2.2.symm.trans (hb (f.f p) (into hn))

include intertwines reflects op here smooth in
/-- The map in every degree is induced by the linear normal map on the
actual normal pairs after the true ambient map has acted on costalks. -/
theorem push_read (k : ℕ) (v : costalk G a k) :
    costalkIso B H hb k (f.push k v) =
      (integral k).map (normalLinear D) (costalkIso A G ga k v) := by
  obtain ⟨N,C,hC⟩ := exists_pulled_chart A B hb f D intertwines reflects op here smooth
  have normal := MarkedSplittingChange.normalEquiv_eq A C
    (ResidualChartTransition.same_actual A C G ga hC) D intertwines
  calc
    _ = costalkIso C G hC k v := ResidualSliceCostalk.push_read C B hC hb f
      (Filter.EventuallyEq.rfl) k v
    _ = _ := by rw [change_chart A G ga C hC,normal]

include intertwines reflects op here smooth in
/-- The signed normal generator transforms by the determinant of the genuine
normal derivative on changing the entire ambient parameter chart. -/
theorem push_orientation (c : ℕ) (pos : 0<c)
    (dV : Module.finrank ℝ V=c) (dW : Module.finrank ℝ W=c) (v : costalk G a c) :
    orientationIso B H hb c pos dW (f.push c v)=
      IncidenceOrientation.transport D.toLinearEquiv (orientationIso A G ga c pos dV v) := by
  obtain ⟨N,C,hC⟩ := exists_pulled_chart A B hb f D intertwines reflects op here smooth
  have normal := MarkedSplittingChange.normalEquiv_eq A C
    (ResidualChartTransition.same_actual A C G ga hC) D intertwines
  calc
    _ = orientationIso C G hC c pos dW v := ResidualSliceCostalk.push_orientation C B hC hb f
      Filter.EventuallyEq.rfl c pos dW v
    _ = _ := by rw [orientation_natural A G ga C hC,normal]

#print axioms residual_derivative_onto
#print axioms residual_smooth
#print axioms exists_pulled_chart
#print axioms push_read
#print axioms push_orientation

end CriticalEmbedding.Coefficients.TransverseResidualCostalk
