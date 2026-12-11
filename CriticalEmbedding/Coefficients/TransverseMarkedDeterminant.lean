import CriticalEmbedding.Coefficients.TransverseResidualCostalk
import CriticalEmbedding.Coefficients.MarkedCostalkChange

/-! Descent of the marked determinant through a change of both the
ambient chart and the normal complement. All maps are evaluated at the
same original marked point. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.TransverseMarkedDeterminant

open Set Function Filter Module
open FlagStarRows.ClosedIncidence CostalkMapGerms NormalHomologyCostalk NormalCostalkEvaluation
open DiscriminantCostalkTransport ResidualHomologyPatch MarkedSplittingChange IncidenceOrientation ResidualMarkedSplitting
open scoped Classical Topology ContDiff

variable {P Q V W : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {p : P} {q : Q} {A : P → V} {B : Q → W} {U : Set P} {U' : Set Q}
  (H : ResidualCoordinates A p U) (J : ResidualCoordinates B q U') {G : Set P} {G' : Set Q}
  (readH : ∀ x∈H.chart.source,x∈G ↔ (H.chart x).2≠0)
  (readJ : ∀ x∈J.chart.source,x∈G' ↔ (J.chart x).2≠0)
  (a : Locus H) (b : Locus J) (f : Germ G G' a.val b.val) (D : V ≃L[ℝ] W)

theorem chart_change (der : ∀ v,D (fderiv ℝ A a.val v)=fderiv ℝ (B ∘ f.f) a.val v)
    (same : ∀ᶠ x in 𝓝 a.val,f.f x∈G' ↔ x∈G)
    {O : Set P} (op : IsOpen O) (here : a.val∈O) (sm : ContDiffOn ℝ ∞ f.f O)
    (c : ℕ) (pos : 0<c) (dv : Module.finrank ℝ V=c) (dw : Module.finrank ℝ W=c)
    (u : costalk G a.val c) :
    orientation J G' readJ c pos dw b (f.push c u)=IncidenceOrientation.transport D.toLinearEquiv (orientation H G readH c pos dv a u) := by
  obtain ⟨H₀⟩ := recenter H a H.chart.source H.chart.open_source Subset.rfl a.property.1
  obtain ⟨J₀⟩ := recenter J b J.chart.source J.chart.open_source Subset.rfl b.property.1
  have h₀ (p) (hp : p∈H₀.chart.source) : p∈G ↔ (H₀.chart p).2≠0 := by
    rw [H₀.normal_coordinate,← H.normal_coordinate]
    exact readH p (H₀.source_le hp)
  have j₀ (p) (hp : p∈J₀.chart.source) : p∈G' ↔ (J₀.chart p).2≠0 := by
    rw [J₀.normal_coordinate,← J.normal_coordinate]
    exact readJ p (J₀.source_le hp)
  have mid := TransverseResidualCostalk.push_orientation H₀ J₀ h₀ j₀ f D der same op here sm c pos dv dw u
  exact (MarkedCostalkChange.recentered_orientation J G' readJ b J₀ j₀ c pos dw _).trans
    (mid.trans (congrArg (IncidenceOrientation.transport D.toLinearEquiv)
      (MarkedCostalkChange.recentered_orientation H G readH a H₀ h₀ c pos dv u).symm))

section Determinant

variable {Z Z' E E' : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  (T : E →L[ℝ] Z) (M : Z →L[ℝ] E) (inv : Bijective (T.comp M))
  (T' : E' →L[ℝ] Z') (M' : Z' →L[ℝ] E') (inv' : Bijective (T'.comp M'))
  (t : Z ≃L[ℝ] Z') (d : E ≃L[ℝ] E') (comm : ∀ v,d (M v)=M' (t v))
  {R : P → T.ker} {R' : Q → T'.ker} {p : P} {q : Q} {U : Set P} {U' : Set Q}
  (H : ResidualCoordinates R p U) (J : ResidualCoordinates R' q U')
  {G : Set P} {G' : Set Q} (good : ∀ x∈H.chart.source,x∈G ↔ (H.chart x).2≠0)
  (other : ∀ x∈J.chart.source,x∈G' ↔ (J.chart x).2≠0)
  (a : Locus H) (b : Locus J) (f : Germ G G' a.val b.val)

local notation "D₀" => normalChange T M inv T' M' inv' t d comm

set_option maxHeartbeats 650000 in
theorem marked_push {ι : Type} [Fintype ι] (c : ℕ) (pos : 0<c)
    (d₁ : Module.finrank ℝ T.ker=c) (d₂ : Module.finrank ℝ T'.ker=c)
    (z : Basis ι ℝ Z) (z' : Basis ι ℝ Z') (w : Basis (Fin c) ℝ T.ker) (w' : Basis (Fin c) ℝ T'.ker)
    (der : ∀ v,D₀ (fderiv ℝ R a.val v)=fderiv ℝ (R' ∘ f.f) a.val v)
    (same : ∀ᶠ x in 𝓝 a.val,f.f x∈G' ↔ x∈G)
    {O : Set P} (op : IsOpen O) (inside : a.val∈O) (sm : ContDiffOn ℝ ∞ f.f O)
    (v : RelativeLattice ι (Fin c) Z E) :
    f.push c ((orientation H G good c pos d₁ a).symm (determinant T M inv z w v))=
      (orientation J G' other c pos d₂ b).symm
        (determinant T' M' inv' z' w' (relativeTransport t.toLinearEquiv d.toLinearEquiv v)) := by
  let source := orientation H G good c pos d₁ a
  let target := orientation J G' other c pos d₂ b
  let value := determinant T M inv z w v
  let value' := determinant T' M' inv' z' w' (relativeTransport t.toLinearEquiv d.toLinearEquiv v)
  have hchange := chart_change H J good other a b f D₀ der same op inside sm c pos d₁ d₂ (source.symm value)
  have cancel := congrArg (IncidenceOrientation.transport (D₀).toLinearEquiv)
    (source.apply_symm_apply value)
  have natural := determinant_natural T M inv T' M' inv' t d comm z z' w w' v
  exact target.injective (hchange.trans (cancel.trans (natural.trans (target.apply_symm_apply value').symm)))

end Determinant

#print axioms chart_change
#print axioms marked_push

end CriticalEmbedding.Coefficients.TransverseMarkedDeterminant
