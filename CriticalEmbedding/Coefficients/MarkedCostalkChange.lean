import CriticalEmbedding.Coefficients.MarkedSplittingChange
import CriticalEmbedding.Coefficients.DiscriminantOrientationTransitions

/-!
# Independence of the marked costalk map on residual-chart overlaps

Recenter either residual chart at any common original parameter.
The residual itself is unchanged, so its costalk reading agrees on
every sufficiently small neighborhood. The genuine disk-to-disk
derivative then identifies the two readings, and naturality of the
marked determinant cancels precisely this transition.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.MarkedCostalkChange

open Set Function Filter Module CategoryTheory
open NormalHomologyCostalk NormalCostalkEvaluation LocalRelativeHomology ResidualHomologyPatch
open DiscriminantCostalkTransport IncidenceOrientation FlagStarRows.ClosedIncidence
open MarkedSplittingChange ResidualMarkedSplitting
open scoped Classical Topology

variable {P V V' : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : P → V} {F' : P → V'} {a b : P} {O O' : Set P}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates F' b O') (G : Set P)
  (hH : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
  (hJ : ∀ p∈J.chart.source,p∈G ↔ (J.chart p).2≠0)

theorem recentered_read (p : Locus H) {U : Set P} (C : ResidualCoordinates F p.val U)
    (hC : ∀ s∈C.chart.source,s∈G ↔ (C.chart s).2≠0) (k : ℕ) (x : costalk G p.val k) :
    trivialization H G hH p k x=costalkIso C G hC k x := by
  let N : Neighborhood p.val := ⟨H.chart.source∩C.chart.source,
    inter_mem (H.chart.open_source.mem_nhds p.property.1) (C.chart.open_source.mem_nhds C.center)⟩
  have readEq : readNeighborhood H G hH (inter_subset_left : N.val⊆H.chart.source)=
      readNeighborhood C G hC (inter_subset_right : N.val⊆C.chart.source) := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro z
      rfl
    · apply TopCat.ext
      intro z
      rfl
  have left := NormalCostalkEvaluation.evaluate H G hH p N inter_subset_left k x
  have right := NormalCostalkEvaluation.evaluate C G hC (center C) N inter_subset_right k x
  rw [readEq] at left
  exact (left.trans right.symm).trans
    (congrArg (costalkIso C G hC k) (transport_self C G hC (center C) k x))

theorem recentered_orientation (p : Locus H) {U : Set P} (C : ResidualCoordinates F p.val U)
    (hC : ∀ s∈C.chart.source,s∈G ↔ (C.chart s).2≠0)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ V=c) (x : costalk G p.val c) :
    orientation H G hH c pos dim p x=orientationIso C G hC c pos dim x :=
  congrArg (NormalOrientationClass.positiveClassIso pos ((Module.finBasis ℝ V).reindex (finCongr dim)))
    (recentered_read H G hH p C hC c x)

/-- The signed chart transition between two uncentered normal readings
is the actual algebraic normal isomorphism when it intertwines the
original parameter differentials. -/
theorem overlap_orientation (q : DiscriminantOrientationTransitions.Common H J)
    (D : V ≃L[ℝ] V') (der : ∀ v,D (fderiv ℝ F q.val v)=fderiv ℝ F' q.val v)
    (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ V=c) (dim' : Module.finrank ℝ V'=c)
    (x : costalk G q.val c) :
    orientation J G hJ c pos dim' (DiscriminantOrientationTransitions.second H J q) x=
      IncidenceOrientation.transport D.toLinearEquiv (orientation H G hH c pos dim (DiscriminantOrientationTransitions.first H J q) x) := by
  let first := DiscriminantOrientationTransitions.first H J q
  let second := DiscriminantOrientationTransitions.second H J q
  let W := H.chart.source∩J.chart.source
  have op : IsOpen W := H.chart.open_source.inter J.chart.open_source
  have hnear : q.val∈W := ⟨q.property.1.1,q.property.2.1⟩
  obtain ⟨H₀⟩ := recenter H first W op inter_subset_left hnear
  obtain ⟨J₀⟩ := recenter J second W op inter_subset_right hnear
  have readH (v) (hv : v∈H₀.chart.source) : v∈G ↔ (H₀.chart v).2≠0 := by
    rw [H₀.normal_coordinate,← H.normal_coordinate]
    exact hH v (H₀.source_le hv).1
  have readJ (v) (hv : v∈J₀.chart.source) : v∈G ↔ (J₀.chart v).2≠0 := by
    rw [J₀.normal_coordinate,← J.normal_coordinate]
    exact hJ v (J₀.source_le hv).2
  have eq := orientation_natural H₀ G readH J₀ readJ c pos dim dim' x
  rw [normalEquiv_eq H₀ J₀ _ D der] at eq
  exact (recentered_orientation J G hJ second J₀ readJ c pos dim' x).trans
    (eq.trans (congrArg (IncidenceOrientation.transport D.toLinearEquiv)
      (recentered_orientation H G hH first H₀ readH c pos dim x).symm))

private theorem same_preimage {A₀ A₁ A₂ : Type*} [Add A₀] [Add A₁] [Add A₂]
    (one : A₀ ≃+ A₁) (two : A₀ ≃+ A₂) (changeValue : A₁ → A₂) (v : A₁) (w : A₂)
    (overlap : two (one.symm v) = changeValue (one (one.symm v)))
    (natural : changeValue v = w) : one.symm v = two.symm w := by
  apply two.injective
  exact overlap.trans ((congrArg changeValue (one.apply_symm_apply v)).trans
    (natural.trans (two.apply_symm_apply w).symm))

section Mark

variable {Z Y Z' Y' : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
  (T : Y →L[ℝ] Z) (B : Z →L[ℝ] Y) (inv : Bijective (T.comp B))
  (T' : Y' →L[ℝ] Z') (B' : Z' →L[ℝ] Y') (inv' : Bijective (T'.comp B'))
  (t : Z ≃L[ℝ] Z') (d : Y ≃L[ℝ] Y')
  (comm : ∀ z,d (B z)=B' (t z))
  {R : P → T.ker} {R' : P → T'.ker}
  (M : ResidualCoordinates R a O) (N : ResidualCoordinates R' b O')
  (mGood : ∀ p∈M.chart.source,p∈G ↔ (M.chart p).2≠0)
  (nGood : ∀ p∈N.chart.source,p∈G ↔ (N.chart p).2≠0)

set_option maxHeartbeats 650000 in
include comm in
/-- Comparison of two costalk elements, both constructed from a
marked coefficient. Neither chart needs to be centered at the point
of comparison. The two splittings are allowed arbitrary complements. -/
theorem marked_costalk_same (q : DiscriminantOrientationTransitions.Common M N)
    (A : P →L[ℝ] Y) (A' : P →L[ℝ] Y') (aComm : ∀ v,d (A v)=A' v)
    (r1 : ∀ v,trueQuotient T B inv (B.toLinearMap.range.mkQ (A v))=fderiv ℝ R q.val v)
    (r2 : ∀ v,trueQuotient T' B' inv' (B'.toLinearMap.range.mkQ (A' v))=fderiv ℝ R' q.val v)
    {l c : ℕ} (pos : 0<c) (dim : Module.finrank ℝ T.ker=c) (dim' : Module.finrank ℝ T'.ker=c)
    (z : Basis (Fin l) ℝ Z) (z' : Basis (Fin l) ℝ Z') (r : Basis (Fin c) ℝ T.ker) (r' : Basis (Fin c) ℝ T'.ker)
    (f : RelativeLattice (Fin l) (Fin c) Z Y) :
    (orientation M G mGood c pos dim (DiscriminantOrientationTransitions.first M N q)).symm
        (determinant T B inv z r f)=
      (orientation N G nGood c pos dim' (DiscriminantOrientationTransitions.second M N q)).symm
        (determinant T' B' inv' z' r' (relativeTransport t.toLinearEquiv d.toLinearEquiv f)) := by
  let D := normalChange T B inv T' B' inv' t d comm
  let one := orientation M G mGood c pos dim (DiscriminantOrientationTransitions.first M N q)
  let two := orientation N G nGood c pos dim' (DiscriminantOrientationTransitions.second M N q)
  let v := determinant T B inv z r f
  have derivatives := parameter_residual_change T B inv T' B' inv' t d comm R R' q.val A A' aComm r1 r2
  have h := overlap_orientation M N G mGood nGood q D derivatives c pos dim dim' (one.symm v)
  exact same_preimage one two (fun x => IncidenceOrientation.transport D.toLinearEquiv x) v
    (determinant T' B' inv' z' r' (relativeTransport t.toLinearEquiv d.toLinearEquiv f))
    h (determinant_natural T B inv T' B' inv' t d comm z z' r r' f)

end Mark

#print axioms recentered_read
#print axioms overlap_orientation
#print axioms marked_costalk_same

end CriticalEmbedding.Coefficients.MarkedCostalkChange
