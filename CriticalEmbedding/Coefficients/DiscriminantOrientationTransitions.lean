import CriticalEmbedding.Coefficients.NormalCostalkEvaluation

/-!
# Local constancy of the integral normal changes on overlaps

Two residual charts may have different centers, tangent spaces, and
equation spaces. At any common point of the discriminant, recenter the
first residual and choose one of its normal rectangles inside both
charts. For every nearby discriminant point, the two chart readings
factor through the same relative group of this rectangle. The first
reading is an isomorphism. Thus the change of the two trivializations,
as an actual homomorphism on all classes, is constant near the point.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.DiscriminantOrientationTransitions

open CategoryTheory CategoryTheory.Limits Set Function Filter
open FlagStarRows.ClosedIncidence LocalRelativeHomology NormalHomologyCostalk
open ResidualHomologyPatch DiscriminantCostalkTransport NormalCostalkEvaluation
open scoped Classical Topology

variable {P Y Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {K : P → Z} {a b : P} {O V : Set P}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates K b V) (G : Set P)
  (hH : ∀ p∈H.chart.source,p∈G ↔ (H.chart p).2≠0)
  (hJ : ∀ p∈J.chart.source,p∈G ↔ (J.chart p).2≠0)

abbrev Common := {v : P // (v∈H.chart.source ∧ (H.chart v).2=0) ∧ (v∈J.chart.source ∧ (J.chart v).2=0)}

def first (p : Common H J) : Locus H := ⟨p.val,p.property.1⟩
def second (p : Common H J) : Locus J := ⟨p.val,p.property.2⟩

def change (p : Common H J) (k : ℕ) : (integral k).obj (normalPair Y) ≃+ (integral k).obj (normalPair Z) :=
  (trivialization H G hH (first H J p) k).symm.trans (trivialization J G hJ (second H J p) k)

theorem in_patches (p : Common H J) (k : ℕ) : ∃ N : Set P,IsOpen N ∧ p.val∈N ∧
    ∀ q : Common H J,q.val∈N → change H J G hH hJ q k=change H J G hH hJ p k := by
  let W := H.chart.source∩J.chart.source
  have op : IsOpen W := H.chart.open_source.inter J.chart.open_source
  have inside : p.val∈W := ⟨p.property.1.1,p.property.2.1⟩
  obtain ⟨B⟩ := recenter H (first H J p) W op inter_subset_left inside
  have hB (v) (hv : v∈B.chart.source) : v∈G ↔ (B.chart v).2≠0 := by
    have e := hH v (B.source_le hv).1
    rwa [H.normal_coordinate,← B.normal_coordinate] at e
  let i := (fit B (⟨univ,univ_mem⟩ : Neighborhood p.val)).val
  let A := (neighborhood B i).val
  have intoH : A⊆H.chart.source := fun _ h => (B.source_le h.1).1
  have intoJ : A⊆J.chart.source := fun _ h => (B.source_le h.1).2
  let E := model B G hB i k
  let R := (integral k).map (readNeighborhood J G hJ intoJ)
  have equate : readNeighborhood H G hH intoH=read B G hB i.s i.r := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro v
      exact Subtype.ext (B.normal_coordinate v.val.val).symm
    · apply TopCat.ext
      intro v
      exact (B.normal_coordinate v.val).symm
  have readH : (integral k).map (readNeighborhood H G hH intoH)=E.hom := by
    rw [equate]
    exact (fullIso_hom B G hB i.s i.r i.hs i.hr i.box k).symm
  have fixed (q : Common H J) (near : A∈𝓝 q.val) (z : (integral k).obj (normalPair Y)) :
      change H J G hH hJ q k z=R (E.inv z) := by
    let T := trivialization H G hH (first H J q) k
    let x := T.symm z
    let N : Neighborhood q.val := ⟨A,near⟩
    have old := evaluate H G hH (first H J q) N intoH k x
    rw [readH] at old
    have er : E.hom (x.val N)=z := old.symm.trans (T.apply_symm_apply z)
    have back : x.val N=E.inv z := by
      apply (ModuleCat.mono_iff_injective E.hom).mp inferInstance
      have h : E.hom (E.inv z)=z := congrArg (fun m : (integral k).obj (normalPair Y) ⟶
        (integral k).obj (normalPair Y) => m z) E.inv_hom_id
      exact er.trans h.symm
    change trivialization J G hJ (second H J q) k x=R (E.inv z)
    exact (evaluate J G hJ (second H J q) N intoJ k x).trans (congrArg R back)
  have centerN : A∈𝓝 p.val := (neighborhood B i).property
  refine ⟨interior A,isOpen_interior,mem_interior_iff_mem_nhds.mpr centerN,?_⟩
  intro q hq
  apply AddEquiv.ext
  intro z
  exact (fixed q (mem_interior_iff_mem_nhds.mp hq) z).trans (fixed p centerN z).symm

/-- Local constancy on the real chart overlap with its actual subspace
topology. No orientation is selected in either chart. -/
theorem locally_constant (p : Common H J) (k : ℕ) :
    ∀ᶠ q in 𝓝 p,change H J G hH hJ q k=change H J G hH hJ p k := by
  obtain ⟨N,op,atN,h⟩ := in_patches H J G hH hJ p k
  have op' : IsOpen {q : Common H J | q.val ∈ N} := op.preimage continuous_subtype_val
  have inside : ∀ᶠ q : Common H J in 𝓝 p, q.val ∈ N := op'.mem_nhds (x := p) atN
  exact inside.mono h

def orientationChange (c : ℕ) (pos : 0<c) (dy : Module.finrank ℝ Y=c) (dz : Module.finrank ℝ Z=c)
    (p : Common H J) :
    IncidenceOrientation.OrientationLattice (Fin c) Y ≃+ IncidenceOrientation.OrientationLattice (Fin c) Z :=
  (NormalOrientationClass.positiveClassIso pos ((Module.finBasis ℝ Y).reindex (finCongr dy))).symm.trans
    ((change H J G hH hJ p c).trans (NormalOrientationClass.positiveClassIso pos ((Module.finBasis ℝ Z).reindex (finCongr dz))))

theorem orientation_locally_constant (c : ℕ) (pos : 0<c) (dy : Module.finrank ℝ Y=c) (dz : Module.finrank ℝ Z=c)
    (p : Common H J) :
    ∀ᶠ q in 𝓝 p,orientationChange H J G hH hJ c pos dy dz q=orientationChange H J G hH hJ c pos dy dz p := by
  filter_upwards [locally_constant H J G hH hJ p c] with q eq
  unfold orientationChange
  rw [eq]

/-- The transition satisfies the usual cocycle law on every actual
triple overlap. All three points in the overlap are the same original
parameter with three different proofs of membership. -/
theorem cocycle {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
    {L : P → Y'} {c : P} {W : Set P} (D : ResidualCoordinates L c W)
    (hD : ∀ p∈D.chart.source,p∈G ↔ (D.chart p).2≠0)
    (p : Common H J) (atD : p.val∈D.chart.source ∧ (D.chart p.val).2=0) (k : ℕ) :
    (change H J G hH hJ p k).trans (change J D G hJ hD ⟨p.val,p.property.2,atD⟩ k)=
      change H D G hH hD ⟨p.val,p.property.1,atD⟩ k := by
  let u := trivialization H G hH (first H J p) k
  let v := trivialization J G hJ (second H J p) k
  let w := trivialization D G hD ⟨p.val,atD⟩ k
  apply AddEquiv.ext
  intro z
  change w (v.symm (v (u.symm z)))=w (u.symm z)
  exact congrArg (fun a => w a) (v.symm_apply_apply (u.symm z))

#print axioms in_patches
#print axioms locally_constant
#print axioms orientation_locally_constant
#print axioms cocycle

end CriticalEmbedding.Coefficients.DiscriminantOrientationTransitions
