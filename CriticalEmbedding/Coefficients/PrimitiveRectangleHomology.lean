import CriticalEmbedding.Coefficients.CalibratedRectangleHomology

/-! Primitive vertex classes determine the local Thom isomorphism on a
complete split normal rectangle. The signed chain relation supplies the
deck sign, and the boundary of a path supplies constancy on each sheet.
The integer reading therefore factors through the discrete sheet set,
and a primitive class at one central vertex suffices for the whole room. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.PrimitiveRectangleHomology

open Set Filter Function CategoryTheory CategoryTheory.Limits
open FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches ResidualHomologyPatch
  IntegralOrientationCover SignedNormalChainComparison SingularSubdivision.Realization
  SignedSingular NormalChains LocalRelativeHomology
open scoped Classical Topology Simplicial

variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P : TopPair.{0}}

/-- The class assigned by the operator to the constant zero simplex. -/
def vertexClass (A : Operator τ c P) (x : X) : Group P c :=
  classOf P c (atVertex A (LowNormalHomology.point x))

theorem vertexClass_atVertex (A : Operator τ c P) (σ : Simplex X 0) :
    classOf P c (atVertex A σ) = vertexClass A (CostalkFlagProducts.vertexPoint σ) :=
  congrArg (fun s => classOf P c (atVertex A s)) (LowNormalHomology.point_vertex σ).symm

/-- The operator sends the boundary of a path to a relative boundary. -/
theorem vertexClass_path (A : Operator τ c P) {x y : X} (γ : Path x y) :
    vertexClass A y = vertexClass A x := by
  apply (classOf_eq P c _ _).mpr
  refine ⟨A.value 1 (projection τ 1 (atom (LowNormalHomology.pathEdge γ))), ?_⟩
  have h := A.boundary 0 (projection τ 1 (atom (LowNormalHomology.pathEdge γ)))
  rw [SignedSingular.boundary_project, LowNormalHomology.path_boundary, map_sub, map_sub] at h
  exact h

/-- The signed source quotient forces the deck action to negate every vertex class. -/
theorem vertexClass_flip (A : Operator τ c P) (x : X) :
    vertexClass A (τ x) = -vertexClass A x := by
  let σ := LowNormalHomology.point (X := X) x
  have hp : post τ σ = LowNormalHomology.point (X := X) (τ x) := by
    apply (TopCat.toSSetObjEquiv X _).injective
    simp only [post_map, σ, LowNormalHomology.point, Equiv.apply_symm_apply] <;> rfl
  have ha : atVertex A (post τ σ) = -atVertex A σ := by
    apply Subtype.ext
    change A.value 0 (projection τ 0 (atom (post τ σ))) =
      -(A.value 0 (projection τ 0 (atom σ)))
    rw [SignedSingular.atom_deck_changes_sign, map_neg]
  change classOf P c (atVertex A (LowNormalHomology.point (X := X) (τ x))) =
    -classOf P c (atVertex A σ)
  rw [← hp, ha, map_neg]

/-- Contracting the convex base to its center preserves the vertex class
on each of the two orientation sheets. -/
theorem vertexClass_center {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Z : Set W) (convex : Convex ℝ Z) (center : Z)
    (e : X ≃ₜ Z × Sheet) (A : Operator τ c P) (x : X) :
    vertexClass A x = vertexClass A (e.symm (center, (e x).2)) := by
  let contraction := NormalProductPatches.convexPatch Z convex center
  let γ : Path (e.symm (center, (e x).2)) x :=
    { toFun := fun t => e.symm (contraction (t, (e x).1), (e x).2)
      continuous_toFun := e.symm.continuous.comp
        ((contraction.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
      source' := congrArg (fun u => e.symm (u, (e x).2)) (contraction.map_zero_left (e x).1)
      target' := (congrArg (fun u => e.symm (u, (e x).2))
        (contraction.map_one_left (e x).1)).trans (e.symm_apply_apply x) }
  exact vertexClass_path A γ

/-- Every integer reading of the vertex classes is continuous on a convex
base times the discrete orientation sheets. -/
theorem continuous_vertex_read {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Z : Set W) (convex : Convex ℝ Z) (center : Z)
    (e : X ≃ₜ Z × Sheet) (A : Operator τ c P) (read : Group P c → ℤ) :
    Continuous fun x : X => read (vertexClass A x) := by
  let χ : Sheet → ℤ := fun sheet => read (vertexClass A (e.symm (center, sheet)))
  have same : (fun x : X => read (vertexClass A x)) = fun x : X => χ (e x).2 := by
    funext x
    exact congrArg read (vertexClass_center Z convex center e A x)
  rw [same]
  exact (continuous_of_discreteTopology : Continuous χ).comp (continuous_snd.comp e.continuous)

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : V → Y} {a : V} {O : Set V}

/-- The positive sheet over the center of the actual tangent ball. -/
def basepoint {H : ResidualCoordinates F a O} (i : RadiusPair H)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet) : X :=
  e.symm (⟨0, Metric.mem_ball_self i.hs⟩, PrimitiveSheetCoordinates.plus)

/-- Every vertex class is the chosen central class or its negative. -/
theorem vertexClass_sign {H : ResidualCoordinates F a O} (i : RadiusPair H)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet)
    (de : ∀ x, e (τ x) = ((e x).1, flip (e x).2))
    (A : Operator τ c P) (x : X) :
    vertexClass A x = vertexClass A (basepoint i e) ∨
      vertexClass A x = -vertexClass A (basepoint i e) := by
  let center : Base (F := F) (a := a) i.s := ⟨0, Metric.mem_ball_self i.hs⟩
  have image : e (basepoint i e) = (center, PrimitiveSheetCoordinates.plus) :=
    e.apply_symm_apply _
  rw [vertexClass_center (Base (F := F) (a := a) i.s) (convex_ball _ _) center e A x]
  rcases (e x).2.property with h | h
  · left
    have hs : (e x).2 = PrimitiveSheetCoordinates.plus := Subtype.ext h
    rw [hs] <;> rfl
  · right
    have rev : e.symm (center, (e x).2) = τ (basepoint i e) := by
      apply e.injective
      rw [e.apply_symm_apply, de, image]
      exact Prod.ext rfl (Subtype.ext h)
    rw [rev, vertexClass_flip]

/-- Transport one integral generator along the two actual sheets.  The
negative sheet uses the negative of the same integer reading. -/
theorem primitive_vertexClass {H : ResidualCoordinates F a O} (i : RadiusPair H)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet)
    (de : ∀ x, e (τ x) = ((e x).1, flip (e x).2))
    (A : Operator τ c P)
    (primitive : ∃ r : Group P c ≃+ ℤ, r (vertexClass A (basepoint i e)) = 1)
    (x : X) : ∃ r : Group P c ≃+ ℤ, r (vertexClass A x) = 1 := by
  obtain ⟨r, hr⟩ := primitive
  rcases vertexClass_sign i e de A x with hp | hn
  · exact ⟨r, (congrArg r hp).trans hr⟩
  · refine ⟨r.trans IntegralOrientationCover.minus, ?_⟩
    change -r (vertexClass A x) = 1
    rw [hn, map_neg, neg_neg, hr]

/-- A signed operator on the actual split rectangle is a Thom isomorphism
when its vertex classes are integral generators. The chain laws supply
the continuity and sign needed by the calibrated comparison. -/
theorem induced_isIso (H : ResidualCoordinates F a O) (G : Set V)
    (good : ∀ p ∈ H.chart.source, p ∈ G ↔ (H.chart p).2 ≠ 0)
    (i : RadiusPair H) (R : originalPair H G i.s i.r ≅ P)
    (τ : X ⟶ X) (round : τ ≫ τ = 𝟙 X) (free : ∀ x, τ x ≠ x)
    (c : ℕ) (pos : 0 < c) (b : Module.Basis (Fin c) ℝ Y)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet)
    (de : ∀ x, e (τ x) = ((e x).1, flip (e x).2))
    (A : Operator τ c P)
    (primitive : ∀ σ : Simplex X 0, ∃ r : Group P c ≃+ ℤ,
      r (classOf P c (atVertex A σ)) = 1) (k : ℕ) :
    IsIso (NormalProductHomology.induced A k) := by
  let read : Group P c ≃+ ℤ := (NormalOrientationClass.underlyingGroup
    ((integral c).mapIso R.symm ≪≫ fullIso H G good i.s i.r i.hs i.hr i.box c)).trans
      (SignedNormalCharts.normalRead Y pos b)
  let center : Base (F := F) (a := a) i.s := ⟨0, Metric.mem_ball_self i.hs⟩
  have co : Continuous fun x : X => read (vertexClass A x) :=
    continuous_vertex_read (Base (F := F) (a := a) i.s) (convex_ball _ _) center e A read
  exact CalibratedRectangleHomology.induced_isIso H G good i R τ round free c pos b e de
    (vertexClass A) (fun x => primitive (LowNormalHomology.point (X := X) x)) co
    (vertexClass_flip A) A (vertexClass_atVertex A) k

/-- A single primitive vertex determines the Thom isomorphism on the
whole split rectangle. No further pointwise calibration is required. -/
theorem induced_isIso_of_one_vertex (H : ResidualCoordinates F a O) (G : Set V)
    (good : ∀ p ∈ H.chart.source, p ∈ G ↔ (H.chart p).2 ≠ 0)
    (i : RadiusPair H) (R : originalPair H G i.s i.r ≅ P)
    (τ : X ⟶ X) (round : τ ≫ τ = 𝟙 X) (free : ∀ x, τ x ≠ x)
    (c : ℕ) (pos : 0 < c) (b : Module.Basis (Fin c) ℝ Y)
    (e : X ≃ₜ Base (F := F) (a := a) i.s × Sheet)
    (de : ∀ x, e (τ x) = ((e x).1, flip (e x).2))
    (A : Operator τ c P)
    (primitive : ∃ r : Group P c ≃+ ℤ, r (vertexClass A (basepoint i e)) = 1)
    (k : ℕ) : IsIso (NormalProductHomology.induced A k) := by
  refine induced_isIso H G good i R τ round free c pos b e de A ?_ k
  intro σ
  rw [vertexClass_atVertex]
  exact primitive_vertexClass i e de A primitive (CostalkFlagProducts.vertexPoint σ)

#print axioms vertexClass
#print axioms vertexClass_atVertex
#print axioms vertexClass_path
#print axioms vertexClass_flip
#print axioms vertexClass_center
#print axioms continuous_vertex_read
#print axioms basepoint
#print axioms vertexClass_sign
#print axioms primitive_vertexClass
#print axioms induced_isIso
#print axioms induced_isIso_of_one_vertex

end CriticalEmbedding.Coefficients.PrimitiveRectangleHomology
