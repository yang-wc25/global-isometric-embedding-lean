import CriticalEmbedding.Coefficients.LocalSignedNormalProduct

/-!
# Signed product operators in original residual rectangles

The normal coordinate of a model chain is clamped to the specified disk.
The inverse of the residual chart then places the entire simplex product
in the parameter rectangle. On overlap the actual two operators, after
transporting the normal class by the transverse derivative, are compared
by a signed chain homotopy in the same original target rectangle.
-/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.OriginalNormalProductComparison

open Set Function Filter CategoryTheory CategoryTheory.Limits
open SingularChainComparison SingularSubdivision.Realization SignedSingular NormalChains
open IncidenceOrientation IntegralOrientationCover NormalDisk NormalProductPatches
open LocalRelativeHomology ResidualHomologyPatch ResidualPatchOrientation ResidualChartTransition
open FlagStarRows.ClosedIncidence SignedNormalChainComparison

open scoped Classical Topology

variable {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ}

def move {P Q : TopPair.{0}} (f : P ⟶ Q) (A : Operator τ c P) : Operator τ c Q where
  value k := ((relativeMap f).f (c+k)).hom.comp (A.value k)
  zero_cycle z := by
    have h := congrArg (fun g : (SingularChainComparison.relative P).X c ⟶ (SingularChainComparison.relative Q).X (c-1) => g (A.value 0 z))
      ((relativeMap f).comm c (c-1))
    change (SingularChainComparison.relative Q).d c (c-1) ((relativeMap f).f c (A.value 0 z))=_
    exact h.trans ((congrArg ((relativeMap f).f (c-1)) (A.zero_cycle z)).trans (map_zero _))
  boundary k z :=
    (relative_boundary f (c+k) (A.value (k+1) z)).trans
      (congrArg ((relativeMap f).f (c+k)) (A.boundary k z))

theorem move_vertex {P Q : TopPair.{0}} (f : P ⟶ Q) (A : Operator τ c P) (σ : Simplex X 0) :
    classOf Q c (atVertex (move f A) σ)=(integral c).map f (classOf P c (atVertex A σ)) :=
  classOf_send f c (atVertex A σ)

variable {V Y Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : V → Y} {K : V → Z} {a : V} {N N' : Set V}
  (H : ResidualCoordinates F a N) (J : ResidualCoordinates K a N') (U : Set V)
  (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  (other : ∀ p∈J.chart.source,p∈U ↔ (J.chart p).2≠0)
  {s r t u : ℝ}

local notation "TBase" => TopCat.of (Base (F := F) (a := a) s)
local notation "WBase" => TopCat.of (Base (F := K) (a := a) t)

def clampTube (B : TopCat.{0}) (r : ℝ) (hr : 0<r) :
    NormalTube Y B ⟶ tube B (X := TopCat.of (Disk Y r)) {v | (v:Y)≠0} :=
  family (X := TopCat.of Y) (D := B) (Y := TopCat.of (Disk Y r))
    B (deletedNormal Y) {v : Disk Y r | (v:Y)≠0} (ContinuousMap.id B)
    ⟨fun p => ⟨clamp r p.2,clamp_disk hr p.2⟩,((clamp_continuous hr).comp continuous_snd).subtype_mk _⟩
    (fun _ _ h => clamp_ne_zero hr h)

def intoRectangle (hr : 0<r) (box : Box H s r) : NormalTube Y TBase ⟶ originalPair H U s r :=
  clampTube TBase r hr ≫ (patchEquiv H U good s r box).inv

theorem read_after_clamp (hr : 0<r) (box : Box H s r) :
    intoRectangle H U good hr box ≫ read H U good s r=
      NormalProductPatches.projection TBase (deletedNormal Y) ≫ diskRetraction Y r hr ≫ diskInclusion Y r := by
  rw [← NormalPatchChainComparison.diskRead_original H U good box]
  unfold intoRectangle NormalPatchChainComparison.diskRead
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  apply MorphismProperty.Arrow.Hom.ext <;> rfl

variable (τ : X ⟶ X) (p : X ⟶ TBase) (χ : C(X,Sheet))
  (overBase : ∀ x,p (τ x)=p x) (opp : ∀ x,χ (τ x)=flip (χ x))
  (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c)
  (h : Group (normalPair Y) c)

def original (hr : 0<r) (box : Box H s r) : Operator τ c (originalPair H U s r) :=
  move (intoRectangle H U good hr box) (LocalSignedNormalProduct.product τ p χ overBase opp Y c pos dim h)

theorem read_vertex (hr : 0<r) (box : Box H s r) (σ : Simplex X 0) :
    (integral c).map (read H U good s r) (classOf _ c (atVertex
      (original H U good τ p χ overBase opp c pos dim h hr box) σ))=
        LocalSignedNormalProduct.weight χ σ • h := by
  let S := LocalSignedNormalProduct.product τ p χ overBase opp Y c pos dim h
  let z := classOf (NormalTube Y TBase) c (atVertex S σ)
  let read := NormalProductPatches.projection TBase (deletedNormal Y)
  have hom : (integral c).map (intoRectangle H U good hr box ≫ ResidualHomologyPatch.read H U good s r)=
      (integral c).map read := by
    rw [read_after_clamp H U good hr box,(integral c).map_comp,
      normal_homotopy_eq (normal_roundtrip r hr) IntObject c,(integral c).map_id,Category.comp_id]
  change (integral c).map _ (classOf _ c (atVertex (move _ S) σ))=_
  rw [move_vertex]
  change ((integral c).map (intoRectangle H U good hr box) ≫ (integral c).map (ResidualHomologyPatch.read H U good s r)) z=_
  rw [← (integral c).map_comp,hom]
  exact LocalSignedNormalProduct.product_vertex_read τ p χ overBase opp Y c pos dim h σ

/-- No base map on the cofinal source patch is prescribed by the proof.
In particular the result applies to every lifted simplex in that patch,
with its genuine coordinates in the two base charts. The output is one
chain homotopy before any base cycle is passed to homology. -/
theorem signed_overlap (ht : 0<t) (hu : 0<u) (box' : Box J t u)
    (shrink : Set V) (near : shrink∈𝓝 a) (dim' : Module.finrank ℝ Z=c)
    (square : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x) :
    ∃ s r : ℝ,∃ hs : 0<s,∃ hr : 0<r,∃ box : Box H s r,∃ sub : patch H s r⊆patch J t u,
      patch H s r⊆shrink ∧
      ∀ (p : X ⟶ TopCat.of (Base (F := F) (a := a) s)) (q : X ⟶ WBase)
        (overP : ∀ x,p (τ x)=p x) (overQ : ∀ x,q (τ x)=q x),
        let D := normalEquiv H J (same_actual H J U good other)
        let h' := (integral c).map (normalLinear D) h
        Nonempty (Comparison (move (overlapMap H J U sub)
          (original H U good τ p χ overP opp c pos dim h hr box))
          (original J U other τ q χ overQ opp c pos dim' h' hu box')) := by
  obtain ⟨s,r,hs,hr,box,sub,small,related⟩ :=
    NormalPatchChainComparison.cofinal_carrier H J U good other ht hu box' shrink near
  refine ⟨s,r,hs,hr,box,sub,small,?_⟩
  intro p q overP overQ D h'
  let left := original H U good τ p χ overP opp c pos dim h hr box
  let right := original J U other τ q χ overQ opp c pos dim' h' hu box'
  let j := overlapMap H J U sub
  let put := NormalPatchChainComparison.placeDisk J U other ht hu box'
  have place : put ≫ read J U other t u=diskRetraction Z u hu ≫ diskInclusion Z u := by
    unfold put NormalPatchChainComparison.placeDisk
    rw [Category.assoc,← NormalPatchChainComparison.diskRead_original J U other box']
    have one : testDisk J U other ht box' ≫ NormalPatchChainComparison.diskRead J U other box'=𝟙 _ := by
      unfold testDisk NormalPatchChainComparison.diskRead
      simp only [Category.assoc,Iso.inv_hom_id_assoc,insert_project]
    rw [← Category.assoc (testDisk J U other ht box'),one,Category.id_comp]
  have after : (integral c).map put ≫ (integral c).map (read J U other t u)=𝟙 _ := by
    rw [← (integral c).map_comp,place,normal_homotopy_eq (normal_roundtrip u hu) IntObject c,
      (integral c).map_id]
  let f := read H U good s r ≫ normalLinear D ≫ put
  have hom : (integral c).map f=(integral c).map j := by
    apply (cancel_epi (relativeHomologyIso (originalPair H U s r) c).hom).mp
    rw [← relativeHomology_natural f c,← relativeHomology_natural j c]
    exact congrArg (fun m => m ≫ (relativeHomologyIso (originalPair J U t u) c).hom)
      (related.some.homologyMap_eq c)
  have reads : (integral c).map j ≫ (integral c).map (read J U other t u)=
      (integral c).map (read H U good s r) ≫ (integral c).map (normalLinear D) := by
    rw [← hom]
    simp only [f,(integral c).map_comp,Category.assoc,after,Category.comp_id]
  refine ⟨on_rectangle J U other c pos dim' t u ht hu box' square free (move j left) right ?_⟩
  intro σ
  rw [fullIso_hom J U other t u ht hu box' c,move_vertex]
  change ((integral c).map j ≫ (integral c).map (read J U other t u)) (classOf _ c (atVertex left σ))=_
  rw [reads]
  change (integral c).map (normalLinear D) ((integral c).map (read H U good s r) (classOf _ c (atVertex left σ)))=_
  rw [read_vertex H U good τ p χ overP opp c pos dim h hr box,map_smul]
  exact (read_vertex J U other τ q χ overQ opp c pos dim' h' hu box' σ).symm

#print axioms read_vertex
#print axioms signed_overlap

end CriticalEmbedding.Coefficients.OriginalNormalProductComparison
