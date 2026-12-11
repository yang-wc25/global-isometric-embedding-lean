import CriticalEmbedding.Coefficients.NestedNormalFlagFiltration
import CriticalEmbedding.Coefficients.RealizedSlicePatches

/-! Normal products read a pointwise integral costalk class on each
actual rectangle. Compatibility on every nested edge follows from
the defining transition identity of the costalk itself. Local
constancy of readings extends from a cofinal family to every fixed
room on its full domain, component by component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.CostalkFlagProducts

open CategoryTheory CategoryTheory.Limits Function Filter Set
open SignedNormalChainComparison NestedNormalFlags NormalHomologyCostalk SignedSubspaceChains
  OriginalNormalProductComparison NormalThomCoverCone NormalChains
  SingularSubdivision.Realization SignedSingular LocalRelativeHomology CostalkMapGerms
open scoped Classical Topology Simplicial

variable {X P : TopCat.{0}} (τ : X ⟶ X) («G» : Set P) («π» : X ⟶ P) (c : ℕ)
  (ν : (x : X) → costalk «G» («π» x) c)

def value (x : X) (W : Set P) («near» : W∈𝓝 («π» x)) : localGroup «G» W c :=
  (ν x).val ⟨W,«near»⟩

theorem include_value (x : X) {U V : Set P} (u : U∈𝓝 («π» x)) (v : V∈𝓝 («π» x)) (sub : U⊆V) :
    inclusionMap «G» sub c (value «G» «π» c ν x U u)=value «G» «π» c ν x V v :=
  (ν x).property ⟨U,u⟩ ⟨V,v⟩ sub

/-- A local read on a smaller true neighborhood suffices to control
the entire value in a larger fixed neighborhood containing it. -/
def StableRead : Prop :=
  ∀ (x : X) (W : Set P),W∈𝓝 («π» x) → ∃ (R : Set P) (atX : R∈𝓝 («π» x)),R⊆W ∧
    ∀ᶠ y in 𝓝 x,∃ «near» : R∈𝓝 («π» y),value «G» «π» c ν y R «near»=value «G» «π» c ν x R atX

theorem locally_in_room (stable : StableRead «G» «π» c ν) {Y : Type} [TopologicalSpace Y]
    («ι» : C(Y,X)) (W : Set P) («near» : ∀ y,W∈𝓝 («π» («ι» y))) (y : Y) :
    ∀ᶠ z in 𝓝 y,value «G» «π» c ν («ι» z) W («near» z)=value «G» «π» c ν («ι» y) W («near» y) := by
  obtain ⟨R,atY,small,law⟩ := stable («ι» y) W («near» y)
  filter_upwards [«ι».continuous.continuousAt law] with z hz
  obtain ⟨atZ,eq⟩ := hz
  exact (include_value «G» «π» c ν («ι» z) atZ («near» z) small).symm.trans
    ((congrArg (inclusionMap «G» small c) eq).trans (include_value «G» «π» c ν («ι» y) atY («near» y) small))

/-- If a cofinal set of real boxes has individually locally constant
primitive evaluations, then every containing box has that property.
The selected patch in the cover must itself contain a neighborhood. -/
theorem stable_from_boxes {I : Type*} (box : I → Set P) (sheet : I → Set X)
    («near» : ∀ i (y : sheet i),box i∈𝓝 («π» y.val))
    (basis : ∀ x W,W∈𝓝 («π» x) → ∃ i,x∈interior (sheet i) ∧ box i⊆W)
    (known : ∀ i (y : sheet i),∀ᶠ z in 𝓝 y,
      value «G» «π» c ν z.val (box i) («near» i z)=value «G» «π» c ν y.val (box i) («near» i y)) :
    StableRead «G» «π» c ν := by
  intro x W hW
  obtain ⟨i,center,sub⟩ := basis x W hW
  let y : sheet i := ⟨x,interior_subset center⟩
  refine ⟨box i,«near» i y,sub,?_⟩
  obtain ⟨A,hA,within⟩ := (mem_nhds_induced (Subtype.val : sheet i → X) y _).mp (known i y)
  filter_upwards [mem_interior_iff_mem_nhds.mp center,hA] with z hz ha
  let z' : sheet i := ⟨z,hz⟩
  exact ⟨«near» i z',within (show z'∈(Subtype.val : sheet i → X) ⁻¹' A from ha)⟩

section Transfer

variable {Y M : TopCat.{0}} (H : Set M) (ρ : Y ⟶ M) (w : (y : Y) → costalk H (ρ y) c)
  (l : X ⟶ Y) (F : P ⟶ M) (same : ∀ x,F («π» x)=ρ (l x)) (good : MapsTo F «G» H)

def physicalGerm (x : X) : CostalkMapGerms.Germ «G» H («π» x) (ρ (l x)) :=
  ⟨F,univ,univ_mem,F.hom.continuous.continuousOn,same x,fun x _ hx => good hx⟩

variable (pushes : ∀ x,(physicalGerm «G» «π» H ρ l F same good x).push c (ν x)=w (l x))
  (U : Set P) (V : Set M) (lands : MapsTo F U V)

local notation "arrow" => NormalSlicePatches.onPatch F.hom good lands

include same pushes in
theorem image_value (x : X) (nU : U∈𝓝 («π» x)) (nV : V∈𝓝 (ρ (l x))) :
    (integral c).map arrow (value «G» «π» c ν x U nU)=value H ρ c w (l x) V nV := by
  let g : CostalkMapGerms.Germ «G» H («π» x) (ρ (l x)) := physicalGerm «G» «π» H ρ l F same good x
  let source : Neighborhood («π» x) := ⟨U,nU⟩
  let target : Neighborhood (ρ (l x)) := ⟨V,nV⟩
  have read : (integral c).map arrow ((ν x).val source)=(g.push c (ν x)).val target :=
    (g.inTarget_on c (ν x) target source (subset_univ U) lands).symm
  exact read.trans (congrArg (fun z : costalk H (ρ (l x)) c => z.val target) (pushes x))

include same pushes in
/- On a full source chart the continuity of the actual target
costalk read implies continuity of the source read, provided the actual
map of these fixed pairs is injective on the relevant group. -/
theorem source_locally (stable : StableRead H ρ c w)
    (inject : Injective ((integral c).map arrow))
    {Z : Type} [TopologicalSpace Z] (u : C(Z,X)) (nu : ∀ z,U∈𝓝 («π» (u z)))
    (nv : ∀ z,V∈𝓝 (ρ (l (u z)))) (z : Z) :
    ∀ᶠ y in 𝓝 z,value «G» «π» c ν (u y) U (nu y)=value «G» «π» c ν (u z) U (nu z) := by
  have eq : ∀ᶠ y in 𝓝 z,value H ρ c w (l (u y)) V (nv y)=value H ρ c w (l (u z)) V (nv z) :=
    locally_in_room H ρ c w stable (l.hom.comp u) V nv z
  filter_upwards [eq] with y hy
  apply inject
  exact (image_value «G» «π» c ν H ρ w l F same good pushes U V lands (u y) (nu y) (nv y)).trans
    (hy.trans (image_value «G» «π» c ν H ρ w l F same good pushes U V lands (u z) (nu z) (nv z)).symm)

end Transfer

section Edges

variable {I : Type*} [Preorder I] (N : I →o Carrier τ P)
  («near» : ∀ i (x : (N i).val.1),(N i).val.2∈𝓝 («π» x.val))
  (op : ∀ i : I,Operator (deck τ (N i).val.1 (N i).property) c (region τ «G» (N i)))

def vertexPoint {Y : TopCat.{0}} (σ : Simplex Y 0) : Y :=
  TopCat.toSSetObjEquiv Y _ σ (.single (0 : Fin 1))

def Calibrated : Prop := ∀ i (σ : Simplex (TopCat.of (N i).val.1) 0),
  classOf (region τ «G» (N i)) c (atVertex (op i) σ)=
    value «G» «π» c ν (vertexPoint σ).val (N i).val.2 («near» i (vertexPoint σ))

theorem edge_reads (actual : Calibrated τ «G» «π» c ν N «near» op) {i j : I} (ij : i≤j)
    (σ : Simplex (TopCat.of (N i).val.1) 0) :
    classOf (region τ «G» (N j)) c (atVertex (upperEdge τ «G» N op ij) σ)=
      classOf (region τ «G» (N j)) c (atVertex (lowerEdge τ «G» N op ij) σ) := by
  let incl := SupportedSingular.nested (N.monotone ij).1
  let x := vertexPoint σ
  have same : (vertexPoint (post incl σ)).val=x.val := by rfl
  change classOf _ _ (atVertex (pull incl _ (op j)) σ)=classOf _ _ (atVertex (move _ (op i)) σ)
  rw [pull_vertex,move_vertex,actual j,actual i]
  change value «G» «π» c ν (vertexPoint (post incl σ)).val _ _=inclusionMap «G» (N.monotone ij).2 c (value «G» «π» c ν x.val _ _)
  simpa only [same] using (include_value «G» «π» c ν x.val («near» i x)
    (show (N j).val.2∈𝓝 («π» x.val) from mem_of_superset («near» i x) (N.monotone ij).2) (N.monotone ij).2).symm

def edge (actual : Calibrated τ «G» «π» c ν N «near» op)
    (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x) (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (Group (region τ «G» (N i)) k))
    (i j : I) (ij : i≤j) : Comparison (upperEdge τ «G» N op ij) (lowerEdge τ «G» N op ij) := by
  apply of_classes (upperEdge τ «G» N op ij) (lowerEdge τ «G» N op ij)
    (TopCat.ext fun x => Subtype.ext (sq x.val))
    (fun x h => fr x.val (congrArg Subtype.val h))
    (edge_reads τ «G» «π» c ν N «near» op actual ij)
  exact fun k => off j _ (by omega)

end Edges
#print axioms locally_in_room
#print axioms source_locally
#print axioms edge
end CriticalEmbedding.Coefficients.CostalkFlagProducts

