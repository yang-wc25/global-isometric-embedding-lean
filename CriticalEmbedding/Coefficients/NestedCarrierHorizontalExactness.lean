import CriticalEmbedding.Coefficients.NestedCarrierSubdivision
import CriticalEmbedding.Coefficients.NestedCarrierRefinements

/-!
# Horizontal exactness after vertical subdivision on the original rectangles

The finite index set for an input is its actual integral support. The
choice for a refined simplex depends only on the image in the ambient
space. Thus its opposite lift gets the same choice even when it occurs
in a different input flag. Horizontal cycles are tested in the signed
quotient, before selecting a raw representative.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution

open Set Function CategoryTheory SingularSubdivision SingularSubdivision.Realization
open SingularSubdivision.SmallChains NestedNormalFlags SignedSingular SupportedSingular
open scoped Classical Simplicial BigOperators

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {X : TopCat.{0}} («π» : X ⟶ TopCat.of E) (good : Set E)
  (τ : X ⟶ X) (same : ∀ x,«π» (τ x)=«π» x) {r k : ℕ}

local notation "Rect" => OriginalRectangle E Z good
local notation "Γ" => actualNodes (Z := Z) τ good «π» same

variable (bad : ∀ x,«π» x∉good) (charts : ∀ x,∃ R : OriginalRectangle E Z good,R.atPoint=«π» x)

include bad charts in
/-- Every generator that survives linear cancellation after subdivision
carries a lower rectangle allowed in its whole flag. -/
theorem supported_refinement (z : Raw τ Γ r k) :
    ∃ (pick : Simplex X k → Option Rect) (N : ℕ),(∀ σ,pick (post τ σ)=pick σ) ∧
      ∀ m≥N,∀ s∈(onSheets τ Γ (fun Y => refineChain Y m k) r z).support,Enabled τ Γ pick s := by
  let L := ↥z.support
  let d : L → ℕ := fun _ => k
  let σ : (i : L) → Simplex X (d i) := fun i => i.val.simplex
  let old : L → Rect := fun j => j.val.labels 0
  have fits (i : L) : trace «π» (σ i)⊆room good (old i) :=
    (trace_sub «π» (σ i)).mpr i.val.fits
  obtain ⟨lower,N,sub⟩ := common_lower_of_original_rectangles «π» good d σ old bad charts fits
  let pick : Simplex X k → Option Rect := fun γ => lower (trace «π» γ)
  refine ⟨pick,N,fun γ => congrArg lower (trace_flip «π» τ same γ),?_⟩
  intro m hm
  let T := Finsupp.supported ℤ ℤ (Set.ofPred fun s : Atom τ Γ r k => Enabled τ Γ pick s)
  have each (s : Atom τ Γ r k) (hs : s∈z.support) :
      onSheets τ Γ (fun Y => refineChain Y m k) r (gen τ Γ s)∈T := by
    let a := liftAtom τ Γ s
    let V := SheetAt τ Γ s.labels
    have ha : post (embed _) a=s.simplex := post_lift _ _ s.fits
    let readV := (attach τ Γ s.labels k).comp (read V a k)
    have entry (v : Vertices k) (hv : v∈boxed k (shrink k^m)) :
        readV (AffineChains.generator v)∈T := by
      let b := labelAtom τ Γ s.labels (reparam V a v)
      have eb : b.simplex=reparam X s.simplex v := (post_reparam (embed _) a v).trans (congrArg (fun γ => reparam X γ v) ha)
      obtain ⟨R,picked,inside,below,_⟩ := sub m hm ⟨s,hs⟩ v hv
      have ok : Enabled τ Γ pick b := by
        refine ⟨R,(congrArg pick eb).trans picked,below,?_⟩
        exact (trace_sub «π» b.simplex).mp ((congrArg (trace «π») eb).symm ▸ inside)
      change attach τ Γ s.labels k (read V a k (AffineChains.generator v))∈T
      rw [read_generator,attach_atom]
      exact Finsupp.single_mem_supported ℤ 1 ok
    have used := map_supported (boxed k (shrink k^m)) T readV entry _
      (iterated_standard_box k m)
    rw [← attach_lift τ Γ s,onSheets_attach]
    change attach τ Γ s.labels k (refineChain V m k (atom a))∈T
    rw [← read_standard V a,refineChain_read]
    exact used
  have support := map_supported (↑z.support : Set (Atom τ Γ r k)) T (onSheets τ Γ (fun Y => refineChain Y m k) r)
    each z (Finsupp.mem_supported_support ℤ z)
  intro s hs
  exact (Finsupp.mem_supported ℤ _).mp support hs

include bad charts in
theorem subdivided_horizontal_cycle (q : Signed τ Γ (r+1) k) (cycle : horizontalD τ Γ r k q=0) :
    ∃ N : ℕ,∀ m≥N,∃ h,horizontalD τ Γ (r+1) k h=subdivide τ Γ m (r+1) k q := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  obtain ⟨pick,N,sym,ready⟩ := supported_refinement «π» good τ same bad charts z
  refine ⟨N,?_⟩
  intro m hm
  have newCycle : horizontalD τ Γ r k (subdivide τ Γ m (r+1) k (project τ Γ (r+1) k z))=0 := by
    rw [subdivision_horizontal,cycle,map_zero]
  exact fill_horizontal_cycle τ Γ pick sym (onSheets τ Γ (fun Y => refineChain Y m k) (r+1) z) (ready m hm) newCycle

theorem subdivision_forget (m k : ℕ) (z : Signed τ Γ 0 k) :
    forget τ Γ k (subdivide τ Γ m 0 k z)=SignedSingular.refine τ m k (forget τ Γ k z) := by
  let f := (forgetRaw τ Γ k).comp (onSheets τ Γ (fun Y => refineChain Y m k) 0)
  let g := (refineChain X m k).comp (forgetRaw τ Γ k)
  have eq : f=g := by
    apply equal_on_labels
    intro v c
    simp only [f,g,LinearMap.comp_apply,onSheets_attach,attach_forget,push_refine]
  obtain ⟨c,rfl⟩ := SignedCoinvariant.project_surjective _ z
  exact congrArg (projection τ k) (DFunLike.congr_fun eq c)

include bad charts in
theorem subdivided_augmentation_kernel (q : Signed τ Γ 0 k) (cycle : forget τ Γ k q=0) :
    ∃ N : ℕ,∀ m≥N,∃ h,horizontalD τ Γ 0 k h=subdivide τ Γ m 0 k q := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  obtain ⟨pick,N,sym,ready⟩ := supported_refinement «π» good τ same bad charts z
  refine ⟨N,?_⟩
  intro m hm
  have newCycle : forget τ Γ k (subdivide τ Γ m 0 k (project τ Γ 0 k z))=0 := by
    rw [subdivision_forget,cycle,map_zero]
  exact fill_horizontal_vertex τ Γ pick sym (onSheets τ Γ (fun Y => refineChain Y m k) 0 z) (ready m hm) newCycle

include charts in
/-- An original signed chain outside the flagged complex can start in
arbitrarily many rectangles. Every sufficiently deep subdivision is
the augmentation of an actual zero-length flagged chain. -/
theorem subdivided_augmentation_surjective (q : ChainGroup τ k) :
    ∃ N : ℕ,∀ m≥N,∃ h,forget τ Γ k h=SignedSingular.refine τ m k q := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  let R : X → Rect := fun x => (charts x).choose
  have center (x : X) : (R x).atPoint = «π» x := (charts x).choose_spec
  let U (x : X) : Set X := «π» ⁻¹' interior (room (Z := Z) good (R x))
  have op (x : X) : IsOpen (U x) := isOpen_interior.preimage «π».hom.continuous
  have cover (x : X) : ∃ y,x∈U y := by
    refine ⟨x,?_⟩
    change «π» x ∈ interior (room (Z := Z) good (R x))
    rw [← center x]
    exact mem_interior_iff_mem_nhds.mpr
      (ResidualHomologyPatch.patch_nhds (R x).coordinates (R x).hs (R x).hr)
  obtain ⟨N,smallN⟩ := small_at_common_depth X U op cover z
  refine ⟨N,?_⟩
  intro m hm
  let w := refineChain X m k z
  let pick (γ : Simplex X k) : Option Rect :=
    if h : ∃ x,range (TopCat.toSSetObjEquiv X _ γ)⊆U x then some (R h.choose) else none
  have lifts (γ : Simplex X k) (hit : ∃ x,range (TopCat.toSSetObjEquiv X _ γ)⊆U x) :
      forgetRaw τ Γ k (startRaw τ Γ pick (atom γ))=atom γ := by
    have inside : Contains τ Γ (R hit.choose) γ := hit.choose_spec.trans (preimage_mono interior_subset)
    rw [startRaw_atom]
    simp only [startValue,pick,dif_pos hit,dif_pos inside,forgetRaw_gen] <;> rfl
  let diff := (forgetRaw τ Γ k).comp (startRaw τ Γ pick)-LinearMap.id
  have hz : w∈diff.ker :=
    map_supported (Set.ofPred fun γ : Simplex X k => ∃ x,range (TopCat.toSSetObjEquiv X _ γ)⊆U x)
      diff.ker LinearMap.id (fun γ hγ => sub_eq_zero.mpr (lifts γ hγ)) w (smallN m hm)
  exact ⟨project τ Γ 0 k (startRaw τ Γ pick w),congrArg (projection τ k) (sub_eq_zero.mp hz)⟩
#print axioms supported_refinement
#print axioms subdivided_horizontal_cycle
#print axioms subdivision_forget
#print axioms subdivided_augmentation_kernel
#print axioms subdivided_augmentation_surjective

end CriticalEmbedding.Coefficients.NestedCarrierResolution
