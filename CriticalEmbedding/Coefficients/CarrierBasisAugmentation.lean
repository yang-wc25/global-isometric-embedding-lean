import CriticalEmbedding.Coefficients.OriginalCarrierAugmentation

/-!
# Signed carrier resolutions in overlapping ambient coordinate charts

A rectangle has an actual subset of the ambient space. Only this
subset enters the order, and only its inverse image enters the source
resolution. The Euclidean tangent and normal models may therefore
change at every rectangle.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.NestedCarrierResolution.AmbientBasis

open Set Function Filter CategoryTheory CategoryTheory.Limits HomologicalComplex
open NestedNormalFlags SignedSingular SupportedSingular SignedSubspaceChains
open SingularSubdivision SingularSubdivision.Realization SingularSubdivision.SmallChains
open scoped Classical Simplicial Topology

variable {X B : TopCat.{0}} (τ : X ⟶ X) («π» : X ⟶ B) (same : ∀ x,«π» (τ x)=«π» x)
  {I : Type} [Preorder I] (room : I → Set B) (mono : Monotone room)

def nodes : I →o Carrier τ B where
  toFun i := ⟨(«π» ⁻¹' room i,room i),SignedExcision.invariant_preimage τ «π» same (room i)⟩
  monotone' _ _ ij := ⟨preimage_mono (mono ij),mono ij⟩

variable {M : TopCat.{0}} (Γ : I →o Carrier τ M) (foot : ∀ i,(Γ i).val.1=«π» ⁻¹' room i)

variable {k r : ℕ}

def footprint (γ : Simplex X k) : Set B := range (fun u => «π» (TopCat.toSSetObjEquiv X _ γ u))

theorem footprint_compact (γ : Simplex X k) : IsCompact (footprint «π» γ) :=
  isCompact_range («π».hom.continuous.comp (TopCat.toSSetObjEquiv X _ γ).continuous)

include same in
theorem footprint_flip (γ : Simplex X k) : footprint «π» (post τ γ)=footprint «π» γ := by
  unfold footprint
  apply congrArg range
  funext u
  rw [post_map]
  exact same _

theorem footprint_sub (γ : Simplex X k) (U : Set B) :
    footprint «π» γ⊆U ↔ range (TopCat.toSSetObjEquiv X _ γ)⊆«π» ⁻¹' U := by
  constructor
  · rintro h _ ⟨u,rfl⟩
    exact h ⟨u,rfl⟩
  · rintro h _ ⟨u,rfl⟩
    exact h ⟨u,rfl⟩

variable (order : ∀ i j,room i⊆room j → i≤j)
  (inner : ∀ i x,«π» x∈room i → «π» x∈interior (room i))
  (basis : ∀ x (U : Set B),U∈𝓝 («π» x) → ∃ i,«π» x∈interior (room i) ∧ room i⊆U)

def FiniteLower : Prop :=
  ∀ (J : Finset I) (x : X) (U : Set B),U∈𝓝 («π» x) → (∀ j∈J,«π» x∈room j) →
    ∃ i,«π» x∈interior (room i) ∧ room i⊆U ∧ ∀ j∈J,i≤j

include order inner basis in
theorem finiteLower_of_inclusions : FiniteLower «π» room := by
  intro J x U nh hit
  let V (j : ↥J) := interior (room j.val)
  have inside : (⋂ j,V j)∈𝓝 («π» x) :=
    (isOpen_iInter_of_finite (fun j : ↥J => (isOpen_interior : IsOpen (V j)))).mem_nhds
      (mem_iInter.mpr fun j => inner j.val x (hit j.val j.property))
  obtain ⟨i,hi,sm⟩ := basis x (U∩⋂ j,V j) (inter_mem nh inside)
  refine ⟨i,hi,sm.trans inter_subset_left,?_⟩
  intro j hj
  exact order _ _ ((sm.trans inter_subset_right).trans ((iInter_subset V ⟨j,hj⟩).trans interior_subset))

variable (lower : FiniteLower «π» room)

include lower in
theorem finite_room_cut {L : Type} [Fintype L] (F : L → Set B) (closed : ∀ i,IsClosed (F i))
    (old : L → I) (sub : ∀ i,F i⊆room (old i)) (x : X) :
    ∃ i,«π» x∈interior (room i) ∧ ∀ j,(room i∩F j).Nonempty → i≤old j := by
  let J := (Finset.univ.filter fun j : L => «π» x∈F j).image old
  let U (j : L) : Set B := if «π» x∈F j then univ else (F j)ᶜ
  have op (j : L) : IsOpen (U j) := by
    by_cases h : «π» x∈F j
    · simpa only [U,if_pos h] using (isOpen_univ : IsOpen (univ : Set B))
    · simpa only [U,if_neg h] using (closed j).isOpen_compl
  have center (j : L) : «π» x∈U j := by by_cases h : «π» x∈F j <;> simp [U,h]
  have hits (j : I) (hj : j∈J) : «π» x∈room j := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    exact sub l (Finset.mem_filter.mp hl).2
  obtain ⟨i,hi,inside,below⟩ := lower J x (⋂ j,U j)
    ((isOpen_iInter_of_finite op).mem_nhds (mem_iInter.mpr center)) hits
  refine ⟨i,hi,?_⟩
  rintro j ⟨p,hp,hf⟩
  by_cases h : «π» x∈F j
  · exact below _ (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
  · have cut := mem_iInter.mp (inside hp) j
    exact False.elim ((show p∉F j by simpa only [U,if_neg h,mem_compl_iff] using cut) hf)

include lower same foot in
theorem ready_at_common_depth [T2Space B] (z : Raw τ Γ r k) :
    ∃ (pick : Simplex X k → Option I) (N : ℕ),(∀ γ,pick (post τ γ)=pick γ) ∧
      ∀ m≥N,∀ s∈(onSheets τ Γ (fun Y => refineChain Y m k) r z).support,Enabled τ Γ pick s := by
  let L := ↥z.support
  let F (j : L) := footprint «π» j.val.simplex
  let old (j : L) := j.val.labels 0
  have closed (j : L) : IsClosed (F j) := (footprint_compact «π» j.val.simplex).isClosed
  have sub (j : L) : F j⊆room (old j) := by
    apply (footprint_sub «π» _ _).mpr
    rw [← foot (old j)]
    exact j.val.fits
  choose low hit below using finite_room_cut «π» room lower F closed old sub
  let U (x : X) := «π» ⁻¹' interior (room (low x))
  have op (x : X) : IsOpen (U x) := isOpen_interior.preimage «π».hom.continuous
  have cover (x : X) : ∃ j,x∈U j := ⟨x,hit x⟩
  choose depth mesh using fun j : L => eventually_small_boxes X U op cover j.val.simplex
  let pickSet (S : Set B) : Option I :=
    if h : ∃ x,S⊆interior (room (low x)) then some (low h.choose) else none
  let pick (γ : Simplex X k) := pickSet (footprint «π» γ)
  refine ⟨pick,Finset.univ.sup depth,fun γ => congrArg pickSet (footprint_flip τ «π» same γ),?_⟩
  intro m hm
  let T := Finsupp.supported ℤ ℤ (Set.ofPred fun s : Atom τ Γ r k => Enabled τ Γ pick s)
  have each (s : Atom τ Γ r k) (hs : s∈z.support) :
      onSheets τ Γ (fun Y => refineChain Y m k) r (gen τ Γ s)∈T := by
    let j : L := ⟨s,hs⟩
    let a := liftAtom τ Γ s
    let V := SheetAt τ Γ s.labels
    have ha : post (embed _) a=s.simplex := post_lift _ _ s.fits
    let readV := (attach τ Γ s.labels k).comp (read V a k)
    have entry (v : Vertices k) (hv : v∈boxed k (shrink k^m)) : readV (AffineChains.generator v)∈T := by
      let γ := reparam X s.simplex v
      let t := labelAtom τ Γ s.labels (reparam V a v)
      have ht : t.simplex=γ := (post_reparam (embed _) a v).trans (congrArg (fun β => reparam X β v) ha)
      obtain ⟨x,hx⟩ := mesh j m ((Finset.le_sup (f := depth) (Finset.mem_univ j)).trans hm) v hv
      have yes : ∃ y,footprint «π» γ⊆interior (room (low y)) := ⟨x,(footprint_sub «π» γ _).mpr hx⟩
      have inside : footprint «π» γ⊆room (low yes.choose) := yes.choose_spec.trans interior_subset
      have subF : footprint «π» γ⊆F j := by
        rintro _ ⟨u,rfl⟩
        exact ⟨affineMap v u,by dsimp [γ]; rw [reparam_map] <;> rfl⟩
      have hits : (room (low yes.choose)∩F j).Nonempty := by
        have hp : «π» (TopCat.toSSetObjEquiv X _ γ (.single 0))∈footprint «π» γ := ⟨.single 0,rfl⟩
        exact ⟨_,inside hp,subF hp⟩
      have go : Enabled τ Γ pick t := by
        refine ⟨low yes.choose,?_,below _ j hits,?_⟩
        · change pickSet (footprint «π» t.simplex)=_
          rw [ht]
          exact dif_pos yes
        · change range (TopCat.toSSetObjEquiv X _ t.simplex)⊆(Γ _).val.1
          rw [foot]
          apply (footprint_sub «π» t.simplex (room (low yes.choose))).mp
          rw [ht]
          exact inside
      change attach τ Γ s.labels k (read V a k (AffineChains.generator v))∈T
      rw [read_generator,attach_atom]
      exact Finsupp.single_mem_supported ℤ 1 go
    have used := map_supported (boxed k (shrink k^m)) T readV entry _ (iterated_standard_box k m)
    rw [← attach_lift τ Γ s,onSheets_attach]
    change attach τ Γ s.labels k (refineChain V m k (atom a))∈T
    rw [← read_standard V a,refineChain_read]
    exact used
  have support := map_supported (↑z.support : Set (Atom τ Γ r k)) T (onSheets τ Γ (fun Y => refineChain Y m k) r)
    each z (Finsupp.mem_supported_support ℤ z)
  intro s hs
  exact (Finsupp.mem_supported ℤ _).mp support hs

include lower foot in
theorem cover_after_subdivision (q : ChainGroup τ k) :
    ∃ N : ℕ,∀ m≥N,∃ h,forget τ Γ k h=SignedSingular.refine τ m k q := by
  obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
  choose R center _sub _below using fun x => lower ∅ x univ univ_mem (by simp)
  let U (x : X) := «π» ⁻¹' interior (room (R x))
  have op (x : X) : IsOpen (U x) := isOpen_interior.preimage «π».hom.continuous
  have cover (x : X) : ∃ y,x∈U y := ⟨x,center x⟩
  obtain ⟨N,sm⟩ := small_at_common_depth X U op cover z
  refine ⟨N,?_⟩
  intro m hm
  let w := refineChain X m k z
  let pick (γ : Simplex X k) : Option I := if h : ∃ x,range (TopCat.toSSetObjEquiv X _ γ)⊆U x then some (R h.choose) else none
  let diff := (forgetRaw τ Γ k).comp (startRaw τ Γ pick)-LinearMap.id
  have hz : w∈diff.ker := by
    refine map_supported (Set.ofPred fun γ : Simplex X k => ∃ x,range (TopCat.toSSetObjEquiv X _ γ)⊆U x)
      diff.ker LinearMap.id ?_ w (sm m hm)
    intro γ hit
    change ∃ x, range (TopCat.toSSetObjEquiv X _ γ) ⊆ U x at hit
    have inside : Contains τ Γ (R hit.choose) γ := by
      change range (TopCat.toSSetObjEquiv X _ γ)⊆(Γ _).val.1
      rw [foot]
      exact hit.choose_spec.trans (preimage_mono interior_subset)
    apply sub_eq_zero.mpr
    change forgetRaw τ Γ k (startRaw τ Γ pick (atom γ))=atom γ
    rw [startRaw_atom]
    simp only [startValue,pick,dif_pos hit,dif_pos inside,forgetRaw_gen] <;> rfl
  exact ⟨project τ Γ 0 k (startRaw τ Γ pick w),congrArg (projection τ k) (sub_eq_zero.mp hz)⟩

include lower foot same in
theorem ambient_augmentation_of_lower [T2Space B] (n : ℕ) : IsIso (homologyMap (augmentation τ Γ) n) := by
  apply Augmented.augmentation_isIso_of_acyclic
  apply Augmented.cycles_bound_of_rows
  intro s k q cycle
  cases s with
  | zero => exact cover_after_subdivision τ «π» room Γ foot lower q
  | succ s =>
    obtain ⟨z,rfl⟩ := SignedCoinvariant.project_surjective _ q
    obtain ⟨pick,N,sym,ready⟩ := ready_at_common_depth τ «π» same room Γ foot lower z
    refine ⟨N,?_⟩
    intro m hm
    have refined : Augmented.RowCycle τ Γ (s+1) k (Augmented.refine τ Γ m (s+1) k (project τ Γ s k z)) := by
      change Augmented.h τ Γ s k (Augmented.refine τ Γ m (s+1) k _)=0
      rw [Augmented.h_refine,cycle,map_zero]
    cases s with
    | zero =>
      obtain ⟨y,hy⟩ := fill_horizontal_vertex τ Γ pick sym _ (ready m hm) refined
      exact ⟨-y,by change -(horizontalD τ Γ 0 k (-y))=_; rw [map_neg,neg_neg]; exact hy⟩
    | succ s =>
      obtain ⟨y,hy⟩ := fill_horizontal_cycle τ Γ pick sym _ (ready m hm) (neg_eq_zero.mp refined)
      exact ⟨-y,by change -(horizontalD τ Γ (s+1) k (-y))=_; rw [map_neg,neg_neg]; exact hy⟩

include order inner basis foot same in
theorem ambient_augmentation_isIso [T2Space B] (n : ℕ) : IsIso (homologyMap (augmentation τ Γ) n) :=
  ambient_augmentation_of_lower τ «π» same room Γ foot (finiteLower_of_inclusions «π» room order inner basis) n
#print axioms footprint_compact
#print axioms footprint_flip
#print axioms footprint_sub
#print axioms finiteLower_of_inclusions
#print axioms finite_room_cut
#print axioms ready_at_common_depth
#print axioms cover_after_subdivision
#print axioms ambient_augmentation_of_lower
#print axioms ambient_augmentation_isIso

end CriticalEmbedding.Coefficients.NestedCarrierResolution.AmbientBasis
