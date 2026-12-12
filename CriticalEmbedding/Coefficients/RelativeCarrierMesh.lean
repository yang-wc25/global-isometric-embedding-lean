import CriticalEmbedding.Coefficients.RelativeCarrierSubdivision
import CriticalEmbedding.Coefficients.CarrierBasisAugmentation

/-! Relative carrier selection on the actual loss locus. A simplex
contained in the open good set is zero in the relative complex. At
every other point a tangential rectangle is chosen below the old labels
whose compact traces contain the point. The resulting subdivision
depth works for all surviving flags in the finite input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory Set Filter Function
open SingularSubdivision SingularSubdivision.Realization SingularSubdivision.SmallChains
open NestedNormalFlags SignedSingular SupportedSingular
open TwoOpenExcision (inside)
open scoped Classical Topology Simplicial

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
local notation "badM" => TopCat.of (Gᶜ : Set M)
private def badInclusion : badM ⟶ M :=
  TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(badM,M))
local notation "Γ" => nodes room
local notation "gen₀" => NestedCarrierResolution.gen (𝟙 M) Γ
local notation "labels" => NestedCarrierResolution.labelAtom (𝟙 M) Γ
local notation "α" => NestedCarrierResolution.attach (𝟙 M) Γ
local notation "ready" => NestedCarrierResolution.Enabled (𝟙 M) Γ

abbrev BadLower := NestedCarrierResolution.AmbientBasis.FiniteLower (badInclusion G) room

variable (oG : IsOpen G) (lower : BadLower G room)

private def opensFor (R : badM → I) (j : Option badM) : Set M :=
  j.elim G (fun x => interior (room (R x)))

include oG in
private theorem opensFor_open (R : badM → I) (j : Option badM) : IsOpen (opensFor G room R j) := by
  cases j with
  | none => exact oG
  | some _ => exact isOpen_interior

private theorem opensFor_cover (R : badM → I) (hit : ∀ b : badM,b.val∈interior (room (R b))) (x : M) :
    ∃ i,x∈opensFor G room R i := by
  by_cases hx : x∈G
  · exact ⟨none,hx⟩
  · exact ⟨some ⟨x,hx⟩,hit ⟨x,hx⟩⟩

private def choiceFor (R : badM → I) {k : ℕ} (σ : Simplex M k) : Option I :=
  if h : ∃ b : badM,range (TopCat.toSSetObjEquiv M _ σ)⊆interior (room (R b)) then some (R h.choose) else none

include oG lower in
theorem refined_ready [T2Space M] {r k : ℕ} (z : Raw room r k) :
    ∃ (pick : Simplex M k → Option I) (m₀ : ℕ),∀ m≥m₀,∀ s∈
      (NestedCarrierResolution.onSheets (𝟙 M) Γ (fun Y => refineChain Y m k) r z).support,
      Good G room s ∨ ready pick s := by
  let L := ↥z.support
  let F (j : L) := range (TopCat.toSSetObjEquiv M _ j.val.simplex)
  let old (j : L) := j.val.labels 0
  have closed (j : L) : IsClosed (F j) := (isCompact_range (TopCat.toSSetObjEquiv M _ j.val.simplex).continuous).isClosed
  have sub (j : L) : F j⊆room (old j) := j.val.fits
  choose R hit below using NestedCarrierResolution.AmbientBasis.finite_room_cut (badInclusion G) room lower F closed old sub
  let U := opensFor G room R
  have op := opensFor_open G room oG R
  have all := opensFor_cover G room R hit
  choose depth mesh using fun j : L => eventually_small_boxes M U op all j.val.simplex
  let pick : Simplex M k → Option I := choiceFor G room R
  refine ⟨pick,Finset.univ.sup depth,?_⟩
  intro m hm
  let T := Finsupp.supported ℤ ℤ (setOf (fun s : Atom room r k => Good G room s ∨ ready pick s))
  let transform := NestedCarrierResolution.onSheets (𝟙 M) Γ (fun Y => refineChain Y m k) r
  have each (s : Atom room r k) (hs : s∈z.support) : transform (gen₀ s)∈T := by
    let j : L := ⟨s,hs⟩
    let b := NestedCarrierResolution.liftAtom (𝟙 M) Γ s
    let V := NestedCarrierResolution.SheetAt (𝟙 M) Γ s.labels
    let readV := (α s.labels k).comp (read V b k)
    have ha : post (embed _) b=s.simplex := post_lift _ _ s.fits
    have entry (v : Vertices k) (hv : v∈boxed k (shrink k^m)) : readV (AffineChains.generator v)∈T := by
      let γ := reparam M s.simplex v
      let atomV := labels s.labels (reparam V b v)
      have eq : atomV.simplex=γ := (post_reparam (embed _) b v).trans (congrArg (fun β => reparam M β v) ha)
      obtain ⟨i,hi⟩ := mesh j m ((Finset.le_sup (f := depth) (Finset.mem_univ j)).trans hm) v hv
      have test : Good G room atomV ∨ ready pick atomV := by
        cases i with
        | none =>
          left
          change range (TopCat.toSSetObjEquiv M _ atomV.simplex)⊆G
          rw [eq]
          exact hi
        | some b₀ =>
          right
          have yes : ∃ b : badM,range (TopCat.toSSetObjEquiv M _ γ)⊆interior (room (R b)) := ⟨b₀,hi⟩
          have within := yes.choose_spec.trans interior_subset
          have trace : range (TopCat.toSSetObjEquiv M _ γ)⊆F j := by
            rintro _ ⟨u,rfl⟩
            exact ⟨affineMap v u,by dsimp [γ]; rw [reparam_map] <;> rfl⟩
          have p : TopCat.toSSetObjEquiv M _ γ (.single 0) ∈ range (TopCat.toSSetObjEquiv M _ γ) :=
            ⟨.single 0,rfl⟩
          refine ⟨R yes.choose,?_,below _ j ⟨_,within p,trace p⟩,?_⟩
          · change choiceFor G room R atomV.simplex=_
            rw [eq,choiceFor,dif_pos yes]
          · change range (TopCat.toSSetObjEquiv M _ atomV.simplex)⊆_
            rw [eq]
            exact within
      change α s.labels k (read V b k (AffineChains.generator v))∈T
      rw [read_generator,NestedCarrierResolution.attach_atom]
      exact Finsupp.single_mem_supported ℤ 1 test
    have support := map_supported (boxed k (shrink k^m)) T readV entry _ (iterated_standard_box k m)
    rw [←NestedCarrierResolution.attach_lift (𝟙 M) Γ s]
    change NestedCarrierResolution.onSheets (𝟙 M) Γ (fun Y => refineChain Y m k) r (α s.labels k (atom b))∈T
    rw [NestedCarrierResolution.onSheets_attach]
    change α s.labels k (refineChain V m k (atom b))∈T
    rw [←read_standard V b,refineChain_read]
    exact support
  have supported := map_supported (↑z.support : Set (Atom room r k)) T transform each z
    (Finsupp.mem_supported_support ℤ z)
  intro a ha
  exact (Finsupp.mem_supported ℤ _).mp supported ha

include oG lower in
/-- A full relative chain needs only a bad-point rectangle or the
original open good set at each sufficiently small simplex. -/
theorem unlabelled_after_refining {k : ℕ} (z : RelativeSmallChains.FullGroup G k) :
    ∃ m₀,∀ m≥m₀,∃ q,forget G room k q=subdivideFull G m k z := by
  obtain ⟨c,rfl⟩ := (inside M G k).mkQ_surjective z
  choose R hit _small _le using fun b : badM => lower ∅ b univ univ_mem (by simp)
  let U := opensFor G room R
  obtain ⟨m₀,mesh⟩ := small_at_common_depth M U (opensFor_open G room oG R) (opensFor_cover G room R hit) c
  refine ⟨m₀,?_⟩
  intro m hm
  let w := refineChain M m k c
  let pick : Simplex M k → Option I := choiceFor G room R
  let f := (NestedCarrierResolution.forgetRaw (𝟙 M) Γ k).comp (NestedCarrierResolution.startRaw (𝟙 M) Γ pick)-LinearMap.id
  have condition (σ : Simplex M k) (h : ∃ j,range (TopCat.toSSetObjEquiv M _ σ)⊆U j) : f (atom σ)∈inside M G k := by
    by_cases yes : ∃ b : badM,range (TopCat.toSSetObjEquiv M _ σ)⊆interior (room (R b))
    · have ok : NestedCarrierResolution.Contains (𝟙 M) Γ (R yes.choose) σ := yes.choose_spec.trans interior_subset
      have eq : NestedCarrierResolution.startValue (𝟙 M) Γ pick σ=
          gen₀ (NestedCarrierResolution.vertexAtom (𝟙 M) Γ _ σ ok) := by
        simp only [NestedCarrierResolution.startValue,pick,choiceFor,dif_pos yes,dif_pos ok]
      simp only [f,LinearMap.sub_apply,LinearMap.comp_apply,NestedCarrierResolution.startRaw_atom,eq,
        NestedCarrierResolution.forgetRaw_gen,LinearMap.id_apply]
      change atom σ-atom σ∈inside M G k
      rw [sub_self]
      exact (inside M G k).zero_mem
    · obtain ⟨j,hj⟩ := h
      have within : range (TopCat.toSSetObjEquiv M _ σ)⊆G := by
        cases j with
        | none => exact hj
        | some b => exact (yes ⟨b,hj⟩).elim
      have eq : NestedCarrierResolution.startValue (𝟙 M) Γ pick σ=0 := by
        simp only [NestedCarrierResolution.startValue,pick,choiceFor,dif_neg yes]
      simp only [f,LinearMap.sub_apply,LinearMap.comp_apply,NestedCarrierResolution.startRaw_atom,eq,map_zero,
        LinearMap.id_apply,zero_sub]
      exact (inside M G k).neg_mem (Finsupp.single_mem_supported ℤ 1 within)
  have hw := map_supported (setOf fun σ : Simplex M k =>
    ∃ j, range (TopCat.toSSetObjEquiv M _ σ) ⊆ U j) (inside M G k) f condition w (mesh m hm)
  exact ⟨project G room 0 k (NestedCarrierResolution.startRaw (𝟙 M) Γ pick w),
    (Submodule.Quotient.eq _).mpr hw⟩

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
