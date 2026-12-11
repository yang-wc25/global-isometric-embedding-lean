import CriticalEmbedding.Coefficients.RelativeCarrierResolution
import CriticalEmbedding.Coefficients.NormalCycleRepresentatives

/-! A fixed horizontal column is a finite sum, on every chain, of the
original relative singular chains of its first rooms. Projection to a
flag commutes with the vertical differential and is a left inverse to
the insertion of that flag. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory CategoryTheory.Limits Set Function
open SingularChainComparison
open SingularSubdivision.Realization SingularSubdivision.SmallChains NestedNormalFlags SignedSingular SupportedSingular
open TwoOpenExcision (inside)
open scoped Classical BigOperators

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M) {r k : ℕ}
local notation "Γ" => nodes room
local notation "gen₀" => NestedCarrierResolution.gen (𝟙 M) Γ
local notation "α" => NestedCarrierResolution.attach (𝟙 M) Γ
local notation "β" => NestedCarrierResolution.labelAtom (𝟙 M) Γ

private def rawPieceAt (v : Flag I r) (s : Atom room r k) : (RelativeSmallChains.FullGroup (localGood G room v) k) :=
  if e : s.labels=v then (RelativeSmallChains.fullProjection (localGood G room v) k) (atom (liftSimplex _ s.simplex (show
    range (TopCat.toSSetObjEquiv M _ s.simplex)⊆room (v 0) from e ▸ s.fits))) else 0

private def rawPiece (v : Flag I r) (k : ℕ) : Raw room r k →ₗ[ℤ] (RelativeSmallChains.FullGroup (localGood G room v) k) :=
  Finsupp.linearCombination ℤ (rawPieceAt G room v)

private theorem rawPiece_gen (v : Flag I r) (s : Atom room r k) :
    rawPiece G room v k (gen₀ s)=rawPieceAt G room v s := by
  simp [rawPiece,NestedCarrierResolution.gen]

private theorem good_lift {v : Flag I r} (s : Atom room r k) (eq : s.labels=v) (yes : Good G room s) :
    rawPieceAt G room v s=0 := by
  subst v
  simp only [rawPieceAt,dif_pos rfl]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Finsupp.single_mem_supported ℤ 1
  rintro _ ⟨u,rfl⟩
  let γ := NestedCarrierResolution.liftAtom (𝟙 M) Γ s
  have orig : post (embed _) γ=s.simplex := post_lift _ _ s.fits
  have h := yes (mem_range_self (f := TopCat.toSSetObjEquiv M _ s.simplex) u)
  rw [←orig,post_map] at h
  exact h

def piece (v : Flag I r) (k : ℕ) : Group G room r k →ₗ[ℤ] (RelativeSmallChains.FullGroup (localGood G room v) k) :=
  (dropped G room r k).liftQ (rawPiece G room v k) (by
    intro z hz
    refine map_supported (setOf (fun s : Atom room r k => Good G room s)) (rawPiece G room v k).ker LinearMap.id ?_ z hz
    intro s hs
    change rawPiece G room v k (gen₀ s)=0
    rw [rawPiece_gen]
    by_cases h : s.labels=v
    · exact good_lift G room s h hs
    · simp [rawPieceAt,h])

private theorem piece_on_atoms {X : TopCat.{0}} {B : Type*} [AddCommGroup B] [Module ℤ B]
    (f g : SingularChain X k →ₗ[ℤ] B) (h : ∀ σ,f (atom σ)=g (atom σ)) (c : SingularChain X k) : f c=g c := by
  have e : f=g := by
    apply Finsupp.lhom_ext
    intro σ a
    have ha : Finsupp.single σ a=a • atom σ := by simp [atom,Finsupp.smul_single]
    rw [ha,map_zsmul,map_zsmul,h]
  exact DFunLike.congr_fun e c

theorem piece_self (v : Flag I r) (q : (RelativeSmallChains.FullGroup (localGood G room v) k)) :
    piece G room v k (localInsert G room v k q)=q := by
  obtain ⟨z,rfl⟩ := (inside (RoomAt room v) (localGood G room v) k).mkQ_surjective q
  change ((rawPiece G room v k).comp (α v k)) z=(RelativeSmallChains.fullProjection (localGood G room v) k) z
  refine piece_on_atoms ((rawPiece G room v k).comp (α v k)) ((RelativeSmallChains.fullProjection (localGood G room v) k)) ?_ z
  intro σ
  refine (congrArg (rawPiece G room v k)
    (NestedCarrierResolution.attach_atom (𝟙 M) Γ v σ)).trans ?_
  refine (rawPiece_gen G room v (β v σ)).trans ?_
  have hit : (β v σ).labels=v := rfl
  simp only [rawPieceAt,dif_pos hit]
  exact congrArg (fun γ => (RelativeSmallChains.fullProjection (localGood G room v) k) (atom γ)) (NestedCarrierResolution.lift_label (𝟙 M) Γ v σ)

theorem piece_other {v u : Flag I r} (ne : u≠v) (q : (RelativeSmallChains.FullGroup (localGood G room u) k)) :
    piece G room v k (localInsert G room u k q)=0 := by
  obtain ⟨z,rfl⟩ := (inside (RoomAt room u) (localGood G room u) k).mkQ_surjective q
  change ((rawPiece G room v k).comp (α u k)) z=(0 : SingularChain (RoomAt room u) k →ₗ[ℤ] (RelativeSmallChains.FullGroup (localGood G room v) k)) z
  refine piece_on_atoms ((rawPiece G room v k).comp (α u k)) (0 : SingularChain (RoomAt room u) k →ₗ[ℤ] (RelativeSmallChains.FullGroup (localGood G room v) k)) ?_ z
  intro σ
  refine (congrArg (rawPiece G room v k)
    (NestedCarrierResolution.attach_atom (𝟙 M) Γ u σ)).trans ?_
  refine (rawPiece_gen G room v (β u σ)).trans ?_
  simp only [rawPieceAt,dif_neg (show (β u σ).labels≠v from ne)] <;> rfl

/-- The labels can be read from any raw representative, and only
finitely many labels of that representative enter the expansion. -/
theorem finite_pieces (q : Group G room r k) :
    ∃ S : Finset (Flag I r), (∑ v∈S,localInsert G room v k (piece G room v k q))=q := by
  obtain ⟨z,rfl⟩ := project_surjective G room r k q
  let S := z.support.image (fun a => a.labels)
  let L := ∑ v∈S,(localInsert G room v k).comp (piece G room v k)
  have h : z∈((L-LinearMap.id).comp (project G room r k)).ker := by
    refine map_supported (↑z.support : Set (Atom room r k)) _ LinearMap.id ?_ z (Finsupp.mem_supported_support ℤ z)
    intro s hs
    change L (project G room r k (gen₀ s))-project G room r k (gen₀ s)=0
    apply sub_eq_zero.mpr
    let b := NestedCarrierResolution.liftAtom (𝟙 M) Γ s
    let z₀ := (RelativeSmallChains.fullProjection (localGood G room s.labels) k) (atom b)
    have e : localInsert G room s.labels k z₀=project G room r k (gen₀ s) := by
      exact (localInsert_project G room s.labels (k := k) (atom b)).trans
        (congrArg (project G room r k) (NestedCarrierResolution.attach_lift (𝟙 M) Γ s))
    rw [←e]
    simp only [L,LinearMap.sum_apply,LinearMap.comp_apply]
    rw [Finset.sum_eq_single_of_mem s.labels (Finset.mem_image.mpr ⟨s,hs,rfl⟩)]
    · rw [piece_self]
    · intro u hu neq
      rw [piece_other G room (Ne.symm neq),map_zero]
  have eq : L (project G room r k z)=project G room r k z := sub_eq_zero.mp h
  exact ⟨S,by simpa only [L,LinearMap.sum_apply,LinearMap.comp_apply] using eq⟩

theorem piece_vertical (v : Flag I r) (q : Group G room r (k+1)) :
    piece G room v k (vertical G room r k q)=
      RelativeSmallChains.fullBoundary (localGood G room v) k (piece G room v (k+1) q) := by
  obtain ⟨S,h⟩ := finite_pieces G room q
  conv_lhs => rw [←h]
  conv_rhs => rw [←h]
  simp only [map_sum,localInsert_vertical]
  apply Finset.sum_congr rfl
  intro u _
  by_cases eq : u=v
  · subst u
    rw [piece_self,piece_self]
  · rw [piece_other G room eq,piece_other G room eq,map_zero]

def VerticalCycle (r : ℕ) : (k : ℕ) → Group G room r k → Prop
  | 0 => fun _ => True
  | k+1 => fun q => vertical G room r k q=0

def RoomCycle (v : Flag I r) : (k : ℕ) → (RelativeSmallChains.FullGroup (localGood G room v) k) → Prop
  | 0 => fun _ => True
  | k+1 => fun q => RelativeSmallChains.fullBoundary (localGood G room v) k q=0

theorem project_cycle (v : Flag I r) (q : Group G room r k) (cycle : VerticalCycle G room r k q) :
    RoomCycle G room v k (piece G room v k q) := by
  cases k with
  | zero => trivial
  | succ k =>
    change vertical G room r k q = 0 at cycle
    change RelativeSmallChains.fullBoundary (localGood G room v) k (piece G room v (k+1) q)=0
    rw [←piece_vertical,cycle,map_zero]

theorem fill_column_of_rooms (k : ℕ)
    (fills : ∀ (v : Flag I r) (z : (RelativeSmallChains.FullGroup (localGood G room v) k)),RoomCycle G room v k z →
      ∃ y,RelativeSmallChains.fullBoundary (localGood G room v) k y=z)
    (q : Group G room r k) (cycle : VerticalCycle G room r k q) :
    ∃ y,vertical G room r k y=q := by
  obtain ⟨S,sum⟩ := finite_pieces G room q
  choose y ey using fun v => fills v (piece G room v k q) (project_cycle G room v q cycle)
  refine ⟨∑ v∈S,localInsert G room v (k+1) (y v),?_⟩
  simpa only [map_sum,localInsert_vertical,ey] using (show
    (∑ v∈S,localInsert G room v k (piece G room v k q))=q from sum)

theorem fill_room_of_zero (v : Flag I r) (k : ℕ)
    (van : IsZero (NormalChains.Group (TopPair.ofSubset (localGood G room v)) k))
    (z : (RelativeSmallChains.FullGroup (localGood G room v) k)) (cycle : RoomCycle G room v k z) :
    ∃ y,RelativeSmallChains.fullBoundary (localGood G room v) k y=z := by
  let E := localRelativeIso G room v
  let P := TopPair.ofSubset (localGood G room v)
  let C := RelativeSmallChains.fullComplex (localGood G room v)
  have closed : C.d k (k-1) z=0 := by
    cases k with
    | zero => rw [C.shape 0 0 (by decide)] <;> rfl
    | succ k => exact (RelativeSmallChains.full_d_apply _ k z).trans cycle
  have invClosed : (relative P).d k (k-1) (E.inv.f k z)=0 := by
    have eq := congrArg (fun f : C.X k ⟶ (relative P).X (k-1) => f z) (E.inv.comm k (k-1))
    exact eq.trans ((congrArg (fun u : C.X (k-1) => E.inv.f (k-1) u) closed).trans
      (map_zero (E.inv.f (k-1)).hom))
  obtain ⟨y,hy⟩ := NormalChains.fill_of_vanishing P k van ⟨E.inv.f k z,invClosed⟩
  refine ⟨E.hom.f (k+1) y,?_⟩
  refine (RelativeSmallChains.full_d_apply (localGood G room v) k (E.hom.f (k+1) y)).symm.trans ?_
  have eq := congrArg (fun f : (relative P).X (k+1) ⟶ C.X k => f y) (E.hom.comm (k+1) k)
  refine eq.trans ?_
  have fill : (relative P).d (k+1) k y = E.inv.f k z := hy
  refine (congrArg (fun u : (relative P).X k => E.hom.f k u) fill).trans ?_
  exact congrArg (fun f : C.X k ⟶ C.X k => f z) ((HomologicalComplex.eval _ _ k).mapIso E).inv_hom_id

theorem column_off (r k : ℕ)
    (off : ∀ i : I,IsZero (NormalChains.Group (TopPair.ofSubset (X := TopCat.of (room i)) {x | x.val∈G}) k))
    (q : Group G room r k) (closed : VerticalCycle G room r k q) :
    ∃ y,vertical G room r k y=q :=
  fill_column_of_rooms G room k (fun v => fill_room_of_zero G room v k (off (v 0))) q closed

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
