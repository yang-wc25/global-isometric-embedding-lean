import CriticalEmbedding.Coefficients.RelativeCarrierRows
import CriticalEmbedding.Coefficients.IntegralHomologyComparison

/-! Reading column zero and the remaining columns of an augmented
filling produces an original relative cycle representative. The same
construction fills a flagged cycle whenever its augmentation bounds in
the ambient relative complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution.Augmented
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open IntegralHomologyComparison
open scoped Classical

variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
local notation "𝒜" => relativeGrid G room

def sourceGrid {n : ℕ} (q : diagonal G room n) : CarrierGrid.Grid 𝒜
  | 0,_ => 0
  | s+1,k => q.val s k

theorem source_degree {n : ℕ} (q : diagonal G room n) : CarrierGrid.degree 𝒜 (n+1) (sourceGrid G room q) := by
  intro s k off
  cases s with
  | zero => rfl
  | succ s => exact q.property s k (by omega)

def readFlags {n : ℕ} (w : CarrierGrid.Grid 𝒜) (dw : CarrierGrid.degree 𝒜 (n+1) w) : diagonal G room n :=
  ⟨fun s k => w (s+1) k,fun s k off => dw (s+1) k (by omega)⟩

def SourceClosed {n : ℕ} (q : diagonal G room n) :=
  ∀ s k,horizontal G room s k (q.val (s+1) k)+((-1:ℤ)^s) • vertical G room s k (q.val s (k+1))=0

theorem source_closed_iff (n : ℕ) (q : diagonal G room n) :
    (total G room).d n (n-1) q=0 ↔ SourceClosed G room q := by
  cases n with
  | zero =>
    constructor
    · intro _ s k
      rw [q.property (s+1) k (by omega),q.property s (k+1) (by omega),map_zero,map_zero,smul_zero,add_zero]
    · intro _
      rw [(total G room).shape 0 0 (by decide)] <;> rfl
  | succ n =>
    change (total G room).d (n+1) n q=0 ↔ _
    rw [total_d]
    constructor
    · intro e s k
      exact congrArg (fun t : diagonal G room n => t.val s k) e
    · intro hc
      apply Subtype.ext
      exact funext fun s => funext fun k => hc s k

private theorem signed_tail {Z : Type*} [AddCommGroup Z] (s : ℕ) (x y : Z) :
    -x + ((-1:ℤ)^(s+1)) • y = -(x+((-1:ℤ)^s) • y) := by
  rw [pow_succ,mul_neg_one,neg_smul,neg_add_rev,add_comm]

theorem differential_tail (x : CarrierGrid.Grid 𝒜) (s k : ℕ) :
    CarrierGrid.differential 𝒜 x (s+1) k=
      -(horizontal G room s k (x (s+2) k)+((-1:ℤ)^s) • vertical G room s k (x (s+1) (k+1))) := by
  exact signed_tail s (horizontal G room s k (x (s+2) k))
    (vertical G room s k (x (s+1) (k+1)))

theorem differential_head (x : CarrierGrid.Grid 𝒜) (k : ℕ) :
    CarrierGrid.differential 𝒜 x 0 k=forget G room k (x 1 k)+RelativeSmallChains.fullBoundary G k (x 0 (k+1)) := by
  change forget G room k (x 1 k) + ((-1:ℤ)^0) • RelativeSmallChains.fullBoundary G k (x 0 (k+1)) = _
  rw [pow_zero,one_smul]

theorem source_tail_zero {n : ℕ} {q : diagonal G room n} (closed : SourceClosed G room q) (s k : ℕ) :
    CarrierGrid.differential 𝒜 (sourceGrid G room q) (s+1) k=0 := by
  rw [differential_tail]
  exact (congrArg Neg.neg (closed s k)).trans neg_zero

theorem source_head {n : ℕ} (q : diagonal G room n) (k : ℕ) :
    CarrierGrid.differential 𝒜 (sourceGrid G room q) 0 k=forget G room k (q.val 0 k) := by
  rw [differential_head]
  change forget G room k (q.val 0 k) + RelativeSmallChains.fullBoundary G k 0 = _
  rw [map_zero,add_zero]

theorem base_tail_zero {n : ℕ} (b : RelativeSmallChains.FullGroup G n) (s k : ℕ) :
    CarrierGrid.differential 𝒜 (CarrierGrid.single 𝒜 0 n b) (s+1) k=0 := by
  rw [differential_tail,CarrierGrid.single_off 𝒜 _ (Or.inl (by omega)),CarrierGrid.single_off 𝒜 _ (Or.inl (by omega)),
    map_zero,map_zero,smul_zero,add_zero,neg_zero]

theorem base_head {n : ℕ} (b : RelativeSmallChains.FullGroup G (n+1)) :
    CarrierGrid.differential 𝒜 (CarrierGrid.single 𝒜 0 (n+1) b) 0 n=RelativeSmallChains.fullBoundary G n b := by
  rw [differential_head,CarrierGrid.single_self,CarrierGrid.single_off 𝒜 _ (Or.inl (by decide)),map_zero,zero_add]

theorem base_closed (n : ℕ) (b : RelativeSmallChains.FullGroup G n) (closed : (RelativeSmallChains.fullComplex G).d n (n-1) b=0) :
    CarrierGrid.differential 𝒜 (CarrierGrid.single 𝒜 0 n b)=0 := by
  funext s k
  cases s with
  | succ s => exact base_tail_zero G room b s k
  | zero =>
    by_cases e : n=k+1
    · subst n
      rw [base_head]
      change (RelativeSmallChains.fullComplex G).d (k+1) k b=0 at closed
      rw [RelativeSmallChains.fullComplex_d] at closed
      exact closed
    · rw [differential_head,CarrierGrid.single_off 𝒜 _ (Or.inl (by decide)),CarrierGrid.single_off 𝒜 _ (Or.inr (Ne.symm e)),
        map_zero,map_zero,add_zero] <;> rfl

private theorem closed_difference (D : CarrierGrid) (n : ℕ) (x y : CarrierGrid.Grid D)
    (deg : CarrierGrid.degree D (n+1) (x-y))
    (tail : ∀ s k, CarrierGrid.differential D x (s+1) k = CarrierGrid.differential D y (s+1) k)
    (head : CarrierGrid.differential D x 0 n = CarrierGrid.differential D y 0 n) :
    CarrierGrid.differential D (x-y) = 0 := by
  funext s k
  by_cases off : s+k ≠ n
  · exact CarrierGrid.differential_degree D deg s k off
  rw [map_sub]
  change CarrierGrid.differential D x s k - CarrierGrid.differential D y s k = 0
  apply sub_eq_zero.mpr
  cases s with
  | zero =>
    have eq : k=n := by omega
    subst k
    exact head
  | succ s => exact tail s k

variable (acyclic : ∀ n (x : CarrierGrid.Grid (relativeGrid G room)),CarrierGrid.degree (relativeGrid G room) n x → CarrierGrid.differential (relativeGrid G room) x=0 →
  ∃ y : CarrierGrid.Grid (relativeGrid G room),CarrierGrid.degree (relativeGrid G room) (n+1) y ∧ CarrierGrid.differential (relativeGrid G room) y=x)

include acyclic in
theorem representative_of_acyclic (n : ℕ) (b : RelativeSmallChains.FullGroup G n)
    (closed : (RelativeSmallChains.fullComplex G).d n (n-1) b=0) :
    ∃ q : diagonal G room n,(total G room).d n (n-1) q=0 ∧ ∃ y : RelativeSmallChains.FullGroup G (n+1),
      RelativeSmallChains.fullBoundary G n y=b-augmentAt G room n q := by
  let z := CarrierGrid.single 𝒜 0 n b
  have dz : CarrierGrid.degree 𝒜 n z := CarrierGrid.single_degree 𝒜 (a := 0) (b := n) b (Nat.zero_add n)
  obtain ⟨w,dw,eq⟩ := acyclic n z dz (base_closed G room n b closed)
  let q := readFlags G room w dw
  have cl : SourceClosed G room q := by
    intro s k
    have e := congrFun (congrFun eq (s+1)) k
    change CarrierGrid.differential 𝒜 w (s+1) k=CarrierGrid.single 𝒜 0 n b (s+1) k at e
    rw [differential_tail,CarrierGrid.single_off 𝒜 _ (Or.inl (by omega)),neg_eq_zero] at e
    exact e
  have e := congrFun (congrFun eq 0) n
  change CarrierGrid.differential 𝒜 w 0 n=CarrierGrid.single 𝒜 0 n b 0 n at e
  rw [differential_head,CarrierGrid.single_self] at e
  refine ⟨q,(source_closed_iff G room n q).mpr cl,w 0 (n+1),?_⟩
  change RelativeSmallChains.fullBoundary G n (w 0 (n+1))=b-forget G room n (w 1 n)
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)

include acyclic in
theorem filling_of_acyclic (n : ℕ) (q : diagonal G room n) (closed : (total G room).d n (n-1) q=0)
    (b : RelativeSmallChains.FullGroup G (n+1)) (fills : RelativeSmallChains.fullBoundary G n b=augmentAt G room n q) :
    ∃ t : diagonal G room (n+1),boundary G room n t=q := by
  let z := CarrierGrid.single 𝒜 0 (n+1) b-sourceGrid G room q
  have dz : CarrierGrid.degree 𝒜 (n+1) z := CarrierGrid.degree_sub 𝒜 (CarrierGrid.single_degree 𝒜 (a := 0) (b := n+1) b (Nat.zero_add (n+1))) (source_degree G room q)
  have cz : CarrierGrid.differential 𝒜 z=0 := by
    apply closed_difference 𝒜 n (CarrierGrid.single 𝒜 0 (n+1) b) (sourceGrid G room q) dz
    · intro s k
      exact (base_tail_zero G room b s k).trans
        (source_tail_zero G room ((source_closed_iff G room n q).mp closed) s k).symm
    · exact (base_head G room b).trans (fills.trans (source_head G room q n).symm)
  obtain ⟨w,dw,eq⟩ := acyclic (n+1) z dz cz
  refine ⟨readFlags G room w dw,?_⟩
  apply Subtype.ext
  funext s k
  have e := congrFun (congrFun eq (s+1)) k
  change CarrierGrid.differential 𝒜 w (s+1) k=
    (show Group G room s k from CarrierGrid.single 𝒜 0 (n+1) b (s+1) k) - q.val s k at e
  rw [differential_tail,CarrierGrid.single_off 𝒜 _ (Or.inl (by omega)),zero_sub,neg_inj] at e
  exact e

private theorem comparison_iso {K L : ChainComplex SingularChainComparison.IntMod ℕ} (f : K ⟶ L)
    (n : ℕ)
    (represent : ∀ b : L.X n, L.d n (n-1) b=0 → ∃ q : K.X n, K.d n (n-1) q=0 ∧
      ∃ y : L.X (n+1), L.d (n+1) n y = b - f.f n q)
    (fill : ∀ q : K.X n, K.d n (n-1) q=0 → ∀ b : L.X (n+1),
      L.d (n+1) n b=f.f n q → ∃ t : K.X (n+1), K.d (n+1) n t=q) :
    IsIso (homologyMap f n) := by
  apply chain_isIso f n
  apply isIso_of_representatives_and_fillings (chainArrow f n)
  · intro b
    obtain ⟨q,hq,y,hy⟩ := represent b.val b.property
    exact ⟨⟨q,hq⟩,y,hy⟩
  · rintro q ⟨b,hb⟩
    exact fill q.val q.property b hb

include acyclic in
theorem augmentation_isIso_of_acyclic (n : ℕ) :
    IsIso (homologyMap (augmentation G room) n) := by
  refine comparison_iso (augmentation G room) n ?_ ?_
  · intro b closed
    obtain ⟨q,hq,y,hy⟩ := representative_of_acyclic G room acyclic n b closed
    exact ⟨q,hq,y,(RelativeSmallChains.full_d_apply G n y).trans hy⟩
  · intro q closed b hb
    have bound : RelativeSmallChains.fullBoundary G n b = augmentAt G room n q :=
      (RelativeSmallChains.full_d_apply G n b).symm.trans hb
    obtain ⟨t,ht⟩ := filling_of_acyclic G room acyclic n q closed b bound
    refine ⟨t,?_⟩
    rw [total_d]
    exact ht

#print axioms source_degree
#print axioms source_closed_iff
#print axioms differential_tail
#print axioms differential_head
#print axioms source_tail_zero
#print axioms source_head
#print axioms base_tail_zero
#print axioms base_head
#print axioms base_closed
#print axioms representative_of_acyclic
#print axioms filling_of_acyclic
#print axioms augmentation_isIso_of_acyclic

end CriticalEmbedding.Coefficients.RelativeCarrierResolution.Augmented

namespace CriticalEmbedding.Coefficients.RelativeCarrierResolution
open CategoryTheory HomologicalComplex
variable {M : TopCat.{0}} (G : Set M) {I : Type} [Preorder I] (room : I →o Set M)
  [T2Space M] (openG : IsOpen G) (lower : BadLower G room)

include openG lower in
/-- Augmentation on actual relative chains, including degree zero. -/
theorem relative_augmentation_isIso (n : ℕ) :
    IsIso (homologyMap (augmentation G room) n) :=
  Augmented.augmentation_isIso_of_acyclic G room (Augmented.homogeneous_cycles_bound G room openG lower) n

include openG lower in
/-- The target is the original subset pair's singular chain complex. -/
theorem native_augmentation_isIso (n : ℕ) :
    IsIso (homologyMap (nativeAugmentation G room) n) := by
  letI := relative_augmentation_isIso G room openG lower n
  unfold nativeAugmentation
  rw [homologyMap_comp]
  change IsIso (homologyMap (augmentation G room) n ≫
    ((HomologicalComplex.homologyFunctor SingularChainComparison.IntMod _ n).mapIso (RelativeSmallChains.nativeIso G)).inv)
  infer_instance

#print axioms relative_augmentation_isIso
#print axioms native_augmentation_isIso

end CriticalEmbedding.Coefficients.RelativeCarrierResolution
