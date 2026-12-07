import CriticalEmbedding.Coefficients.NativeRelativeDiskClasses
import Mathlib.Topology.Homotopy.HomotopyGroup

/-! # Based homotopy classes of the original normalized singular cells

The ordered barycentric parametrization reads each simplex as a cube. A
zero cube coordinate omits exactly the corresponding vertex. A unit
coordinate before the last collapses the remainder into the intersection
of two faces. On the interior the parameters are unique. These facts let
a based homotopy of cubes descend through the parametrization, including
at all times on the entire boundary of the original singular cell. -/

noncomputable section

open Set Function Convexity
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open SingularCone

abbrev Cubical (k : ℕ) := Fin k → unitInterval

def prependWeight {k : ℕ} (t : unitInterval) (v : Dom (k+1)) : Dom (k+2) :=
  simplexOf (Fin.cases (t:ℝ) (fun i => (1-(t:ℝ))*v.weights i))
    (fun i => Fin.cases t.property.1 (fun j => mul_nonneg (sub_nonneg.mpr t.property.2) (v.weights_nonneg j)) i)
    (by rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero,Fin.cases_succ,← Finset.mul_sum,v.total_of_fintype,mul_one]; ring)

@[simp] theorem prepend_zero {k : ℕ} (t : unitInterval) (v : Dom (k+1)) :
    (prependWeight t v).weights 0=(t:ℝ) := simplexOf_apply _ _ _ _

@[simp] theorem prepend_succ {k : ℕ} (t : unitInterval) (v : Dom (k+1)) (i : Fin (k+1)) :
    (prependWeight t v).weights i.succ=(1-(t:ℝ))*v.weights i := simplexOf_apply _ _ _ _

theorem continuous_prepend {k : ℕ} :
    Continuous (fun p : unitInterval × Dom (k+1) => prependWeight p.1 p.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Function.comp_apply,prepend_zero] using (continuous_subtype_val.comp
      (continuous_fst : Continuous (Prod.fst : unitInterval × Dom (k+1) → _)))
  · simpa only [Function.comp_apply,prepend_succ] using
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)

def orderedCube : (k : ℕ) → C(Cubical k,Dom (k+1))
  | 0 => ContinuousMap.const _ (simplexOf (fun _ => (1:ℝ)) (by intros; norm_num) (by simp))
  | k+1 => ⟨fun u => prependWeight (u 0) (orderedCube k (fun i => u i.succ)),
      continuous_prepend.comp ((continuous_apply 0).prodMk ((orderedCube k).continuous.comp
        (continuous_pi fun i => continuous_apply i.succ)))⟩

theorem orderedCube_zero_head (k : ℕ) (u : Cubical (k+1)) :
    (orderedCube (k+1) u).weights 0=(u 0:ℝ) := prepend_zero _ _

theorem orderedCube_succ_weight (k : ℕ) (u : Cubical (k+1)) (i : Fin (k+1)) :
    (orderedCube (k+1) u).weights i.succ=(1-(u 0:ℝ))*(orderedCube k (fun j => u j.succ)).weights i :=
  prepend_succ _ _ _

theorem simplex_only_weight (x : Dom 1) : x.weights 0=1 := by
  simpa only [Fin.sum_univ_one] using x.total_of_fintype

theorem cube_rim_iff (k : ℕ) (u : Cubical k) :
    u ∈ Cube.boundary (Fin k) ↔ ∃ i,(orderedCube k u).weights i=0 := by
  induction k with
  | zero =>
    constructor
    · rintro ⟨i,_⟩
      exact i.elim0
    · rintro ⟨i,h⟩
      fin_cases i
      rw [simplex_only_weight] at h
      exact (one_ne_zero h).elim
  | succ k ih =>
    constructor
    · rintro ⟨i,hi⟩
      refine Fin.cases (motive := fun i => (u i=0 ∨ u i=1) → _) ?_ (fun j hj => ?_) i hi
      · rintro (h|h)
        · exact ⟨0,(orderedCube_zero_head k u).trans (congrArg Subtype.val h)⟩
        · refine ⟨(0 : Fin (k+1)).succ,?_⟩
          rw [orderedCube_succ_weight,h]
          simp
      · obtain ⟨i,zero⟩ := (ih (fun l => u l.succ)).mp ⟨j,hj⟩
        exact ⟨i.succ,by rw [orderedCube_succ_weight,zero,mul_zero]⟩
    · rintro ⟨i,hi⟩
      refine Fin.cases (motive := fun i => (orderedCube (k+1) u).weights i=0 → _) ?_ (fun j hj => ?_) i hi
      · intro h
        exact ⟨0,Or.inl (Subtype.ext ((orderedCube_zero_head k u).symm.trans h))⟩
      · rw [orderedCube_succ_weight] at hj
        rcases mul_eq_zero.mp hj with one|zero
        · exact ⟨0,Or.inr (Subtype.ext (by change (u 0:ℝ)=1; linarith))⟩
        · obtain ⟨l,endpt⟩ := (ih (fun i => u i.succ)).mpr ⟨j,zero⟩
          exact ⟨l.succ,endpt⟩

private theorem tail_weights_sum {k : ℕ} (x : Dom (k+2)) :
    ∑ i : Fin (k+1),x.weights i.succ=1-x.weights 0 := by
  have sum := x.total_of_fintype
  rw [Fin.sum_univ_succ] at sum
  linarith

private def normalizedRemainder {k : ℕ} (x : Dom (k+2)) (before : x.weights 0<1) : Dom (k+1) :=
  simplexOf (fun i => x.weights i.succ/(1-x.weights 0))
    (fun i => div_nonneg (x.weights_nonneg _) (sub_nonneg.mpr before.le))
    (by rw [← Finset.sum_div,tail_weights_sum,div_self (sub_ne_zero.mpr before.ne')])

theorem orderedCube_onto (k : ℕ) : Surjective (orderedCube k) := by
  induction k with
  | zero =>
    intro x
    refine ⟨fun i => i.elim0,?_⟩
    apply StdSimplex.ext
    ext i
    fin_cases i
    exact (simplex_only_weight _).trans (simplex_only_weight x).symm
  | succ k ih =>
    intro x
    let h : unitInterval := ⟨x.weights 0,x.weights_nonneg 0,x.weights_apply_le_one 0⟩
    by_cases one : x.weights 0=1
    · let u : Cubical (k+1) := Fin.cases h (fun _ => 0)
      refine ⟨u,?_⟩
      apply StdSimplex.ext
      ext i
      refine Fin.cases (orderedCube_zero_head k u) (fun j => ?_) i
      have lower : x.weights j.succ ≤ ∑ l : Fin (k+1),x.weights l.succ :=
        Finset.single_le_sum (fun l _ => x.weights_nonneg l.succ) (Finset.mem_univ j)
      rw [tail_weights_sum,one] at lower
      rw [orderedCube_succ_weight]
      change (1-x.weights 0)*_=_
      rw [one,sub_self,zero_mul]
      linarith [x.weights_nonneg j.succ]
    · have before := lt_of_le_of_ne (x.weights_apply_le_one 0) one
      obtain ⟨v,hv⟩ := ih (normalizedRemainder x before)
      let u : Cubical (k+1) := Fin.cases h v
      refine ⟨u,?_⟩
      apply StdSimplex.ext
      ext i
      refine Fin.cases (orderedCube_zero_head k u) (fun j => ?_) i
      rw [orderedCube_succ_weight]
      change (1-x.weights 0)*(orderedCube k v).weights j=x.weights j.succ
      rw [hv]
      change (1-x.weights 0)*(normalizedRemainder x before).weights j=_
      rw [show (normalizedRemainder x before).weights j=x.weights j.succ/(1-x.weights 0) from simplexOf_apply _ _ _ _]
      field_simp [sub_ne_zero.mpr before.ne']

theorem orderedCube_unique_interior (k : ℕ) {u v : Cubical k}
    (interior : u ∉ Cube.boundary (Fin k)) (same : orderedCube k u=orderedCube k v) : u=v := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have head : u 0=v 0 := Subtype.ext (by
      simpa only [orderedCube_zero_head] using congrArg (fun x : Dom (k+2) => x.weights 0) same)
    have un : (u 0:ℝ) ≠ 1 := fun eq => interior ⟨0,Or.inr (Subtype.ext eq)⟩
    have tail : orderedCube k (fun j => u j.succ)=orderedCube k (fun j => v j.succ) := by
      apply StdSimplex.ext
      ext i
      have eq := congrArg (fun x : Dom (k+2) => x.weights i.succ) same
      simp only [orderedCube_succ_weight,← head] at eq
      exact mul_left_cancel₀ (sub_ne_zero.mpr un.symm) eq
    have interiorTail : (fun j => u j.succ) ∉ Cube.boundary (Fin k) := by
      rintro ⟨i,h⟩
      exact interior ⟨i.succ,h⟩
    have ht := ih interiorTail tail
    funext i
    exact Fin.cases head (fun j => congrFun ht j) i

theorem prepend_on_zero {k : ℕ} (v : Dom (k+1)) : prependWeight 0 v=faceMap 0 v := by
  apply StdSimplex.ext
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (prepend_zero _ _).trans (faceMap_zero 0 v).symm
  · simpa only [prepend_succ,unitInterval.coe_zero,sub_zero,one_mul,Fin.zero_succAbove] using
      (faceMap_kept 0 v j).symm

theorem prepend_through_face {k : ℕ} (j : Fin (k+2)) (u : Dom (k+1)) (t : unitInterval) :
    prependWeight t (faceMap j u)=faceMap j.succ (prependWeight t u) := by
  apply StdSimplex.ext
  ext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa only [Fin.succ_succAbove_zero,prepend_zero] using (faceMap_kept j.succ (prependWeight t u) 0).symm
  · by_cases atFace : l=j
    · subst l
      rw [prepend_succ,faceMap_zero,mul_zero,faceMap_zero]
    · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq atFace
      rw [prepend_succ,faceMap_kept]
      simpa only [Fin.succ_succAbove_succ,prepend_succ] using
        (faceMap_kept j.succ (prependWeight t u) i.succ).symm

/-- Every lower cube face parametrizes the corresponding ordered simplex face
by exactly the same smaller map. -/
theorem orderedCube_lower (k : ℕ) (u : Cubical (k+1)) (j : Fin (k+1)) (zero : u j=0) :
    orderedCube (k+1) u=faceMap j.castSucc (orderedCube k (fun i => u (j.succAbove i))) := by
  induction k with
  | zero =>
    fin_cases j
    change prependWeight (u 0) _=_
    rw [zero]
    simpa only [Fin.zero_succAbove] using prepend_on_zero (orderedCube 0 (fun i => u i.succ))
  | succ k ih =>
    refine Fin.cases (motive := fun j => u j=0 → _) ?_ (fun j hz => ?_) j zero
    · intro hz
      change prependWeight (u 0) _=_
      rw [hz]
      simpa only [Fin.zero_succAbove] using prepend_on_zero (orderedCube (k+1) (fun i => u i.succ))
    · have rest := ih (fun i => u i.succ) j hz
      change prependWeight (u 0) (orderedCube (k+1) (fun i => u i.succ))=_
      rw [rest,prepend_through_face]
      congr 1
      change prependWeight (u 0) _=prependWeight (u (j.succ.succAbove 0)) _
      simp only [Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]

/-- If a unit coordinate is encountered, every later barycentric weight vanishes. -/
theorem orderedCube_after_one (k : ℕ) (u : Cubical (k+1)) (j : Fin (k+1)) (one : u j=1)
    (i : Fin (k+2)) (later : j.val<i.val) : (orderedCube (k+1) u).weights i=0 := by
  induction k with
  | zero =>
    fin_cases j
    fin_cases i
    · omega
    · rw [orderedCube_succ_weight,one]
      simp
  | succ k ih =>
    refine Fin.cases (motive := fun j => u j=1 → j.val<i.val → _) ?_ (fun j hj hji => ?_) j one later
    · intro hu hpos
      refine Fin.cases (motive := fun i => 0<i.val → _) (by omega) (fun l _ => ?_) i hpos
      rw [orderedCube_succ_weight,hu]
      simp
    · refine Fin.cases (motive := fun i => j.succ.val<i.val → _) (by omega) (fun l hlt => ?_) i hji
      rw [orderedCube_succ_weight,ih (fun i => u i.succ) j hj l (by omega),mul_zero]

/-- An upper face other than the last is genuinely in the codimension-two
skeleton. Its based class therefore drops out after ridge straightening. -/
theorem orderedCube_early_upper (k : ℕ) (u : Cubical (k+1)) (j : Fin (k+1))
    (one : u j=1) (early : j.val<k) :
    ∃ i l : Fin (k+2),i≠l ∧ (orderedCube (k+1) u).weights i=0 ∧ (orderedCube (k+1) u).weights l=0 := by
  let i : Fin (k+2) := ⟨k,by omega⟩
  let l : Fin (k+2) := ⟨k+1,by omega⟩
  exact ⟨i,l,fun eq => (show k≠k+1 by omega) (congrArg Fin.val eq),
    orderedCube_after_one k u j one i early,orderedCube_after_one k u j one l (by dsimp [l]; omega)⟩

theorem orderedCube_last_upper (k : ℕ) (u : Cubical (k+1)) (one : u (Fin.last k)=1) :
    orderedCube (k+1) u=faceMap (Fin.last (k+1)) (orderedCube k (fun i => u i.castSucc)) := by
  induction k with
  | zero =>
    apply StdSimplex.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := faceMap_kept (Fin.last 1) (orderedCube 0 (fun i => u i.castSucc)) 0
      change (faceMap (Fin.last 1) (orderedCube 0 (fun i => u i.castSucc))).weights 0=_ at h
      rw [h,simplex_only_weight,orderedCube_zero_head]
      exact congrArg Subtype.val one
    · fin_cases j
      exact (orderedCube_after_one 0 u (Fin.last 0) one _ (by decide)).trans (faceMap_zero _ _).symm
  | succ k ih =>
    have tail := ih (fun i => u i.succ) one
    change prependWeight (u 0) (orderedCube (k+1) (fun i => u i.succ))=_
    rw [tail,prepend_through_face]
    rfl

variable {X : Type*} [TopologicalSpace X] {b : X}

/-- An actual generalised loop representing the original based singular simplex. -/
def cellLoop {k : ℕ} (f : C(Dom (k+1),X))
    (rim : ∀ x, (∃ i,x.weights i=0) → f x=b) : GenLoop (Fin k) X b :=
  ⟨f.comp (orderedCube k),fun u h => rim _ ((cube_rim_iff k u).mp h)⟩

def cellClass {k : ℕ} (f : C(Dom (k+1),X)) (rim : ∀ x, (∃ i,x.weights i=0) → f x=b) :
    HomotopyGroup (Fin k) X b := ⟦cellLoop f rim⟧

/-- Equality in the genuine absolute homotopy group is detected by
homotopies of the original ordered singular disks fixing their original rim. -/
theorem cellClass_eq_iff {k : ℕ} (f g : C(Dom (k+1),X))
    (fr : ∀ x, (∃ i,x.weights i=0) → f x=b) (gr : ∀ x, (∃ i,x.weights i=0) → g x=b) :
    cellClass f fr=cellClass g gr ↔ f.HomotopicRel g {x | ∃ i,x.weights i=0} := by
  constructor
  · intro eq
    obtain ⟨H⟩ : GenLoop.Homotopic (cellLoop f fr) (cellLoop g gr) := Quotient.exact eq
    let π : unitInterval × Cubical k → unitInterval × Dom (k+1) := fun p => (p.1,orderedCube k p.2)
    have onto : Surjective π := by
      rintro ⟨t,x⟩
      obtain ⟨u,hu⟩ := orderedCube_onto k x
      exact ⟨(t,u),Prod.ext rfl hu⟩
    have quot : Topology.IsQuotientMap π := Topology.IsQuotientMap.of_surjective_continuous onto
      (continuous_fst.prodMk ((orderedCube k).continuous.comp continuous_snd))
    have fixed (t : unitInterval) (u : Cubical k) (hu : u∈Cube.boundary (Fin k)) :
        H (t,u)=b := (H.eq_fst t hu).trans (fr _ ((cube_rim_iff _ _).mp hu))
    have descend (p q : unitInterval × Cubical k) (he : π p=π q) : H p=H q := by
      rcases p with ⟨t,u⟩
      rcases q with ⟨s,v⟩
      have time : t=s := congrArg Prod.fst he
      subst s
      have same : orderedCube k u=orderedCube k v := congrArg Prod.snd he
      by_cases on : u∈Cube.boundary (Fin k)
      · have h := (cube_rim_iff k u).mp on
        rw [same] at h
        exact (fixed _ _ on).trans (fixed _ _ ((cube_rim_iff k v).mpr h)).symm
      · rw [orderedCube_unique_interior k on same]
    let track (p : unitInterval × Dom (k+1)) := H (onto p).choose
    have agrees (p : unitInterval × Cubical k) : track (π p)=H p :=
      descend _ _ (onto (π p)).choose_spec
    have continuous : Continuous track := quot.continuous_iff.mpr (by
      change Continuous (track ∘ π)
      have eqn : track ∘ π = H.toContinuousMap := funext agrees
      exact eqn.symm ▸ H.continuous)
    refine ⟨{toContinuousMap := ⟨track,continuous⟩,map_zero_left := ?_,map_one_left := ?_,prop' := ?_}⟩
    · intro x
      obtain ⟨u,rfl⟩ := orderedCube_onto k x
      exact (agrees (0,u)).trans (H.apply_zero u)
    · intro x
      obtain ⟨u,rfl⟩ := orderedCube_onto k x
      exact (agrees (1,u)).trans (H.apply_one u)
    · intro t x hx
      obtain ⟨u,rfl⟩ := orderedCube_onto k x
      exact ((agrees (t,u)).trans (fixed _ _ ((cube_rim_iff k u).mpr hx))).trans (fr _ hx).symm
  · rintro ⟨H⟩
    apply Quotient.sound
    exact ⟨{toContinuousMap := ⟨fun p => H (p.1,orderedCube k p.2),H.continuous.comp
      (continuous_fst.prodMk ((orderedCube k).continuous.comp continuous_snd))⟩,
      map_zero_left := fun u => H.apply_zero _,map_one_left := fun u => H.apply_one _,
      prop' := fun t u hu => H.eq_fst t ((cube_rim_iff _ _).mp hu)}⟩

theorem cellClass_one_iff {k : ℕ} (f : C(Dom (k+2),X)) (fr : ∀ x, (∃ i,x.weights i=0) → f x=b) :
    cellClass f fr=1 ↔ f.HomotopicRel (ContinuousMap.const _ b) {x | ∃ i,x.weights i=0} := by
  let g := ContinuousMap.const (Dom (k+2)) b
  have gr : ∀ x, (∃ i,x.weights i=0) → g x=b := fun _ _ => rfl
  have constLoop : cellLoop g gr=GenLoop.const := GenLoop.ext _ _ (fun _ => rfl)
  have eq : cellClass g gr=(1 : HomotopyGroup (Fin (k+1)) X b) := by
    rw [HomotopyGroup.one_def]
    exact congrArg (fun a : GenLoop (Fin (k+1)) X b => (⟦a⟧ : HomotopyGroup (Fin (k+1)) X b)) constLoop
  rw [← eq]
  exact cellClass_eq_iff f g fr gr

/-- The preceding relative disk range gives one normalization on *all*
singular cells of the next dimension in the same actual path fiber.
Faces shared by two cells use the same track. An already based cell
remains fixed, including its interior. -/
theorem pathFiber_based_cells {A : Set X} {x : X} (q : PathFiber A x) (k : ℕ)
    (previous : RelativeDiskContractions (k+1) A) :
    ∃ P : AdjacentTracks ({q} : Set (PathFiber A x)) (k+1),
      (∀ f : C(Dom (k+2),PathFiber A x), ∀ z, (∃ i,z.weights i=0) → P.upper f (1,z)=q) ∧
      ∀ f : C(Dom (k+2),PathFiber A x), (∀ z, (∃ i,z.weights i=0) → f z=q) →
        ∀ t z,P.upper f (t,z)=f z := by
  let F := PathFiber A x
  have large : DiskExtensions (k+1) F :=
    diskExtensions_of_nullhomotopies ((relative_disks_iff_path_spheres A (k+1)).mp previous x)
  have small : DiskExtensions k ({q} : Set F) := by
    intro m room f
    let o : ({q} : Set F) := ⟨q,mem_singleton _⟩
    exact ⟨ContinuousMap.const _ o,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨P,ends⟩ := coherent_relative_skeleton ({q} : Set F)
    (relative_of_disk_extensions ({q} : Set F) small large) k le_rfl
  obtain ⟨Q,lower,held⟩ := extend_free P
  refine ⟨Q,?_,?_⟩
  · intro f z rim
    obtain ⟨i,zero⟩ := rim
    let v := omitZero i z zero
    have side := Q.faces f 1 i v
    rw [show faceMap i v=z from faceMap_omit _ _ _,lower] at side
    exact side.trans (ends _ _)
  · intro f based
    exact held f (fun i v => based _ ⟨i,faceMap_zero _ _⟩)

#print axioms orderedCube_lower
#print axioms orderedCube_last_upper
#print axioms cellClass_one_iff
#print axioms pathFiber_based_cells

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
