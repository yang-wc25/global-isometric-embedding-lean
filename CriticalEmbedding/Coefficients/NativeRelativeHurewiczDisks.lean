import CriticalEmbedding.Coefficients.NativeReducedAmbientChains
import CriticalEmbedding.Coefficients.RelativeExcisionNaturality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Relative disk representatives and their finite integral boundaries

The induction begins with the actual relative 0- and 1-disks of a
path-connected subspace of a simply connected space. A radial collar
makes every lower-dimensional relative contraction stationary on the
boundary. In positive degree the original singular disk represents an
integral relative cycle, and vanishing of its class supplies a finite
integral bounding chain with an explicit error in the subspace.
-/
noncomputable section
open Set Metric Function Filter Convexity CategoryTheory CategoryTheory.Limits
open scoped Classical BigOperators Topology Simplicial

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

variable {X : Type*} [TopologicalSpace X]

private theorem disk_norm_le {m : ℕ} (v : Disk m) : ‖v.val‖≤1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using v.property

private def e₁ : CriticalEmbedding.E 1 := EuclideanSpace.single 0 1

private theorem e₁_norm : ‖e₁‖=1 := by simp [e₁]

private theorem axis_repr (v : CriticalEmbedding.E 1) : v=(v 0) • e₁ := by
  apply PiLp.ext
  intro i
  fin_cases i
  simp [e₁,EuclideanSpace.single,PiLp.single_apply]

private theorem axis_norm (v : CriticalEmbedding.E 1) : ‖v‖=|v 0| := by
  calc
    ‖v‖=‖v 0 • e₁‖ := congrArg norm (axis_repr v)
    _=|v 0| := by rw [norm_smul,e₁_norm,mul_one,Real.norm_eq_abs]

def segmentPoint (t : unitInterval) : Disk 1 :=
  ⟨(2*(t:ℝ)-1) • e₁,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,e₁_norm,mul_one,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [t.property.1,t.property.2]⟩

def segmentTime (v : Disk 1) : unitInterval :=
  ⟨(v.val 0+1)/2,by
    have bound := abs_le.mp ((axis_norm v.val).symm.trans_le (disk_norm_le v))
    constructor <;> linarith⟩

theorem segmentPoint_cont : Continuous segmentPoint :=
  (((continuous_const.mul continuous_subtype_val).sub continuous_const).smul continuous_const).subtype_mk _

theorem segmentTime_cont : Continuous segmentTime := by
  have ev : Continuous (fun v : CriticalEmbedding.E 1 => v 0) := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  exact ((((ev.comp continuous_subtype_val).add continuous_const).div_const 2)).subtype_mk _

theorem segment_inverse (v : Disk 1) : segmentPoint (segmentTime v)=v := by
  apply Subtype.ext
  change (2*((v.val 0+1)/2)-1) • e₁=v.val
  rw [show 2*((v.val 0+1)/2)-1=v.val 0 by ring]
  exact (axis_repr _).symm

theorem segment_ends (s : Sphere 1) : segmentTime (diskPoint s)=0 ∨ segmentTime (diskPoint s)=1 := by
  have len : |s.val 0|=1 := (axis_norm s.val).symm.trans (mem_sphere_zero_iff_norm.mp s.property)
  by_cases p : 0≤s.val 0
  · right
    rw [abs_of_nonneg p] at len
    apply Subtype.ext
    change (s.val 0+1)/2=1
    rw [len]
    norm_num
  · left
    rw [abs_of_neg (lt_of_not_ge p)] at len
    apply Subtype.ext
    change (s.val 0+1)/2=0
    linarith

private theorem segment_end_norm (t : unitInterval) (h : t=0 ∨ t=1) : ‖(segmentPoint t).val‖=1 := by
  rcases h with rfl|rfl <;> norm_num [segmentPoint,norm_smul,e₁_norm]

/-- Homotope any interval-valued relative representative into the smaller
space while fixing its original endpoints. -/
theorem one_disk_fixed [SimplyConnectedSpace X] (A : Set X) [PathConnectedSpace A] (f : C(Disk 1,X))
    (rim : ∀ s : Sphere 1,f (diskPoint s)∈A) :
    ∃ H : C(unitInterval × Disk 1,X),(∀ v,H (0,v)=f v) ∧ (∀ v,H (1,v)∈A) ∧
      ∀ t s,H (t,diskPoint s)=f (diskPoint s) := by
  let p : Path (f (segmentPoint 0)) (f (segmentPoint 1)) := ⟨f.comp ⟨segmentPoint,segmentPoint_cont⟩,rfl,rfl⟩
  have edge (t : unitInterval) (e : t=0 ∨ t=1) : f (segmentPoint t)∈A :=
    rim ⟨(segmentPoint t).val,mem_sphere_zero_iff_norm.mpr (segment_end_norm t e)⟩
  let a : A := ⟨f (segmentPoint 0),edge 0 (Or.inl rfl)⟩
  let b : A := ⟨f (segmentPoint 1),edge 1 (Or.inr rfl)⟩
  obtain ⟨q⟩ := PathConnectedSpace.joined a b
  let g : Path a.val b.val := q.map continuous_subtype_val
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic p g
  refine ⟨K.toContinuousMap.comp ⟨fun u : unitInterval × Disk 1 => (u.1,segmentTime u.2),
    continuous_fst.prodMk (segmentTime_cont.comp continuous_snd)⟩,?_,?_,?_⟩
  · intro v
    exact (K.map_zero_left _).trans (congrArg f (segment_inverse v))
  · intro v
    change K (1,segmentTime v)∈A
    have he : K (1,segmentTime v)=g (segmentTime v) := K.map_one_left _
    rw [he]
    exact (q (segmentTime v)).property
  · intro t s
    have e := congrArg f (segment_inverse (diskPoint s))
    rcases segment_ends s with h|h
    · rw [h] at e
      change K (t,segmentTime (diskPoint s))=_
      rw [h,K.source]
      exact e
    · rw [h] at e
      change K (t,segmentTime (diskPoint s))=_
      rw [h,K.target]
      exact e

/-- The initial range of the relative disk induction comes directly
from path connectivity of the small space and simple connectivity of
the large space. -/
theorem contractions_through_one [SimplyConnectedSpace X] (A : Set X) [PathConnectedSpace A] :
    RelativeDiskContractions 1 A := by
  intro m fee f rim
  interval_cases m
  · let a : A := Classical.choice (inferInstance : Nonempty A)
    obtain ⟨p⟩ := PathConnectedSpace.joined (f (origin 0)) a.val
    refine ⟨p.toContinuousMap.comp (ContinuousMap.fst : C(unitInterval × Disk 0, unitInterval)),fun v => p.source.trans (congrArg f (Subsingleton.elim _ _)),?_,?_⟩
    · intro v
      change p 1∈A
      rw [p.target]
      exact a.property
    · intro _ s
      have zero : s.val=0 := Subsingleton.elim _ _
      have norm := mem_sphere_zero_iff_norm.mp s.property
      rw [zero,norm_zero] at norm
      norm_num at norm
  · obtain ⟨H,start,stop,fix⟩ := one_disk_fixed A f rim
    exact ⟨H,start,stop,fun t s => by rw [fix]; exact rim s⟩

section Collar

/-- At time one the central half-disk goes to the original top face.
The outer annulus reaches the original side. The named rim remains
fixed throughout the reparameterization. -/
def collarTime {m : ℕ} (v : Disk m) : unitInterval :=
  ⟨min 1 (2*(1-‖v.val‖)),le_min zero_le_one (by linarith [disk_norm_le v]),min_le_left _ _⟩

def collarFactor {m : ℕ} (v : Disk m) : ℝ := 1/max (1/2:ℝ) ‖v.val‖

def collarScale {m : ℕ} (t : unitInterval) (v : Disk m) : ℝ := (1-(t:ℝ))+(t:ℝ)*collarFactor v

theorem collarFactor_pos {m : ℕ} (v : Disk m) : 0<collarFactor v :=
  one_div_pos.mpr (lt_of_lt_of_le (by norm_num : 0<(1/2:ℝ)) (le_max_left _ _))

theorem collarScale_nonneg {m : ℕ} (t : unitInterval) (v : Disk m) : 0≤collarScale t v :=
  add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 (collarFactor_pos _).le)

theorem scaled_norm_le {m : ℕ} (t : unitInterval) (v : Disk m) : collarScale t v*‖v.val‖≤1 := by
  have dpos : 0<max (1/2:ℝ) ‖v.val‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have upper : collarFactor v*‖v.val‖≤1 := by
    change (1/max (1/2:ℝ) ‖v.val‖)*‖v.val‖≤1
    rw [one_div,← div_eq_inv_mul,div_le_one dpos]
    exact le_max_right _ _
  have a := mul_le_mul_of_nonneg_left (disk_norm_le v) (sub_nonneg.mpr t.property.2)
  have b := mul_le_mul_of_nonneg_left upper t.property.1
  dsimp only [collarScale]
  nlinarith

def collarPoint {m : ℕ} (t : unitInterval) (v : Disk m) : Disk m :=
  ⟨collarScale t v • v.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (collarScale_nonneg _ _)]
    exact scaled_norm_le _ _⟩

theorem collarTime_cont {m : ℕ} : Continuous (collarTime (m := m)) :=
  (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_subtype_val.norm))).subtype_mk _

theorem collarPoint_cont {m : ℕ} : Continuous (fun z : unitInterval × Disk m => collarPoint z.1 z.2) := by
  have factor : Continuous (collarFactor (m := m)) := continuous_const.div (continuous_const.max continuous_subtype_val.norm)
    (fun v => (lt_of_lt_of_le (by norm_num : 0<(1/2:ℝ)) (le_max_left _ ‖v.val‖)).ne')
  have clock : Continuous (fun z : unitInterval × Disk m => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub clock).add (clock.mul (factor.comp continuous_snd))).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def collar {m : ℕ} : C(unitInterval × Disk m,unitInterval × Disk m) :=
  ⟨fun z => (z.1*collarTime z.2,collarPoint z.1 z.2),(continuous_fst.mul (collarTime_cont.comp continuous_snd)).prodMk collarPoint_cont⟩

theorem collar_bottom {m : ℕ} (v : Disk m) : collar (0,v)=(0,v) := by
  apply Prod.ext
  · exact zero_mul _
  · apply Subtype.ext
    simp [collar,collarPoint,collarScale]

theorem collar_side {m : ℕ} (t : unitInterval) (s : Sphere m) : collar (t,diskPoint s)=(0,diskPoint s) := by
  have one : ‖(diskPoint s).val‖=1 := mem_sphere_zero_iff_norm.mp s.property
  have tm : collarTime (diskPoint s)=0 := by
    apply Subtype.ext
    simp [collarTime,one]
  apply Prod.ext
  · change t*collarTime (diskPoint s)=0
    rw [tm,mul_zero]
  · apply Subtype.ext
    change collarScale t (diskPoint s) • (diskPoint s).val=(diskPoint s).val
    rw [show collarScale t (diskPoint s)=1 by unfold collarScale collarFactor; rw [one]; norm_num <;> ring]
    exact one_smul _ _

theorem collar_top {m : ℕ} (v : Disk m) :
    (collar (1,v)).1=1 ∨ ‖(collar (1,v)).2.val‖=1 := by
  by_cases h : ‖v.val‖≤1/2
  · left
    apply Subtype.ext
    change (1:ℝ)*min 1 (2*(1-‖v.val‖))=1
    rw [one_mul,min_eq_left (by linarith)]
  · right
    have pos : 0<‖v.val‖ := by linarith [lt_of_not_ge h]
    change ‖collarScale 1 v • v.val‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (collarScale_nonneg _ _)]
    change ((1-(1:ℝ))+1*(1/max (1/2:ℝ) ‖v.val‖))*‖v.val‖=1
    rw [max_eq_right (le_of_not_ge h)]
    rw [sub_self,zero_add,one_mul,div_mul_cancel₀ _ pos.ne']

/-- Turn a relative deformation whose boundary moves in the subspace
into a homotopy fixing the entire old boundary pointwise. The new last
disk lands in the subspace even along the transition annulus. -/
theorem fix_boundary {m : ℕ} (A : Set X) (f : C(Disk m,X)) (H : C(unitInterval × Disk m,X))
    (start : ∀ v,H (0,v)=f v) (stop : ∀ v,H (1,v)∈A)
    (side : ∀ t s,H (t,diskPoint s)∈A) :
    ∃ F : C(unitInterval × Disk m,X),(∀ v,F (0,v)=f v) ∧ (∀ v,F (1,v)∈A) ∧
      ∀ t s,F (t,diskPoint s)=f (diskPoint s) := by
  refine ⟨H.comp collar,fun v => (congrArg H (collar_bottom v)).trans (start v),?_,
    fun t s => (congrArg H (collar_side t s)).trans (start _)⟩
  intro v
  change H (collar (1,v))∈A
  generalize eq : collar (1,v) = z
  obtain ⟨t,w⟩ := z
  have ends := collar_top v
  rw [eq] at ends
  rcases ends with ht|hw
  · change t=1 at ht
    subst t
    exact stop w
  · exact side t ⟨w.val,mem_sphere_zero_iff_norm.mpr hw⟩

end Collar

section Representatives

open SingularCone SingularSubdivision SingularSubdivision.Realization TwoOpenExcision
  SingularChainComparison SupportedSingular SupportedRelativeHomology RelativeExcision LocalRelativeHomology

/-- Delete coordinate zero of the probability simplex. All remaining
coordinates are nonnegative and their sum is at most one. -/
def tailBody (m : ℕ) : Dom (m+1) → simplexBody (Fin m) := fun p =>
  ⟨fun j => p.weights j.succ,fun j => p.weights_nonneg _,
    by have eq := p.total_of_fintype; rw [Fin.sum_univ_succ] at eq; linarith [p.weights_nonneg 0]⟩

def insertHead {m : ℕ} (p : simplexBody (Fin m)) : Dom (m+1) :=
  simplexOf (Fin.cases (1-∑ j,p.val j) p.val)
    (fun i => Fin.cases (sub_nonneg.mpr p.property.2) p.property.1 i)
    (by rw [Fin.sum_univ_succ]; simp)

def simplexTail (m : ℕ) : Dom (m+1) ≃ₜ simplexBody (Fin m) where
  toFun := tailBody m
  invFun := insertHead
  left_inv p := by
    apply StdSimplex.ext
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have eq := p.total_of_fintype
      rw [Fin.sum_univ_succ] at eq
      change (insertHead (tailBody m p)).weights 0=p.weights 0
      rw [insertHead,simplexOf_apply,Fin.cases_zero]
      change 1-∑ j : Fin m,p.weights j.succ=p.weights 0
      linarith
    · exact simplexOf_apply _ _ _ _
  right_inv p := Subtype.ext (funext (fun i => simplexOf_apply _ _ _ _))
  continuous_toFun := (continuous_pi fun i : Fin m => StdSimplex.continuous_weights_apply ℝ i.succ).subtype_mk _
  continuous_invFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply,insertHead,simplexOf_apply,Fin.cases_zero]
      exact continuous_const.sub (continuous_finset_sum Finset.univ
        (fun j _ => (continuous_apply j).comp continuous_subtype_val))
    · simp only [Function.comp_apply,insertHead,simplexOf_apply,Fin.cases_succ]
      exact (continuous_apply j).comp continuous_subtype_val

theorem tail_on_rim {m : ℕ} (p : Dom (m+1)) :
    (tailBody m p).val∈frontier (simplexBody (Fin m)) ↔ ∃ i,p.weights i=0 := by
  rw [simplexBody_frontier _ (tailBody m p).property]
  have eq := p.total_of_fintype
  rw [Fin.sum_univ_succ] at eq
  constructor
  · rintro (⟨j,h⟩ | h)
    · exact ⟨j.succ,h⟩
    · refine ⟨0,?_⟩
      change ∑ j : Fin m,p.weights j.succ=1 at h
      linarith
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.cases ?_ (fun j hj => Or.inl ⟨j,hj⟩) i
    intro h
    right
    change ∑ j : Fin m,p.weights j.succ=1
    linarith

/-- A single ordinary singular simplex of the actual disk, including a
precise identification of its full geometric boundary. -/
theorem disk_simplex_coordinates (m : ℕ) :
    ∃ e : Dom (m+1) ≃ₜ Disk m,∀ p,(e p).val∈Metric.sphere (0 : CriticalEmbedding.E m) 1 ↔ ∃ i,p.weights i=0 := by
  have co : ∃ e : (Fin m → ℝ) ≃ₜ CriticalEmbedding.E m,
      e '' simplexBody (Fin m)=Metric.closedBall (0 : CriticalEmbedding.E m) 1 ∧ e '' frontier (simplexBody (Fin m))=Metric.sphere (0 : CriticalEmbedding.E m) 1 := by
    let P (n : ℕ) := ∃ e : (Fin m → ℝ) ≃ₜ CriticalEmbedding.E n,
      e '' simplexBody (Fin m)=Metric.closedBall 0 1 ∧
      e '' frontier (simplexBody (Fin m))=Metric.sphere 0 1
    exact (congrArg P (Fintype.card_fin m)).mp (body_disk_coordinates (Fin m))
  obtain ⟨e,db,sb⟩ := co
  have disk (u : Fin m → ℝ) : e u∈Metric.closedBall (0 : CriticalEmbedding.E m) 1 ↔ u∈simplexBody (Fin m) := by rw [← db,e.injective.mem_set_image]
  let home : simplexBody (Fin m) ≃ₜ Disk m :=
    { toFun := fun v => ⟨e v.val,(disk _).mpr v.property⟩
      invFun := fun w => ⟨e.symm w.val,(disk _).mp (by simpa only [e.apply_symm_apply] using w.property)⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply _)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨(simplexTail m).trans home,fun p => ?_⟩
  have he : (((simplexTail m).trans home) p).val = e (tailBody m p).val := rfl
  rw [he,← sb,e.injective.mem_set_image,tail_on_rim]

variable {Y : TopCat.{0}}

/-- Vanishing in the actual topological integral relative homology implies
the signed finite-chain equation on the original disk representative. -/
theorem disk_bounds_mod_subspace {k : ℕ} (A : Set Y) (f : C(Disk (k+1),Y))
    (rim : ∀ s : Sphere (k+1),f (diskPoint s)∈A)
    (vanish : IsZero ((integral (k+1)).obj (TopPair.ofSubset A))) :
    ∃ e : Dom (k+2) ≃ₜ Disk (k+1),
      (∀ v,(e v).val∈Metric.sphere (0 : CriticalEmbedding.E (k+1)) 1 ↔ ∃ i,v.weights i=0) ∧
      ∃ B : SingularChain Y (k+2),∃ a∈inside Y A (k+1),
        differential Y (k+1) B+a=atom (native (f.comp (_root_.toContinuousMap e))) := by
  obtain ⟨e,edge⟩ := disk_simplex_coordinates (k+1)
  let σ := native (X := Y) (f.comp (_root_.toContinuousMap e))
  have insideFace (i : Fin (k+2)) : atom ((TopCat.toSSet.obj Y).δ i σ)∈inside Y A k := by
    apply Finsupp.single_mem_supported ℤ 1
    rintro _ ⟨v,rfl⟩
    rw [singular_coface]
    change f (e (faceMap i v))∈A
    exact rim ⟨(e (faceMap i v)).val,(edge _).mpr ⟨i,faceMap_zero i v⟩⟩
  have cycle : atom σ∈cycles Y univ A (k+1) := by
    refine ⟨in_univ _ _ _,?_⟩
    change differential Y k (atom σ)∈inside Y A k
    rw [differential_atom]
    exact (inside Y A k).sum_mem fun i _ => (inside Y A k).smul_mem _ (insideFace i)
  let z : cycles Y univ A (k+1) := ⟨atom σ,cycle⟩
  let M := ModuleCat.of ℤ (Group Y univ A (k+1))
  let h := ((integral (k+1)).mapIso (univPairIso A)).symm ≪≫ nativeClassIso (subset_univ A) (k+1)
  have zero : IsZero M := IsZero.of_iso vanish h.symm
  have killed : (cycleBoundaries Y univ A (k+1)).mkQ z=0 := by
    have eq : (𝟙 M : M ⟶ M)=0 := zero.eq_of_src _ _
    exact congrArg (fun g : M ⟶ M => g ((cycleBoundaries Y univ A (k+1)).mkQ z)) eq
  have hz : z∈cycleBoundaries Y univ A (k+1) :=
    (Submodule.Quotient.mk_eq_zero (cycleBoundaries Y univ A (k+1))).mp killed
  have bounds : atom σ∈boundaries Y univ A (k+1) := hz
  obtain ⟨B,_,a,ha,eq⟩ := (mem_boundaries univ A _).mp bounds
  exact ⟨e,edge,B,a,ha,eq⟩

end Representatives

#print axioms one_disk_fixed
#print axioms contractions_through_one
#print axioms fix_boundary
#print axioms disk_simplex_coordinates
#print axioms disk_bounds_mod_subspace

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
