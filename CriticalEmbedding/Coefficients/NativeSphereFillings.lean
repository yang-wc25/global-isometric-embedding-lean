import CriticalEmbedding.Coefficients.NativeColorSection
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homotopy.Equiv

/-! # Filling barycentric faces from nullhomotopies of ordinary spheres

Dropping one active coordinate identifies a face with the closed affine
simplex in its genuine dimension. In those coordinates its frontier is given
by a vanishing barycentric coordinate. The convex-body homeomorphism carries
that pair to the Euclidean disk and its ordinary unit sphere.
-/

noncomputable section
open Set Function Metric Filter Manifold
open scoped Classical BigOperators Topology ContDiff

namespace CriticalEmbedding.Coefficients.ColorCarrier

variable {κ ι X : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [TopologicalSpace X]

def simplexBody (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {v | (∀ i,0≤v i) ∧ ∑ i,v i≤1}

def simplexInside (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {v | (∀ i,0<v i) ∧ ∑ i,v i<1}

theorem simplexBody_closed : IsClosed (simplexBody κ) := by
  change IsClosed ({v : κ → ℝ | ∀ i,0≤v i} ∩ {v | ∑ i,v i≤1})
  apply IsClosed.inter
  · simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

theorem simplexBody_compact : IsCompact (simplexBody κ) := by
  have sub : simplexBody κ⊆Metric.closedBall 0 1 := by
    intro v hv
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (hv.1 i)]
    exact (Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)).trans hv.2
  exact (isCompact_closedBall 0 1).of_isClosed_subset simplexBody_closed sub

theorem simplexBody_convex : Convex ℝ (simplexBody κ) := by
  intro u hu v hv a b ha hb eq
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),?_⟩
  change (∑ i, (a * u i + b * v i)) ≤ 1
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hu.2),mul_nonneg hb (sub_nonneg.mpr hv.2)]

theorem simplexInside_open : IsOpen (simplexInside κ) := by
  change IsOpen ({v : κ → ℝ | ∀ i,0<v i} ∩ {v | ∑ i,v i<1})
  apply IsOpen.inter
  · simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · exact isOpen_lt (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const

theorem simplexBody_interior : interior (simplexBody κ)=simplexInside κ := by
  apply Set.Subset.antisymm
  · intro v hv
    obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
    let h := r/2
    have pos : 0<h := half_pos hr
    have m : (fun i => v i-h)∈Metric.ball v r := by
      apply (dist_pi_lt_iff hr).mpr
      intro i
      rw [Real.dist_eq,show v i-h-v i= -h by ring,abs_neg,abs_of_pos pos]
      exact half_lt_self hr
    have p : (fun i => v i+h)∈Metric.ball v r := by
      apply (dist_pi_lt_iff hr).mpr
      intro i
      rw [Real.dist_eq,show v i+h-v i=h by ring,abs_of_pos pos]
      exact half_lt_self hr
    have minus := inside m
    have plus := (inside p).2
    refine ⟨fun i => by linarith [minus.1 i],?_⟩
    cases isEmpty_or_nonempty κ with
    | inl empty =>
      letI := empty
      simp
    | inr nonempty =>
      letI := nonempty
      have hc : 0<(Fintype.card κ:ℝ) := by exact_mod_cast Fintype.card_pos
      change (∑ i, (v i + h)) ≤ 1 at plus
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at plus
      linarith [mul_pos hc pos]
  · exact interior_maximal (fun _ h => ⟨fun i => (h.1 i).le,h.2.le⟩) simplexInside_open

theorem simplexBody_full : (interior (simplexBody κ)).Nonempty := by
  let r : ℝ := ((Fintype.card κ:ℝ)+1)⁻¹
  have pos : 0<r := by dsimp [r]; positivity
  have eq : ((Fintype.card κ:ℝ)+1)*r=1 := mul_inv_cancel₀ (by positivity)
  rw [simplexBody_interior]
  refine ⟨fun _ => r,fun _ => pos,?_⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  nlinarith

theorem simplexBody_frontier (v : κ → ℝ) (h : v∈simplexBody κ) :
    v∈frontier (simplexBody κ) ↔ (∃ i,v i=0) ∨ ∑ i,v i=1 := by
  rw [← closure_sdiff_interior,simplexBody_closed.closure_eq,simplexBody_interior]
  change (v∈simplexBody κ ∧ ¬((∀ i,0<v i) ∧ ∑ i,v i<1)) ↔ _
  constructor
  · rintro ⟨_,bad⟩
    by_cases eq : ∑ i,v i=1
    · exact Or.inr eq
    · left
      by_contra! nz
      exact bad ⟨fun i => lt_of_le_of_ne (h.1 i) (Ne.symm (nz i)),lt_of_le_of_ne h.2 eq⟩
  · rintro (⟨i,hi⟩|sum)
    · exact ⟨h,fun good => (ne_of_gt (good.1 i)) hi⟩
    · exact ⟨h,fun good => (ne_of_lt good.2) sum⟩

section Coordinates

variable (s : Finset ι) (a : ι) (ha : a∈s)

local notation "J" => Subtype (fun i : ι => i ∈ s.erase a)

def «omit» (w : face s) (j : J) := weight w.val j.val

theorem omit_sum (w : face s) : (∑ j : J,«omit» s a w j)+weight w.val a=1 := by
  have sub : ∑ i∈s,weight w.val i=1 := by
    calc
      _ = ∑ i,weight w.val i := Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => w.property i hi)
      _ = 1 := w.val.property
  change (∑ j : J,weight w.val j.val)+weight w.val a=1
  rw [Finset.sum_coe_sort]
  by_cases h : a ∈ s
  · rw [Finset.sum_erase_add _ _ h]
    exact sub
  · rw [Finset.erase_eq_of_notMem h,w.property a h,add_zero]
    exact sub

theorem omit_mem (w : face s) : «omit» s a w∈simplexBody J :=
  ⟨fun j => (w.val.val j.val).property.1,by
    have h : 0 ≤ weight w.val a := (w.val.val a).property.1
    linarith [omit_sum s a w]⟩

def restore (v : J → ℝ) (i : ι) : ℝ :=
  if i=a then 1-∑ j,v j else if h : i∈s.erase a then v ⟨i,h⟩ else 0

theorem restore_at (v : J → ℝ) : restore s a v a=1-∑ j,v j := if_pos rfl

theorem restore_kept (v : J → ℝ) (j : J) : restore s a v j.val=v j := by
  simp [restore,(Finset.mem_erase.mp j.property).1,j.property]

include ha in
theorem restore_outside (v : J → ℝ) (i : ι) (h : i∉s) : restore s a v i=0 := by
  have ne : i≠a := fun eq => h (eq.symm ▸ ha)
  have miss : i∉s.erase a := fun hi => h (Finset.mem_of_mem_erase hi)
  simp [restore,ne,miss]

theorem restore_sum (v : J → ℝ) : ∑ i,restore s a v i=1 := by
  have outside (i : ι) (hi : i ∉ insert a (s.erase a)) : restore s a v i = 0 := by
    have ne : i ≠ a := fun eq => hi (Finset.mem_insert.mpr (Or.inl eq))
    have miss : i ∉ s.erase a := fun h => hi (Finset.mem_insert_of_mem h)
    simp [restore,ne,miss]
  have erased : a ∉ s.erase a := fun h => (Finset.mem_erase.mp h).1 rfl
  rw [← Finset.sum_subset (Finset.subset_univ (insert a (s.erase a)))
    (fun i _ hi => outside i hi),Finset.sum_insert erased,restore_at]
  have kept : ∑ i∈s.erase a,restore s a v i=∑ j : J,v j := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl (fun j _ => restore_kept s a v j)
  rw [kept]
  ring

theorem restore_nonnegative (v : simplexBody J) (i : ι) : 0≤restore s a v.val i := by
  by_cases eq : i=a
  · subst i
    rw [restore_at]
    exact sub_nonneg.mpr v.property.2
  · by_cases mem : i∈s.erase a
    · rw [show restore s a v.val i=v.val ⟨i,mem⟩ from restore_kept s a v.val ⟨i,mem⟩]
      exact v.property.1 _
    · simp [restore,eq,mem]

def restoreFace (v : simplexBody J) : face s := by
  let u (i : ι) := restore s a v.val i
  have pos (i : ι) : 0≤u i := restore_nonnegative s a v i
  have sum : ∑ i,u i=1 := restore_sum s a v.val
  have le (i : ι) : u i≤1 := (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)).trans_eq sum
  exact ⟨⟨fun i => ⟨u i,pos i,le i⟩,sum⟩,fun i hi => restore_outside s a ha v.val i hi⟩

theorem restore_continuous (i : ι) : Continuous (fun v : simplexBody J => restore s a v.val i) := by
  by_cases eq : i=a
  · subst i
    simp only [restore_at]
    exact continuous_const.sub (continuous_finset_sum _ fun j _ => (continuous_apply j).comp continuous_subtype_val)
  · by_cases mem : i∈s.erase a
    · simp only [restore,if_neg eq,dif_pos mem]
      exact (continuous_apply _).comp continuous_subtype_val
    · simpa only [restore,if_neg eq,dif_neg mem] using
        (continuous_const : Continuous (fun _ : simplexBody J => (0 : ℝ)))

/-- Omit the named vertex and recover it by the sum equation; all other
inactive coordinates remain identically zero. -/
def face_body_equiv : face s ≃ₜ simplexBody J where
  toFun w := ⟨«omit» s a w,omit_mem s a w⟩
  invFun := restoreFace s a ha
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change restore s a («omit» s a w) i=weight w.val i
    by_cases eq : i=a
    · subst i
      rw [restore_at]
      linarith [omit_sum s a w]
    · by_cases mem : i∈s
      · exact restore_kept s a _ ⟨i,Finset.mem_erase.mpr ⟨eq,mem⟩⟩
      · rw [restore_outside s a ha _ i mem,w.property i mem]
  right_inv v := by
    apply Subtype.ext
    funext j
    exact restore_kept s a v.val j
  continuous_toFun := by
    have coord (j : J) : Continuous (fun w : face s => «omit» s a w j) :=
      (weight_continuous j.val).comp
        (continuous_subtype_val : Continuous (fun w : face s => w.val))
    have hc : Continuous (fun w : face s => «omit» s a w) := continuous_pi coord
    exact hc.subtype_mk (fun w => omit_mem s a w)
  continuous_invFun := ((continuous_pi fun i => (restore_continuous s a i).subtype_mk _).subtype_mk _).subtype_mk _

include ha in
theorem boundary_iff_frontier (w : face s) :
    w∈boundary s ↔ «omit» s a w∈frontier (simplexBody J) := by
  rw [simplexBody_frontier _ (omit_mem s a w)]
  constructor
  · rintro ⟨i,hi,hzero⟩
    by_cases eq : i=a
    · subst i
      right
      linarith [omit_sum s a w]
    · exact Or.inl ⟨⟨i,Finset.mem_erase.mpr ⟨eq,hi⟩⟩,hzero⟩
  · rintro (⟨i,hi⟩|eq)
    · exact ⟨i.val,Finset.mem_of_mem_erase i.property,hi⟩
    · exact ⟨a,ha,by linarith [omit_sum s a w]⟩

end Coordinates

/-- The domain and its boundary are carried simultaneously to the ordinary
Euclidean disk and sphere, in dimension exactly the number of coordinates. -/
theorem body_disk_coordinates (κ : Type*) [Fintype κ] :
    ∃ e : (κ → ℝ) ≃ₜ CriticalEmbedding.E (Fintype.card κ),
      e '' simplexBody κ=Metric.closedBall 0 1 ∧ e '' frontier (simplexBody κ)=Metric.sphere 0 1 := by
  let V := CriticalEmbedding.E (Fintype.card κ)
  let T : (κ → ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V,CriticalEmbedding.E,Module.finrank_pi])
  let h := T.toHomeomorph
  let D : Set V := h '' simplexBody κ
  have compact : IsCompact D := simplexBody_compact.image h.continuous
  have conv : Convex ℝ D := simplexBody_convex.linear_image T.toLinearMap
  have ne : (interior D).Nonempty := by
    rw [show interior D=h '' interior (simplexBody κ) from (h.image_interior _).symm]
    exact simplexBody_full.image h
  obtain ⟨g,_,disk,sphere⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall conv ne compact.isBounded
  rw [compact.isClosed.closure_eq] at disk
  refine ⟨h.trans g,?_,?_⟩
  · change (g ∘ h) '' simplexBody κ=_
    exact (Set.image_comp g h _).trans disk
  · change (g ∘ h) '' frontier (simplexBody κ)=_
    rw [Set.image_comp,h.image_frontier]
    exact sphere

abbrev Disk (m : ℕ) := ↥(Metric.closedBall (0 : CriticalEmbedding.E m) 1)
abbrev Sphere (m : ℕ) := ↥(Metric.sphere (0 : CriticalEmbedding.E m) 1)

def diskPoint {m : ℕ} (u : Sphere m) : Disk m := ⟨u.val,Metric.sphere_subset_closedBall u.property⟩

/-- Ordinary Euclidean sphere extensions, up to the last admissible disk.
For dimension zero this explicitly supplies a point of the target. -/
def DiskExtensions (d : ℕ) (X : Type*) [TopologicalSpace X] :=
  ∀ m,m≤d → ∀ f : C(Sphere m,X),∃ F : C(Disk m,X),∀ z,F (diskPoint z)=f z

/-- Convert actual disk extensions into every named simplex extension in the
material closed-cover construction. The empty named face has empty domain. -/
theorem fillsFaces_of_diskExtensions {k : ℕ} (hk : 0<k) (fill : DiskExtensions (k-1) X) : FillsFaces (Fin k) X := by
  classical
  intro s f
  by_cases ne : s.Nonempty
  · let a := ne.choose
    have ha : a∈s := ne.choose_spec
    let J := ↥(s.erase a)
    let m := Fintype.card J
    have fee : m≤k-1 := by
      have max := Finset.card_le_univ s
      have count : m=s.card-1 := by simp [m,J,Finset.card_erase_of_mem ha]
      simp only [Fintype.card_fin] at max
      omega
    obtain ⟨e,hd,hb⟩ := body_disk_coordinates J
    let b : face s ≃ₜ simplexBody J := face_body_equiv s a ha
    have ed (v : J → ℝ) : e v∈Metric.closedBall 0 1 ↔ v∈simplexBody J := by
      rw [← hd,e.injective.mem_set_image]
    have eb (v : J → ℝ) : e v∈Metric.sphere 0 1 ↔ v∈frontier (simplexBody J) := by
      rw [← hb,e.injective.mem_set_image]
    let forward (u : face s) : Disk m := ⟨e (b u).val,(ed _).mpr (b u).property⟩
    have cf : Continuous forward := (e.continuous.comp (continuous_subtype_val.comp b.continuous)).subtype_mk _
    let backBody (z : Sphere m) : simplexBody J :=
      ⟨e.symm z.val,(ed _).mp (by simpa only [e.apply_symm_apply] using Metric.sphere_subset_closedBall z.property)⟩
    let back (z : Sphere m) : boundary s := ⟨b.symm (backBody z),(boundary_iff_frontier s a ha _).mpr (by
      have h := (eb (e.symm z.val)).mp (by simpa only [e.apply_symm_apply] using z.property)
      change (b (b.symm (backBody z))).val∈frontier (simplexBody J)
      simpa only [b.apply_symm_apply] using h)⟩
    have cb : Continuous back := (b.symm.continuous.comp ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
    obtain ⟨F,edge⟩ := fill m fee (f.comp ⟨back,cb⟩)
    refine ⟨F.comp ⟨forward,cf⟩,fun w => ?_⟩
    let z : Sphere m := ⟨(forward w.val).val,(eb _).mpr ((boundary_iff_frontier s a ha w.val).mp w.property)⟩
    have id : back z=w := by
      apply Subtype.ext
      change b.symm (backBody z)=w.val
      apply b.injective
      rw [b.apply_symm_apply]
      exact Subtype.ext (e.symm_apply_apply _)
    exact (edge z).trans (congrArg f id)
  · have no (w : face s) : False := ne (nonempty_of_mem_face w.property)
    exact ⟨⟨fun w => (no w).elim,continuous_iff_continuousAt.mpr (fun w => (no w).elim)⟩,
      fun w => (no w.val).elim⟩

/-- A concrete free nullhomotopy of each ordinary sphere. Its dimension is
`m-1`; the empty sphere at `m=0` carries the nonemptiness condition. -/
def SphereNullhomotopies (d : ℕ) (X : Type*) [TopologicalSpace X] :=
  ∀ m,m≤d → ∀ f : C(Sphere m,X),∃ x : X,∃ H : C(unitInterval × Sphere m,X),
    (∀ u,H (0,u)=f u) ∧ ∀ u,H (1,u)=x

/-- Contractibility of maps from these spheres is invariant under an actual
homotopy equivalence. In particular it can be transferred from genuine
material paths to their ambient open parameter fiber. -/
theorem sphereNullhomotopies_iff_homotopic {d : ℕ} :
    SphereNullhomotopies d X ↔ ∀ m,m≤d → ∀ f : C(Sphere m,X),∃ x : X,f.Homotopic (ContinuousMap.const _ x) := by
  constructor
  · intro h m hm f
    obtain ⟨x,H,first,last⟩ := h m hm f
    exact ⟨x,⟨{toContinuousMap := H,map_zero_left := first,map_one_left := last}⟩⟩
  · intro h m hm f
    obtain ⟨x,⟨H⟩⟩ := h m hm f
    exact ⟨x,H.toContinuousMap,H.map_zero_left,H.map_one_left⟩

theorem sphereNullhomotopies_of_equiv {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (h : SphereNullhomotopies d Y) : SphereNullhomotopies d X := by
  apply sphereNullhomotopies_iff_homotopic.mpr
  intro m hm f
  obtain ⟨y,hy⟩ := sphereNullhomotopies_iff_homotopic.mp h m hm (e.toFun.comp f)
  have start : f.Homotopic (e.invFun.comp (e.toFun.comp f)) := e.left_inv.symm.comp (ContinuousMap.Homotopic.refl f)
  have finish : (e.invFun.comp (e.toFun.comp f)).Homotopic (ContinuousMap.const _ (e.invFun y)) :=
    (ContinuousMap.Homotopic.refl e.invFun).comp hy
  exact ⟨e.invFun y,start.trans finish⟩

/-- A sphere nullhomotopy fills the whole disk. The inner half disk is
constant, so the formula never normalizes the zero vector. -/
theorem diskExtensions_of_nullhomotopies {d : ℕ} (null : SphereNullhomotopies d X) : DiskExtensions d X := by
  intro m dim f
  obtain ⟨x,H,h0,h1⟩ := null m dim f
  let r (u : Disk m) := ‖u.val‖
  have cr : Continuous r := continuous_subtype_val.norm
  have le (u : Disk m) : r u≤1 := by simpa only [r,Metric.mem_closedBall,dist_zero_right] using u.property
  let U : Bool → Set (Disk m) := Bool.rec {u | r u≤1/2} {u | 1/2≤r u}
  have cover (u : Disk m) : ∃ i,u∈U i := by
    rcases le_total (r u) (1/2) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have op (i : Bool) : IsClosed (U i) := by
    cases i
    · exact isClosed_le cr continuous_const
    · exact isClosed_le continuous_const cr
  have half_le (u : U true) : (1 : ℝ) / 2 ≤ r u.val := u.property
  have outer_pos (u : U true) : 0 < r u.val :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (half_le u)
  have outer_cont : Continuous (fun u : U true => r u.val) :=
    cr.comp continuous_subtype_val
  let radius (u : U true) : unitInterval :=
    ⟨2*(1-r u.val),by constructor <;> linarith [half_le u,le u.val]⟩
  let direction (u : U true) : Sphere m := ⟨(r u.val)⁻¹ • u.val.val,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (outer_pos u))]
    exact inv_mul_cancel₀ (outer_pos u).ne'⟩
  have ct : Continuous radius := (continuous_const.mul (continuous_const.sub outer_cont)).subtype_mk _
  have cd : Continuous direction := ((outer_cont.inv₀ (fun u => (outer_pos u).ne')).smul
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let piece (i : Bool) : C(↥(U i), X) :=
    Bool.rec (motive := fun j => C(↥(U j), X))
      (ContinuousMap.const (↥(U false)) x)
      (H.comp ⟨fun u : ↥(U true) => (radius u,direction u),ct.prodMk cd⟩) i
  have meet (u : Disk m) (hl : u∈U false) (hr : u∈U true) : piece true ⟨u,hr⟩=x := by
    have eq : radius ⟨u,hr⟩=1 := Subtype.ext (by change 2*(1-r u)=1; linarith [show r u≤1/2 from hl,show 1/2≤r u from hr])
    change H (radius _,direction _)=x
    rw [eq]
    exact h1 _
  obtain ⟨F,edge⟩ := paste_closed U op cover piece (by
    intro u i j hi hj
    cases i <;> cases j
    · rfl
    · exact (meet u hi hj).symm
    · exact meet u hj hi
    · rfl)
  refine ⟨F,fun z => ?_⟩
  have rz : r (diskPoint z)=1 := mem_sphere_zero_iff_norm.mp z.property
  have inU : diskPoint z∈U true := show (1:ℝ)/2≤r (diskPoint z) by rw [rz]; norm_num
  have ct0 : radius ⟨diskPoint z,inU⟩=0 := Subtype.ext (by change 2*(1-r (diskPoint z))=0; rw [rz]; ring)
  have cd0 : direction ⟨diskPoint z,inU⟩=z := Subtype.ext (by change (r (diskPoint z))⁻¹ • z.val=z.val; simp [rz])
  rw [edge _ true inU]
  change H (radius _,direction _)=f z
  rw [ct0,cd0,h0]

section Material

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] [T2Space M] {lo hi : ℝ}
local notation "Slab" => M × Icc lo hi

/-- The section theorem used at TeX 1557 on the actual material slow slab.
The sole connectivity input contracts spheres of dimensions at most `n` in
each original fiber. There is no extra cover, triangulation, or simplex datum. -/
theorem material_section_of_sphere_nullhomotopies (ord : lo≤hi) (O : Set (Slab×X)) (op : IsOpen O)
    (null : ∀ y : Slab,SphereNullhomotopies (n+1) {x : X // (y,x)∈O}) :
    ∃ F : C(Slab,X),∀ y,(y,F y)∈O := by
  apply material_section_of_face_fillings (n := n) ord O op
  intro y
  exact fillsFaces_of_diskExtensions (k := n + 2) (by omega)
    (diskExtensions_of_nullhomotopies (null y))

end Material

#print axioms face_body_equiv
#print axioms body_disk_coordinates
#print axioms fillsFaces_of_diskExtensions
#print axioms diskExtensions_of_nullhomotopies
#print axioms material_section_of_sphere_nullhomotopies
end CriticalEmbedding.Coefficients.ColorCarrier
