import CriticalEmbedding.Coefficients.NativeRelativeHurewiczDisks

/-! # Radial representatives in the genuine mapping-path fiber

A relative disk gives a sphere of actual paths from the subspace to
its center value. A contraction of that sphere through paths produces
a relative deformation of the original disk. Joint continuity in the
homotopy parameter is obtained by coning into a continuous-map space.
-/
noncomputable section
open Set Metric Function Filter
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] [LocallyCompactSpace T]
variable {m d : ℕ} {A : Set X} {b : X}

theorem ray_continuous : Continuous (fun p : Sphere m × unitInterval => ray p.1 p.2) :=
  scalarDisk_continuous.comp ((revI_cont.comp continuous_snd).prodMk
    ((continuous_subtype_val.subtype_mk (fun s : Sphere m => (diskPoint s).property) :
        Continuous (diskPoint (m := m))).comp continuous_fst))

/-- The old disk itself is recovered from the radial evaluation of this
specific path sphere. Its common endpoint is its actual center value. -/
def diskPaths (f : C(Disk m,X)) (rim : ∀ s,f (diskPoint s)∈A) : C(Sphere m,PathFiber A (f (origin m))) :=
  pathFamily ⟨fun p => f (ray p.1 p.2),f.continuous.comp ray_continuous⟩
    (fun s => by change f (ray s 0)∈A; simpa only [ray,revI_zero,scalarDisk_one] using rim s)
    (fun s => by change f (ray s 1)=_; rw [ray,revI_one,scalarDisk_zero])

/-- Form geometric cones on a continuous family in a single target.
All common endpoints are preserved as actual center values; no local
or parameter-wise choice of a disk filling occurs. -/
theorem joint_cones (p : C(T × Sphere m,PathFiber A b)) :
    ∃ F : C(T × Disk m,X),(∀ z,F (z,origin m)=b) ∧ ∀ z s t,F (z,ray s t)=(p (z,s)).val t := by
  let value : C((Sphere m × unitInterval) × T,X) :=
    ⟨fun q => (p (q.2,q.1.1)).val q.1.2,
      continuous_eval.comp ((continuous_subtype_val.comp (p.continuous.comp (continuous_snd.prodMk
        (continuous_fst.comp continuous_fst)))).prodMk (continuous_snd.comp continuous_fst))⟩
  let fixed := (ContinuousMap.const T b)
  let h : C(Sphere m,PathFiber (univ : Set C(T,X)) fixed) :=
    pathFamily value.curry (fun _ => mem_univ _) (fun s => by
      apply ContinuousMap.ext
      intro z
      exact (p (z,s)).property.2)
  obtain ⟨«D»,center,radii⟩ := cone_of_paths h
  let F : C(T × Disk m,X) := ⟨fun z => «D» z.2 z.1,continuous_eval.comp
    ((«D».continuous.comp continuous_snd).prodMk continuous_fst)⟩
  exact ⟨F,fun z => congrArg (fun g : C(T,X) => g z) center,
    fun z s t => congrArg (fun g : C(T,X) => g z) (radii s t)⟩

private def radiusTime (v : Disk m) : unitInterval := ⟨1-‖v.val‖,by
  have upper : ‖v.val‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
  constructor <;> linarith [norm_nonneg v.val]⟩

private theorem radiusTime_cont : Continuous (radiusTime (m := m)) :=
  (continuous_const.sub continuous_subtype_val.norm).subtype_mk (fun v : Disk m => (radiusTime v).property)

private theorem radiusTime_ray (s : Sphere m) (t : unitInterval) : radiusTime (ray s t)=t := by
  apply Subtype.ext
  change 1-‖(ray s t).val‖=(t:ℝ)
  rw [ray_norm]
  ring

private theorem radiusTime_side (s : Sphere m) : radiusTime (diskPoint s)=0 := by
  apply Subtype.ext
  change 1-‖s.val‖=0
  rw [mem_sphere_zero_iff_norm.mp s.property,sub_self]

/-- Nullhomotopy of the actual radial sphere suffices to push the given
disk into the subspace, fixing its boundary pointwise at the end of the
construction. This transfers a homotopy-group relation back to the disk
with its original trace. -/
theorem disk_contraction_of_radial_null (f : C(Disk m,X)) (rim : ∀ s,f (diskPoint s)∈A)
    (p : PathFiber A (f (origin m)))
    (null : (diskPaths f rim).Homotopic (ContinuousMap.const _ p)) :
    ∃ H : C(unitInterval × Disk m,X),(∀ v,H (0,v)=f v) ∧ (∀ v,H (1,v)∈A) ∧
      ∀ t s,H (t,diskPoint s)=f (diskPoint s) := by
  obtain ⟨H⟩ := null
  obtain ⟨F,center,rad⟩ := joint_cones H.toContinuousMap
  have top (v : Disk m) : F (1,v)=p.val (radiusTime v) := by
    obtain ⟨a,rfl⟩ := parameterize_onto m v
    cases a with
    | inl _ =>
      change F (1,origin m)=p.val (radiusTime (origin m))
      rw [center,show radiusTime (origin m)=1 from Subtype.ext (by simp [radiusTime,origin]),p.property.2]
    | inr z =>
      change F (1,ray z.1 z.2)=p.val (radiusTime (ray z.1 z.2))
      rw [radiusTime_ray]
      exact (rad 1 z.1 z.2).trans
        (congrArg (fun q : PathFiber A (f (origin m)) => q.val z.2) (H.apply_one z.1))
  have bottom (v : Disk m) : F (0,v)=f v := by
    obtain ⟨a,rfl⟩ := parameterize_onto m v
    cases a with
    | inl _ => exact center _
    | inr z =>
      change F (0,ray z.1 z.2)=_
      exact (rad 0 z.1 z.2).trans
        (congrArg (fun q : PathFiber A (f (origin m)) => q.val z.2) (H.apply_zero z.1))
  have edge (t : unitInterval) (s : Sphere m) : F (t,diskPoint s)∈A := by
    have r := rad t s 0
    rw [show ray s 0=diskPoint s by simp [ray]] at r
    rw [r]
    exact (H (t,s)).property.1
  let after : C(Disk m × unitInterval,X) :=
    ⟨fun z => p.val (revI z.2*radiusTime z.1),p.val.continuous.comp
      ((revI_cont.comp continuous_snd).mul (radiusTime_cont.comp continuous_fst))⟩
  let before := F.comp (⟨Prod.swap,continuous_swap⟩ : C(Disk m × unitInterval,unitInterval × Disk m))
  have meet (v : Disk m) : before (v,1)=after (v,0) := by
    change F (1,v)=p.val (revI 0*radiusTime v)
    rw [revI_zero,one_mul,top]
  let G := (stitch before after meet).comp (⟨Prod.swap,continuous_swap⟩ : C(unitInterval × Disk m,Disk m × unitInterval))
  apply fix_boundary A f G
  · intro v
    exact (stitch_zero before after meet v).trans (bottom v)
  · intro v
    have endG := stitch_one before after meet v
    change G (1,v)=p.val (revI 1*radiusTime v) at endG
    rw [endG,revI_one,zero_mul]
    exact p.property.1
  · intro t s
    change (if (t:ℝ)≤1/2 then before (diskPoint s,firstTime t) else after (diskPoint s,lastTime t))∈A
    split
    · exact edge _ s
    · change p.val (revI (lastTime t)*radiusTime (diskPoint s))∈A
      rw [radiusTime_side,mul_zero]
      exact p.property.1

/-- Pair connectivity through a range is equivalent to sphere
nullhomotopy in each actual path fiber. Both directions are given
by explicit continuous disk and path maps. -/
theorem relative_disks_iff_path_spheres (A : Set X) (d : ℕ) :
    RelativeDiskContractions d A ↔ ∀ b : X,SphereNullhomotopies d (PathFiber A b) := by
  refine ⟨fun h b => pathFiber_of_relative_disks b h,?_⟩
  intro fibers m fee f rim
  obtain ⟨p,hp⟩ := sphereNullhomotopies_iff_homotopic.mp (fibers (f (origin m))) m fee (diskPaths f rim)
  obtain ⟨H,start,stop,edge⟩ := disk_contraction_of_radial_null f rim p hp
  exact ⟨H,start,stop,fun t s => by rw [edge]; exact rim s⟩

section ChangeCenter

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
variable (seg : C((Y×Y)×unitInterval,Y))
  (zero : ∀ a c,seg ((a,c),0)=a) (one : ∀ a c,seg ((a,c),1)=c)
  (σ : C(Y,X))

/-- Start at a moving point of the subspace, travel in the given cell
to its nominated center, and follow the indicated tail to the common
endpoint. Every path in the family has that same endpoint. -/
def routeFamily {U : Type*} [TopologicalSpace U] (v c : C(U,Y)) (enters : ∀ u,σ (v u)∈A)
    (tail : C(U×unitInterval,X)) («begin» : ∀ u,tail (u,0)=σ (c u)) (stop : ∀ u,tail (u,1)=b) :
    C(U,PathFiber A b) :=
  let first : C(U×unitInterval,X) :=
    σ.comp (seg.comp ⟨fun p => ((v p.1,c p.1),p.2),
      ((v.continuous.comp continuous_fst).prodMk (c.continuous.comp continuous_fst)).prodMk continuous_snd⟩)
  let same (u : U) : first (u,1)=tail (u,0) := (congrArg σ (one _ _)).trans («begin» u).symm
  pathFamily (stitch first tail same)
    (fun u => by rw [stitch_zero]; change σ (seg ((v u,c u),0))∈A; rw [zero]; exact enters u)
    (fun u => (stitch_one first tail same u).trans (stop u))

/-- The same construction with a fixed center and a single chosen
path from its image to the common endpoint. -/
def cellRoute (v : C(Z,Y)) (enters : ∀ z,σ (v z)∈A) (c : Y) (p : Path (σ c) b) :
    C(Z,PathFiber A b) :=
  routeFamily seg zero one σ v (ContinuousMap.const _ c) enters
    (p.toContinuousMap.comp (ContinuousMap.snd : C(Z × unitInterval,unitInterval)))
    (fun _ => p.source) (fun _ => p.target)

theorem routeFamily_value {U : Type*} [TopologicalSpace U] (v c : C(U,Y)) (enters : ∀ u,σ (v u)∈A)
    (tail : C(U×unitInterval,X)) («begin» : ∀ u,tail (u,0)=σ (c u)) (stop : ∀ u,tail (u,1)=b)
    (u : U) (t : unitInterval) :
    ((routeFamily seg zero one σ v c enters tail «begin» stop u).val t)=
      if (t:ℝ)≤1/2 then σ (seg ((v u,c u),firstTime t)) else tail (u,lastTime t) := rfl

/-- A homotopy with fixed endpoints of the tail gives a homotopy of
the entire routed boundary family, preserving its starting point. -/
theorem change_tail (v : C(Z,Y)) (enters : ∀ z,σ (v z)∈A) (c : Y) (p q : Path (σ c) b)
    (paths : p.Homotopic q) :
    (cellRoute seg zero one σ v enters c p).Homotopic (cellRoute seg zero one σ v enters c q) := by
  obtain ⟨K⟩ := paths
  let tail : C((unitInterval×Z)×unitInterval,X) :=
    K.toContinuousMap.comp ⟨fun u => (u.1.1,u.2),(continuous_fst.comp continuous_fst).prodMk continuous_snd⟩
  let H := routeFamily seg zero one σ (v.comp (ContinuousMap.snd : C(unitInterval × Z,Z)))
    (ContinuousMap.const _ c)
    (fun u => enters u.2) tail (fun u => K.source u.1) (fun u => K.target u.1)
  refine ⟨{toContinuousMap := H,map_zero_left := ?_,map_one_left := ?_}⟩
  · intro z
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change (if (t:ℝ)≤1/2 then _ else K (0,lastTime t))=(if (t:ℝ)≤1/2 then _ else p (lastTime t))
    have h0 : K (0,lastTime t)=p (lastTime t) := K.map_zero_left _
    rw [h0] <;> rfl
  · intro z
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change (if (t:ℝ)≤1/2 then _ else K (1,lastTime t))=(if (t:ℝ)≤1/2 then _ else q (lastTime t))
    have h1 : K (1,lastTime t)=q (lastTime t) := K.map_one_left _
    rw [h1] <;> rfl

/-- In a simply connected large space the chosen center and its tail may
both change. This is one homotopy on the entire set of boundary points,
even when their images in A vary. -/
theorem change_center [SimplyConnectedSpace X] (v : C(Z,Y)) (enters : ∀ z,σ (v z)∈A)
    (a c : Y) (p : Path (σ a) b) (q : Path (σ c) b) :
    (cellRoute seg zero one σ v enters a p).Homotopic (cellRoute seg zero one σ v enters c q) := by
  let center : C(unitInterval,Y) := seg.comp ⟨fun t => ((a,c),t),continuous_const.prodMk continuous_id⟩
  let leg : C(unitInterval×unitInterval,X) := σ.comp (seg.comp ⟨fun u => ((center u.1,c),u.2),
    ((center.continuous.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd⟩)
  let last := q.toContinuousMap.comp (ContinuousMap.snd : C(unitInterval × unitInterval,unitInterval))
  have meet (t : unitInterval) : leg (t,1)=last (t,0) := (congrArg σ (one _ _)).trans q.source.symm
  let tail := stitch leg last meet
  have initial (t : unitInterval) : tail (t,0)=σ (center t) :=
    (stitch_zero leg last meet t).trans (congrArg σ (zero _ _))
  have final (t : unitInterval) : tail (t,1)=b := (stitch_one leg last meet t).trans q.target
  let u : Path (σ a) b := ⟨tail.comp ⟨fun t => (0,t),continuous_const.prodMk continuous_id⟩,
    (initial 0).trans (congrArg σ (zero _ _)),final 0⟩
  let w : Path (σ c) b := ⟨tail.comp ⟨fun t => (1,t),continuous_const.prodMk continuous_id⟩,
    (initial 1).trans (congrArg σ (one _ _)),final 1⟩
  let run := routeFamily seg zero one σ (v.comp (ContinuousMap.snd : C(unitInterval × Z,Z)))
    (center.comp (ContinuousMap.fst : C(unitInterval × Z,unitInterval)))
    (fun z => enters z.2) (tail.comp ⟨fun z : (unitInterval×Z)×unitInterval => (z.1.1,z.2),
      (continuous_fst.comp continuous_fst).prodMk continuous_snd⟩) (fun z => initial z.1) (fun z => final z.1)
  have mid : (cellRoute seg zero one σ v enters a u).Homotopic (cellRoute seg zero one σ v enters c w) := by
    refine ⟨{toContinuousMap := run,map_zero_left := ?_,map_one_left := ?_}⟩
    · intro z
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change (if (t:ℝ)≤1/2 then σ (seg ((v z,center 0),firstTime t)) else tail (0,lastTime t))=_
      rw [show center 0=a from zero _ _]
      rfl
    · intro z
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change (if (t:ℝ)≤1/2 then σ (seg ((v z,center 1),firstTime t)) else tail (1,lastTime t))=_
      rw [show center 1=c from one _ _]
      rfl
  exact ((change_tail seg zero one σ v enters a p u (SimplyConnectedSpace.paths_homotopic p u)).trans mid).trans
    (change_tail seg zero one σ v enters c w q (SimplyConnectedSpace.paths_homotopic w q))

end ChangeCenter

section Simplex

open SingularCone Convexity

def joinSimplex (m : ℕ) : C((Dom m×Dom m)×unitInterval,Dom m) := by
  let a (z : (Dom m×Dom m)×unitInterval) (i : Fin m) :=
    (1-(z.2:ℝ))*z.1.1.weights i+(z.2:ℝ)*z.1.2.weights i
  have nn (z) (i) : 0≤a z i := add_nonneg (mul_nonneg (sub_nonneg.mpr z.2.property.2) (z.1.1.weights_nonneg i))
    (mul_nonneg z.2.property.1 (z.1.2.weights_nonneg i))
  have total (z) : ∑ i,a z i=1 := by
    simp only [a,Finset.sum_add_distrib,← Finset.mul_sum,z.1.1.total_of_fintype,z.1.2.total_of_fintype,mul_one]
    ring
  refine ⟨fun z => simplexOf (a z) (nn z) (total z),?_⟩
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  have t : Continuous (fun z : (Dom m×Dom m)×unitInterval => (z.2:ℝ)) := continuous_subtype_val.comp continuous_snd
  simp only [Function.comp_apply,simplexOf_apply,a]
  exact ((continuous_const.sub t).mul ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_fst.comp continuous_fst))).add
      (t.mul ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_snd.comp continuous_fst)))

theorem join_weight {m : ℕ} (a c : Dom m) (t : unitInterval) (i : Fin m) :
    (joinSimplex m ((a,c),t)).weights i=(1-(t:ℝ))*a.weights i+(t:ℝ)*c.weights i :=
  by simp [joinSimplex,simplexOf_apply]

theorem join_zero {m : ℕ} (a c : Dom m) : joinSimplex m ((a,c),0)=a := by
  apply StdSimplex.ext
  ext i
  rw [join_weight]
  norm_num

theorem join_one {m : ℕ} (a c : Dom m) : joinSimplex m ((a,c),1)=c := by
  apply StdSimplex.ext
  ext i
  rw [join_weight]
  norm_num

theorem join_face {m : ℕ} (i : Fin (m+1)) (a c : Dom m) (t : unitInterval) :
    faceMap i (joinSimplex m ((a,c),t))=joinSimplex (m+1) ((faceMap i a,faceMap i c),t) := by
  apply StdSimplex.ext
  ext j
  by_cases eq : j=i
  · subst j
    rw [faceMap_zero,join_weight,faceMap_zero,faceMap_zero,mul_zero,mul_zero,add_zero]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
    rw [faceMap_kept,join_weight,join_weight,faceMap_kept,faceMap_kept]

abbrev ridges (m : ℕ) := {v : Dom m // ∃ i j,i≠j ∧ v.weights i=0 ∧ v.weights j=0}

def include_rim (m : ℕ) : C(Rim m,Dom m) := ⟨Subtype.val,continuous_subtype_val⟩

def faceRidge (i : Fin (m+1)) : C(Rim m,ridges (m+1)) :=
  ⟨fun v => ⟨faceMap i v.val,by
    obtain ⟨j,hj⟩ := v.property
    exact ⟨i,i.succAbove j,(Fin.succAbove_ne _ _).symm,faceMap_zero i v.val,(faceMap_kept i v.val j).trans hj⟩⟩,
    continuous_induced_rng.2 ((faceMap i).continuous.comp continuous_subtype_val)⟩

theorem belongs_on_ridges (σ : C(Dom (m+2),X))
    (faces : ∀ i j v,σ (faceMap i (faceMap j v))∈A) (v : ridges (m+2)) : σ v.val∈A := by
  obtain ⟨i,j,ne,hi,hj⟩ := v.property
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne.symm
  let w := omitZero i v.val hi
  have z : w.weights j=0 := (omitZero_apply _ _ _ _).trans hj
  have same : faceMap i (faceMap j (omitZero j w z))=v.val := by rw [faceMap_omit,faceMap_omit]
  rw [← same]
  exact faces i j _

/-- Every face route can be compared with the restriction of one map
on the entire codimension-two skeleton. All comparisons use the same
endpoint b and the original oriented coface maps. The lower-dimensional
input is precisely the double-face conclusion of normalized_bounding_chain. -/
theorem common_ridge_routes [SimplyConnectedSpace X] (σ : C(Dom (m+2),X))
    (faces : ∀ i j v,σ (faceMap i (faceMap j v))∈A) (center : Dom (m+2)) (tail : Path (σ center) b) :
    ∃ F : C(ridges (m+2),PathFiber A b),
      ∀ (i : Fin (m+2)) (a : Dom (m+1)) (p : Path (σ (faceMap i a)) b),
        let sub := σ.comp (faceMap i)
        let clean : ∀ w : Rim (m+1),sub w.val∈A := fun w => belongs_on_ridges σ faces (faceRidge i w)
        (cellRoute (joinSimplex (m+1)) join_zero join_one sub (include_rim _) clean a p).Homotopic
          (F.comp (faceRidge i)) := by
  let v : C(ridges (m+2),Dom (m+2)) := ⟨Subtype.val,continuous_subtype_val⟩
  let F := cellRoute (joinSimplex _) join_zero join_one σ v (belongs_on_ridges σ faces) center tail
  refine ⟨F,?_⟩
  intro i a p sub clean
  let w := v.comp (faceRidge i)
  have route := change_center (joinSimplex _) join_zero join_one σ w (fun u => belongs_on_ridges _ faces (faceRidge i u))
    (faceMap i a) center p tail
  have same : cellRoute (joinSimplex (m+1)) join_zero join_one sub (include_rim _) clean a p=
      cellRoute (joinSimplex _) join_zero join_one σ w (fun u => belongs_on_ridges _ faces (faceRidge i u)) (faceMap i a) p := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change (if (t:ℝ)≤1/2 then σ (faceMap i (joinSimplex _ ((z.val,a),firstTime t))) else p (lastTime t))=
      (if (t:ℝ)≤1/2 then σ (joinSimplex _ ((faceMap i z.val,faceMap i a),firstTime t)) else p (lastTime t))
    rw [join_face]
  rw [same]
  exact route

end Simplex

#print axioms joint_cones
#print axioms disk_contraction_of_radial_null
#print axioms relative_disks_iff_path_spheres
#print axioms change_center
#print axioms common_ridge_routes
end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
