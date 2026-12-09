import CriticalEmbedding.Coefficients.NativeGenuinePathSection

/-! # Relative disks and the actual small-to-large path fiber

A sphere of paths determines a relative disk by collapsing its common final
end. A homotopy of this disk into the small space supplies a continuous disk
of paths, after prepending paths entirely in the small space on its boundary.
The boundary comparison and the radial contraction are explicit.
-/
noncomputable section
open Set Metric Function Filter
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

abbrev PathFiber (A : Set X) (b : X) := {p : C(unitInterval,X) // p 0∈A ∧ p 1=b}

/-- A relative disk can be homotoped into the subspace. Throughout the
homotopy its boundary stays in the subspace; boundary endpoints are free. -/
def RelativeDiskContractions (d : ℕ) (A : Set X) :=
  ∀ m,m≤d → ∀ u : C(Disk m,X),(∀ z : Sphere m,u (diskPoint z)∈A) →
    ∃ H : C(unitInterval × Disk m,X),(∀ v,H (0,v)=u v) ∧ (∀ v,H (1,v)∈A) ∧
      ∀ t z,H (t,diskPoint z)∈A

def origin (m : ℕ) : Disk m := ⟨0,by simp⟩

def scalarDisk {m : ℕ} (t : unitInterval) (v : Disk m) : Disk m :=
  ⟨(t:ℝ) • v.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    have h : ‖v.val‖≤1 := by simpa only [Metric.mem_closedBall,dist_zero_right] using v.property
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr h),t.property.2]⟩

theorem scalarDisk_continuous {m : ℕ} : Continuous (fun u : unitInterval × Disk m => scalarDisk u.1 u.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

@[simp] theorem scalarDisk_zero {m : ℕ} (v : Disk m) : scalarDisk 0 v=origin m := Subtype.ext (zero_smul _ _)
@[simp] theorem scalarDisk_one {m : ℕ} (v : Disk m) : scalarDisk 1 v=v := Subtype.ext (one_smul _ _)

def revI (t : unitInterval) : unitInterval := ⟨1-(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
theorem revI_cont : Continuous revI := (continuous_const.sub continuous_subtype_val).subtype_mk _
@[simp] theorem revI_zero : revI 0=1 := Subtype.ext (by norm_num [revI])
@[simp] theorem revI_one : revI 1=0 := Subtype.ext (by norm_num [revI])

def ray {m : ℕ} (s : Sphere m) (t : unitInterval) := scalarDisk (revI t) (diskPoint s)

abbrev coneCarrier (m : ℕ) := Unit ⊕ (Sphere m × unitInterval)

def parameterize {m : ℕ} : coneCarrier m → Disk m := Sum.elim (fun _ => origin m) (fun p => ray p.1 p.2)

theorem ray_norm {m : ℕ} (s : Sphere m) (t : unitInterval) : ‖(ray s t).val‖=1-(t:ℝ) := by
  have unit : ‖s.val‖=(1 : ℝ) := by simpa only [Metric.mem_sphere,dist_zero_right] using s.property
  change ‖((revI t):ℝ) • s.val‖=1-(t:ℝ)
  rw [norm_smul,Real.norm_of_nonneg (revI t).property.1,unit,mul_one] <;> rfl

theorem ray_zero_iff {m : ℕ} (s : Sphere m) (t : unitInterval) : ray s t=origin m ↔ t=1 := by
  constructor
  · intro eq
    have h : 1-(t:ℝ)=0 := (ray_norm s t).symm.trans
      ((congrArg (fun v : Disk m => ‖v.val‖) eq).trans norm_zero)
    exact Subtype.ext (by change (t:ℝ)=1; linarith)
  · rintro rfl
    simp [ray]

theorem parameterize_onto (m : ℕ) : Surjective (parameterize (m := m)) := by
  intro v
  by_cases zero : v.val=0
  · exact ⟨.inl (),Subtype.ext zero.symm⟩
  · let r := ‖v.val‖
    have pr : 0<r := norm_pos_iff.mpr zero
    have bound : r≤1 := by simpa only [r,Metric.mem_closedBall,dist_zero_right] using v.property
    let s : Sphere m := ⟨r⁻¹ • v.val,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pr)]
      exact inv_mul_cancel₀ pr.ne'⟩
    let t : unitInterval := ⟨1-r,by constructor <;> linarith⟩
    refine ⟨.inr (s,t),Subtype.ext ?_⟩
    change (1-(1-r)) • (r⁻¹ • v.val)=v.val
    rw [show 1-(1-r)=r by ring,smul_smul,mul_inv_cancel₀ pr.ne',one_smul]

theorem parameterize_quotient (m : ℕ) : Topology.IsQuotientMap (parameterize (m := m)) := by
  letI : CompactSpace (Sphere m) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have d : Continuous (diskPoint (m := m)) := continuous_subtype_val.subtype_mk _
  have radius : Continuous (fun u : Sphere m × unitInterval => ray u.1 u.2) :=
    scalarDisk_continuous.comp ((revI_cont.comp continuous_snd).prodMk (d.comp continuous_fst))
  have continuous : Continuous (parameterize (m := m)) := continuous_sum_dom.mpr ⟨continuous_const,radius⟩
  exact Topology.IsQuotientMap.of_surjective_continuous (parameterize_onto m) continuous

/-- The cone of a sphere of paths, with exact values on each radius,
including the common center and the true small boundary. -/
theorem cone_of_paths {m : ℕ} {A : Set X} {b : X} (f : C(Sphere m,PathFiber A b)) :
    ∃ F : C(Disk m,X),F (origin m)=b ∧ ∀ s t,F (ray s t)=((f s).val t) := by
  let q := parameterize (m := m)
  let val : coneCarrier m → X := Sum.elim (fun _ => b) (fun u => (f u.1).val u.2)
  have cv : Continuous val := continuous_sum_dom.mpr ⟨continuous_const,continuous_eval.comp
    ((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  have same (u v : coneCarrier m) (eq : q u=q v) : val u=val v := by
    cases u with
    | inl _ =>
      cases v with
      | inl _ => rfl
      | inr v =>
        have t := (ray_zero_iff v.1 v.2).mp eq.symm
        change b=(f v.1).val v.2
        rw [t,(f v.1).property.2]
    | inr u =>
      cases v with
      | inl _ =>
        have t := (ray_zero_iff u.1 u.2).mp eq
        change (f u.1).val u.2=b
        rw [t,(f u.1).property.2]
      | inr v =>
        have radii := congrArg (fun v : Disk m => ‖v.val‖) eq
        change ‖(ray u.1 u.2).val‖=‖(ray v.1 v.2).val‖ at radii
        rw [ray_norm,ray_norm] at radii
        have time : u.2=v.2 := Subtype.ext (by linarith)
        change (f u.1).val u.2=(f v.1).val v.2
        by_cases top : u.2=1
        · have endTime : v.2=1 := time.symm.trans top
          exact ((congrArg (fun t => (f u.1).val t) top).trans (f u.1).property.2).trans
            (((congrArg (fun t => (f v.1).val t) endTime).trans (f v.1).property.2).symm)
        · have nz : (1-(u.2:ℝ))≠0 := fun z => top (Subtype.ext (by change (u.2:ℝ)=1; linarith))
          have h := congrArg Subtype.val eq
          change (1-(u.2:ℝ)) • u.1.val=(1-(v.2:ℝ)) • v.1.val at h
          rw [← time] at h
          have point : u.1=v.1 := Subtype.ext (by
            have inv := congrArg (fun v : CriticalEmbedding.E m => (1-(u.2:ℝ))⁻¹ • v) h
            simpa only [smul_smul,inv_mul_cancel₀ nz,one_smul] using inv)
          rw [point,time]
  let F (v : Disk m) := val ((parameterize_onto m v).choose)
  have spec (u : coneCarrier m) : F (q u)=val u := same _ u (parameterize_onto m (q u)).choose_spec
  have eqn : F ∘ q=val := funext spec
  have comp : Continuous (F ∘ q) := eqn.symm ▸ cv
  have cf : Continuous F := (parameterize_quotient m).continuous_iff.mpr comp
  exact ⟨⟨F,cf⟩,spec (.inl ()),fun s t => spec (.inr (s,t))⟩


def firstTime (t : unitInterval) : unitInterval := ⟨min 1 (2*(t:ℝ)),le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩
def lastTime (t : unitInterval) : unitInterval := ⟨max 0 (2*(t:ℝ)-1),le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩
theorem firstTime_cont : Continuous firstTime := (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
theorem lastTime_cont : Continuous lastTime := (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

theorem firstTime_mid {t : unitInterval} (h : (t:ℝ)=1/2) : firstTime t=1 := Subtype.ext (by norm_num [firstTime,h])
theorem lastTime_before {t : unitInterval} (h : (t:ℝ)≤1/2) : lastTime t=0 := Subtype.ext (max_eq_left (by linarith))
@[simp] theorem firstTime_zero : firstTime 0=0 := Subtype.ext (by norm_num [firstTime])
@[simp] theorem lastTime_one : lastTime 1=1 := Subtype.ext (by norm_num [lastTime])

/-- Concatenate two moving path families at half time. This construction is
jointly continuous in all parameters, including moving relative boundaries. -/
def stitch (u v : C(Z×unitInterval,X)) (meet : ∀ z,u (z,1)=v (z,0)) : C(Z×unitInterval,X) where
  toFun p := if (p.2:ℝ)≤1/2 then u (p.1,firstTime p.2) else v (p.1,lastTime p.2)
  continuous_toFun := Continuous.if_le
    (u.continuous.comp (continuous_fst.prodMk (firstTime_cont.comp continuous_snd)))
    (v.continuous.comp (continuous_fst.prodMk (lastTime_cont.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const (fun p e => by
      rw [firstTime_mid e,lastTime_before e.le,meet])

@[simp] theorem stitch_zero (u v : C(Z×unitInterval,X)) (meet) (z : Z) : stitch u v meet (z,0)=u (z,0) := by
  change (if ((0:unitInterval):ℝ)≤1/2 then _ else _)=_
  rw [if_pos (by norm_num : ((0:unitInterval):ℝ)≤1/2),firstTime_zero]

@[simp] theorem stitch_one (u v : C(Z×unitInterval,X)) (meet) (z : Z) : stitch u v meet (z,1)=v (z,1) := by
  change (if ((1:unitInterval):ℝ)≤1/2 then _ else _)=_
  rw [if_neg (by norm_num : ¬((1:unitInterval):ℝ)≤1/2),lastTime_one]

def pathFamily {A : Set X} {b : X} (p : C(Z×unitInterval,X)) (start : ∀ z,p (z,0)∈A)
    (stop : ∀ z,p (z,1)=b) : C(Z,PathFiber A b) :=
  ⟨fun z => ⟨p.curry z,start z,stop z⟩,p.curry.continuous.subtype_mk _⟩

/-- Both halves have the same endpoint at the switch. A parameter from 0
to 1 increases the length of the initial relative boundary path. -/
def relativePrefix {m : ℕ} (H : C(unitInterval × Disk m,X)) :
    C((unitInterval × Disk m) × unitInterval,X) :=
  ⟨fun u => H (u.1.1*revI u.2,u.1.2),H.continuous.comp
    (((continuous_fst.comp continuous_fst).mul (revI_cont.comp continuous_snd)).prodMk (continuous_snd.comp continuous_fst))⟩

def radialTail {m : ℕ} (F : C(Disk m,X)) : C((unitInterval × Disk m) × unitInterval,X) :=
  ⟨fun u => F (scalarDisk (revI u.2) u.1.2),F.continuous.comp (scalarDisk_continuous.comp
    ((revI_cont.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)))⟩

def prefixTail {m : ℕ} (H : C(unitInterval × Disk m,X)) (F : C(Disk m,X)) (start : ∀ v,H (0,v)=F v) :
    C((unitInterval × Disk m) × unitInterval,X) :=
  stitch (relativePrefix H) (radialTail F) (fun u => by
    change H (u.1*revI 1,u.2)=F (scalarDisk (revI 0) u.2)
    rw [revI_one,mul_zero,revI_zero,scalarDisk_one,start])

theorem prefixTail_start {m : ℕ} (H : C(unitInterval × Disk m,X)) (F : C(Disk m,X)) (start) (s : unitInterval) (v : Disk m) :
    prefixTail H F start ((s,v),0)=H (s,v) := by
  rw [prefixTail,stitch_zero]
  change H (s*revI 0,v)=_
  rw [revI_zero,mul_one]

theorem prefixTail_stop {m : ℕ} (H : C(unitInterval × Disk m,X)) (F : C(Disk m,X)) (start) (s : unitInterval) (v : Disk m) :
    prefixTail H F start ((s,v),1)=F (origin m) := by
  rw [prefixTail,stitch_one]
  change F (scalarDisk (revI 1) v)=_
  rw [revI_one,scalarDisk_zero]

theorem prefixTail_initial_radius {m : ℕ} {A : Set X} {b : X} (f : C(Sphere m,PathFiber A b))
    (H : C(unitInterval × Disk m,X)) (F : C(Disk m,X)) (start) (rad : ∀ s t,F (ray s t)=(f s).val t)
    (s : Sphere m) (t : unitInterval) : prefixTail H F start ((0,diskPoint s),t)=(f s).val (lastTime t) := by
  by_cases h : (t:ℝ)≤1/2
  · change (if (t:ℝ)≤1/2 then _ else _)=_
    rw [if_pos h,lastTime_before h]
    change H (0*revI (firstTime t),diskPoint s)=(f s).val 0
    rw [zero_mul,start]
    simpa only [ray,revI_zero,scalarDisk_one] using rad s 0
  · change (if (t:ℝ)≤1/2 then _ else _)=_
    rw [if_neg h]
    exact rad s (lastTime t)

def blendTime (r u v : unitInterval) : unitInterval :=
  ⟨(1-(r:ℝ))*(u:ℝ)+(r:ℝ)*(v:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr r.property.2) u.property.1) (mul_nonneg r.property.1 v.property.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr u.property.2),
        mul_nonneg r.property.1 (sub_nonneg.mpr v.property.2)]⟩

theorem blendTime_cont : Continuous (fun p : unitInterval × unitInterval × unitInterval => blendTime p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval × unitInterval =>
    (1-(p.1:ℝ))*(p.2.1:ℝ)+(p.1:ℝ)*(p.2.2:ℝ))
  fun_prop

@[simp] theorem blendTime_zero (u v : unitInterval) : blendTime 0 u v=u := Subtype.ext (by simp [blendTime])
@[simp] theorem blendTime_one (u v : unitInterval) : blendTime 1 u v=v := Subtype.ext (by simp [blendTime])
@[simp] theorem blendTime_same (r u : unitInterval) : blendTime r u u=u := Subtype.ext (by change (1-(r:ℝ))*(u:ℝ)+(r:ℝ)*(u:ℝ)=u; ring)


/-- Relative disks through dimension `d` contract all spheres of dimension
at most `d-1` in the actual path fiber, including the empty sphere. The
construction does not require relative homotopies fixed on the boundary. -/
theorem pathFiber_of_relative_disks {A : Set X} (b : X) {d : ℕ} (rel : RelativeDiskContractions d A) :
    SphereNullhomotopies d (PathFiber A b) := by
  apply sphereNullhomotopies_iff_homotopic.mpr
  intro m dim f
  obtain ⟨F,center,rad⟩ := cone_of_paths f
  have side (s : Sphere m) : F (diskPoint s)∈A := by
    have eq : F (diskPoint s)=(f s).val 0 := by simpa only [ray,revI_zero,scalarDisk_one] using rad s 0
    rw [eq]
    exact (f s).property.1
  obtain ⟨H,start,last,boundary⟩ := rel m dim F side
  let P := prefixTail H F start
  have begins (r : unitInterval) (v : Disk m) : P ((r,v),0)=H (r,v) :=
    prefixTail_start H F start r v
  have ends (r : unitInterval) (v : Disk m) : P ((r,v),1)=b :=
    (prefixTail_stop H F start r v).trans center
  have cd : Continuous (diskPoint (m := m)) := continuous_subtype_val.subtype_mk _
  let diskPath : C(Disk m,PathFiber A b) := pathFamily
    (P.comp ⟨fun u : Disk m × unitInterval => ((1,u.1),u.2),(continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩)
    (fun v => by
      change P ((1,v),0)∈A
      rw [begins]
      exact last v) (ends 1)
  let rim : C(unitInterval × Sphere m,PathFiber A b) := pathFamily
    (P.comp ⟨fun u : (unitInterval × Sphere m) × unitInterval => ((u.1.1,diskPoint u.1.2),u.2),
      ((continuous_fst.comp continuous_fst).prodMk (cd.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd⟩)
    (fun u => by
      change P ((u.1,diskPoint u.2),0)∈A
      rw [begins]
      exact boundary u.1 u.2)
    (fun u => ends u.1 (diskPoint u.2))
  let rimStart : C(Sphere m,PathFiber A b) := rim.comp ⟨fun s => (0,s),continuous_const.prodMk continuous_id⟩
  let rimEnd : C(Sphere m,PathFiber A b) := diskPath.comp ⟨diskPoint,cd⟩
  have first (s : Sphere m) (t : unitInterval) : (rimStart s).val t=(f s).val (lastTime t) :=
    prefixTail_initial_radius f H F start rad s t
  let reparam : C((unitInterval × Sphere m) × unitInterval,X) :=
    ⟨fun u => (f u.1.2).val (blendTime u.1.1 u.2 (lastTime u.2)),continuous_eval.comp
      ((continuous_subtype_val.comp (f.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
        (blendTime_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.prodMk (lastTime_cont.comp continuous_snd)))))⟩
  let slow : C(unitInterval × Sphere m,PathFiber A b) := pathFamily reparam
    (fun u => by
      change (f u.2).val (blendTime u.1 0 (lastTime 0))∈A
      rw [lastTime_before (t := (0 : unitInterval)) (by norm_num),blendTime_same]
      exact (f u.2).property.1)
    (fun u => by
      change (f u.2).val (blendTime u.1 1 (lastTime 1))=b
      rw [lastTime_one,blendTime_same,(f u.2).property.2])
  have a : f.Homotopy rimStart := {
    toContinuousMap := slow
    map_zero_left := fun s => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change (f s).val (blendTime 0 t (lastTime t))=(f s).val t
      rw [blendTime_zero]
    map_one_left := fun s => by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change (f s).val (blendTime 1 t (lastTime t))=(rimStart s).val t
      rw [blendTime_one,first] }
  have u : rimStart.Homotopy rimEnd := {toContinuousMap := rim,map_zero_left := fun _ => rfl,map_one_left := fun _ => rfl}
  have v : rimEnd.Homotopy (ContinuousMap.const _ (diskPath (origin m))) := {
    toFun := fun p => diskPath (ray p.2 p.1)
    continuous_toFun := diskPath.continuous.comp (scalarDisk_continuous.comp
      ((revI_cont.comp continuous_fst).prodMk (cd.comp continuous_snd)))
    map_zero_left := fun s => by change diskPath (ray s 0)=diskPath (diskPoint s); simp [ray]
    map_one_left := fun s => by change diskPath (ray s 1)=diskPath (origin m); simp [ray] }
  exact ⟨diskPath (origin m),⟨(a.trans u).trans v⟩⟩

end CriticalEmbedding.Coefficients.ColorCarrier

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.Endpoint

open ColorCarrier
variable {ι F U : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] (e : Endpoint ι F U)

local notation "State" => (ι → F) × U

/-- The enlarged good space in its actual normal and polynomial fibers. -/
abbrev goodSpace (good : Set State) : Type _ := {v : State //
  (∀ i,e.project i (v.1 i)=v.1 i ∧ ‖v.1 i‖=e.radius i) ∧ e.polyProject v.2=v.2 ∧ v∈good}

def smallSpace (good : Set State) : Set (e.goodSpace good) := {v | v.val.2=0}

def goodEndpoint (good : Set State) (paid : (e.value,e.poly)∈good) : e.goodSpace good :=
  ⟨(e.value,e.poly),fun i => ⟨e.fixes i,e.norm_value i⟩,e.fixesPoly,paid⟩

/-- The genuine path condition used by the physical endpoint is precisely
the topological mapping-path fiber of the small inclusion. -/
def genuine_path_homeomorph (good : Set State) (paid : (e.value,e.poly)∈good) :
    {p : C(unitInterval,State) // e.Genuine good p} ≃ₜ PathFiber (e.smallSpace good) (e.goodEndpoint good paid) where
  toFun p := ⟨⟨fun t => ⟨p.val t,p.property.2.2 t⟩,p.val.continuous.subtype_mk _⟩,p.property.2.1,Subtype.ext p.property.1⟩
  invFun p := ⟨⟨fun t => (p.val t).val,continuous_subtype_val.comp p.val.continuous⟩,
    congrArg Subtype.val p.property.2,p.property.1,fun t => (p.val t).property⟩
  left_inv p := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rfl
  right_inv p := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    have eval : Continuous (fun q : {p : C(unitInterval,State) // e.Genuine good p} × unitInterval =>
        q.1.val q.2) := continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact eval.subtype_mk (fun q => q.1.property.2.2 q.2)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    have eval : Continuous (fun q : PathFiber (e.smallSpace good) (e.goodEndpoint good paid) × unitInterval =>
        q.1.val q.2) := continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact continuous_subtype_val.comp eval

/-- Apply the relative-disk connectivity statement at precisely this
enlarged endpoint. The small state has zero auxiliary polynomial. -/
theorem genuine_spheres_of_relative_disks (good : Set State) (paid : (e.value,e.poly)∈good) {d : ℕ}
    (rel : RelativeDiskContractions d (e.smallSpace good)) :
    SphereNullhomotopies d {p : C(unitInterval,State) // e.Genuine good p} :=
  sphereNullhomotopies_of_equiv (e.genuine_path_homeomorph good paid).toHomotopyEquiv
    (pathFiber_of_relative_disks (e.goodEndpoint good paid) rel)

#print axioms CriticalEmbedding.Coefficients.ColorCarrier.parameterize_quotient
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.cone_of_paths
#print axioms CriticalEmbedding.Coefficients.ColorCarrier.pathFiber_of_relative_disks
#print axioms genuine_path_homeomorph
#print axioms genuine_spheres_of_relative_disks

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.Endpoint

