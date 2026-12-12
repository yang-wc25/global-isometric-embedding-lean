import CriticalEmbedding.Coefficients.NativeRelativeFaceObstruction

/-! # Raising the connectivity of the original pair by one degree

The normalized integral bounding chain gives a filling in the path
fiber of the actual disk. The simplex coordinates used to obtain the
chain need not carry radial lines to affine segments. Interpolating
the two paths in the simplex keeps every starting point and the common
endpoint fixed. This recovers a contraction of the very disk whose
relative class was used to choose the bounding chain. -/

noncomputable section

open Set Metric Function CategoryTheory CategoryTheory.Limits Convexity
open scoped Classical Topology Simplicial

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SingularCone LocalRelativeHomology
variable {X : TopCat.{0}} [SimplyConnectedSpace X] {A : Set X}

private theorem join_self {m : ℕ} (a : Dom m) (t : unitInterval) : joinSimplex m ((a,a),t)=a := by
  apply StdSimplex.ext
  ext i
  rw [join_weight]
  ring

private def inverseBoundary {m : ℕ} (e : Dom (m+1) ≃ₜ Disk m)
    (edge : ∀ a,(e a).val∈sphere 0 1 ↔ ∃ i,a.weights i=0) : C(Sphere m,Rim (m+1)) :=
  ⟨fun s => ⟨e.symm (diskPoint s),(edge _).mp (by rw [e.apply_symm_apply]; exact s.property)⟩,
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk (fun s : Sphere m => (diskPoint s).property) : Continuous (diskPoint (m := m)))).subtype_mk _⟩

private theorem firstTime_late {t : unitInterval} (h : 1/2≤(t:ℝ)) : firstTime t=1 :=
  Subtype.ext (min_eq_left (by linarith))

/-- A filling of the boundary route chosen by the relative cochain
contracts the original disk, with its original boundary pointwise fixed
throughout the deformation. -/
theorem disk_fixed_of_face_fill (k : ℕ) (f : C(Disk (k+1),X)) (rim : ∀ s,f (diskPoint s)∈A)
    (e : Dom (k+2) ≃ₜ Disk (k+1)) (edge : ∀ a,(e a).val∈sphere 0 1 ↔ ∃ i,a.weights i=0)
    (clean : ∀ w : Rim (k+2),(f.comp (_root_.toContinuousMap e)) w.val∈A)
    (fill : FillsSimplexRim (faceRoute A (f (origin (k+1))) (f.comp (_root_.toContinuousMap e)) clean)) :
    ∃ H : C(unitInterval × Disk (k+1),X),(∀ v,H (0,v)=f v) ∧ (∀ v,H (1,v)∈A) ∧
      ∀ t s,H (t,diskPoint s)=f (diskPoint s) := by
  let m := k+1
  let a := e.symm (origin m)
  let b := f (origin m)
  let σ := f.comp (_root_.toContinuousMap e)
  let tail : Path (σ a) b :=
    ⟨ContinuousMap.const _ b,(congrArg f (e.apply_symm_apply (origin m))).symm,rfl⟩
  let route := cellRoute (joinSimplex (k+2)) join_zero join_one σ (include_rim _) clean a tail
  have filled : FillsSimplexRim route := fills_homotopic (faceRoute_change_center A b σ clean a tail) fill
  obtain ⟨U,traceEq⟩ := filled
  let back := inverseBoundary e edge
  let old : C(Sphere m × unitInterval,Dom (k+2)) := (_root_.toContinuousMap e.symm).comp
    ⟨fun p => ray p.1 p.2,ray_continuous⟩
  let chord : C(Sphere m × unitInterval,Dom (k+2)) := (joinSimplex _).comp
    ⟨fun p => (((back p.1).val,a),firstTime p.2),
      (((continuous_subtype_val.comp back.continuous).comp continuous_fst).prodMk continuous_const).prodMk
        (firstTime_cont.comp continuous_snd)⟩
  have c0 (s : Sphere m) : chord (s,0)=(back s).val := by
    change joinSimplex _ (((back s).val,a),firstTime 0)=_
    rw [firstTime_zero,join_zero]
  have c1 {t : unitInterval} (h : 1/2≤(t:ℝ)) (s : Sphere m) : chord (s,t)=a := by
    change joinSimplex _ (((back s).val,a),firstTime t)=_
    rw [firstTime_late h,join_one]
  have r0 (s : Sphere m) : old (s,0)=(back s).val := by
    change e.symm (ray s 0)=e.symm (diskPoint s)
    simp only [ray,revI_zero,scalarDisk_one]
  have r1 (s : Sphere m) : old (s,1)=a := by
    change e.symm (ray s 1)=e.symm (origin m)
    simp only [m,ray,revI_one,scalarDisk_zero]
  let index : C((unitInterval×Sphere m)×unitInterval,Sphere m×unitInterval) :=
    ⟨fun p => (p.1.2,p.2),(continuous_snd.comp continuous_fst).prodMk continuous_snd⟩
  let interpolation : C((unitInterval×Sphere m)×unitInterval,X) :=
    σ.comp ((joinSimplex _).comp
      ⟨fun p => ((old (index p),chord (index p)),p.1.1),
        ((old.continuous.comp index.continuous).prodMk (chord.continuous.comp index.continuous)).prodMk
          (continuous_fst.comp continuous_fst)⟩)
  let vary : C(unitInterval×Sphere m,PathFiber A b) := pathFamily interpolation (by
    intro p
    change σ (joinSimplex _ ((old (p.2,0),chord (p.2,0)),p.1))∈A
    rw [r0,c0,join_self]
    exact clean (back p.2)) (by
    intro p
    change σ (joinSimplex _ ((old (p.2,1),chord (p.2,1)),p.1))=b
    rw [r1,c1 (t := 1) (by norm_num),join_self]
    exact congrArg f (e.apply_symm_apply _))
  have paths : (diskPaths f rim).Homotopic (route.comp back) := by
    refine ⟨{toContinuousMap := vary,map_zero_left := ?_,map_one_left := ?_}⟩
    · intro s
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change σ (joinSimplex _ ((old (s,t),chord (s,t)),0))=f (ray s t)
      rw [join_zero]
      exact congrArg f (e.apply_symm_apply _)
    · intro s
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change σ (joinSimplex _ ((old (s,t),chord (s,t)),1))=
        (if (t:ℝ)≤1/2 then σ (joinSimplex _ (((back s).val,a),firstTime t)) else b)
      rw [join_one]
      split
      · rfl
      · rename_i late
        rw [c1 (lt_of_not_ge late).le]
        exact congrArg f (e.apply_symm_apply _)
  have null : (route.comp back).Homotopic (ContinuousMap.const _ (U a)) := by
    let swap : C(unitInterval × Sphere m,Sphere m × unitInterval) :=
      ⟨fun z => (z.2,z.1),continuous_snd.prodMk continuous_fst⟩
    refine ⟨{toContinuousMap := U.comp (old.comp swap),map_zero_left := ?_,map_one_left := ?_}⟩
    · intro s
      change U (e.symm (ray s 0))=route (back s)
      exact (congrArg U (r0 s)).trans (traceEq (back s))
    · intro s
      exact congrArg U (r1 s)
  exact disk_contraction_of_radial_null f rim (U a) (paths.trans null)

/-- One high relative Hurewicz step uses the previous connectivity
range and integral homology in the next degree. The starting range
ensures the ordinary homotopy group used by the cochain is abelian. -/
theorem relative_disk_step (A : Set X) (n : ℕ) (previous : RelativeDiskContractions (n+2) A)
    (vanish : IsZero ((integral (n+3)).obj (TopPair.ofSubset A)))
    (f : C(Disk (n+3),X)) (rim : ∀ s,f (diskPoint s)∈A) :
    ∃ H : C(unitInterval × Disk (n+3),X),(∀ v,H (0,v)=f v) ∧ (∀ v,H (1,v)∈A) ∧
      ∀ t s,H (t,diskPoint s)=f (diskPoint s) := by
  obtain ⟨e,edge,B,a,ha,bounds,ridges⟩ := normalized_bounding_chain A previous f rim vanish
  let σ := f.comp (_root_.toContinuousMap e)
  have clean (w : Rim (n+4)) : σ w.val∈A := rim ⟨(e w.val).val,(edge _).mpr w.property⟩
  let u : Rim (n+4) := rimFace (0 : Fin (n+4)) (StdSimplex.single 0)
  let s : Sphere (n+3) := ⟨(e u.val).val,(edge _).mpr u.property⟩
  let q := diskPaths f rim s
  obtain ⟨P,based,fixed⟩ := pathFiber_based_cells q (n+1) previous
  have fill := relative_bounds_zero q n P based fixed σ clean B a ha bounds ridges
  exact disk_fixed_of_face_fill (n+2) f rim e edge clean fill

/-- Raise the supplied initial range to the requested degree. Homology
is used only in the new degrees. Each disk remains a disk in the same
ambient space and all contractions end in the same subspace. -/
theorem relative_disks_of_integral_vanishing (A : Set X) (lo hi : ℕ) (low : 2≤lo)
    (previous : RelativeDiskContractions lo A)
    (vanish : ∀ k,lo<k → k≤hi → IsZero ((integral k).obj (TopPair.ofSubset A))) :
    RelativeDiskContractions hi A := by
  have bounded (j : ℕ) : j≤hi → RelativeDiskContractions j A := by
    induction j with
    | zero =>
      intro _ m hm
      exact previous m (by omega)
    | succ j ih =>
      intro hj m hm f rim
      by_cases first : m≤lo
      · exact previous m first f rim
      by_cases earlier : m≤j
      · exact ih (by omega) m earlier f rim
      have dim : m=j+1 := by omega
      subst m
      obtain ⟨n,rfl⟩ : ∃ n,j=n+2 := ⟨j-2,by omega⟩
      obtain ⟨H,beg,last,edge⟩ := relative_disk_step A n (ih (by omega))
        (vanish _ (by omega) hj) f rim
      exact ⟨H,beg,last,fun t s => by rw [edge]; exact rim s⟩
  exact bounded hi le_rfl

#print axioms disk_fixed_of_face_fill
#print axioms relative_disk_step
#print axioms relative_disks_of_integral_vanishing

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
