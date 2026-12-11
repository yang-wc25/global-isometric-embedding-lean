import CriticalEmbedding.Coefficients.NativeRelativeHurewiczDisks
import CriticalEmbedding.Coefficients.SingularFaceHomotopies

/-! # Coherent deformations of original relative singular simplices

The existing simplex homotopy extension extends assigned face tracks.
The subsequent relative disk contraction
fixes their terminal boundary pointwise. Assignments are made on singular
simplices themselves, so repeated faces retain the same tracks.
-/
noncomputable section
open Set Function Filter Metric Convexity
open scoped Classical Topology BigOperators

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

open SingularCone
variable {m : ℕ} {X : Type*} [TopologicalSpace X]


/-- Each genuine relative disk contraction yields a simplex deformation
that fixes its entire original boundary pointwise. -/
theorem simplexRemoval_of_relative_disks {d : ℕ} (A : Set X) (rel : RelativeDiskContractions d A) :
    SimplexRemoval Aᶜ (d+1) := by
  intro n fee f clean
  obtain ⟨e,rim⟩ := disk_simplex_coordinates n
  let u := f.comp (_root_.toContinuousMap e.symm)
  have side (s : Sphere n) : u (diskPoint s)∈A := by
    apply not_not.mp (clean (e.symm (diskPoint s)) _)
    exact (rim _).mp (by rw [e.apply_symm_apply]; exact s.property)
  obtain ⟨F,start,stop,edge⟩ := rel n (by omega) u side
  obtain ⟨F,start,stop,fix⟩ := fix_boundary A u F start stop edge
  let run : C(unitInterval×Dom (n+1),X) :=
    F.comp ⟨fun z => (z.1,e z.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  let last : C(Dom (n+1),X) := ⟨fun z => run (1,z),run.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨last,⟨{toContinuousMap := run,map_zero_left := ?_,map_one_left := fun _ => rfl,prop' := ?_}⟩,
    fun z => not_not.mpr (stop (e z))⟩
  · intro z
    exact (start (e z)).trans (congrArg f (e.symm_apply_apply _))
  · intro t z h
    let s : Sphere n := ⟨(e z).val,(rim _).mpr h⟩
    exact (fix t s).trans (congrArg f (e.symm_apply_apply _))

abbrev Track (n : ℕ) := C(unitInterval×Dom n,X)
abbrev Assignment (X : Type*) [TopologicalSpace X] (n : ℕ) := C(Dom n,X) → C(unitInterval×Dom n,X)

def beginAt (U : Assignment X m) := ∀ f v,U f (0,v)=f v
def fixesIn (A : Set X) (U : Assignment X m) := ∀ f,(∀ v,f v∈A) → ∀ t v,U f (t,v)=f v
def endsIn (A : Set X) (U : Assignment X m) := ∀ f v,U f (1,v)∈A

structure AdjacentTracks (A : Set X) (n : ℕ) where
  lower : Assignment X n
  upper : Assignment X (n+1)
  upper_start : beginAt upper
  upper_fixed : fixesIn A upper
  faces : ∀ f t (i : Fin (n+1)) v,upper f (t,faceMap i v)=lower (f.comp (faceMap i)) (t,v)

def delayed (U : Assignment X m) : Assignment X m :=
  fun f => (U f).comp ⟨fun z => (firstTime z.1,z.2),(firstTime_cont.comp continuous_fst).prodMk continuous_snd⟩

private def constantTrack (f : C(Dom m,X)) : Track (X := X) m := f.comp (ContinuousMap.snd : C(unitInterval×Dom m,Dom m))

theorem adjacent_double_faces {A : Set X} (P : AdjacentTracks A m) (f : C(Dom (m+2),X)) :
    ∀ t (z : Dom (m+2)) i j (hi : z.weights i=0) (hj : z.weights j=0),
      P.upper (f.comp (faceMap i)) (t,omitZero i z hi)=P.upper (f.comp (faceMap j)) (t,omitZero j z hj) := by
  intro t z i j hi hj
  by_cases eq : j=i
  · subst j
    rfl
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
  let a := omitZero i z hi
  have zero : a.weights k=0 := (omitZero_apply i z hi k).trans hj
  let v := omitZero k a zero
  have left : faceMap k v=a := faceMap_omit k a zero
  have right : faceMap (k.predAbove i) v=omitZero (i.succAbove k) z hj := by
    apply faceMap_injective (i.succAbove k)
    rw [← face_swap,left,faceMap_omit,faceMap_omit]
  change P.upper (f.comp (faceMap i)) (t,a)=_
  rw [← left,← right,P.faces,P.faces]
  apply congrArg (fun g : C(Dom m,X) => P.lower g (t,v))
  apply ContinuousMap.ext
  intro w
  exact congrArg f (face_swap i k w)

private theorem elementary_step {A : Set X} {d n : ℕ} (remove : SimplexRemoval Aᶜ (d+1))
    (fee : n≤d) (U : Assignment X n) (endU : endsIn A U) (start : beginAt U) (stationary : fixesIn A U)
    (agree : ∀ f : C(Dom (n+1),X),∀ t (z : Dom (n+1)) i j (hi : z.weights i=0) (hj : z.weights j=0),
      U (f.comp (faceMap i)) (t,omitZero i z hi)=U (f.comp (faceMap j)) (t,omitZero j z hj)) :
    ∃ Q : AdjacentTracks A n,Q.lower=delayed U ∧ endsIn A Q.upper := by
  classical
  have build (f : C(Dom (n+1),X)) : ∃ H : Track (X := X) (n+1),(∀ v,H (0,v)=f v) ∧
      (∀ t i v,H (t,faceMap i v)=U (f.comp (faceMap i)) (firstTime t,v)) ∧
      (∀ v,H (1,v)∈A) ∧ ((∀ v,f v∈A) → ∀ t v,H (t,v)=f v) := by
    by_cases held : ∀ v,f v∈A
    · refine ⟨constantTrack f,fun _ => rfl,fun t i v => ?_,held,fun _ _ _ => rfl⟩
      exact (stationary (f.comp (faceMap i)) (fun w => held (faceMap i w)) (firstTime t) v).symm
    obtain ⟨H,beg,edge,finish⟩ := extend_to_avoiding_simplex remove n (by omega) f
      (fun i => U (f.comp (faceMap i))) (fun i v => start _ _) (agree f)
      (fun i v => not_not.mpr (endU _ _))
    exact ⟨H,beg,edge,fun v => not_not.mp (finish v),fun bad => (held bad).elim⟩
  choose H hs he hf hx using build
  exact ⟨⟨delayed U,H,hs,hx,he⟩,rfl,hf⟩

/-- Assign tracks to all singular simplices of the two adjacent degrees,
with common tracks on double faces. Every upper simplex ends in the
subspace and every simplex already there stays fixed. -/
theorem coherent_skeleton_of_simplexRemoval {d : ℕ} (A : Set X) (remove : SimplexRemoval Aᶜ (d+1)) (n : ℕ) (fee : n≤d) :
    ∃ P : AdjacentTracks A n,endsIn A P.upper := by
  induction n with
  | zero =>
    let U : Assignment X 0 := fun f => constantTrack f
    have no (v : Dom 0) : False := Fin.elim0 v.nonempty.some
    obtain ⟨P,_,endP⟩ := elementary_step remove fee U (fun _ v => (no v).elim)
      (fun _ _ => rfl) (fun _ _ _ _ => rfl) (by
        intro f t z i j hi hj
        exact (no (omitZero i z hi)).elim)
    exact ⟨P,endP⟩
  | succ n ih =>
    obtain ⟨P,finish⟩ := ih (by omega)
    obtain ⟨Q,_,endQ⟩ := elementary_step remove fee P.upper finish P.upper_start P.upper_fixed
      (adjacent_double_faces P)
    exact ⟨Q,endQ⟩

theorem coherent_relative_skeleton {d : ℕ} (A : Set X) (rel : RelativeDiskContractions d A) (n : ℕ) (fee : n≤d) :
    ∃ P : AdjacentTracks A n,endsIn A P.upper :=
  coherent_skeleton_of_simplexRemoval A (simplexRemoval_of_relative_disks A rel) n fee

/-- Identify a simplex with face zero of one higher simplex with the
same image. The retraction merges the two first named vertices. -/
private theorem as_zero_face {n : ℕ} (f : C(Dom (n+1),X)) :
    ∃ g : C(Dom (n+2),X),g.comp (faceMap 0)=f ∧ ∀ v,∃ w,g v=f w := by
  let drop : Fin (n+2) → Fin (n+1) := Fin.cases 0 id
  let r : C(Dom (n+2),Dom (n+1)) := ⟨fun v => v.map drop,StdSimplex.continuous_map ℝ drop⟩
  refine ⟨f.comp r,?_,fun v => ⟨r v,rfl⟩⟩
  apply ContinuousMap.ext
  intro w
  apply congrArg f
  change (w.map (0 : Fin (n+2)).succAbove).map drop=w
  rw [StdSimplex.map_map]
  have eq : (fun j => drop ((0 : Fin (n+2)).succAbove j))=id := funext fun j => by simp [drop,Fin.zero_succAbove]
  rw [eq,StdSimplex.map_id]

theorem AdjacentTracks.lower_start {A : Set X} (P : AdjacentTracks A m) : beginAt P.lower := by
  cases m with
  | zero => exact fun _ v => Fin.elim0 v.nonempty.some
  | succ n =>
    intro f v
    obtain ⟨g,eq,_⟩ := as_zero_face f
    have h := P.faces g 0 0 v
    rw [eq] at h
    exact h.symm.trans ((P.upper_start g _).trans (DFunLike.congr_fun eq v))

theorem AdjacentTracks.lower_fixed {A : Set X} (P : AdjacentTracks A m) : fixesIn A P.lower := by
  cases m with
  | zero => exact fun _ _ _ v => Fin.elim0 v.nonempty.some
  | succ n =>
    intro f held t v
    obtain ⟨g,eq,inside⟩ := as_zero_face f
    have stays (w) : g w∈A := by obtain ⟨z,h⟩ := inside w; rw [h]; exact held z
    have h := P.faces g t 0 v
    rw [eq] at h
    exact h.symm.trans ((P.upper_fixed g stays t _).trans (DFunLike.congr_fun eq v))

theorem AdjacentTracks.lower_end {A : Set X} (P : AdjacentTracks A m) (paid : endsIn A P.upper) : endsIn A P.lower := by
  cases m with
  | zero => exact fun _ v => Fin.elim0 v.nonempty.some
  | succ n =>
    intro f v
    obtain ⟨g,eq,_⟩ := as_zero_face f
    have h := P.faces g 1 0 v
    rw [eq] at h
    rw [← h]
    exact paid _ _

/-- After the lower skeleton has moved, extend face tracks in the next
two degrees without forcing their interiors into the subspace. A
relative disk with all of its faces originally in A stays fixed. -/
theorem extend_free {A : Set X} (P : AdjacentTracks A m) :
    ∃ Q : AdjacentTracks A (m+1),Q.lower=P.upper ∧
      ∀ f : C(Dom (m+2),X),(∀ i v,f (faceMap i v)∈A) → ∀ t v,Q.upper f (t,v)=f v := by
  classical
  have make (f : C(Dom (m+2),X)) : ∃ H : Track (X := X) (m+2),(∀ v,H (0,v)=f v) ∧
      (∀ t i v,H (t,faceMap i v)=P.upper (f.comp (faceMap i)) (t,v)) ∧
      ((∀ i v,f (faceMap i v)∈A) → ∀ t v,H (t,v)=f v) := by
    by_cases rim : ∀ i v,f (faceMap i v)∈A
    · refine ⟨constantTrack f,fun _ => rfl,fun t i v => ?_,fun _ _ _ => rfl⟩
      exact (P.upper_fixed (f.comp (faceMap i)) (rim i) t v).symm
    obtain ⟨H,beg,edge⟩ := extend_simplex_face_tracks (m+1) f (fun i => P.upper (f.comp (faceMap i)))
      (fun i v => P.upper_start _ _) (adjacent_double_faces P f)
    exact ⟨H,beg,edge,fun failed => (rim failed).elim⟩
  choose H beg side fixed using make
  exact ⟨⟨P.upper,H,beg,fun f clean => fixed f (fun _ _ => clean _),side⟩,rfl,fixed⟩

section Chains

open CategoryTheory CategoryTheory.Limits SingularSubdivision SingularSubdivision.Realization
  TwoOpenExcision SupportedSingular LocalRelativeHomology
open scoped Simplicial

variable {Y : TopCat.{0}} {k : ℕ}

def lastSimplex (U : Assignment Y (k+1)) (σ : Simplex Y k) : Simplex Y k :=
  native ⟨fun v => U (TopCat.toSSetObjEquiv Y _ σ) (1,v),
    (U (TopCat.toSSetObjEquiv Y _ σ)).continuous.comp (continuous_const.prodMk continuous_id)⟩

def lastChain (U : Assignment Y (k+1)) : SingularChain Y k →ₗ[ℤ] SingularChain Y k :=
  Finsupp.linearCombination ℤ (fun σ => atom (lastSimplex U σ))

@[simp] theorem lastChain_atom (U : Assignment Y (k+1)) (σ : Simplex Y k) :
    lastChain U (atom σ)=atom (lastSimplex U σ) := by simp [lastChain,atom]

theorem lastSimplex_face {A : Set Y} (P : AdjacentTracks A (k+1)) (σ : Simplex Y (k+1)) (i : Fin (k+2)) :
    (TopCat.toSSet.obj Y).δ i (lastSimplex P.upper σ)=lastSimplex P.lower ((TopCat.toSSet.obj Y).δ i σ) := by
  apply (TopCat.toSSetObjEquiv Y _).injective
  apply ContinuousMap.ext
  intro w
  rw [singular_coface]
  simp only [lastSimplex,native_read]
  change P.upper (TopCat.toSSetObjEquiv Y _ σ) (1,faceMap i w)=P.lower (TopCat.toSSetObjEquiv Y _ ((TopCat.toSSet.obj Y).δ i σ)) (1,w)
  rw [P.faces]
  apply congrArg (fun f => P.lower f (1,w))
  apply ContinuousMap.ext
  intro v
  exact (singular_coface Y σ i v).symm

theorem lastChain_differential {A : Set Y} (P : AdjacentTracks A (k+1)) (c : SingularChain Y (k+1)) :
    differential Y k (lastChain P.upper c)=lastChain P.lower (differential Y k c) := by
  refine on_atoms ((differential Y k).comp (lastChain P.upper)) ((lastChain P.lower).comp (differential Y k)) ?_ c
  intro σ
  change differential Y k (lastChain P.upper (atom σ))=lastChain P.lower (differential Y k (atom σ))
  rw [lastChain_atom,differential_atom,differential_atom,map_sum]
  simp only [map_zsmul,lastChain_atom,lastSimplex_face]

theorem lastSimplex_fixed (U : Assignment Y (k+1)) (σ : Simplex Y k)
    (fixed : ∀ v,U (TopCat.toSSetObjEquiv Y _ σ) (1,v)=TopCat.toSSetObjEquiv Y _ σ v) :
    lastSimplex U σ=σ := by
  apply (TopCat.toSSetObjEquiv Y _).injective
  apply ContinuousMap.ext
  intro v
  rw [lastSimplex,native_read]
  exact fixed v

theorem lastChain_inside {A : Set Y} (U : Assignment Y (k+1)) (fixed : fixesIn A U)
    (a : SingularChain Y k) (ha : a∈inside Y A k) : lastChain U a=a := by
  let L := lastChain U-LinearMap.id
  have ker : inside Y A k≤L.ker := by
    rw [inside,Finsupp.supported_eq_span_single,Submodule.span_le]
    rintro _ ⟨σ,hσ,rfl⟩
    change lastChain U (atom σ)-atom σ=0
    rw [lastChain_atom,lastSimplex_fixed U σ (fun v => fixed _ (fun v => hσ (mem_range_self v)) 1 v),sub_self]
  exact sub_eq_zero.mp (show L a=0 from ker ha)

theorem lastChain_supported (U : Assignment Y (k+1)) (S : Set (Simplex Y k))
    (all : ∀ σ,lastSimplex U σ∈S) (c : SingularChain Y k) :
    lastChain U c∈Finsupp.supported ℤ ℤ S := by
  let K := Finsupp.supported ℤ ℤ S
  apply (Submodule.Quotient.mk_eq_zero _).mp
  refine on_atoms (K.mkQ.comp (lastChain U)) 0 ?_ c
  intro σ
  change K.mkQ (lastChain U (atom σ))=0
  rw [lastChain_atom]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Finsupp.single_mem_supported ℤ 1 (all σ))

/-- Each surviving (k+2)-simplex has all its codimension-two faces
in A. Hence all its (k+1)-faces are genuine relative disk
representatives. The original relative disk itself is unchanged. -/
theorem normalized_bounding_chain (A : Set Y) (lower : RelativeDiskContractions k A)
    (f : C(Disk (k+1),Y)) (rim : ∀ s : Sphere (k+1),f (diskPoint s)∈A)
    (vanish : IsZero ((integral (k+1)).obj (TopPair.ofSubset A))) :
    ∃ e : Dom (k+2) ≃ₜ Disk (k+1),
      (∀ v,(e v).val∈Metric.sphere (0 : CriticalEmbedding.E (k+1)) 1 ↔ ∃ i,v.weights i=0) ∧
      ∃ B : SingularChain Y (k+2),∃ a∈inside Y A (k+1),
        differential Y (k+1) B+a=atom (native (f.comp (_root_.toContinuousMap e))) ∧
        ∀ σ∈ B.support,∀ (i : Fin (k+3)) (j : Fin (k+2)) v,
          TopCat.toSSetObjEquiv Y _ ((TopCat.toSSet.obj Y).δ j ((TopCat.toSSet.obj Y).δ i σ)) v∈A := by
  obtain ⟨e,edge,B,a,ha,bounds⟩ := disk_bounds_mod_subspace A f rim vanish
  obtain ⟨P,finish⟩ := coherent_relative_skeleton A lower k le_rfl
  obtain ⟨Q,Qlo,Qfix⟩ := extend_free P
  obtain ⟨T,Tlo,_⟩ := extend_free Q
  let u := f.comp (_root_.toContinuousMap e)
  have old : lastSimplex Q.upper (native u)=native u := by
    apply lastSimplex_fixed
    rw [native_read]
    apply Qfix u
    intro i v
    exact rim ⟨(e (faceMap i v)).val,(edge _).mpr ⟨i,faceMap_zero i v⟩⟩
  have signed := congrArg (lastChain Q.upper) bounds
  have sameBoundary : differential Y (k+1) (lastChain T.upper B)=lastChain Q.upper (differential Y (k+1) B) := by
    rw [lastChain_differential,Tlo]
  refine ⟨e,edge,lastChain T.upper B,a,ha,?_,?_⟩
  · rw [sameBoundary]
    rw [map_add,lastChain_atom,lastChain_inside Q.upper Q.upper_fixed a ha] at signed
    exact signed.trans (congrArg atom old)
  · let S : Set (Simplex Y (k+2)) := {σ | ∀ (i : Fin (k+3)) (j : Fin (k+2)) v,
        TopCat.toSSetObjEquiv Y _ ((TopCat.toSSet.obj Y).δ j ((TopCat.toSSet.obj Y).δ i σ)) v∈A}
    have each (σ : Simplex Y (k+2)) : lastSimplex T.upper σ∈S := by
      intro i j v
      rw [lastSimplex_face,Tlo,lastSimplex_face,Qlo]
      exact finish _ v
    intro σ hσ
    exact (Finsupp.mem_supported ℤ _).mp (lastChain_supported T.upper S each B) hσ

end Chains

#print axioms simplexRemoval_of_relative_disks
#print axioms coherent_relative_skeleton
#print axioms lastChain_differential
#print axioms normalized_bounding_chain
end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
