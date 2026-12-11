import CriticalEmbedding.Coefficients.NativeAmbientSphereConnectivity
import CriticalEmbedding.Coefficients.SingularSubdivisionRealization
import Mathlib.Data.Fin.Tuple.Basic

/-! # Genuine singular simplex fillings and compatible extra cones

A family of ordinary singular faces satisfying the simplicial face
identities glues on the entire closed boundary. The cap supplied by the
actual disk extension retains precisely these face maps. The index is the
number of vertices, so dimension zero and the augmentation are included.
-/
noncomputable section
open Set Function Convexity
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.SingularCone

abbrev Dom (n : ℕ) := StdSimplex ℝ (Fin n)

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

def simplexOf {ι : Type*} [Fintype ι] (x : ι → ℝ) (pos : ∀ i,0≤x i) (one : ∑ i,x i=1) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg i := by simpa using pos i
  total := by simpa [Finsupp.sum_fintype] using one

@[simp] theorem simplexOf_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (p) (q) (i : ι) :
    (simplexOf x p q).weights i=x i := by simp [simplexOf]

def baryStd (ι : Type*) [Fintype ι] : Bary ι ≃ₜ StdSimplex ℝ ι where
  toFun v := simplexOf (fun i => (v.val i).val) (fun i => (v.val i).property.1) v.property
  invFun v := ⟨fun i => ⟨v.weights i,v.weights_nonneg i,v.weights_apply_le_one i⟩,v.total_of_fintype⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact simplexOf_apply _ _ _ i
  right_inv v := by
    apply StdSimplex.ext
    ext i
    exact simplexOf_apply _ _ _ i
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    simpa only [Function.comp_apply,simplexOf_apply,weight] using (weight_continuous i)
  continuous_invFun := (continuous_pi (fun i => (StdSimplex.continuous_weights_apply ℝ i).subtype_mk _)).subtype_mk _

def faceMap (j : Fin (n+1)) : C(Dom n,Dom (n+1)) :=
  ⟨fun u => u.map j.succAbove,StdSimplex.continuous_map ℝ _⟩

theorem faceMap_kept (j : Fin (n+1)) (x : Dom n) (i : Fin n) : (faceMap j x).weights (j.succAbove i)=x.weights i := by
  simp only [faceMap,ContinuousMap.coe_mk,StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective j.succAbove_right_injective]

theorem faceMap_zero (j : Fin (n+1)) (x : Dom n) : (faceMap j x).weights j=0 := by
  apply Finsupp.mapDomain_of_notMem_range
  simpa only [Fin.range_succAbove,Set.mem_compl_iff,Set.mem_singleton_iff,not_not]

/-- Omit a vanishing weight from a point of the corresponding face. -/
def omitZero (j : Fin (n+1)) (u : Dom (n+1)) (hu : u.weights j=0) : Dom n :=
  simplexOf (fun i => u.weights (j.succAbove i)) (fun i => u.weights_nonneg _) (by
    have sum := u.total_of_fintype
    rw [Fin.sum_univ_succAbove _ j,hu,zero_add] at sum
    exact sum)

@[simp] theorem omitZero_apply (j : Fin (n+1)) (u : Dom (n+1)) (h) (i : Fin n) :
    (omitZero j u h).weights i=u.weights (j.succAbove i) := simplexOf_apply _ _ _ _

theorem faceMap_omit (j : Fin (n+1)) (u : Dom (n+1)) (h : u.weights j=0) : faceMap j (omitZero j u h)=u := by
  apply StdSimplex.ext
  ext b
  by_cases eq : b=j
  · subst b
    rw [faceMap_zero,h]
  · obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq eq
    rw [faceMap_kept,omitZero_apply]

theorem omit_faceMap (j : Fin (n+1)) (u : Dom n) : omitZero j (faceMap j u) (faceMap_zero j u)=u := by
  apply StdSimplex.ext
  ext b
  exact (omitZero_apply _ _ _ _).trans (faceMap_kept j u b)

theorem faceMap_injective (j : Fin (n+1)) : Injective (faceMap j) := by
  intro a b e
  apply StdSimplex.ext
  ext i
  exact (faceMap_kept j a i).symm.trans ((congrArg (fun u : Dom (n+1) => u.weights (j.succAbove i)) e).trans (faceMap_kept j b i))

theorem face_swap (i : Fin (n+2)) (j : Fin (n+1)) (v : Dom n) :
    faceMap i (faceMap j v)=faceMap (i.succAbove j) (faceMap (j.predAbove i) v) := by
  change (v.map j.succAbove).map i.succAbove=(v.map (j.predAbove i).succAbove).map (i.succAbove j).succAbove
  simp only [StdSimplex.map_map]
  exact congrArg v.map (funext fun z => (Fin.succAbove_succAbove_succAbove_predAbove i j z).symm)

abbrev Rim (n : ℕ) := {x : Dom n // ∃ i,x.weights i=0}

theorem on_rim {d : ℕ} (input : DiskExtensions d X) (fee : n+1≤d) (f : C(Rim (n+2),X)) :
    ∃ F : C(Dom (n+2),X),∀ w : Rim (n+2),F w.val=f w := by
  let N := Fin (n+2)
  let e := baryStd N
  let s := (Finset.univ : Finset N)
  let plain (w : Dom (n+2)) : face s := ⟨e.symm w,fun i hi => (hi (Finset.mem_univ i)).elim⟩
  let fromEdge (w : boundary s) : Rim (n+2) := ⟨e w.val.val,by
    obtain ⟨i,_,hi⟩ := w.property
    exact ⟨i,(simplexOf_apply (fun j => (w.val.val.val j).val)
      (fun j => (w.val.val.val j).property.1) w.val.val.property i).trans hi⟩⟩
  have c : Continuous fromEdge :=
    (e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have disks : DiskExtensions ((n+2)-1) X := fun m h => input m (by omega)
  obtain ⟨G,keep⟩ := fillsFaces_of_diskExtensions (by omega : 0<n+2) disks s (f.comp ⟨fromEdge,c⟩)
  refine ⟨G.comp ⟨plain,e.symm.continuous.subtype_mk _⟩,fun w => ?_⟩
  have here : plain w.val∈boundary s := by
    obtain ⟨i,hi⟩ := w.property
    exact ⟨i,Finset.mem_univ _,hi⟩
  exact (keep ⟨plain w.val,here⟩).trans (congrArg f (Subtype.ext (e.apply_symm_apply _)))

/-- An actual singular simplex with all prescribed faces. Double omissions
are compared by the same monotone embeddings used by singular homology. -/
theorem fill_prescribed_faces {d : ℕ} (fill : DiskExtensions d X) (fee : n+1≤d)
    (f : Fin (n+2) → C(Dom (n+1),X))
    (agree : ∀ (i : Fin (n+2)) (j : Fin (n+1)) (v : Dom n),
      f i (faceMap j v)=f (i.succAbove j) (faceMap (j.predAbove i) v)) :
    ∃ F : C(Dom (n+2),X),∀ i v,F (faceMap i v)=f i v := by
  let U (i : Fin (n+2)) : Set (Rim (n+2)) := {w | w.val.weights i=0}
  have cl (i : Fin (n+2)) : IsClosed (U i) :=
    isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val) continuous_const
  let read (i : Fin (n+2)) (w : U i) := omitZero i w.val.val w.property
  have cr (i : Fin (n+2)) : Continuous (read i) := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    have incl : Continuous (fun w : U i => w.val.val) :=
      (continuous_subtype_val : Continuous (fun z : Rim (n+2) => z.val)).comp
        (continuous_subtype_val : Continuous (fun w : U i => w.val))
    simpa only [Function.comp_def,read,omitZero_apply] using
      (StdSimplex.continuous_weights_apply ℝ (i.succAbove j)).comp incl
  obtain ⟨G,own⟩ := paste_closed U cl (fun w => w.property) (fun i => (f i).comp ⟨read i,cr i⟩) (by
    intro w i l hi hl
    by_cases eq : l=i
    · subst l
      rfl
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
    let a := omitZero i w.val hi
    have z : a.weights j=0 := (omitZero_apply i w.val hi j).trans hl
    let v := omitZero j a z
    have right : faceMap (j.predAbove i) v=omitZero (i.succAbove j) w.val hl := by
      apply faceMap_injective (i.succAbove j)
      rw [← face_swap,faceMap_omit,faceMap_omit,faceMap_omit]
    change f i a=f (i.succAbove j) (omitZero (i.succAbove j) w.val hl)
    exact (congrArg (f i) (faceMap_omit j a z).symm).trans ((agree i j v).trans (congrArg (f _) right)))
  obtain ⟨F,eq⟩ := on_rim fill fee G
  refine ⟨F,fun i v => ?_⟩
  let p : Rim (n+2) := ⟨faceMap i v,i,faceMap_zero i v⟩
  exact (eq p).trans ((own p i (faceMap_zero i v)).trans (congrArg (f i) (omit_faceMap i v)))

/-- Two consecutive extra cone operators. The face opposite the apex is
the original singular simplex. Every other face is literally the cone on
the corresponding singular face. -/
structure ConePair (X : Type*) [TopologicalSpace X] (n : ℕ) where
  previous : C(Dom n,X) → C(Dom (n+1),X)
  next : C(Dom (n+1),X) → C(Dom (n+2),X)
  opposite : ∀ f v,next f (faceMap 0 v)=f v
  radial : ∀ f (i : Fin (n+1)) (v : Dom (n+1)),next f (faceMap i.succ v)=previous (f.comp (faceMap i)) v

theorem conePair_zero {d : ℕ} (fill : DiskExtensions d X) (fee : 1≤d) (o : X) :
    ∃ P : ConePair X 0,∀ σ v,P.previous σ v=o := by
  classical
  let head (σ : C(Dom 0,X)) : C(Dom 1,X) := ContinuousMap.const _ o
  let sides (σ : C(Dom 1,X)) : Fin 2 → C(Dom 1,X) :=
    Fin.cases σ (fun i => head (σ.comp (faceMap i)))
  have make (σ : C(Dom 1,X)) := fill_prescribed_faces (n := 0) fill fee (sides σ) (by
    intro _ _ v
    obtain ⟨i⟩ := v.nonempty
    exact Fin.elim0 i)
  refine ⟨⟨head,fun σ => (make σ).choose,fun σ v => (make σ).choose_spec 0 v,
    fun σ i v => (make σ).choose_spec i.succ v⟩,fun _ _ => rfl⟩

theorem conePair_succ {d : ℕ} (fill : DiskExtensions d X) (fee : n+2≤d) (P : ConePair X n) :
    ∃ Q : ConePair X (n+1),Q.previous=P.next := by
  classical
  let sides (σ : C(Dom (n+2),X)) : Fin (n+3) → C(Dom (n+2),X) :=
    Fin.cases σ (fun i => P.next (σ.comp (faceMap i)))
  have compat (σ : C(Dom (n+2),X)) (i : Fin (n+3)) (j : Fin (n+2)) (v : Dom (n+1)) :
      sides σ i (faceMap j v)=sides σ (i.succAbove j) (faceMap (j.predAbove i) v) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [sides,Fin.cases_zero,Fin.zero_succAbove,Fin.predAbove_right_zero,Fin.cases_succ,P.opposite,ContinuousMap.comp_apply]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [sides,Fin.cases_succ,Fin.succ_succAbove_zero,Fin.predAbove_zero_succ,
          Fin.cases_zero,P.opposite,ContinuousMap.comp_apply]
      · simp only [sides,Fin.cases_succ,Fin.succ_succAbove_succ,Fin.succ_predAbove_succ,P.radial]
        apply congrArg (fun b : C(Dom n,X) => P.previous b v)
        apply ContinuousMap.ext
        intro w
        exact congrArg σ (face_swap i j w)
  have make (σ : C(Dom (n+2),X)) := fill_prescribed_faces (n := n+1) fill fee (sides σ) (compat σ)
  refine ⟨⟨P.next,fun σ => (make σ).choose,fun σ v => (make σ).choose_spec 0 v,
    fun σ i v => (make σ).choose_spec i.succ v⟩,rfl⟩

/-- Produce both actual singular cone operations through the required
dimension. There is no prescribed chain contraction among the hypotheses. -/
theorem conePair_of_disks {d : ℕ} (fill : DiskExtensions d X) (o : X) (n : ℕ) (fee : n+1≤d) :
    Nonempty (ConePair X n) := by
  induction n with
  | zero =>
    obtain ⟨P,_⟩ := conePair_zero fill fee o
    exact ⟨P⟩
  | succ n ih =>
    obtain ⟨P⟩ := ih (by omega)
    obtain ⟨Q,_⟩ := conePair_succ fill fee P
    exact ⟨Q⟩

#print axioms fill_prescribed_faces
#print axioms conePair_zero
#print axioms conePair_succ
#print axioms conePair_of_disks

end CriticalEmbedding.Coefficients.ColorCarrier.SingularCone
