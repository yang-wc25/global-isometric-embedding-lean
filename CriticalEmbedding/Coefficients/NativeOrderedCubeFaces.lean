import CriticalEmbedding.Coefficients.NativeCubicalFolding

/-! # Ordered face classes and adjacent cubical coordinates

Deleting the left or right member of an adjacent axis pair gives the
same indexing of its passive variables. This literal order agreement
is what allows the same group isomorphism to be used on all four
terms of the folding identity. -/

noncomputable section
open Set Function
open scoped Classical Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SquareFold

variable {X M N : Type*} [TopologicalSpace X] {b : X}

def transported (e : M ≃ N) (p : GenLoop M X b) : GenLoop N X b :=
  ⟨⟨fun u => p (u ∘ e),p.val.continuous.comp (continuous_pi fun i => continuous_apply (e i))⟩,by
    rintro u ⟨j,hj⟩
    apply p.property
    exact ⟨e.symm j,by simpa only [Function.comp_apply,e.apply_symm_apply] using hj⟩⟩

private theorem transport_homotopy (e : M ≃ N) {p q : GenLoop M X b} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (transported e p) (transported e q) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toContinuousMap := ⟨fun z => H (z.1,z.2 ∘ e),H.continuous.comp (continuous_fst.prodMk
      (continuous_pi fun i => (continuous_apply (e i)).comp' continuous_snd))⟩
    map_zero_left := fun u => H.apply_zero _
    map_one_left := fun u => H.apply_one _
    prop' := ?_ }⟩
  rintro t u ⟨i,hi⟩
  exact H.eq_fst t ⟨e.symm i,by simpa only [Function.comp_apply,e.apply_symm_apply] using hi⟩

def transportClass (e : M ≃ N) : HomotopyGroup M X b → HomotopyGroup N X b :=
  Quotient.map (transported e) (fun _ _ h => transport_homotopy e h)

private theorem precomp_update (e : M ≃ N) (u : N → Ivl) (i : M) (v : Ivl) :
    (Function.update u (e i) v) ∘ e=Function.update (u ∘ e) i v := by
  funext j
  by_cases hi : j=i
  · subst j
    simp
  · have he : e j≠e i := e.injective.ne hi
    simp only [Function.comp_apply,Function.update_of_ne hi,Function.update_of_ne he]

private theorem transport_trans (e : M ≃ N) (i : M) (p q : GenLoop M X b) :
    transported e (GenLoop.transAt i p q)=GenLoop.transAt (e i) (transported e p) (transported e q) := by
  classical
  apply GenLoop.ext
  intro u
  change (if ((u ∘ e) i:ℝ)≤1/2 then p (Function.update (u ∘ e) i (clamp (2*(u (e i):ℝ))))
    else q (Function.update (u ∘ e) i (clamp (2*(u (e i):ℝ)-1))))=
    if (u (e i):ℝ)≤1/2 then p ((Function.update u (e i) (clamp (2*(u (e i):ℝ)))) ∘ e)
    else q ((Function.update u (e i) (clamp (2*(u (e i):ℝ)-1))) ∘ e)
  simp only [precomp_update,Function.comp_apply]

theorem transport_mul [Nonempty M] [Nonempty N] (e : M ≃ N) (p q : HomotopyGroup M X b) :
    transportClass e (p*q)=transportClass e p*transportClass e q := by
  classical
  induction p using Quotient.inductionOn with
  | _ f =>
    induction q using Quotient.inductionOn with
    | _ g =>
      let i : M := Classical.arbitrary M
      let src (a : GenLoop M X b) : HomotopyGroup M X b := ⟦a⟧
      let dst (a : GenLoop N X b) : HomotopyGroup N X b := ⟦a⟧
      change transportClass e (src f * src g) = dst (transported e f) * dst (transported e g)
      have hs : src f * src g = src (GenLoop.transAt i g f) :=
        HomotopyGroup.mul_spec (i := i) (p := f) (q := g)
      have hd : dst (transported e f) * dst (transported e g) =
          dst (GenLoop.transAt (e i) (transported e g) (transported e f)) :=
        HomotopyGroup.mul_spec (i := e i) (p := transported e f) (q := transported e g)
      exact ((congrArg (transportClass e) hs).trans (congrArg dst (transport_trans e i g f))).trans hd.symm

theorem transport_one [Nonempty M] [Nonempty N] (e : M ≃ N) :
    transportClass (b := b) e 1=1 := by
  rw [HomotopyGroup.one_def,HomotopyGroup.one_def]
  exact congrArg (fun a : GenLoop N X b => (⟦a⟧ : HomotopyGroup N X b))
    (GenLoop.ext _ _ (fun _ => rfl))

private abbrev classicalEq (A : Type*) : DecidableEq A := inferInstance

theorem transport_mul_with [dM : DecidableEq M] [dN : DecidableEq N] [Nonempty M] [Nonempty N]
    (e : M ≃ N) (p q : HomotopyGroup M X b) :
    transportClass e (p*q)=transportClass e p*transportClass e q := by
  have hM : dM=classicalEq M := Subsingleton.elim _ _
  have hN : dN=classicalEq N := Subsingleton.elim _ _
  subst dM
  subst dN
  exact transport_mul e p q

theorem transport_one_with [dM : DecidableEq M] [dN : DecidableEq N] [Nonempty M] [Nonempty N]
    (e : M ≃ N) : transportClass (b := b) e 1=1 := by
  have hM : dM=classicalEq M := Subsingleton.elim _ _
  have hN : dN=classicalEq N := Subsingleton.elim _ _
  subst dM
  subst dN
  exact transport_one e

/-- The square uses a passive type without a chosen equality test.
Only the destination has an externally specified equality test. -/
theorem transport_option_mul {R : Type*} [DecidableEq N] [Nonempty N]
    (e : Option R ≃ N) (p q : HomotopyGroup (Option R) X b) :
    transportClass e (p*q)=transportClass e p*transportClass e q :=
  transport_mul_with e p q

theorem transport_option_one {R : Type*} [DecidableEq N] [Nonempty N]
    (e : Option R ≃ N) : transportClass (b := b) e 1=1 :=
  transport_one_with e

abbrev faceVector {n : ℕ} (i : Fin (n+1)) (s : Ivl) (v : Cubical n) : Cubical (n+1) :=
  Fin.insertNth (α := fun _ => Ivl) i s v

theorem continuous_faceVector {n : ℕ} (i : Fin (n+1)) :
    Continuous (fun p : Ivl × Cubical n => faceVector i p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases eq : j=i
  · subst j
    simpa only [faceVector,Fin.insertNth_apply_same] using (continuous_fst : Continuous (Prod.fst : Ivl × Cubical n → _))
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
    simpa only [faceVector,Fin.insertNth_apply_succAbove] using (continuous_apply j).comp'
      (continuous_snd : Continuous (Prod.snd : Ivl × Cubical n → _))

def OrderedRidges {n : ℕ} (f : C(Cubical n,X)) (b : X) : Prop :=
  ∀ u, ∀ i j, i≠j → EndOf (u i) → EndOf (u j) → f u=b

def faceLoop {n : ℕ} (f : C(Cubical (n+1),X)) (h : OrderedRidges f b) (i : Fin (n+1))
    (v : Ivl) (hv : EndOf v) : GenLoop (Fin n) X b :=
  ⟨⟨fun u => f (faceVector i v u),f.continuous.comp ((continuous_faceVector i).comp
    (continuous_const.prodMk continuous_id))⟩,by
    rintro u ⟨j,hj⟩
    exact h _ i (i.succAbove j) (Fin.ne_succAbove _ _) (by simpa only [faceVector,Fin.insertNth_apply_same] using hv)
      (by simpa only [faceVector,Fin.insertNth_apply_succAbove,EndOf] using hj)⟩

def faceClass {n : ℕ} (f : C(Cubical (n+1),X)) (h : OrderedRidges f b) (i : Fin (n+1))
    (v : Ivl) (hv : EndOf v) : HomotopyGroup (Fin n) X b := ⟦faceLoop f h i v hv⟧

def slot {n : ℕ} (j : Fin (n+1)) : Option (Fin n) ≃ Fin (n+1) :=
  Equiv.ofBijective (fun i => i.elim j j.succAbove) ⟨by
    rintro (_|u) (_|v) eq
    · rfl
    · exact ((Fin.ne_succAbove j v) eq).elim
    · exact ((Fin.succAbove_ne j u) eq).elim
    · exact congrArg some (Fin.succAbove_right_injective eq),by
    intro i
    by_cases hi : i=j
    · exact ⟨none,hi.symm⟩
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨some u,rfl⟩⟩

theorem face_exchange {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    i.castSucc.succAbove (i.succAbove j)=i.succ.succAbove (i.succAbove j) := by
  rcases lt_or_gt_of_ne (Fin.succAbove_ne i j) with lt|gt
  · rw [Fin.succAbove_castSucc_of_lt _ _ lt,Fin.succAbove_succ_of_le _ _ lt.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ gt.le,Fin.succAbove_succ_of_lt _ _ gt]

def assemble {n : ℕ} (i : Fin (n+1)) (p : Body (Fin n)) : Cubical (n+2) :=
  faceVector i.castSucc p.1.1 (faceVector i p.1.2 p.2)

theorem continuous_assemble {n : ℕ} (i : Fin (n+1)) : Continuous (assemble i) :=
  (continuous_faceVector i.castSucc).comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_faceVector i).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

theorem assemble_other_order {n : ℕ} (i : Fin (n+1)) (p : Body (Fin n)) :
    assemble i p=faceVector i.succ p.1.2 (faceVector i p.1.1 p.2) := by
  funext j
  by_cases first : j=i.castSucc
  · subst j
    have entry := Fin.insertNth_apply_succAbove (α := fun _ => Ivl) i.succ p.1.2 (faceVector i p.1.1 p.2) i
    simp only [Fin.succAbove_succ_self,faceVector,Fin.insertNth_apply_same] at entry
    exact (Fin.insertNth_apply_same _ _ _).trans entry.symm
  by_cases second : j=i.succ
  · subst j
    change faceVector i.castSucc _ _ i.succ=faceVector i.succ _ _ i.succ
    have entry := Fin.insertNth_apply_succAbove (α := fun _ => Ivl) i.castSucc p.1.1 (faceVector i p.1.2 p.2) i
    simp only [Fin.succAbove_castSucc_self,faceVector,Fin.insertNth_apply_same] at entry
    exact entry.trans (Fin.insertNth_apply_same (α := fun _ => Ivl) i.succ p.1.2 (faceVector i p.1.1 p.2)).symm
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq first
  have diff : k≠i := by
    intro e
    subst k
    exact second (hk.symm.trans (Fin.succAbove_castSucc_self i))
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq diff
  rw [← hk]
  simp only [assemble,faceVector,Fin.insertNth_apply_succAbove]
  rw [face_exchange,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_succAbove]

def separate {n : ℕ} (i : Fin (n+1)) (u : Cubical (n+2)) : Body (Fin n) :=
  ((u i.castSucc,u i.succ),fun j => u (i.castSucc.succAbove (i.succAbove j)))

theorem continuous_separate {n : ℕ} (i : Fin (n+1)) : Continuous (separate i) :=
  ((continuous_apply _).prodMk (continuous_apply _)).prodMk (continuous_pi fun _ => continuous_apply _)

theorem assemble_separate {n : ℕ} (i : Fin (n+1)) (u : Cubical (n+2)) : assemble i (separate i u)=u := by
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rfl
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp only [separate,Fin.removeNth,Fin.succAbove_castSucc_self]
    · rfl

theorem separate_assemble {n : ℕ} (i : Fin (n+1)) (p : Body (Fin n)) : separate i (assemble i p)=p := by
  apply Prod.ext
  · apply Prod.ext
    · simp only [separate,assemble,faceVector,Fin.insertNth_apply_same]
    · change faceVector i.castSucc _ _ i.succ=p.1.2
      rw [← Fin.succAbove_castSucc_self i,faceVector,Fin.insertNth_apply_succAbove,faceVector,Fin.insertNth_apply_same]
  · funext j
    simp only [separate,assemble,faceVector,Fin.insertNth_apply_succAbove]

def squareCell {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) : Cell (Fin n) X :=
  f.comp ⟨assemble i,continuous_assemble i⟩

theorem squareCell_ok {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) :
    Foldable (squareCell i f) b := by
  constructor
  · intro p hp hq w
    have read := congrArg Prod.fst (separate_assemble i (p,w))
    exact h _ i.castSucc i.succ ((show i.castSucc ≠ i.succ from ne_of_lt Fin.castSucc_lt_succ))
      (by change EndOf ((separate i (assemble i (p,w))).1.1); rw [read]; exact hp)
      (by change EndOf ((separate i (assemble i (p,w))).1.2); rw [read]; exact hq)
  · intro p hp w hw
    obtain ⟨j,hj⟩ := hw
    let a := i.castSucc.succAbove (i.succAbove j)
    have hy : EndOf (assemble i (p,w) a) := by
      change EndOf ((separate i (assemble i (p,w))).2 j)
      rw [separate_assemble]
      exact hj
    rcases hp with hx|hx
    · exact h _ a i.castSucc (Fin.succAbove_ne _ _) hy (by
        change EndOf ((separate i (assemble i (p,w))).1.1); rw [separate_assemble]; exact hx)
    · have ne : a ≠ i.succ := by
        intro eq
        exact (Fin.succAbove_ne i j) (Fin.succAbove_right_injective (eq.trans (Fin.succAbove_castSucc_self i).symm))
      exact h _ a i.succ ne hy (by
        change EndOf ((separate i (assemble i (p,w))).1.2); rw [separate_assemble]; exact hx)

def foldAxes {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) : C(Cubical (n+2),X) :=
  (folded (squareCell i f)).comp ⟨separate i,continuous_separate i⟩

theorem squareCell_foldAxes {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) :
    squareCell i (foldAxes i f)=folded (squareCell i f) := by
  apply ContinuousMap.ext
  intro p
  change folded (squareCell i f) (separate i (assemble i p))=_
  rw [separate_assemble]

def passiveIndex {n : ℕ} (i : Fin (n+1)) (j : Fin n) : Fin (n+2) :=
  i.castSucc.succAbove (i.succAbove j)

private theorem passive_ne_left {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    passiveIndex i j ≠ i.castSucc := Fin.succAbove_ne _ _

private theorem passive_ne_right {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    passiveIndex i j ≠ i.succ := by
  intro eq
  exact (Fin.succAbove_ne i j) (Fin.succAbove_right_injective (eq.trans (Fin.succAbove_castSucc_self i).symm))

private theorem passive_injective {n : ℕ} (i : Fin (n+1)) : Injective (passiveIndex i) :=
  Fin.succAbove_right_injective.comp Fin.succAbove_right_injective

theorem axis_cases {n : ℕ} (i : Fin (n+1)) (j : Fin (n+2)) :
    j=i.castSucc ∨ j=i.succ ∨ ∃ l,j=passiveIndex i l := by
  by_cases first : j=i.castSucc
  · exact Or.inl first
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq first
  by_cases second : t=i
  · subst t
    exact Or.inr (Or.inl (ht.symm.trans (Fin.succAbove_castSucc_self i)))
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq second
  exact Or.inr (Or.inr ⟨l,ht.symm⟩)

def moveAxes {n : ℕ} (i : Fin (n+1)) (s : Ivl) (u : Cubical (n+2)) :=
  assemble i (square s (separate i u).1,(separate i u).2)

theorem continuous_moveAxes {n : ℕ} (i : Fin (n+1)) : Continuous (fun z : Ivl × Cubical (n+2) => moveAxes i z.1 z.2) :=
  (continuous_assemble i).comp ((continuous_square.comp
    (continuous_fst.prodMk (continuous_fst.comp ((continuous_separate i).comp continuous_snd)))).prodMk
    (continuous_snd.comp ((continuous_separate i).comp continuous_snd)))

theorem passive_unchanged {n : ℕ} (i : Fin (n+1)) (j : Fin n) (t : Ivl) (u : Cubical (n+2)) :
    moveAxes i t u (passiveIndex i j)=u (passiveIndex i j) :=
  congrFun (congrArg Prod.snd (separate_assemble i (square t (separate i u).1,(separate i u).2))) j

private theorem active_edge {n : ℕ} (i : Fin (n+1)) (t : Ivl) (u : Cubical (n+2))
    (edge : EndOf (u i.castSucc) ∨ EndOf (u i.succ)) :
    EndOf (moveAxes i t u i.castSucc) ∨ EndOf (moveAxes i t u i.succ) := by
  change OnEdge (separate i (assemble i _)).1
  rw [separate_assemble]
  exact square_edge _ edge

/-- A second boundary coordinate, together with a fixed passive face,
keeps the homotopy on the actual ridges. This applies for *all* times. -/
private theorem passive_track_fixed {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X))
    (h : OrderedRidges f b) (t : Ivl) (u : Cubical (n+2)) (j : Fin n) (a : Fin (n+2))
    (ne : passiveIndex i j ≠ a) (hj : EndOf (u (passiveIndex i j))) (ha : EndOf (u a)) :
    f (moveAxes i t u)=b := by
  have fixed : EndOf (moveAxes i t u (passiveIndex i j)) := (passive_unchanged i j t u).symm ▸ hj
  have active (edge : EndOf (u i.castSucc) ∨ EndOf (u i.succ)) : f (moveAxes i t u)=b := by
    rcases active_edge i t u edge with left|right
    · exact h _ _ _ (passive_ne_left i j) fixed left
    · exact h _ _ _ (passive_ne_right i j) fixed right
  rcases axis_cases i a with rfl|rfl|⟨l,rfl⟩
  · exact active (Or.inl ha)
  · exact active (Or.inr ha)
  · exact h _ _ _ ne fixed ((passive_unchanged i l t u).symm ▸ ha)

theorem foldAxes_ridges {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) :
    OrderedRidges (foldAxes i f) b := by
  intro u a c ne ha hc
  change f (moveAxes i 1 u)=b
  have corner (right : EndOf (u i.succ)) : f (moveAxes i 1 u)=b := by
    have hd : EndOf (moveAxes i 1 u i.castSucc) ∧ EndOf (moveAxes i 1 u i.succ) := by
      change EndOf (separate i (assemble i _)).1.1 ∧ EndOf (separate i (assemble i _)).1.2
      rw [separate_assemble]
      change EndOf (square 1 (u i.castSucc,u i.succ)).1 ∧ EndOf (square 1 (u i.castSucc,u i.succ)).2
      rcases right with eq|eq
      · rw [eq,square_one_bottom]
        exact ⟨Or.inl rfl,Or.inl rfl⟩
      · rw [eq,square_one_top]
        exact ⟨Or.inr rfl,Or.inr rfl⟩
    exact h _ _ _ ((show i.castSucc ≠ i.succ from ne_of_lt Fin.castSucc_lt_succ)) hd.1 hd.2
  rcases axis_cases i a with rfl|rfl|⟨j,rfl⟩
  · rcases axis_cases i c with rfl|rfl|⟨j,rfl⟩
    · exact (ne rfl).elim
    · exact corner hc
    · exact passive_track_fixed i f h 1 u j _ (Ne.symm ne) hc ha
  · exact corner ha
  · exact passive_track_fixed i f h 1 u j _ ne ha hc

private theorem track_class {N : Type*} (p q : GenLoop N X b)
    (H : C(Ivl × (N → Ivl),X)) (zero : ∀ u, H (0,u)=p u) (one : ∀ u, H (1,u)=q u)
    (fixed : ∀ t u, u∈Cube.boundary N → H (t,u)=b) :
    (⟦p⟧ : HomotopyGroup N X b)=⟦q⟧ := by
  apply Quotient.sound
  exact ⟨{
    toContinuousMap := H
    map_zero_left := zero
    map_one_left := one
    prop' := fun t u hu => (fixed t u hu).trans (p.property u hu).symm }⟩

private theorem face_track {k : ℕ} (f g : C(Cubical (k+1),X))
    (hf : OrderedRidges f b) (hg : OrderedRidges g b)
    (a : Fin (k+1)) (v : Ivl) (hv : EndOf v)
    (H : Ivl → Cubical (k+1) → Cubical (k+1))
    (hc : Continuous (fun p : Ivl × Cubical (k+1) => H p.1 p.2))
    (hz : ∀ w, H 0 w = w) (ho : ∀ w, f (H 1 w) = g w)
    (hr : ∀ t w j, a ≠ j → EndOf (w a) → EndOf (w j) → f (H t w) = b) :
    faceClass g hg a v hv = faceClass f hf a v hv := by
  have ci : Continuous (faceVector a v) :=
    (continuous_faceVector a).comp (continuous_const.prodMk continuous_id)
  let run : C(Ivl × Cubical k, Cubical (k+1)) :=
    ⟨fun z => H z.1 (faceVector a v z.2),
      hc.comp (continuous_fst.prodMk (ci.comp continuous_snd))⟩
  symm
  refine track_class (faceLoop f hf a v hv) (faceLoop g hg a v hv) (f.comp run)
    (fun u => congrArg f (hz (faceVector a v u))) (fun u => ho (faceVector a v u)) ?_
  rintro t u ⟨j,hj⟩
  exact hr t (faceVector a v u) (a.succAbove j) (Fin.ne_succAbove _ _)
    (by simpa only [faceVector,Fin.insertNth_apply_same] using hv)
    (by simpa only [faceVector,Fin.insertNth_apply_succAbove,EndOf] using hj)

private theorem moveAxes_zero {n : ℕ} (i : Fin (n+1)) (u : Cubical (n+2)) :
    moveAxes i 0 u = u := by
  rw [moveAxes,square_zero,Prod.mk.eta,assemble_separate]

set_option maxHeartbeats 600000 in
theorem passive_faceClass {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X))
    (h : OrderedRidges f b) (j : Fin n) (v : Ivl) (hv : EndOf v) :
    faceClass (foldAxes i f) (foldAxes_ridges i f h) (passiveIndex i j) v hv=
      faceClass f h (passiveIndex i j) v hv := by
  exact face_track f (foldAxes i f) h (foldAxes_ridges i f h) (passiveIndex i j) v hv
    (moveAxes i) (continuous_moveAxes i) (moveAxes_zero i) (fun _ => rfl)
    (fun t w => passive_track_fixed i f h t w j)

def axis {n : ℕ} (i : Fin (n+1)) : Side → Fin (n+2)
  | .left | .right => i.castSucc
  | .bottom | .top => i.succ

def sideValue : Side → Ivl
  | .left | .bottom => 0
  | .right | .top => 1

private theorem side_end (s : Side) : EndOf (sideValue s) := by cases s <;> simp [EndOf,sideValue]

theorem numbered_edge {n : ℕ} (i : Fin (n+1)) (s : Side) (u : Cubical (n+1)) :
    assemble i (point s (u i),fun j => u (i.succAbove j))=faceVector (axis i s) (sideValue s) u := by
  have rest : faceVector i (u i) (fun j => u (i.succAbove j))=u := Fin.insertNth_self_removeNth _ _
  cases s with
  | left => exact congrArg (faceVector i.castSucc 0) rest
  | right => exact congrArg (faceVector i.castSucc 1) rest
  | top =>
    rw [assemble_other_order]
    exact congrArg (faceVector i.succ 1) rest
  | bottom =>
    rw [assemble_other_order]
    exact congrArg (faceVector i.succ 0) rest

theorem transport_edge {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) (s : Side) :
    transportClass (slot i) (edgeClass (squareCell i f) (squareCell_ok i f h) s)=
      faceClass f h (axis i s) (sideValue s) (side_end s) := by
  apply congrArg (fun a : GenLoop (Fin (n+1)) X b => (⟦a⟧ : HomotopyGroup (Fin (n+1)) X b))
  apply GenLoop.ext
  intro u
  exact congrArg f (numbered_edge i s u)

theorem folded_edge_class {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) (s : Side) :
    transportClass (slot i) (edgeClass (folded (squareCell i f)) (folded_ok _ (squareCell_ok i f h)) s)=
      faceClass (foldAxes i f) (foldAxes_ridges i f h) (axis i s) (sideValue s) (side_end s) := by
  have edgeEq {A B : Cell (Fin n) X} (ha : Foldable A b) (hb : Foldable B b) (e : A=B) :
      edgeClass A ha s = edgeClass B hb s := by subst B; rfl
  exact (congrArg (transportClass (slot i))
    (edgeEq (folded_ok _ (squareCell_ok i f h))
      (squareCell_ok i (foldAxes i f) (foldAxes_ridges i f h)) (squareCell_foldAxes i f).symm)).trans
    (transport_edge i (foldAxes i f) (foldAxes_ridges i f h) s)

/-- One fold replaces exactly the two neighboring pairs in the common
group indexed by the order-preserving deletion of a coordinate. -/
theorem ordered_fold_classes {n : ℕ} (i : Fin (n+1)) (f : C(Cubical (n+2),X)) (h : OrderedRidges f b) :
    let A (j : Fin (n+2)) (s : Ivl) (hs : EndOf s) := faceClass f h j s hs
    let B (j : Fin (n+2)) (s : Ivl) (hs : EndOf s) := faceClass (foldAxes i f) (foldAxes_ridges i f h) j s hs
    B i.castSucc 0 (Or.inl rfl)=A i.succ 1 (Or.inr rfl)*A i.castSucc 0 (Or.inl rfl) ∧
    B i.castSucc 1 (Or.inr rfl)=A i.castSucc 1 (Or.inr rfl)*A i.succ 0 (Or.inl rfl) ∧
    B i.succ 0 (Or.inl rfl)=1 ∧ B i.succ 1 (Or.inr rfl)=1 ∧
    ∀ j : Fin n, ∀ (v : Ivl) (hv : EndOf v),B (passiveIndex i j) v hv=A (passiveIndex i j) v hv := by
  intro A B
  let src := squareCell i f
  let ok := squareCell_ok i f h
  let tr := transportClass (X := X) (b := b) (slot i)
  have left := congrArg tr (folded_left_class src ok)
  have right := congrArg tr (folded_right_class src ok)
  have ends := folded_bottom_top src ok
  have lo := congrArg tr ends.1
  have hi := congrArg tr ends.2
  dsimp only [tr,src,ok] at left right lo hi
  rw [transport_option_mul,folded_edge_class i f h,transport_edge i f h,transport_edge i f h] at left right
  rw [transport_option_one,folded_edge_class i f h] at lo hi
  exact ⟨left,right,lo,hi,passive_faceClass i f h⟩

#print axioms transport_mul
#print axioms ordered_fold_classes
#print axioms passive_faceClass
end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
