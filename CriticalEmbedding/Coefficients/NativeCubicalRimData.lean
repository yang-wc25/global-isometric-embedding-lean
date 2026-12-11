import CriticalEmbedding.Coefficients.NativeCubicalBoundaryRelation

/-! # Folding a boundary map without assuming an extension

All values here belong to the boundary map supplied as input. To read
the left and top sides on a whole auxiliary square one retracts it onto
those two sides. The bottom and right sides have a separate retraction.
Both fix their requested sides at every value of every passive variable. -/

noncomputable section
open Set Function
open scoped Classical Topology BigOperators

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SquareFold

abbrev CubeRim (n : ℕ) := {u : Cubical n // u∈Cube.boundary (Fin n)}
abbrev RimMap (n : ℕ) (X : Type*) [TopologicalSpace X] := C(CubeRim n,X)

def TwoEnds {n : ℕ} (u : Cubical n) : Prop :=
  ∃ i j : Fin n, i≠j ∧ EndOf (u i) ∧ EndOf (u j)

def RimRidges {X : Type*} [TopologicalSpace X] {n : ℕ} (f : RimMap n X) (b : X) :=
  ∀ p : CubeRim n, TwoEnds p.val → f p=b

theorem split_left {n : ℕ} (i : Fin (n+1)) (p : Body (Fin n)) : assemble i p i.castSucc=p.1.1 :=
  congrArg (fun z : Body (Fin n) => z.1.1) (separate_assemble i p)

theorem split_right {n : ℕ} (i : Fin (n+1)) (p : Body (Fin n)) : assemble i p i.succ=p.1.2 :=
  congrArg (fun z : Body (Fin n) => z.1.2) (separate_assemble i p)

theorem split_passive {n : ℕ} (i : Fin (n+1)) (p : Body (Fin n)) (j : Fin n) :
    assemble i p (passiveIndex i j)=p.2 j :=
  congrFun (congrArg Prod.snd (separate_assemble i p)) j

private theorem away_first {n : ℕ} (i : Fin (n+1)) (j : Fin n) : passiveIndex i j≠i.castSucc :=
  Fin.succAbove_ne _ _

private theorem away_second {n : ℕ} (i : Fin (n+1)) (j : Fin n) : passiveIndex i j≠i.succ := by
  intro eq
  exact (Fin.succAbove_ne i j) (Fin.succAbove_right_injective (eq.trans (Fin.succAbove_castSucc_self i).symm))

theorem assembled_edge {n : ℕ} (i : Fin (n+1)) (p : Sq) (w : Cubical n) (e : OnEdge p) :
    assemble i (p,w)∈Cube.boundary (Fin (n+2)) := by
  rcases e with l|r
  · exact ⟨i.castSucc,(split_left i _).symm ▸ l⟩
  · exact ⟨i.succ,(split_right i _).symm ▸ r⟩

theorem assembled_corner {n : ℕ} (i : Fin (n+1)) (p : Sq) (w : Cubical n) (l : EndOf p.1) (r : EndOf p.2) :
    TwoEnds (assemble i (p,w)) :=
  ⟨i.castSucc,i.succ,Fin.ne_of_lt Fin.castSucc_lt_succ,(split_left i _).symm ▸ l,(split_right i _).symm ▸ r⟩

theorem assembled_rim_edge {n : ℕ} (i : Fin (n+1)) (p : Sq) (w : Cubical n) (e : OnEdge p)
    (wrim : w∈Cube.boundary (Fin n)) : TwoEnds (assemble i (p,w)) := by
  obtain ⟨j,hj⟩ := wrim
  rcases e with l|r
  · exact ⟨passiveIndex i j,i.castSucc,away_first i j,(split_passive i _ j).symm ▸ hj,(split_left i _).symm ▸ l⟩
  · exact ⟨passiveIndex i j,i.succ,away_second i j,(split_passive i _ j).symm ▸ hj,(split_right i _).symm ▸ r⟩

private theorem move_boundary {n : ℕ} (i : Fin (n+1)) (t : Ivl) (p : CubeRim (n+2)) :
    moveAxes i t p.val∈Cube.boundary (Fin (n+2)) := by
  obtain ⟨j,hj⟩ := p.property
  rcases axis_cases i j with rfl|rfl|⟨a,rfl⟩
  · exact assembled_edge i _ _ (square_edge t (Or.inl hj))
  · exact assembled_edge i _ _ (square_edge t (Or.inr hj))
  · exact ⟨passiveIndex i a,(passive_unchanged i a t p.val).symm ▸ hj⟩

def rimTrack {n : ℕ} (i : Fin (n+1)) : C(Ivl × CubeRim (n+2),CubeRim (n+2)) :=
  ⟨fun p => ⟨moveAxes i p.1 p.2.val,move_boundary i p.1 p.2⟩,
    ((continuous_moveAxes i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem rimTrack_zero {n : ℕ} (i : Fin (n+1)) (p : CubeRim (n+2)) : rimTrack i (0,p)=p := by
  apply Subtype.ext
  change assemble i (square 0 (separate i p.val).1,(separate i p.val).2)=_
  rw [square_zero,Prod.mk.eta,assemble_separate]

private theorem passive_stays_on_ridge {n : ℕ} (i : Fin (n+1)) (u : Cubical (n+2)) (t : Ivl) (j : Fin n)
    (a : Fin (n+2)) (ne : passiveIndex i j≠a) (hj : EndOf (u (passiveIndex i j))) (ha : EndOf (u a)) :
    TwoEnds (moveAxes i t u) := by
  have active (e : OnEdge (separate i u).1) : TwoEnds (moveAxes i t u) :=
    assembled_rim_edge i _ _ (square_edge t e) ⟨j,hj⟩
  rcases axis_cases i a with rfl|rfl|⟨l,rfl⟩
  · exact active (Or.inl ha)
  · exact active (Or.inr ha)
  · exact ⟨_,_,ne,(passive_unchanged i j t u).symm ▸ hj,(passive_unchanged i l t u).symm ▸ ha⟩

private theorem last_stays_on_ridge {n : ℕ} (i : Fin (n+1)) (u : Cubical (n+2)) (h : EndOf (u i.succ)) :
    TwoEnds (moveAxes i 1 u) := by
  change TwoEnds (assemble i (square 1 (u i.castSucc,u i.succ),(separate i u).2))
  rcases h with l|r
  · rw [l,square_one_bottom]
    exact assembled_corner i _ _ (Or.inl rfl) (Or.inl rfl)
  · rw [r,square_one_top]
    exact assembled_corner i _ _ (Or.inr rfl) (Or.inr rfl)

private theorem terminal_ridges {n : ℕ} (i : Fin (n+1)) (u : Cubical (n+2)) (h : TwoEnds u) :
    TwoEnds (moveAxes i 1 u) := by
  obtain ⟨a,c,ne,ha,hc⟩ := h
  rcases axis_cases i a with rfl|rfl|⟨j,rfl⟩
  · rcases axis_cases i c with rfl|rfl|⟨j,rfl⟩
    · exact (ne rfl).elim
    · exact last_stays_on_ridge i _ hc
    · exact passive_stays_on_ridge i u 1 j _ (Ne.symm ne) hc ha
  · exact last_stays_on_ridge i _ ha
  · exact passive_stays_on_ridge i u 1 j _ ne ha hc

variable {X : Type*} [TopologicalSpace X] {b : X}

def foldRim {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) : RimMap (n+2) X :=
  ⟨fun p => f (rimTrack i (1,p)),f.continuous.comp ((rimTrack i).continuous.comp (continuous_const.prodMk continuous_id))⟩

theorem foldedRim_ok {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b) :
    RimRidges (foldRim i f) b := fun p hp => h _ (terminal_ridges i p.val hp)

def facePoint {n : ℕ} (j : Fin (n+1)) (t : Ivl) (ht : EndOf t) : C(Cubical n,CubeRim (n+1)) :=
  ⟨fun u => ⟨faceVector j t u,⟨j,by simpa only [faceVector,Fin.insertNth_apply_same,EndOf] using ht⟩⟩,
    ((continuous_faceVector j).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def rimLoop {n : ℕ} (f : RimMap (n+1) X) (h : RimRidges f b) (j : Fin (n+1)) (t : Ivl) (ht : EndOf t) :
    GenLoop (Fin n) X b :=
  ⟨f.comp (facePoint j t ht),by
    rintro u ⟨i,hi⟩
    exact h _ ⟨j,j.succAbove i,Fin.ne_succAbove _ _,
      (by simpa only [facePoint,ContinuousMap.coe_mk,faceVector,Fin.insertNth_apply_same,EndOf] using ht),
      (by simpa only [facePoint,ContinuousMap.coe_mk,faceVector,Fin.insertNth_apply_succAbove,EndOf] using hi)⟩⟩

def rimClass {n : ℕ} (f : RimMap (n+1) X) (h : RimRidges f b) (j : Fin (n+1)) (t : Ivl) (ht : EndOf t) :
    HomotopyGroup (Fin n) X b := ⟦rimLoop f h j t ht⟧

/-- The two retractions trace complementary adjacent edge pairs. -/
def leftRet (p : Sq) : Sq := (clamp ((p.1:ℝ)+(p.2:ℝ)-1),clamp ((p.1:ℝ)+(p.2:ℝ)))
def rightRet (p : Sq) : Sq := (clamp ((p.1:ℝ)+(p.2:ℝ)),clamp ((p.1:ℝ)+(p.2:ℝ)-1))

private theorem coordSum_cont : Continuous (fun p : Sq => (p.1:ℝ)+(p.2:ℝ)) :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

theorem leftRet_cont : Continuous leftRet :=
  (continuous_clamp.comp (coordSum_cont.sub continuous_const)).prodMk (continuous_clamp.comp coordSum_cont)

theorem rightRet_cont : Continuous rightRet :=
  (continuous_clamp.comp coordSum_cont).prodMk (continuous_clamp.comp (coordSum_cont.sub continuous_const))

private theorem leftRet_edge (p : Sq) : OnEdge (leftRet p) := by
  by_cases half : (p.1:ℝ)+(p.2:ℝ)≤1
  · exact Or.inl (Or.inl (clamp_low (by linarith)))
  · exact Or.inr (Or.inr (clamp_high (le_of_not_ge half)))

private theorem rightRet_edge (p : Sq) : OnEdge (rightRet p) := by
  rcases leftRet_edge p with l|r
  · exact Or.inr l
  · exact Or.inl r

private theorem leftRet_corner (p : Sq) (hx : EndOf p.1) (hy : EndOf p.2) :
    EndOf (leftRet p).1 ∧ EndOf (leftRet p).2 := by
  rcases p with ⟨x,y⟩
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    norm_num [leftRet,EndOf,clamp,Set.projIcc,Subtype.ext_iff]

private theorem rightRet_corner (p : Sq) (hx : EndOf p.1) (hy : EndOf p.2) :
    EndOf (rightRet p).1 ∧ EndOf (rightRet p).2 := (leftRet_corner p hx hy).symm

private theorem leftRet_fix_left (v : Ivl) : leftRet (point .left v)=point .left v := by
  change (clamp (0+(v:ℝ)-1),clamp (0+(v:ℝ)))=(0,v)
  rw [zero_add,clamp_coe,clamp_low (by linarith [v.property.2])]

private theorem leftRet_fix_top (v : Ivl) : leftRet (point .top v)=point .top v := by
  change (clamp ((v:ℝ)+1-1),clamp ((v:ℝ)+1))=(v,1)
  rw [add_sub_cancel_right,clamp_coe,clamp_high (by linarith [v.property.1])]

private theorem rightRet_fix_bottom (v : Ivl) : rightRet (point .bottom v)=point .bottom v := by
  change (clamp ((v:ℝ)+0),clamp ((v:ℝ)+0-1))=(v,0)
  rw [add_zero,clamp_coe,clamp_low (by linarith [v.property.2])]

private theorem rightRet_fix_right (v : Ivl) : rightRet (point .right v)=point .right v := by
  change (clamp (1+(v:ℝ)),clamp (1+(v:ℝ)-1))=(1,v)
  rw [show 1+(v:ℝ)-1=(v:ℝ) by ring,clamp_coe,clamp_high (by linarith [v.property.1])]

private theorem leftRet_fold (v : Ivl) : leftRet (square 1 (point .left v))=square 1 (point .left v) := by
  rw [show point .left v=(0,v) from rfl,square_one_left]
  by_cases early : (v:ℝ)≤1/2
  · rw [clamp_low (show 2*(v:ℝ)-1≤0 by linarith)]
    exact leftRet_fix_left _
  · rw [clamp_high (show 1≤2*(v:ℝ) by linarith)]
    exact leftRet_fix_top _

private theorem rightRet_fold (v : Ivl) : rightRet (square 1 (point .right v))=square 1 (point .right v) := by
  rw [show point .right v=(1,v) from rfl,square_one_right]
  by_cases early : (v:ℝ)≤1/2
  · rw [clamp_low (show 2*(v:ℝ)-1≤0 by linarith)]
    exact rightRet_fix_bottom _
  · rw [clamp_high (show 1≤2*(v:ℝ) by linarith)]
    exact rightRet_fix_right _

private def squareAt {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (R : C(Sq,Sq)) (he : ∀ p,OnEdge (R p)) :
    Cell (Fin n) X := f.comp ⟨fun p => ⟨assemble i (R p.1,p.2),assembled_edge i _ _ (he _)⟩,
      ((continuous_assemble i).comp ((R.continuous.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

private theorem squareAt_ok {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b)
    (R : C(Sq,Sq)) (he : ∀ p,OnEdge (R p)) (hc : ∀ p,EndOf p.1 → EndOf p.2 → EndOf (R p).1 ∧ EndOf (R p).2) :
    Foldable (squareAt i f R he) b :=
  ⟨fun p x y w => h _ (assembled_corner i _ w (hc p x y).1 (hc p x y).2),
   fun p _ w hw => h _ (assembled_rim_edge i _ w (he p) hw)⟩

private theorem ret_edge {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b)
    (R : C(Sq,Sq)) (he : ∀ p,OnEdge (R p)) (ok : Foldable (squareAt i f R he) b) (s : Side)
    (fix : ∀ t,R (point s t)=point s t) :
    transportClass (slot i) (edgeClass _ ok s)=rimClass f h (axis i s) (sideValue s)
      (by cases s <;> simp [sideValue,EndOf]) := by
  apply congrArg (fun p : GenLoop (Fin (n+1)) X b => (⟦p⟧ : HomotopyGroup (Fin (n+1)) X b))
  apply GenLoop.ext
  intro u
  apply congrArg f
  apply Subtype.ext
  change assemble i (R (point s (u i)),fun j => u (i.succAbove j))=_
  rw [fix]
  exact numbered_edge i s u

private theorem ret_folded_edge {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b)
    (R : C(Sq,Sq)) (he : ∀ p,OnEdge (R p)) (ok : Foldable (squareAt i f R he) b) (s : Side)
    (fix : ∀ t,R (square 1 (point s t))=square 1 (point s t)) :
    transportClass (slot i) (edgeClass _ (folded_ok _ ok) s)=
      rimClass (foldRim i f) (foldedRim_ok i f h) (axis i s) (sideValue s)
        (by cases s <;> simp [sideValue,EndOf]) := by
  apply congrArg (fun p : GenLoop (Fin (n+1)) X b => (⟦p⟧ : HomotopyGroup (Fin (n+1)) X b))
  apply GenLoop.ext
  intro u
  apply congrArg f
  apply Subtype.ext
  let w := fun j => u (i.succAbove j)
  let p := (point s (u i),w)
  have atSide := numbered_edge i s u
  change assemble i (R (square 1 p.1),w)=moveAxes i 1 (faceVector (axis i s) (sideValue s) u)
  rw [← atSide]
  change assemble i (R (square 1 p.1),w)=assemble i (square 1 (separate i (assemble i p)).1,(separate i (assemble i p)).2)
  rw [separate_assemble,fix]

/-- The surviving two ordered classes for a genuine boundary input,
proved without an interior value of that input. -/
theorem rim_fold_active {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b) :
    let A (j : Fin (n+2)) (s : Ivl) (hs : EndOf s) := rimClass f h j s hs
    let B (j : Fin (n+2)) (s : Ivl) (hs : EndOf s) := rimClass (foldRim i f) (foldedRim_ok i f h) j s hs
    B i.castSucc 0 (Or.inl rfl)=A i.succ 1 (Or.inr rfl)*A i.castSucc 0 (Or.inl rfl) ∧
    B i.castSucc 1 (Or.inr rfl)=A i.castSucc 1 (Or.inr rfl)*A i.succ 0 (Or.inl rfl) := by
  intro A B
  let H : C(Sq,Sq) := ⟨leftRet,leftRet_cont⟩
  let J : C(Sq,Sq) := ⟨rightRet,rightRet_cont⟩
  let L := squareAt i f H leftRet_edge
  let rightSquare := squareAt i f J rightRet_edge
  have okL := squareAt_ok i f h H leftRet_edge leftRet_corner
  have okD := squareAt_ok i f h J rightRet_edge rightRet_corner
  let tr := transportClass (X := X) (b := b) (slot i)
  have l := congrArg tr (folded_left_class L okL)
  have r := congrArg tr (folded_right_class rightSquare okD)
  dsimp only [tr,L,rightSquare] at l r
  rw [transport_option_mul,ret_folded_edge i f h H leftRet_edge okL .left leftRet_fold,
    ret_edge i f h H leftRet_edge okL .top leftRet_fix_top,ret_edge i f h H leftRet_edge okL .left leftRet_fix_left] at l
  rw [transport_option_mul,ret_folded_edge i f h J rightRet_edge okD .right rightRet_fold,
    ret_edge i f h J rightRet_edge okD .right rightRet_fix_right,ret_edge i f h J rightRet_edge okD .bottom rightRet_fix_bottom] at r
  exact ⟨l,r⟩

theorem rim_fold_passive {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b)
    (j : Fin n) (v : Ivl) (hv : EndOf v) :
    rimClass (foldRim i f) (foldedRim_ok i f h) (passiveIndex i j) v hv=
      rimClass f h (passiveIndex i j) v hv := by
  symm
  apply Quotient.sound
  let idx := passiveIndex i j
  let face := facePoint idx v hv
  let run : C(Ivl × Cubical (n+1),CubeRim (n+2)) :=
    (rimTrack i).comp ⟨fun z => (z.1, face z.2),continuous_fst.prodMk (face.continuous.comp continuous_snd)⟩
  refine ⟨{toContinuousMap := f.comp run,map_zero_left := ?_,map_one_left := fun _ => rfl,prop' := ?_}⟩
  · intro u
    exact congrArg f (rimTrack_zero i (face u))
  · intro t u rim
    refine Eq.trans ?_ ((rimLoop f h idx v hv).property u rim).symm
    obtain ⟨l,hl⟩ := rim
    exact h _ (passive_stays_on_ridge i (face u).val t j (idx.succAbove l) (Fin.ne_succAbove _ _)
      (by simpa only [face,idx,facePoint,ContinuousMap.coe_mk,faceVector,Fin.insertNth_apply_same,EndOf] using hv)
      (by simpa only [face,idx,facePoint,ContinuousMap.coe_mk,faceVector,Fin.insertNth_apply_succAbove,EndOf] using hl))

theorem quiet_fold_terminal {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b)
    (p : CubeRim (n+2)) (atEnd : EndOf (p.val i.succ)) : foldRim i f p=b :=
  h _ (last_stays_on_ridge i p.val atEnd)

theorem rim_constant_face {n : ℕ} [Nonempty (Fin n)] (f : RimMap (n+1) X) (h : RimRidges f b)
    (j : Fin (n+1)) (v : Ivl) (hv : EndOf v) (off : ∀ p : CubeRim (n+1),p.val j=v → f p=b) :
    rimClass f h j v hv=1 := by
  rw [HomotopyGroup.one_def]
  apply congrArg (fun q : GenLoop (Fin n) X b => (⟦q⟧ : HomotopyGroup (Fin n) X b))
  apply GenLoop.ext
  intro w
  exact off (facePoint j v hv w) (by simp only [facePoint,ContinuousMap.coe_mk,faceVector,Fin.insertNth_apply_same])

#print axioms rimTrack_zero
#print axioms foldedRim_ok
#print axioms rim_fold_active
#print axioms rim_fold_passive

#print axioms split_left
#print axioms split_right
#print axioms split_passive
#print axioms assembled_edge
#print axioms assembled_corner
#print axioms assembled_rim_edge
#print axioms leftRet_cont
#print axioms rightRet_cont
#print axioms quiet_fold_terminal
#print axioms rim_constant_face

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
