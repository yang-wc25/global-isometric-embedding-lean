import CriticalEmbedding.Feedback.HistoryGridPurchase

/-! # Prepay the full finite family of translated profile requests

A profile solve asks for a finite set of weighted derivatives. Add
the direct section and the preceding annular moments, then take the
next order. The receiving grid order fixes the last profile order.
This recursion uses no realized profile, centre, or choice of nodes.
-/

noncomputable section
open Set Function
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation
variable {n stage : ℕ}

def historyProfileMoments (par : PhysicalFeedbackParameters n stage) : ℕ :=
  (exists_nat_gt ((blockExponent stage/640)/par.β)).choose

theorem history_profile_moments (par : PhysicalFeedbackParameters n stage) :
    let moments := historyProfileMoments par
    7*(blockExponent stage/5120) < (moments:ℝ)*par.β ∧
    blockExponent stage/1024 ≤ 2*par.β*(moments:ℝ) := by
  intro moments
  have high : blockExponent stage/640 < (moments:ℝ)*par.β :=
    (div_lt_iff₀ par.beta_pos).mp (exists_nat_gt ((blockExponent stage/640)/par.β)).choose_spec
  constructor <;> linarith only [high,blockExponent_pos stage]

#print axioms historyProfileMoments
#print axioms history_profile_moments

variable (request : ℕ → Finset (ℕ × ℕ))

def historyProfileRectangle (J : ℕ) : Finset (ℕ × ℕ) :=
  request J ∪ Finset.Iic (J,J+1)

def historyProfileOrder (moments J : ℕ) : ℕ → ℕ
  | 0 => J
  | p+1 =>
    let rect := historyProfileRectangle request (historyProfileOrder moments J p)
    max (rect.sup Prod.fst + moments) (rect.sup Prod.snd)

theorem history_profile_step (moments J p : ℕ) :
    let current := historyProfileOrder request moments J p
    let prior := historyProfileOrder request moments J (p+1)
    let rect := historyProfileRectangle request current
    current+1 ≤ prior ∧ current+moments ≤ prior ∧
    request current ⊆ rect ∧ Finset.Iic (current,current+1) ⊆ rect ∧
    rect.sup Prod.fst+moments ≤ prior ∧ rect.sup Prod.snd ≤ prior := by
  intro current prior rect
  have cover : Finset.Iic (current,current+1) ⊆ rect := Finset.subset_union_right
  have top := cover (Finset.mem_Iic.mpr le_rfl)
  have high : current+1 ≤ rect.sup Prod.snd := Finset.le_sup (f:=Prod.snd) top
  have wide : current ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) top
  have eq : prior = max (rect.sup Prod.fst + moments) (rect.sup Prod.snd) := by
    unfold prior
    rw [historyProfileOrder]
  rw [eq]
  exact ⟨high.trans (le_max_right _ _),(Nat.add_le_add_right wide _).trans (le_max_left _ _),
    Finset.subset_union_left,cover,le_max_left _ _,le_max_right _ _⟩

#print axioms historyProfileRectangle
#print axioms historyProfileOrder
#print axioms history_profile_step

/-- The final rectangle still carries every derivative of the terminal
source. Each earlier one pays for the next spatial moment and every
derivative needed by either real section. -/
theorem history_profile_chain (moments J L : ℕ) :
    let profile := fun p => historyProfileOrder request moments J (L-p)
    let need := historyProfileOrder request moments J (L+1)
    let rect := fun p => historyProfileRectangle request (profile p)
    profile L = J ∧
    (∀ p, J ≤ profile p ∧ profile p+1 ≤ need ∧ request (profile p) ⊆ rect p ∧
      Finset.Iic (profile p,profile p+1) ⊆ rect p) ∧
    (∀ p < L, (rect (p+1)).sup Prod.fst+moments ≤ profile p ∧
      (rect (p+1)).sup Prod.snd ≤ profile p) ∧
    (rect 0).sup Prod.fst+moments ≤ need ∧ (rect 0).sup Prod.snd ≤ need ∧
    ∀ j ≤ J, (0,j) ∈ rect L := by
  intro profile need rect
  have mono : Monotone (historyProfileOrder request moments J) := by
    apply monotone_nat_of_le_succ
    intro i
    exact (Nat.le_succ _).trans (history_profile_step request moments J i).1
  have last : profile L = J := by simp only [profile,Nat.sub_self,historyProfileOrder]
  have head := (history_profile_step request moments J L).2.2.2.2
  refine ⟨last,?_,?_,head.1,head.2,?_⟩
  · intro p
    have step := history_profile_step request moments J (L-p)
    exact ⟨(show J = historyProfileOrder request moments J 0 by rfl).trans_le
        (mono (Nat.zero_le _)),step.1.trans (mono (Nat.succ_le_succ (Nat.sub_le _ _))),
      step.2.2.1,step.2.2.2.1⟩
  · intro p hp
    have step := (history_profile_step request moments J (L-(p+1))).2.2.2.2
    rw [show L-(p+1)+1 = L-p by omega] at step
    exact step
  · intro j hj
    unfold rect
    rw [last]
    exact Finset.mem_union_right _ (Finset.mem_Iic.mpr
      (show ((0,j):ℕ × ℕ) ≤ (J,J+1) from ⟨Nat.zero_le _,hj.trans (Nat.le_succ _)⟩))

#print axioms history_profile_chain

/-- The extra order in the material purchase belongs to the original
normal row. It is in addition to both the mask derivative and the
entire translated rectangle. -/
def historyProfileDemand (par : PhysicalFeedbackParameters n stage)
    (extra : ℕ → ℕ) (J : ℕ) : ℕ :=
  let L := 2*nativeGridFeedbackDepth n stage+1
  max (extra J) (historyProfileOrder request (historyProfileMoments par) (8*(J+1)+1) (L+1+1)+1)

theorem history_profile_schedule (par : PhysicalFeedbackParameters n stage)
    (extra : ℕ → ℕ) (N depth : ℕ) :
    let L := 2*nativeGridFeedbackDepth n stage+1
    let moments := historyProfileMoments par
    let demand := historyProfileDemand request par extra
    let grade := historyGrade depth N demand
    ∀ i : Fin depth,
    let J := grade i.succ
    let base := 8*(J+1)+1
    let profile := fun p => historyProfileOrder request moments base (L+1-p)
    let need := historyProfileOrder request moments base (L+1+1)
    let rect := fun p => historyProfileRectangle request (profile p)
    N+3 ≤ grade i.castSucc ∧ extra J ≤ grade i.castSucc ∧
    need+1 ≤ grade i.castSucc ∧ grade i.castSucc ≤ grade 0 ∧
    (∀ p, base ≤ profile p ∧ profile p+1 ≤ need) ∧
    (∀ p < L+1, (rect (p+1)).sup Prod.fst+moments ≤ profile p ∧
      (rect (p+1)).sup Prod.snd ≤ profile p) ∧
    (∀ p, request (profile p) ⊆ rect p ∧ Finset.Iic (profile p,profile p+1) ⊆ rect p) ∧
    (∀ j ≤ base, (0,j) ∈ rect (L+1)) := by
  intro L moments demand grade i J base profile need rect
  have outer := (history_grade depth N demand).2 i
  have paid : max (extra J) (need+1) ≤ grade i.castSucc := outer.2.1
  have inner := history_profile_chain request moments base (L+1)
  exact ⟨outer.1,(le_max_left _ _).trans paid,(le_max_right _ _).trans paid,outer.2.2.2,
    fun p => ⟨(inner.2.1 p).1,(inner.2.1 p).2.1⟩,inner.2.2.1,
    fun p => (inner.2.1 p).2.2,inner.2.2.2.2.2⟩

#print axioms historyProfileDemand
#print axioms history_profile_schedule

/-- All Cartesian profile input requests incurred by the two physical
rows up to the chosen local order, before any room or slot is drawn. -/
def registeredRoomKernelRequest (rectangles : ℕ → ℕ → Finset (ℕ × ℕ)) (J : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.Iic (J+2,J+1)).biUnion fun p => rectangles p.1 p.2

theorem registered_room_kernel_request (rectangles : ℕ → ℕ → Finset (ℕ × ℕ))
    {J k l : ℕ} (hk : k ≤ J+2) (hl : l ≤ J+1) :
    rectangles k l ⊆ registeredRoomKernelRequest rectangles J := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨(k,l),Finset.mem_Iic.mpr ⟨hk,hl⟩,hp⟩

/-- The actual left-room layer grade. The physical stencil degree is
fixed first and is not increased by the analytic history. -/
def registeredRoomLayerGrade (n depth N q : ℕ) (t : Fin depth) : ℕ :=
  (historyGrade depth N (fun J => max (J+q+n+1) (N+3)+q)) t.succ

/-- The independent high observer for the actual room schedule, at its
chosen number of spatial moments. The polynomial grade is unchanged. -/
def registeredRoomHistoryObserverAtMoments (n stage depth N q moments : ℕ) : ℕ :=
  Finset.univ.sup fun t : Fin depth =>
    historyProfileOrder request moments
      (8*(registeredRoomLayerGrade n depth N q t+1)+1) (2*nativeGridFeedbackDepth n stage+3)+2

theorem registered_room_history_observer_at_moments (n stage depth N q moments : ℕ) (t : Fin depth) :
    let L := 2*nativeGridFeedbackDepth n stage+1
    let grade := registeredRoomLayerGrade n depth N q t
    let base := 8*(grade+1)+1
    let need := historyProfileOrder request moments base (L+2)
    let profile := fun p => historyProfileOrder request moments base (L+1-p)
    let rect := fun p => historyProfileRectangle request (profile p)
    need+2 ≤ registeredRoomHistoryObserverAtMoments request n stage depth N q moments ∧
    profile (L+1) = base ∧
    (∀ p, base ≤ profile p ∧ profile p+1 ≤ need ∧ request (profile p) ⊆ rect p ∧
      Finset.Iic (profile p,profile p+1) ⊆ rect p) ∧
    (∀ p < L+1, (rect (p+1)).sup Prod.fst+moments ≤ profile p ∧
      (rect (p+1)).sup Prod.snd ≤ profile p) ∧
    (rect 0).sup Prod.fst+moments ≤ need ∧ (rect 0).sup Prod.snd ≤ need ∧
    ∀ j ≤ base, (0,j) ∈ rect (L+1) := by
  intro L grade base need profile rect
  have bound := Finset.le_sup (s:=(Finset.univ : Finset (Fin depth)))
    (f:=fun t : Fin depth =>
      historyProfileOrder request moments (8*(registeredRoomLayerGrade n depth N q t+1)+1)
        (2*nativeGridFeedbackDepth n stage+3)+2) (Finset.mem_univ t)
  have visits : L+2 = 2*nativeGridFeedbackDepth n stage+3 := by dsimp [L]; omega
  have bought : need+2 ≤ registeredRoomHistoryObserverAtMoments request n stage depth N q moments := by
    dsimp only [need,registeredRoomHistoryObserverAtMoments]
    rw [visits]
    exact bound
  exact ⟨bought,history_profile_chain request moments base (L+1)⟩

/-- The original moment-price schedule is a specialization. -/
def registeredRoomHistoryObserver (par : PhysicalFeedbackParameters n stage)
    (depth N q : ℕ) : ℕ :=
  registeredRoomHistoryObserverAtMoments request n stage depth N q (historyProfileMoments par)

theorem registered_room_history_observer (par : PhysicalFeedbackParameters n stage)
    (depth N q : ℕ) (t : Fin depth) :
    let L := 2*nativeGridFeedbackDepth n stage+1
    let moments := historyProfileMoments par
    let grade := registeredRoomLayerGrade n depth N q t
    let base := 8*(grade+1)+1
    let need := historyProfileOrder request moments base (L+2)
    let profile := fun p => historyProfileOrder request moments base (L+1-p)
    let rect := fun p => historyProfileRectangle request (profile p)
    need+2 ≤ registeredRoomHistoryObserver request par depth N q ∧
    profile (L+1) = base ∧
    (∀ p, base ≤ profile p ∧ profile p+1 ≤ need ∧ request (profile p) ⊆ rect p ∧
      Finset.Iic (profile p,profile p+1) ⊆ rect p) ∧
    (∀ p < L+1, (rect (p+1)).sup Prod.fst+moments ≤ profile p ∧
      (rect (p+1)).sup Prod.snd ≤ profile p) ∧
    (rect 0).sup Prod.fst+moments ≤ need ∧ (rect 0).sup Prod.snd ≤ need ∧
    ∀ j ≤ base, (0,j) ∈ rect (L+1) :=
  registered_room_history_observer_at_moments request n stage depth N q (historyProfileMoments par) t

/-- The extra thin-tail moment is chosen before the ordinary tape. Its
radius is h^β, not the inter-layer spacing exponent β/depth. -/
def registeredRoomThinMoments (stage visits : ℕ) (β η : ℝ) : ℕ :=
  max (exists_nat_gt ((blockExponent stage/640)/β)).choose ⌈(6+(visits:ℝ)*η)/β⌉₊

theorem registered_room_thin_moments (stage visits : ℕ) (β η : ℝ) (positive : 0 < β) :
    let p := registeredRoomThinMoments stage visits β η
    blockExponent stage/640 < (p:ℝ)*β ∧ 6+(visits:ℝ)*η ≤ (p:ℝ)*β := by
  intro p
  have base := (exists_nat_gt ((blockExponent stage/640)/β)).choose_spec
  have small := (div_lt_iff₀ positive).mp base
  have first : ((exists_nat_gt ((blockExponent stage/640)/β)).choose:ℝ) ≤ p :=
    Nat.cast_le.mpr (le_max_left _ _)
  have second : (⌈(6+(visits:ℝ)*η)/β⌉₊:ℝ) ≤ p :=
    Nat.cast_le.mpr (le_max_right _ _)
  exact ⟨small.trans_le (mul_le_mul_of_nonneg_right first positive.le),
    (div_le_iff₀ positive).mp ((Nat.le_ceil _).trans second)⟩

#print axioms registered_room_history_observer_at_moments
#print axioms registered_room_thin_moments

/-- The high-order request compares the actual pitches only. It does not
assert equality of samplers, geometric constants or allocation caps. -/
theorem registered_room_history_observer_of_same_pitch
    (par other : PhysicalFeedbackParameters n stage) (pitch : par.β = other.β)
    (depth N q : ℕ) :
    registeredRoomHistoryObserver request par depth N q =
      registeredRoomHistoryObserver request other depth N q := by
  have moments : historyProfileMoments par = historyProfileMoments other := by
    simp only [historyProfileMoments,pitch]
  simp only [registeredRoomHistoryObserver,moments]

#print axioms registered_room_kernel_request
#print axioms registered_room_history_observer_of_same_pitch
#print axioms registeredRoomLayerGrade
#print axioms registeredRoomHistoryObserver
#print axioms registered_room_history_observer

/-- Spend the actual thin mask estimate at the strengthened moment index.
The extra exponent cancels the number of genuine inverse visits. -/
theorem registered_room_thin_tail_envelope
    (stage visits : ℕ) (β η : ℝ) (positive:0<β)
    {h:ℝ} (hp:0<h) (h₁:h≤1) (A T:ℝ) (An:0≤A) :
    let p := registeredRoomThinMoments stage visits β η
    T≤A*h^((p:ℝ)*β) → T≤A*h^(6+(visits:ℝ)*η) := by
  intro p bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp h₁ (registered_room_thin_moments stage visits β η positive).2) An)

#print axioms registered_room_thin_tail_envelope

/-- The same observer, computed on the grade function actually received
by W1. The canonical primary grade is only a specialization of this
operation; the station processor need not recompute it. -/
def registeredLayerHistoryObserverAtMoments {depth : ℕ}
    (n stage : ℕ) (grade : Fin depth → ℕ) (moments : ℕ) : ℕ :=
  Finset.univ.sup fun t : Fin depth =>
    historyProfileOrder request moments (8*(grade t+1)+1) (2*nativeGridFeedbackDepth n stage+3)+2

theorem registered_layer_history_observer_le {depth : ℕ}
    (n stage : ℕ) (grade : Fin depth → ℕ) (moments : ℕ) (t : Fin depth) :
    historyProfileOrder request moments (8*(grade t+1)+1) (2*nativeGridFeedbackDepth n stage+3)+2 ≤
      registeredLayerHistoryObserverAtMoments request n stage grade moments :=
  Finset.le_sup (f:=fun p : Fin depth =>
    historyProfileOrder request moments (8*(grade p+1)+1) (2*nativeGridFeedbackDepth n stage+3)+2)
      (Finset.mem_univ t)

theorem registered_layer_history_observer_on_primary (n stage depth N q moments : ℕ) :
    registeredLayerHistoryObserverAtMoments request n stage
      (registeredRoomLayerGrade n depth N q) moments =
      registeredRoomHistoryObserverAtMoments request n stage depth N q moments := rfl

#print axioms registered_layer_history_observer_le
#print axioms registered_layer_history_observer_on_primary

/-- To pay the legacy cost at every actual visit rather than just its
final defect, reserve the full low prefix exponent in the thin tail.
The same scalar pitch and original layer grade still determine the
observer; this reserve does not feed back into the stencil. -/
def registeredRoomThinVisitMoments (n stage : ℕ) (β η : ℝ) : ℕ :=
  registeredRoomThinMoments stage (2*nativeGridFeedbackDepth n stage+2) β
    (η+7*(blockExponent stage/5120))

theorem registered_room_thin_visit_moments (n stage : ℕ) (β η : ℝ) (positive:0<β) :
    let visits := 2*nativeGridFeedbackDepth n stage+2
    let p := registeredRoomThinVisitMoments n stage β η
    blockExponent stage/640 < (p:ℝ)*β ∧
      6+(visits:ℝ)*(η+7*(blockExponent stage/5120)) ≤ (p:ℝ)*β :=
  registered_room_thin_moments stage (2*nativeGridFeedbackDepth n stage+2) β
    (η+7*(blockExponent stage/5120)) positive

#print axioms registered_room_thin_visit_moments

end CriticalEmbedding.Feedback.PhysicalBand
