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

/-- A thin cutoff can spend one extra moment chosen after the native visit
depth and sampling parameters are fixed, but before the room is bought.
It covers every genuine repetition of the sampled spectral inverse. -/
def historyRetunedTailMoments (par : PhysicalFeedbackParameters n stage) (τ : ℝ) : ℕ :=
  let L := 2*nativeGridFeedbackDepth n stage+1
  max (historyProfileMoments par) ⌈(6+((L+1:ℕ):ℝ)*par.η)/τ⌉₊

theorem history_retuned_tail_moment_paid (par : PhysicalFeedbackParameters n stage)
    (τ : ℝ) (tp : 0<τ) :
    let L := 2*nativeGridFeedbackDepth n stage+1
    let p := historyRetunedTailMoments par τ
    historyProfileMoments par≤p ∧ 6+((L+1:ℕ):ℝ)*par.η≤(p:ℝ)*τ := by
  intro L p
  have hi : ⌈(6+((L+1:ℕ):ℝ)*par.η)/τ⌉₊≤p := le_max_right _ _
  exact ⟨le_max_left _ _,(div_le_iff₀ tp).1 ((Nat.le_ceil _).trans (by exact_mod_cast hi))⟩


/-- Spend the configured moment in the actual thin-tail price. The added
power is read from the previously fixed visit count. -/
theorem history_retuned_tail_envelope (par : PhysicalFeedbackParameters n stage)
    (τ : ℝ) (tp : 0<τ) {h : ℝ} (hp : 0<h) (h₁ : h≤1)
    (A T : ℝ) (An : 0≤A) :
    let L := 2*nativeGridFeedbackDepth n stage+1
    let p := historyRetunedTailMoments par τ
    T≤A*h^((p:ℝ)*τ) → T≤A*h^(6+((L+1:ℕ):ℝ)*par.η) := by
  intro L p small
  exact small.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp h₁ (history_retuned_tail_moment_paid par τ tp).2) An)

#print axioms history_retuned_tail_envelope

/-- Enter the stronger thin-tail rectangle through the original extra
order of the history purchase. The sampler, native visit count and
already prescribed observation grade do not change. -/
def historyRetunedTailExtra (par : PhysicalFeedbackParameters n stage)
    (τ : ℝ) (extra : ℕ → ℕ) (J : ℕ) : ℕ :=
  let L := 2*nativeGridFeedbackDepth n stage+1
  max (extra J)
    (historyProfileOrder request (historyRetunedTailMoments par τ) (8*(J+1)+1) (L+1+1)+1)

theorem history_retuned_tail_schedule (par : PhysicalFeedbackParameters n stage)
    (τ : ℝ) (tp : 0<τ) (extra : ℕ → ℕ) (N depth : ℕ) :
    let L := 2*nativeGridFeedbackDepth n stage+1
    let moments := historyRetunedTailMoments par τ
    let uplift := historyRetunedTailExtra request par τ extra
    let demand := historyProfileDemand request par uplift
    let grade := historyGrade depth N demand
    ∀ i : Fin depth,
    let J := grade i.succ
    let base := 8*(J+1)+1
    let profile := fun p => historyProfileOrder request moments base (L+1-p)
    let need := historyProfileOrder request moments base (L+1+1)
    let rect := fun p => historyProfileRectangle request (profile p)
    N+3≤grade i.castSucc ∧ extra J≤grade i.castSucc ∧
    need+1≤grade i.castSucc ∧ grade i.castSucc≤grade 0 ∧
    6+((L+1:ℕ):ℝ)*par.η≤(moments:ℝ)*τ ∧
    (∀ p, base≤profile p ∧ profile p+1≤need) ∧
    (∀ p<L+1,(rect (p+1)).sup Prod.fst+moments≤profile p ∧
      (rect (p+1)).sup Prod.snd≤profile p) ∧
    (∀ p,request (profile p)⊆rect p ∧ Finset.Iic (profile p,profile p+1)⊆rect p) ∧
    (∀ j≤base,(0,j)∈rect (L+1)) := by
  intro L moments uplift demand grade i J base profile need rect
  have old := history_profile_schedule request par uplift N depth i
  have bought : max (extra J) (need+1)≤grade i.castSucc := old.2.1
  have inner := history_profile_chain request moments base (L+1)
  exact ⟨old.1,(le_max_left _ _).trans bought,(le_max_right _ _).trans bought,old.2.2.2.1,
    (history_retuned_tail_moment_paid par τ tp).2,
    fun p ↦ ⟨(inner.2.1 p).1,(inner.2.1 p).2.1⟩,inner.2.2.1,
    fun p ↦ (inner.2.1 p).2.2,inner.2.2.2.2.2⟩

#print axioms history_retuned_tail_moment_paid
#print axioms history_retuned_tail_schedule

end CriticalEmbedding.Feedback.PhysicalBand
