import CriticalEmbedding.Feedback.TaylorVisibleZone
import CriticalEmbedding.Feedback.TaylorRadialPencil

/-! # Freeze the pencil at a surviving letter of the signed word

A raw four-slot test can contain padding and cancellations. Fix its
anchor using only the integer word and the first slot. When a completed
draw presents the word with all slots surviving, this convention uses
exactly the first slot of the presentation.
-/

noncomputable section
open Set Function MeasureTheory Measure Manifold GlobalEmbedding.Paper
open scoped BigOperators Classical ENNReal ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Installation
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.NewBatch07.Sublevel
set_option backward.isDefEq.respectTransparency false

section Support
variable {Key : Type*} [DecidableEq Key]

def taylorPencilAnchor (m : Key →₀ ℤ) (first : Key) : Key :=
  if first ∈ m.support then first else
    if live : m.support.Nonempty then live.choose else first

theorem taylor_anchor_first (m : Key →₀ ℤ) {first : Key} (kept : first ∈ m.support) :
    taylorPencilAnchor m first = first := by
  rw [taylorPencilAnchor,if_pos kept]

theorem taylor_anchor_pair (m : Key →₀ ℤ) (first : Key) (two : 2 ≤ m.support.card) :
    let a := taylorPencilAnchor m first
    a ∈ m.support ∧ ∃ b ∈ m.support, a ≠ b := by
  intro a
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp two
  have live : m.support.Nonempty := ⟨i,hi⟩
  have kept : a ∈ m.support := by
    by_cases hit : first ∈ m.support
    · simpa only [a,taylor_anchor_first m hit] using hit
    · unfold a taylorPencilAnchor
      rw [if_neg hit,dif_pos live]
      exact live.choose_spec
  refine ⟨kept,?_⟩
  by_cases eq : a = i
  · exact ⟨j,hj,fun same => ne (eq.symm.trans same)⟩
  exact ⟨i,hi,eq⟩

/-- This is the raw integer sum of four occurrences, before the angular
draw. Only membership of the two surviving labels is needed for visibility. -/
theorem taylor_anchor_occurrences (s : Fin 4 → Fin 3) (l : Fin 4 → Key)
    (zone : Key → Finset Key) (nearby : ∀ i j, l j ∈ zone (l i)) :
    let m : Key →₀ ℤ := ∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)
    let a := taylorPencilAnchor m (l 0)
    2 ≤ m.support.card →
      (∑ b ∈ m.support, |(m b:ℝ)|) ≤ 4 ∧
      a ∈ m.support ∧ a ∈ zone a ∧
      ∃ b ∈ m.support, a ≠ b ∧ b ∈ zone a ∧ a ∈ zone b := by
  intro m a two
  let sign := fun i => (((s i).val:ℤ)-1)
  let term := fun i => (Finsupp.single (l i) (sign i) : Key →₀ ℤ)
  have bound (i) : |(sign i:ℝ)| ≤ 1 := by
    have h₀ : 0 ≤ ((s i).val:ℝ) := Nat.cast_nonneg _
    have h₂ : ((s i).val:ℝ) ≤ 2 := by
      exact_mod_cast (show (s i).val ≤ 2 from Nat.le_of_lt_succ (s i).isLt)
    unfold sign
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_one,abs_le]
    constructor <;> linarith only [h₀,h₂]
  have member {b} (hb : b ∈ m.support) : ∃ i, l i = b := by
    by_contra miss
    have different (i) : l i ≠ b := fun eq => miss ⟨i,eq⟩
    apply Finsupp.mem_support_iff.mp hb
    simp only [m,Finsupp.finsetSum_apply,Finsupp.single_apply,different,if_false,Finset.sum_const_zero]
  have visible {b c} (hb : b ∈ m.support) (hc : c ∈ m.support) : c ∈ zone b := by
    obtain ⟨i,rfl⟩ := member hb
    obtain ⟨j,rfl⟩ := member hc
    exact nearby i j
  obtain ⟨ha,b,hb,ne⟩ := taylor_anchor_pair m (l 0) two
  refine ⟨?_,ha,visible ha ha,b,hb,ne,visible ha hb,visible hb ha⟩
  calc
    _ ≤ ∑ b ∈ m.support, ∑ i : Fin 4, |(term i b:ℝ)| := by
      apply Finset.sum_le_sum
      intro y _
      change |(((∑ i : Fin 4, term i) y:ℤ):ℝ)| ≤ _
      rw [Finsupp.finsetSum_apply,Int.cast_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4, ∑ b ∈ m.support, |(term i b:ℝ)| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hit : l i ∈ m.support
      · rw [Finset.sum_eq_single_of_mem (l i) hit]
        · simpa only [term,Finsupp.single_eq_same] using bound i
        intro b _ ne
        simp only [term,Finsupp.single_apply,if_neg (Ne.symm ne),Int.cast_zero,abs_zero]
      have off (b) (hb : b ∈ m.support) : l i ≠ b := fun eq => hit (eq.symm ▸ hb)
      rw [Finset.sum_eq_zero (fun b hb => by
        simp only [term,Finsupp.single_apply,if_neg (off b hb),Int.cast_zero,abs_zero])]
      exact zero_le_one
    _ = 4 := by simp

/-- The first two slots cancel. The two different surviving letters are
exactly 1 and 2, despite having used 0 as the initial occurrence. -/
example :
    let l : Fin 4 → Fin 3 := ![0,0,1,2]
    let s : Fin 4 → Fin 3 := ![2,0,2,0]
    let m : Fin 3 →₀ ℤ := ∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)
    m.support = {1,2} ∧ l 0 ∉ m.support ∧ taylorPencilAnchor m (l 0) ∈ m.support := by
  intro l s m
  have support : m.support = {1,2} := by
    ext x
    rw [Finsupp.mem_support_iff]
    simp only [m,Finsupp.finsetSum_apply,Finsupp.single_apply,l,s,Fin.sum_univ_succ]
    fin_cases x <;> decide
  have two : 2 ≤ m.support.card := by rw [support]; decide
  exact ⟨support,by rw [support]; change (0:Fin 3) ∉ ({1,2} : Finset (Fin 3)); decide,(taylor_anchor_pair m (l 0) two).1⟩

end Support

#print axioms taylorPencilAnchor
#print axioms taylor_anchor_first
#print axioms taylor_anchor_pair
#print axioms taylor_anchor_occurrences

/-- Holding all other letters fixed leaves one real radial coordinate
for each selected label, regardless of its number of occurrences. -/
theorem taylor_anchor_section {Key V : Type*} [DecidableEq Key]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (m : Key →₀ ℤ) {a b : Key}
    (ha : a ∈ m.support) (hb : b ∈ m.support) (ne : a ≠ b)
    (coeff : Key → ℝ) (field : Key → V) (u v : V) (x y : ℝ) :
    let shift := ∑ i ∈ (m.support.erase b).erase a, coeff i • field i
    let read := fun i => if i = a then x • u else if i = b then y • v else field i
    (∑ i ∈ m.support, coeff i • read i) =
      shift + (x*coeff a) • u + (y*coeff b) • v := by
  intro shift read
  let f := fun i => coeff i • read i
  have inner : (∑ i ∈ (m.support.erase b).erase a, f i) = shift := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨ia,rest⟩ := Finset.mem_erase.mp hi
    simp only [f,read,if_neg ia,if_neg (Finset.mem_erase.mp rest).1]
  have left : f a = (x*coeff a) • u := by
    simp only [f,read,if_pos rfl,smul_smul,mul_comm (coeff a) x]
  have right : f b = (y*coeff b) • v := by
    simp only [f,read,if_neg ne.symm,if_pos rfl,smul_smul,mul_comm (coeff b) y]
  have keep : a ∈ m.support.erase b := Finset.mem_erase.mpr ⟨ne,ha⟩
  change (∑ i ∈ m.support, f i) = _
  rw [← Finset.sum_erase_add _ f hb,← Finset.sum_erase_add _ f keep,inner,left,right]

#print axioms taylor_anchor_section

variable {n stage levels : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ (CriticalEmbedding.E n)

/-- The anchor is selected from the reduced word before any marks.
The two signed coordinates of its section use the same registered
basis and row. The threshold is the original determinant loss. -/
theorem taylor_anchor_radial (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (dim : 2 ≤ n)
    {h : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    {bank : Fin levels → Type*}
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) :
    let Key := Σ t, bank t
    let ref := h^(blockExponent stage+2*par.β)
    let wave := fun i : Key => (bandWidth par levels h (i.1.val+1))^2
    ∀ [DecidableEq Key] (basis : Key → Fin n → Cov) (rows : Key → Fin n → S)
      (s : Fin 4 → Fin 3) (l : Fin 4 → Key) (zone : Key → Finset Key),
    (∀ i j, l j ∈ zone (l i)) →
    let m : Key →₀ ℤ := ∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)
    let a := taylorPencilAnchor m (l 0)
    let p := fun ξ => (nativeRegisteredPencilMatrix tensor (basis a) (rows a) ξ).det
    let coeff := fun i : Key => (m i:ℝ)*(ref/wave i)
    2 ≤ m.support.card →
    a ∈ m.support ∧ a ∈ zone a ∧
    ∃ b ∈ m.support, a ≠ b ∧ b ∈ zone a ∧ a ∈ zone b ∧
      ∀ (field : Key → Cov) (u v : Cov) {δ r κ : ℝ}, 0 < δ → δ ≤ r → 0 < κ →
      2*κ*h^(par.η/2) ≤ |(fderiv ℝ (fderiv ℝ p) u v) v| →
      let α := fun x : ℝ => 1+δ*(x+1/2)
      let law : Measure ℝ := volume.restrict (Icc (-(1/2:ℝ)) (1/2))
      let C := bivariateCoefficientLengthConstant n (1+r) (1+r)
      let read := fun (z : ℝ × ℝ) i =>
        if i = a then α z.1 • u else if i = b then α z.2 • v else field i
      (law.prod law) {z : ℝ × ℝ | |p (∑ i ∈ m.support, coeff i • read z i)| ≤ h^par.detLoss} ≤
        ENNReal.ofReal (δ⁻¹^2*(C/κ)^(((2*n:ℕ):ℝ)⁻¹)*h^(par.η/(4*(n:ℝ)))) := by
  intro Key ref wave dec basis rows s l zone nearby m a p coeff two
  obtain ⟨mass,ha,self,b,hb,ne,ab,ba⟩ := taylor_anchor_occurrences s l zone nearby two
  obtain ⟨bounds,_,rate⟩ := taylor_visible_coefficients (bank:=bank) par positive hp unit m two mass
  refine ⟨ha,self,b,hb,ne,ab,ba,?_⟩
  intro field u v δ r κ dp dr kp strong α law C read
  let shift := ∑ i ∈ (m.support.erase b).erase a, coeff i • field i
  have card : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using dim
  have exactPrice := taylor_radial_pencil_price tensor (basis a) (rows a)
    card u v shift (coeff a) (coeff b) hp (Real.rpow_pos_of_pos hp (2*par.β)) dp dr kp
    (gain:=1) (η:=par.η) zero_le_one (bounds a ha).2.2.1 (bounds b hb).2.2.1 strong
  have same (z : ℝ × ℝ) :
      (∑ i ∈ m.support, coeff i • read z i) =
        shift + (α z.1*coeff a) • u + (α z.2*coeff b) • v :=
    taylor_anchor_section m ha hb ne coeff field u v (α z.1) (α z.2)
  have loss : (h^(2*par.β))^n*h^par.η = h^par.detLoss := by
    simpa only [one_mul] using rate 1
  simp only [same]
  simpa only [Fintype.card_fin,one_mul,mul_one,loss] using exactPrice

#print axioms taylor_anchor_radial

/-- Use the selected tuple only after the full sampling statement has
supplied its support guarantee. The same equality changes the chart,
the basis, the kernel rows and all covectors in the determinant. -/
theorem taylor_anchored_words (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) {bank : Fin levels → Type*} [∀ t, Fintype (bank t)]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    {M L : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (halo : ℝ) :
    let h := site.amplitude
    let ref := h^(blockExponent stage+2*par.β)
    let Key := Σ t, bank t
    let width := fun b : Key => bandWidth par levels h (b.1.val+1)
    ∀ [DecidableEq Key] (owner : Key → L) (point : Key → X) (active : Key → Set X)
      (basis : Key → Fin n → Cov) (rows : Key → Fin n → S)
      (Θ : Key → Type*) (letter : ∀ b, Θ b → X → Cov) (node : ∀ b, Θ b),
    let chart := fun a => site.chart (owner a)
    let zone := historyVisibleZone site.chart owner point active halo
    let pencil := fun a => nativeRegisteredPencilMatrix tensor (basis a) (rows a)
    let raw := fun (s : Fin 4 → Fin 3) (l : Fin 4 → Key) =>
      ∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)
    let freq := fun (a b : Key) (θ : Θ b) =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (letter b θ (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ b ∈ m.support, |(m b:ℝ)|) ≤ 4 →
      (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
      ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key, raw s l = m ∧ (∀ i, l i ∈ m.support) ∧
        let a := taylorPencilAnchor (raw s l) (l 0)
        h^par.detLoss < |(pencil a (∑ b ∈ m.support,
          ((m b:ℝ)*(ref/(width b)^2)) • freq a b (node b))).det|) →
    let draw := fun b => letter b (node b)
    let frozen := fun a b =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (draw b (cross (point a))).comp (fderiv ℝ cross (point a))
    ∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ b ∈ full.support, |(full b:ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b:ℝ)*(ref/(width b)^2)
        (∀ b ∈ full.support, 0 < ref ∧ ref ≤ (width b)^2 ∧
          h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
        h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det| := by
  intro h ref Key width dec owner point active basis rows Θ letter node chart zone pencil raw freq result
  refine taylor_visible_words (bank:=bank) par positive site halo owner point active pencil Θ
    letter node ?_
  intro m two mass visible
  obtain ⟨s,l,word,kept,price⟩ := result m two mass visible
  have restore : taylorPencilAnchor (raw s l) (l 0) = l 0 := by
    rw [word]
    exact taylor_anchor_first m (kept 0)
  rw [restore] at price
  exact ⟨l,kept,price⟩

#print axioms taylor_anchored_words
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
