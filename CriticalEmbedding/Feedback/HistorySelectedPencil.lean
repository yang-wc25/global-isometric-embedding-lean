import CriticalEmbedding.Feedback.HistorySelectedWord
import CriticalEmbedding.Feedback.HistoryRetainedVisibility
import CriticalEmbedding.Feedback.HistoryFinePencil

/-! # The fixed reference test on a selected mixed return

Read a selected integer word of the installed list on the uncut
angular draw. Its nonzero occurrence gives a common physical point,
which proves every required visibility incidence. The determinant is
then read on the original integer register at the fine reference.
-/

noncomputable section
open Set Function Metric Manifold Bundle
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation Endpoint Correction.IntegerCarriers
variable {n stage : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype L] [DecidableEq L] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ X

theorem history_register_frequency {N : ℕ}
    (m : Fin N →₀ ℤ) (word : (ℕ⊕ℕ) →₀ ℤ) (signed : m.embDomain (historyRegister N) = word)
    (period : Fin N → ℝ) (registered : (ℕ⊕ℕ) → ℝ)
    (same : ∀ i : Fin N, registered (Sum.inl i.val) = period i)
    (reference : ℝ) (frozen : Fin N → Cov) (freq : (ℕ⊕ℕ) → Cov)
    (equal : ∀ i ∈ m.support, freq (Sum.inl i.val) = frozen i) :
    (∑ a ∈ word.support, ((word a:ℝ)*(reference/registered a)) • freq a) =
      ∑ i ∈ m.support, ((m i:ℝ)*(reference/period i)) • frozen i := by
  let index := historyRegister N
  have support : word.support = m.support.map index := by rw [← signed] <;> rfl
  have value (i) : word (index i) = m i := by rw [← signed]; simp [index]
  rw [support,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  rw [value i,show registered (index i) = period i from same i,
    show freq (index i) = frozen i from equal i hi]

#print axioms history_register_frequency

theorem history_selected_fine_pencil {J : Type*} [Fintype J] [DecidableEq J] (par : PhysicalFeedbackParameters n stage)
    {δ A : ℝ} (dp : 0 < δ) (big : 1 ≤ A) :
    ∃ entry : Pos, ∀ site : MixedPhysicalSite (ℕ⊕ℕ) L n M, site.amplitude ≤ (entry:ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ site.window j → p ∈ site.window i → y ∈ (site.chart i).source →
      (site.scale:ℝ)*dist (site.chart i y) (site.chart i p) ≤ δ →
      y ∈ (site.chart j).source ∧
        dist (site.chart j y) (site.chart j p) ≤ A*dist (site.chart i y) (site.chart i p)) →
    let h := site.amplitude
    let e := blockExponent stage
    let halo := ((A+1)*2)*h^(e/2-par.β)
    let reference := h^(e+2*par.β)
    ∀ u : Pos, (u:ℝ) = 33*h^(e/2-e/640)/128 →
    ∀ {levels : ℕ}, 0 < levels → ∀ (family : Fin levels → PhysicalBand n M)
      (s : Fin levels → ℝ) {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
      (slot : ∀ t, Fin (family t).count ↪ Bank t),
    let Key := Σ t, Bank t
    let idx := historyRetainedIndex family slot
    let width := fun a : Key => bandWidth par levels h (a.1.val+1)
    let U := total family s
    ∀ (cover : MixedPrimaryCover site U) (owner : Key → L)
      (center point : Key → X) (window : Key → Set X)
      (pencil : Key → Cov → Matrix J J ℝ) (frozen : Key → Key → Cov),
    let zone := historyVisibleZone site.chart owner point window halo
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆ window a) →
    (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val+1))^2) →
    (∀ i : Fin (Fintype.card (Label family)), let a := idx i
      point a ∈ (site.chart (owner a)).target ∧ point a ∈ closedBall (center a) (4*(u:ℝ)) ∧
      ∀ x ∈ (site.chart (cover.source i)).symm '' cover.body i,
        x ∈ site.window (owner a) ∧
        ‖site.chart (owner a) x - point a‖ ≤ width a*(2/h^par.β)) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a:ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b:ℝ)*(reference/(width b)^2)
        (∀ b ∈ full.support, 0 < reference ∧ reference ≤ (width b)^2 ∧
          h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
        h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    ∀ (V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
      (b : L) (alphabet : Finset (ℕ⊕ℕ)) (K : Set X), K ⊆ (site.chart b).target →
    (∀ j : Fin (Fintype.card (Label family)), site.wavelength b (Sum.inl j.val) = wave family j) →
    (1 ≤ i.val → site.uses V (site.forcing U U U 0)) →
    (2 ≤ i.val → site.uses Z (site.forcing U V U 1)) →
    ∀ l ∈ selectedReturnWordSet alphabet (i.val+2) K (site.forcing U V Z i b),
      2 ≤ l.support.card →
      ∃ z ∈ K, ∃ m : Fin (Fintype.card (Label family)) →₀ ℤ,
      m.embDomain (historyRegister _) = l ∧ (∑ j ∈ m.support, |(m j:ℝ)|) ≤ 4 ∧
      (∀ j ∈ m.support, (site.chart b).symm z ∈ (site.chart (cover.source j)).symm '' cover.body j) ∧
      ∃ a ∈ m.support, ∀ freq : (ℕ⊕ℕ) → Cov,
      (∀ j ∈ m.support, freq (Sum.inl j.val) = frozen (idx a) (idx j)) →
      h^par.detLoss < |(pencil (idx a)
        (∑ k ∈ l.support, ((l k:ℝ)*(reference/site.wavelength b k)) • freq k)).det| := by
  obtain ⟨entry,visible⟩ := history_retained_visibility (L:=L) (M:=M) par dp big
  refine ⟨entry,?_⟩
  intro site entered compare h e halo reference u scale levels positive family s Bank finite slot
    Key idx width U cover owner center point window pencil frozen zone inside same held paid
    V Z i b alphabet K target waves priorB priorC l selected many
  obtain ⟨z,hz,m,signed,cards,mass,touch⟩ := history_selected_word site U V Z i cover
    (fun _ => rfl) b alphabet K target priorB priorC l selected
  obtain ⟨enough,short,common,_,_⟩ := visible site entered compare u scale positive family slot
    owner center point window inside ((site.chart b).symm z) m (many.trans_eq cards.symm) mass
      (fun j hj => ⟨(held j).1,(held j).2.1,(held j).2.2 _ (touch j hj).2.2⟩)
  obtain ⟨a,ha,_,det⟩ := history_fine_pencil par h family slot same pencil frozen m
    (paid _ enough short common)
  refine ⟨z,hz,m,signed,mass,fun j hj => (touch j hj).2.2,a,ha,?_⟩
  intro freq read
  rw [history_register_frequency m l signed (wave family) (site.wavelength b) waves
    reference (fun j => frozen (idx a) (idx j)) freq read]
  exact det

#print axioms history_selected_fine_pencil

end CriticalEmbedding.Feedback.PhysicalBand
