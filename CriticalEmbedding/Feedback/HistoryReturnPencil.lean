import CriticalEmbedding.Feedback.HistorySelectedPencil
import CriticalEmbedding.Feedback.HistoryReturnWord

/-! # The fixed fine test for a room with previous returns

Read the same frozen matrix after the twice-enlarged address has
been transported to the current mask. Geometry uses the common
receiving mesh. Spectral coefficients still use the individual
unchanged squared widths. -/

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

theorem history_return_pencil {J : Type*} [Fintype J] [DecidableEq J] (par : PhysicalFeedbackParameters n stage)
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
    ∀ mesh : Pos, (mesh:ℝ) = Real.sqrt (h^e) →
    ∀ {levels : ℕ} (family : Fin levels → PhysicalBand n M)
      {Bank : Fin levels → Type*} [∀ t, Fintype (Bank t)]
      (slot : ∀ t, Fin (family t).count ↪ Bank t),
    let Key := Σ t, Bank t
    let idx := historyRetainedIndex family slot
    let width := fun a : Key => bandWidth par levels h (a.1.val+1)
    ∀ (owner : Key → L)
      (center point : Key → X) (window : Key → Set X)
      (pencil : Key → Cov → Matrix J J ℝ) (frozen : Key → Key → Cov),
    let zone := historyVisibleZone site.chart owner point window halo
    (∀ a, closedBall (center a) (8*(u:ℝ)) ⊆ window a) →
    (∀ t j, (family t).wavelength j = (bandWidth par levels h (t.val+1))^2) →
    (∀ i : Fin (Fintype.card (Label family)), let a := idx i
      point a ∈ (site.chart (owner a)).target ∧ point a ∈ closedBall (center a) (4*(u:ℝ))) →
    (∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a:ℝ)|) ≤ 4 →
      (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
      ∃ a ∈ full.support,
        let coeff := fun b : Key => (full b:ℝ)*(reference/(width b)^2)
        (∀ b ∈ full.support, 0 < reference ∧ reference ≤ (width b)^2 ∧
          h^(2*par.β) ≤ |coeff b| ∧ |coeff b| ≤ 4) ∧
        h^par.detLoss < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b)).det|) →
    ∀ (i : Fin 3) (b : L) (alphabet : Finset (ℕ⊕ℕ)) (K : Set X)
      (source : X → X → X → (((ℕ⊕ℕ) →₀ ℤ) →₀ ℝ) × (((ℕ⊕ℕ) →₀ ℤ) →₀ ℝ)),
    (∀ j : Fin (Fintype.card (Label family)), site.wavelength b (Sum.inl j.val) = wave family j) →
    let visit := fun j y => (site.chart b).symm y ∈ site.window (owner (idx j)) ∧
      ‖site.chart (owner (idx j)) ((site.chart b).symm y) - point (idx j)‖ ≤ (mesh:ℝ)*(2/h^par.β)
    (∀ l ∈ alphabet, ∃ j : Fin (Fintype.card (Label family)), (Sum.inl j.val : ℕ⊕ℕ) = l ∧ ∀ y ∈ K, visit j y) →
    ∀ l ∈ selectedReturnWordSet alphabet (i.val+2) K source, 2 ≤ l.support.card →
      ∃ z ∈ K, ∃ m : Fin (Fintype.card (Label family)) →₀ ℤ,
      m.embDomain (historyRegister _) = l ∧ (∑ j ∈ m.support, |(m j:ℝ)|) ≤ 4 ∧
      (∀ j ∈ m.support, visit j z) ∧
      ∃ a ∈ m.support, ∀ freq : (ℕ⊕ℕ) → Cov,
      (∀ j ∈ m.support, freq (Sum.inl j.val) = frozen (idx a) (idx j)) →
      h^par.detLoss < |(pencil (idx a)
        (∑ k ∈ l.support, ((l k:ℝ)*(reference/site.wavelength b k)) • freq k)).det| := by
  obtain ⟨entry,gate⟩ := history_cluster_collar par dp A big
  refine ⟨entry,?_⟩
  intro site entered compare h e halo reference u scale mesh wide levels family Bank finite slot
    Key idx width owner center point window pencil frozen zone inside same held paid
    i b alphabet K source waves visit address l selected many
  obtain ⟨z,hz,_,m,signed,cards,mass,raw⟩ := history_return_word i visit address l selected
  obtain ⟨collar,room,identity,nearby⟩ := gate h site.positive entered
  let reach := 2*h^(e/2-par.β)
  have fits : A*reach+reach ≤ (u:ℝ) := identity.symm.le.trans (room.trans_eq scale.symm)
  have close (j) (hj : j ∈ m.support) :
      dist (site.chart (owner (idx j)) ((site.chart b).symm z)) (point (idx j)) ≤ reach := by
    rw [dist_eq_norm]
    exact (raw j hj).2.2.trans (nearby mesh wide.le)
  obtain ⟨enough,short,common,_,_⟩ := history_retained_word family slot zone m
    (many.trans_eq cards.symm) mass (by
      intro a ha d hd
      obtain ⟨src,seen,limit⟩ := history_visible_pair site (zero_le_one.trans big) collar
        fits u.property compare (held a).1 (raw a ha).2.1 (raw d hd).2.1 (close a ha) (close d hd)
          (held d).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,src,inside _ seen,limit.trans_eq identity.symm⟩)
  obtain ⟨a,ha,_,det⟩ := history_fine_pencil par h family slot same pencil frozen m
    (paid _ enough short common)
  refine ⟨z,hz,m,signed,mass,fun j hj => (raw j hj).2,a,ha,?_⟩
  intro freq read
  rw [history_register_frequency m l signed (wave family) (site.wavelength b) waves
    reference (fun j => frozen (idx a) (idx j)) freq read]
  exact det

#print axioms history_return_pencil

end CriticalEmbedding.Feedback.PhysicalBand
