import CriticalEmbedding.Feedback.HistoryReturnRooms
import CriticalEmbedding.Feedback.HistoryReturnWindows

/-! # Propagate the measured ancestry of the physical returns

Record both the closed union of realized supports and its inclusion
in the original receiver. The next solve sees the original occupied
letters of the current mask, even when a solved field fills the ball.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
open Convergence.RegisteredGridSpectrum
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Reg n M

theorem history_return_successors
    (site : MixedPhysicalSite Reg L n M) (origin : L → X) (mesh : Pos)
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (site.atlas.part i) →
      gridCardinalStencil (nativeChart (site.chart i) (origin i) mesh x) ⊆ box)
    (U V Z : Weight) (i : Fin 3) (cover : MixedPrimaryCover site U)
    (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (fits : 2*materialGridRadius n mesh ≤ site.atlas.radius) :
    let G := historyReturnSpectrum site origin mesh box enough U V Z i cover second third
    let Cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let cell := mixedGridCell G.labels
    let room := fun c => tsupport (G.partition c)
    let W := fun c : Cuts => historyReceiver site origin mesh c.val.1 c.val.2
    ∀ (p : Fin G.count → QuarticModeField n M) (Y : Weight),
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      let c := cell a
      let z := nativeGridCenter (origin (G.origin c)) mesh c.val.2
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        (site.chart (G.origin c)).symm '' ball z (materialGridRadius n mesh)) →
    Y.hasLetterOrder (i.val+2) →
    (∀ windows : Cuts → Set M, (∀ t, tsupport (G.partition t) ⊆ windows t) →
      (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) →
      Y.carriedByRooms windows G.palette) →
    Y.carriedByRooms (historyReturnWindow G p) G.palette ∧
    (i.val = 0 → Y.hasLetterOrder 2 ∧ Y.carriedByRooms W
      (fun c => U.occupiedLetters (room c))) ∧
    (i.val = 1 → Y.hasLetterOrder 3 ∧ Y.carriedByRooms W
      (fun c => U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) := by
  intro G Cuts cell room W p Y placed order carry
  have spec := (history_return_rooms site origin mesh box enough U V Z i cover second third).2.2
  obtain ⟨inside,single⟩ := history_return_windows G p origin mesh (fun c => c.val.2)
    (fun c => (spec c).2.1) (fun c => (spec c).2.2.1) fits placed
  have actual := carry (historyReturnWindow G p) (fun c => (inside c).2.1) single
  have pulled : Y.carriedByRooms W (fun c => occupiedFeedbackPalette U V Z i (room c)) := by
    intro a
    obtain ⟨c,subset,support⟩ := actual a
    refine ⟨c,?_,?_⟩
    · rw [(spec c).2.2.2] at subset
      exact subset
    · intro x hx
      exact ((inside c).2.2.2 x (support hx)).2
  refine ⟨actual,?_,?_⟩
  · intro zero
    rw [zero] at order
    exact ⟨order,by simpa only [occupiedFeedbackPalette,zero,show ¬1 ≤ (0:ℕ) by decide,
      show ¬2 ≤ (0:ℕ) by decide,if_false,Finset.union_empty] using pulled⟩
  · intro one
    rw [one] at order
    exact ⟨order,by simpa only [occupiedFeedbackPalette,one,le_refl,show ¬2 ≤ (1:ℕ) by decide,
      if_true,if_false,Finset.union_empty] using pulled⟩

#print axioms history_return_successors

end CriticalEmbedding.Feedback.PhysicalBand
