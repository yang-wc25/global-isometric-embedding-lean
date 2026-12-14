import CriticalEmbedding.Feedback.HistoryMixedSpectrum
import CriticalEmbedding.Feedback.HistoryMixedCoefficients
import CriticalEmbedding.Feedback.HistoryPhaseRegister

/-! # The actual selected harmonic and its own wavelength

The cell palette consists of the retained primary labels. Its single
letter therefore has a layer index and an actual paid wavelength.
Use that period, including at every intermediate layer, for the two
signed returns. Neither the period nor the frequency is rounded.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers

variable {n levels stage : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Reg" => (ℕ⊕ℕ)
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_fine_return_clock (par : PhysicalFeedbackParameters n stage)
    (positive : 0 < levels) (site : MixedPhysicalSite Reg L n M)
    (width : site.exponent = blockExponent stage+2*par.β)
    (tiny : Real.sqrt (site.amplitude^(blockExponent stage)) ≤ 1/2)
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ)
    (scheduled : ∀ t j, (family t).wavelength j =
      (bandWidth par levels site.amplitude (t.val+1))^2)
    (cover : MixedPrimaryCover site (total family s))
    (named : ∀ j, cover.primary j = Sum.inl j.val)
    (V Z : MixedPhysicalWeight Reg n M) (i : Fin 3) (o : L) (room mask : Set X)
    (word : Reg →₀ ℤ)
    (selected : word ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette site (total family s) cover o room)
      (i.val+2) mask (site.forcing (total family s) V Z i o))
    (one : word.support.card ≤ 1) :
    let tune := historyPad (wave family) 1
    let coarse := Real.sqrt (site.amplitude^(blockExponent stage))
    ∃ j : Fin (Fintype.card (Label family)),
      let l : Reg := Sum.inl j.val
      let level := (read family j).1.val+1
      let d := bandWidth par levels site.amplitude level
      (∃ z ∈ room, (site.chart o).symm z ∈ (site.chart (cover.source j)).symm '' cover.body j) ∧
      cover.primary j = l ∧ level ≤ levels ∧
      0 < d ∧ d ≤ coarse ∧ tune l = d^2 ∧ site.δ ≤ tune l ∧
      ∃ a : ℤ, 1 ≤ a ∧ a ≤ (i.val:ℤ)+2 ∧ a ≤ 4 ∧
        (word = Finsupp.single l a ∨ word = -Finsupp.single l a) ∧
        (∃ z ∈ mask, ∃ x y, foldedIntegerSource
          (site.forcing (total family s) V Z i o x y z) (Finsupp.single l a) ≠ 0) ∧
        ∃ u : Pos, (u:ℝ) = registeredHarmonicScale (tune l) a ∧
          (u:ℝ)^2 = 2*tune l/(a:ℝ) ∧ site.δ ≤ 2*(u:ℝ)^2 ∧
          (u:ℝ) ≤ min 1 (2*coarse) ∧
          ∀ k : ℕ, max 1 ((site.δ / (u:ℝ)^2)^k) ≤ (2:ℝ)^k := by
  intro tune coarse
  rcases registered_selected_harmonic (grade:=i) selected with many |
    ⟨l,inRoom,a,lower,high,four,orientation,present⟩
  · omega
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp inRoom
  rw [named j] at orientation present
  refine ⟨j,?_⟩
  intro l level d
  have cap : level ≤ levels := (read family j).1.isLt
  have paid : tune l = d^2 :=
    (history_pad_read (wave family) 1 j).trans (scheduled (read family j).1 (read family j).2)
  have range := band_range par positive site.positive site.small level cap
  have front := history_wave_ratio par positive site.positive site.small cap le_rfl
  have last : site.δ = (bandWidth par levels site.amplitude levels)^2 := by
    unfold MixedPhysicalSite.δ
    rw [width,(band_endpoints (h:=site.amplitude) par positive).2,
      Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
  have delta : site.δ ≤ tune l :=
    last.trans_le (((div_le_one front.1).mp front.2.2.2).trans_eq paid.symm)
  have pos : 0 < tune l := front.1.trans_eq paid.symm
  have sq : Real.sqrt (tune l) = d := by rw [paid,Real.sqrt_sq range.1.le]
  have fit : Real.sqrt (tune l) ≤ coarse := sq.trans_le range.2.2.1
  obtain ⟨up,equal,below,_,bounded,_,_,_,_,cost⟩ :=
    registered_harmonic_scale lower four pos (fit.trans tiny) fit (tiny.trans (by norm_num))
  exact ⟨(Finset.mem_filter.mp hj).2,named j,cap,range.1,range.2.2.1,paid,delta,
    a,lower,high,four,orientation,present,⟨_,up⟩,rfl,equal,delta.trans below,bounded,
    cost _ (Real.rpow_nonneg site.positive.le _) delta⟩

#print axioms history_fine_return_clock

end CriticalEmbedding.Feedback.PhysicalBand
