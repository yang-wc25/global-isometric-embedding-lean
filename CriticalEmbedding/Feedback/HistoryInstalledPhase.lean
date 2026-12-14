import CriticalEmbedding.Feedback.HistoryPhaseRegister

/-! # The registered table of the installed physical list

Read the original weight table on the real and imaginary supports.
Each label uses its own wavelength and the germ of its own return.
The integer register is injective on the entire retained list.
-/

noncomputable section
open Set Filter Function Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {n levels : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_installed_phase (base : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (collar : MaterialPhaseCollar base.atlas base.window)
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ) (width : Fin levels → Pos)
    (scheduled : ∀ t j, (family t).wavelength j = (width t:ℝ)^2)
    (owner : Fin (Fintype.card (Label family)) → L)
    (point : Fin (Fintype.card (Label family)) → X)
    (ξ : Fin (Fintype.card (Label family)) → StrongDual ℝ X) :
    let U := total family s
    let d := fun j => width (read family j).1
    let offset := fun j => -(ξ j (point j))
    let φ := historyPad (fun j =>
      (collar.affine base.center base.scale (owner j) (ξ j) (offset j)).phase) 0
    let tune := historyPad (wave family) 1
    let site := base.withMaterialPhases φ tune
    let addr := historyRegister (Fintype.card (Label family))
    (∀ a, 0 < tune a) ∧
    (∀ o : L, φ = fun a =>
      (collar.affine base.center base.scale (historyPad owner o a)
        (historyPad ξ 0 a) (historyPad offset 0 a)).phase) ∧
    Injective addr ∧
    (∀ i j, U.label j = Finsupp.single (addr j) 1 ∧
      site.wavelength i (addr j) = U.weight.wavelength j ∧
      U.weight.wavelength j = (d j:ℝ)^2) ∧
    ∀ cover : MixedPrimaryCover site U,
    (∀ j, (site.chart (cover.source j)).symm '' cover.body j ⊆ site.window (owner j)) →
    ∀ (i : L) j (z : X), z ∈ (site.chart i).target →
      (site.chart i).symm z ∈ tsupport (U.weight.realField j) ∪ tsupport (U.weight.imagField j) →
      let table := WeightCarrierTable.integer U.weight U.label (site.phase i) (site.wavelength i)
      let back := ((site.chart (owner j)) : M → X) ∘ ((site.chart i).symm : X → M)
      table.phase j =ᶠ[𝓝 z]
        (doubleVisitPhase (registeredPrimaryWidth (d j)) (point j) (ξ j)) ∘ back := by
  intro U d offset φ tune site addr
  have period (j) : wave family j = (d j:ℝ)^2 :=
    scheduled (read family j).1 (read family j).2
  have tuneEq : tune = historyPad (fun j => (d j:ℝ)^2) 1 :=
    congrArg (fun p => historyPad p 1) (funext period)
  obtain ⟨pos,equal,germ⟩ := history_phase_register base collar owner point ξ d
  refine ⟨tuneEq.symm ▸ pos,equal,addr.injective,?_,?_⟩
  · exact fun _ j => ⟨rfl,history_pad_read (wave family) 1 j,period j⟩
  · intro cover held i j z hz live table back
    have inside := held j ((union_subset (cover.realBody j) (cover.imagBody j)) live)
    change materialIntegerPhase (sampledPrimaryLabel j) (site.phase i) (site.wavelength i) =ᶠ[𝓝 z] _
    change materialIntegerPhase _ ((base.withMaterialPhases φ tune).phase i)
      ((base.withMaterialPhases φ tune).wavelength i) =ᶠ[𝓝 z] _
    rw [tuneEq]
    exact (germ i j).2 z hz inside

#print axioms history_installed_phase

end CriticalEmbedding.Feedback.PhysicalBand
