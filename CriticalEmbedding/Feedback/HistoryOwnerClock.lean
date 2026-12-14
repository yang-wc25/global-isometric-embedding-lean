import CriticalEmbedding.Feedback.HistoryInstalledPhase

/-! # Owner coordinates of the registered return clock

At each center of the native estimate, the original owner transition
is the identity on a neighborhood. No support extension or change of
the registered list is needed for this native reading.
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

theorem history_owner_clock (base : MixedPhysicalSite (ℕ⊕ℕ) L n M)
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
    ∀ j : Fin (Fintype.card (Label family)),
      let e := site.chart (owner j)
      let table := WeightCarrierTable.integer U.weight U.label
        (site.phase (owner j)) (site.wavelength (owner j))
      ∀ y ∈ e.target, e.symm y ∈ site.window (owner j) →
        table.phase j =ᶠ[𝓝 y] doubleVisitPhase (registeredPrimaryWidth (d j)) (point j) (ξ j) := by
  intro U d offset φ tune site j e table y hy inside
  have period (k) : wave family k = (d k:ℝ)^2 :=
    scheduled (read family k).1 (read family k).2
  have tuneEq : tune = historyPad (fun k => (d k:ℝ)^2) 1 :=
    congrArg (fun p => historyPad p 1) (funext period)
  let back := (e : M → X) ∘ (e.symm : X → M)
  let clock := doubleVisitPhase (registeredPrimaryWidth (d j)) (point j) (ξ j)
  have germ : table.phase j =ᶠ[𝓝 y] clock ∘ back := by
    change materialIntegerPhase (sampledPrimaryLabel j)
      ((base.withMaterialPhases φ tune).phase (owner j))
      ((base.withMaterialPhases φ tune).wavelength (owner j)) =ᶠ[𝓝 y] _
    rw [tuneEq]
    exact ((history_phase_register base collar owner point ξ d).2.2 (owner j) j).2 y hy inside
  filter_upwards [germ,e.open_target.mem_nhds hy] with x eq hx
  exact eq.trans (congrArg clock (e.right_inv hx))

#print axioms history_owner_clock

end CriticalEmbedding.Feedback.PhysicalBand
