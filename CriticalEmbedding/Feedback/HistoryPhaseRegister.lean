import CriticalEmbedding.Feedback.HistorySelectedWord
import CriticalEmbedding.Feedback.NominalPair
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-! # Global primary phases on the original integer register

Extend the finite labels only at unused addresses. The phase outside
the list is zero, independently of the observing chart, even for an
empty list. On a used address the true integer carrier has exactly the
germ of the installed Hermite return on its original double clock.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation Endpoint Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {N n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def historyPad {V : Type*} (v : Fin N → V) (unused : V) : (ℕ⊕ℕ) → V
  | .inl i => if hi : i < N then v ⟨i,hi⟩ else unused
  | .inr _ => unused

theorem history_pad_read {V : Type*} (v : Fin N → V) (unused : V) (j : Fin N) :
    historyPad v unused (Sum.inl j.val) = v j := by
  simp [historyPad,j.isLt]

theorem history_pad_unused {V : Type*} (v : Fin N → V) (fallback : V) {i : ℕ} (hi : ¬ i < N) :
      historyPad v fallback (Sum.inl i) = fallback := by
    simp [historyPad,hi]

theorem history_register_support (m : Fin N →₀ ℤ) (l : (ℕ⊕ℕ) →₀ ℤ)
    (same : m.embDomain (historyRegister N) = l) :
    (∀ a, a ∈ l.support ↔ ∃ i ∈ m.support, Sum.inl i.val = a) ∧
    (∀ i : Fin N, l (Sum.inl i.val) = m i) ∧
    (∑ a ∈ l.support, |(l a:ℝ)|) = ∑ i ∈ m.support, |(m i:ℝ)| := by
  let addr := historyRegister N
  have supp : l.support = m.support.map addr := by rw [← same] <;> rfl
  have atIndex (i : Fin N) : l (addr i) = m i := by rw [← same]; simp [addr]
  refine ⟨fun a => ?_,atIndex,?_⟩
  · rw [supp]
    exact Finset.mem_map
  · rw [supp,Finset.sum_map]
    simp only [atIndex]

variable {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [DecidableEq L] [CompactSpace M] [T2Space M]

theorem history_phase_register (base : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (collar : MaterialPhaseCollar base.atlas base.window)
    (owner : Fin N → L) (point : Fin N → X) (ξ : Fin N → StrongDual ℝ X) (d : Fin N → Pos) :
    let offset := fun j => -(ξ j (point j))
    let phase := historyPad (fun j =>
      (collar.affine base.center base.scale (owner j) (ξ j) (offset j)).phase) 0
    let wave := historyPad (fun j => (d j:ℝ)^2) 1
    let site := base.withMaterialPhases phase wave
    (∀ a, 0 < wave a) ∧
    (∀ o : L, phase = fun a =>
      (collar.affine base.center base.scale (historyPad owner o a)
        (historyPad ξ 0 a) (historyPad offset 0 a)).phase) ∧
    ∀ (i : L) (j : Fin N),
      site.wavelength i (Sum.inl j.val) = (d j:ℝ)^2 ∧
      ∀ z ∈ (site.chart i).target, (site.chart i).symm z ∈ site.window (owner j) →
        let back := ((site.chart (owner j)) : M → X) ∘ ((site.chart i).symm : X → M)
        materialIntegerPhase (sampledPrimaryLabel j) (site.phase i) (site.wavelength i) =ᶠ[𝓝 z]
          (doubleVisitPhase (registeredPrimaryWidth (d j)) (point j) (ξ j)) ∘ back := by
  intro offset phase wave site
  have zero (o) : (collar.affine base.center base.scale o 0 0).phase = 0 := by
    funext x
    change (0:ℝ) + 0 = 0
    exact add_zero _
  refine ⟨?_,?_,?_⟩
  · rintro (a|a)
    · by_cases ha : a < N
      · have read : wave (Sum.inl a) = (d ⟨a,ha⟩:ℝ)^2 :=
          history_pad_read (fun j => (d j:ℝ)^2) 1 ⟨a,ha⟩
        rw [read]
        exact sq_pos_of_pos (d ⟨a,ha⟩).property
      · rw [show wave (Sum.inl a) = 1 from history_pad_unused (fun j => (d j:ℝ)^2) 1 ha]
        exact one_pos
    · exact one_pos
  · intro o
    funext a
    cases a with
    | inl i =>
      by_cases hi : i < N
      · have read (j : Fin N) : phase (Sum.inl j.val) =
            (collar.affine base.center base.scale (historyPad owner o (Sum.inl j.val))
              (historyPad ξ 0 (Sum.inl j.val)) (historyPad offset 0 (Sum.inl j.val))).phase := by
          unfold phase
          rw [history_pad_read,history_pad_read,history_pad_read,history_pad_read]
        exact read ⟨i,hi⟩
      · unfold phase
        rw [history_pad_unused _ _ hi,history_pad_unused owner o hi,history_pad_unused ξ 0 hi,
          history_pad_unused offset 0 hi,zero]
    | inr i => exact (zero o).symm
  · intro i j
    have tune : site.wavelength i (Sum.inl j.val) = (d j:ℝ)^2 :=
      history_pad_read (fun k => (d k:ℝ)^2) 1 j
    refine ⟨tune,?_⟩
    intro z hz live back
    have germ := collar.affine_germ base.center base.scale (owner j) i (ξ j)
      (offset j) z hz (interior_subset (collar.protects (owner j) live))
    have same : site.phase i (Sum.inl j.val) =ᶠ[𝓝 z]
        fun x => ξ j (back x-point j) := by
      change (phase (Sum.inl j.val)) ∘ ((base.chart i).symm : X → M) =ᶠ[𝓝 z] _
      unfold phase
      rw [history_pad_read]
      filter_upwards [germ] with x hx
      refine hx.trans ?_
      change ξ j (back x) + -(ξ j (point j)) = ξ j (back x-point j)
      rw [map_sub,sub_eq_add_neg]
    filter_upwards [same] with x hx
    rw [Function.comp_apply,double_visit_phase_eq]
    simp [sampledPrimaryLabel,materialIntegerPhase,Finsupp.prod,hx,tune,GaussianPrimary.phase,
      mul_comm Complex.I]

#print axioms historyPad
#print axioms history_pad_read
#print axioms history_pad_unused
#print axioms history_register_support
#print axioms history_phase_register

end CriticalEmbedding.Feedback.PhysicalBand
