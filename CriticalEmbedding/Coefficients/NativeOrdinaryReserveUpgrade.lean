import CriticalEmbedding.Coefficients.NativeOrdinaryReserveReadings

/-!
# Polymorphic combinators on `OrdinaryReserveWitness`

Keeps all `OrdinaryReserveWitness` projections, `shrink_map_test`, `map_test`,
and ball-neighborhood extractions inside a low-parameter polymorphic section so
concrete `MaterialKernelPatch` callers never trigger kernel or `whnf` blowup.
-/

noncomputable section
set_option cleanup.letToHave false
set_option quotPrecheck false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter CriticalEmbedding.SignedPencils
  CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
  SignedPencilScratch CriticalEmbedding.NewBatch06
open scoped Classical BigOperators ContDiff Topology Matrix ComplexOrder Matrix.Norms.Elementwise

variable {X E₀ V K I : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E₀] [Module ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V] [Module ℝ V] [Fintype I] [DecidableEq I]
  {W : Submodule ℝ (LinearMap.BilinForm ℝ X)}

attribute [local instance] ordinaryFormAddGroup

variable {C : W →ₗ[ℝ] E₀} {cot : X ≃ₗ[ℝ] V} {nat : C.ker → K}
  {polar : V → V → K → ℝ} {squareRead : V → K → ℝ}
  {plane : Submodule ℝ X} {p : X →ₗ[ℝ] ℝ}
  {u : X} {τ : C.ker} {sign : ℝ} {r₀ : Fin 2 → X} {selected : Fin 96 → C.ker}

local notation "Y" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "R" => originalOpeningRiesz W C
local notation "Tang" => (plane ⊓ p.ker : Submodule ℝ X)
local notation "Two" => (Fin 2 → ℝ)
local notation "Rows" => (Two →ₗ[ℝ] Matrix I (Fin 2) ℝ)

omit [FiniteDimensional ℝ E₀] in
theorem ordinaryReserveWitness_upgrade_germ_and
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {P₀ P₁ : ↥Tang → Prop}
    (paid : Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => P₀ v ∧ g)))
    (Q : ↥Tang → (Fin 2 → X) → Prop)
    (hgerm : ∀ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → X),
      u + (ψ (0, 0) : X) = u → r (0, 0) = r₀ →
      ContDiffAt ℝ ∞ ψ (0, 0) → (∀ i, ContDiffAt ℝ ∞ (fun z => r z i) (0, 0)) →
      ∀ᶠ y in 𝓝 ((0, 0) : ℝ × ℝ), Q (ψ y) (r y))
    (hstep : ∀ (v : ↥Tang) (r : Fin 2 → X),
      Q v r →
      finrank ℝ (rightAt W C (u + (v : X))) = 2 →
      (∀ i, r i ∈ rightAt W C (u + (v : X))) →
      P₁ v) :
    Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => P₀ v ∧ g ∧ P₁ v)) := by
  exact Nonempty.elim paid fun w₀ => by
    have at₀ := w₀.hball (0, 0) (Metric.mem_ball_self w₀.hgr)
    have germ := hgerm w₀.ψ w₀.r (w₀.center 0).1 (w₀.center 0).2 at₀.1 at₀.2.1
    obtain ⟨ε', hε', hQ⟩ := Metric.mem_nhds_iff.mp germ
    refine ⟨OrdinaryReserveWitness.shrink_map_test W C cot nat polar squareRead plane p u τ sign r₀ selected
      w₀ hε' fun y inBall geom => ?_⟩
    have rank : finrank ℝ (rightAt W C (u + (w₀.ψ y : X))) = 2 :=
      ((rightAt W C (u + (w₀.ψ y : X))).equivMapOfInjective
        cot.toLinearMap cot.injective).finrank_eq.trans geom.2.2.2.2.1
    have right (i : Fin 2) : w₀.r y i ∈ rightAt W C (u + (w₀.ψ y : X)) := by
      obtain ⟨v, hv, eq⟩ := geom.2.2.2.2.2.1 i
      exact (cot.injective eq) ▸ hv
    exact ⟨geom.1, geom.2, hstep (w₀.ψ y) (w₀.r y) (hQ inBall) rank right⟩

omit [FiniteDimensional ℝ E₀] in
theorem ordinaryReserveWitness_map_and_right
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {P₀ P₁ : ↥Tang → Prop}
    (paid : Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => P₀ v ∧ g)))
    (hstep : ∀ v : ↥Tang, P₀ v → finrank ℝ (rightAt W C (u + (v : X))) = 2 → P₁ v) :
    Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => P₁ v ∧ g)) := by
  exact Nonempty.elim paid fun w₀ =>
    ⟨OrdinaryReserveWitness.map_test W C cot nat polar squareRead plane p u τ sign r₀ selected
      w₀ fun y inside => by
      have rank : finrank ℝ (rightAt W C (u + (w₀.ψ y : X))) = 2 :=
        ((rightAt W C (u + (w₀.ψ y : X))).equivMapOfInjective
          cot.toLinearMap cot.injective).finrank_eq.trans inside.2.2.2.2.1
      exact ⟨hstep (w₀.ψ y) inside.1 rank, inside.2⟩⟩

omit [FiniteDimensional ℝ E₀] in
theorem ordinaryReserveWitness_map_and_moving
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {P₀ P₁ : ↥Tang → Prop}
    (paid : Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => P₀ v ∧ g)))
    (hstep : ∀ v : ↥Tang, P₀ v → p (u + (v : X)) = 1 →
      0 < sign * squareRead (cot (u + (v : X))) (nat τ) →
      Surjective (intrinsicTerminalSchur W Tang C (u + (v : X))) → P₁ v) :
    Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => (P₀ v ∧ g) ∧ P₁ v)) := by
  exact Nonempty.elim paid fun w₀ =>
    ⟨OrdinaryReserveWitness.map_test W C cot nat polar squareRead plane p u τ sign r₀ selected
      w₀ fun y hy => ⟨hy, hstep (w₀.ψ y) hy.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.2.2.2.2⟩⟩

omit [FiniteDimensional ℝ E₀] in
theorem ordinaryReserveWitness_extract_moving_rows
    {tables : X → (Fin 2 → X) → (Fin 2 → Y) → Rows × Rows}
    {P₀ P₁ : ↥Tang → Prop} {P₂ : (ℝ × ℝ → ↥Tang) → (ℝ × ℝ → Fin 2 → X) → (ℝ × ℝ → Fin 2 → Y) → ℝ × ℝ → Prop}
    (paid : Nonempty (OrdinaryReserveWitness (I := I) W C cot nat polar squareRead plane p u τ sign r₀
      selected tables (fun v g => (P₀ v ∧ g) ∧ P₁ v)))
    (hrow : ∀ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → X) (l : ℝ × ℝ → Fin 2 → Y) (y : ℝ × ℝ),
      Surjective (intrinsicTerminalSchur W Tang C (u + (ψ y : X))) →
      (∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
        (∀ i, cot (r t i) ∈ (rightAt W C (u + (ψ t : X))).map cot.toLinearMap) ∧
        ∀ i η, polar (cot (u + (ψ t : X))) η (nat ((R).symm (l t i))) = 0) →
      P₂ ψ r l y) :
    ∃ (ψ : ℝ × ℝ → ↥Tang) (r : ℝ × ℝ → Fin 2 → X) (l : ℝ × ℝ → Fin 2 → Y) (d₂ : Two),
      (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      ∀ α : ℝ, 0 < α →
        OriginalOpeningReserve
          (fun y => (tables (u + (ψ y : X)) (r y) (l y)).1)
          (fun y => (tables (u + (ψ y : X)) (r y) (l y)).2)
          ![Pi.single 0 (1 : ℝ), d₂]
          (fun y => P₀ (ψ y) ∧ P₁ (ψ y) ∧ P₂ ψ r l y) α := by
  exact Nonempty.elim paid fun w₀ =>
    ⟨w₀.ψ, w₀.r, w₀.l, w₀.d₂, w₀.hd₂, fun α hα => by
      refine OriginalOpeningReserve.mono_radius (β := α) ?_ (min_le_left α w₀.gainRadius)
      apply OriginalOpeningReserve.map_in_ball (w₀.hres α hα)
      intro y small field
      have loc : Metric.ball ((0, 0) : ℝ × ℝ) w₀.gainRadius ∈ 𝓝 y :=
        Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_right α w₀.gainRadius) small)
      have ref := Filter.mem_of_superset loc fun t ht => w₀.hball t ht
      obtain ⟨⟨hP₀, _, _, _, _, _, _, _, hsur⟩, hP₁⟩ := field
      exact ⟨hP₀, hP₁, hrow w₀.ψ w₀.r w₀.l y hsur ref⟩⟩

theorem exists2_and8_map_last {α : Prop} {β : Type*}
    {P₁ P₂ P₃ P₄ P₅ P₆ P₇ Q₁ Q₂ : α → β → Prop}
    (h : ∃ (a : α) (b : β), P₁ a b ∧ P₂ a b ∧ P₃ a b ∧ P₄ a b ∧ P₅ a b ∧ P₆ a b ∧ P₇ a b ∧ Q₁ a b)
    (f : ∀ (a : α) (b : β), Q₁ a b → Q₂ a b) :
    ∃ (a : α) (b : β), P₁ a b ∧ P₂ a b ∧ P₃ a b ∧ P₄ a b ∧ P₅ a b ∧ P₆ a b ∧ P₇ a b ∧ Q₂ a b :=
  let ⟨a, b, h1, h2, h3, h4, h5, h6, h7, hq⟩ := h
  ⟨a, b, h1, h2, h3, h4, h5, h6, h7, f a b hq⟩

theorem exists2_and8_elim_open_last {α : Prop} {β : Type*}
    {P₁ P₂ P₃ P₄ P₅ P₆ P₇ Q₁ Q₂ : α → β → Prop}
    (h : ∃ (a : α) (b : β), P₁ a b ∧ P₂ a b ∧ P₃ a b ∧ P₄ a b ∧ P₅ a b ∧ P₆ a b ∧ P₇ a b ∧ Q₁ a b)
    (f : ∀ (a : α) (b : β), P₁ a b → P₂ a b → Q₁ a b → Q₂ a b) :
    ∃ (a : α) (b : β), P₁ a b ∧ P₂ a b ∧ Q₂ a b :=
  let ⟨a, b, h1, h2, _, _, _, _, _, hq⟩ := h
  ⟨a, b, h1, h2, f a b h1 h2 hq⟩

#print axioms ordinaryReserveWitness_upgrade_germ_and
#print axioms ordinaryReserveWitness_map_and_right
#print axioms ordinaryReserveWitness_map_and_moving
#print axioms ordinaryReserveWitness_extract_moving_rows
#print axioms exists2_and8_map_last
#print axioms exists2_and8_elim_open_last

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
