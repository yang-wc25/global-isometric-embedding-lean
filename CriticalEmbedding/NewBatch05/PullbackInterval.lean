import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Group.Basic

/-! # Extending a homotopy of unit sections along a pullback interval

In the last-line cancellation, the target bundle is pulled back from the
base without the pulse interval. Thus along each pulse interval the two
sections already take values in one fixed fiber. A homotopy on the zero
slice extends by contracting and re-expanding this interval.
-/

noncomputable section
open Bundle Set
open scoped Bundle unitInterval

namespace CriticalEmbedding.NewBatch05

private def unitSectionHomotopic {X : Type*} [TopologicalSpace X] (F : Type*)
    {E : X → Type*} [∀ x, Norm (E x)] [TopologicalSpace (TotalSpace F E)]
    (u v : (x : X) → E x) : Prop :=
  ∃ H : I → (x : X) → E x,
    Continuous (fun y : I × X => TotalSpace.mk' F y.2 (H y.1 y.2)) ∧
    (∀ t x, ‖H t x‖ = 1) ∧ (∀ x, H 0 x = u x) ∧ ∀ x, H 1 x = v x

/-- Joining paths of sections uses the same two half-intervals at every base point. -/
private theorem unitSectionHomotopic_trans {X : Type*} [TopologicalSpace X] {F : Type*}
    {E : X → Type*} [∀ x, Norm (E x)] [TopologicalSpace (TotalSpace F E)]
    {u v w : (x : X) → E x}
    (huv : unitSectionHomotopic F u v) (hvw : unitSectionHomotopic F v w) :
    unitSectionHomotopic F u w := by
  obtain ⟨H,hH,hHun,hH0,hH1⟩ := huv
  obtain ⟨J,hJ,hJun,hJ0,hJ1⟩ := hvw
  let left (t : I) : I := projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let right (t : I) : I := projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hl : Continuous left := by unfold left; fun_prop
  have hr : Continuous right := by unfold right; fun_prop
  let K (t : I) (x : X) : E x :=
    if (t : ℝ) ≤ 1/2 then H (left t) x else J (right t) x
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · have h := (hH.comp ((hl.comp continuous_fst).prodMk continuous_snd)).if_le
      (hJ.comp ((hr.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) (continuous_const (y := (1/2:ℝ))) (by
        intro y hy
        change (y.1 : ℝ) = 1/2 at hy
        have hleft : left y.1 = 1 := by
          unfold left
          rw [hy]
          norm_num
        have hright : right y.1 = 0 := by
          unfold right
          rw [hy]
          norm_num
        change TotalSpace.mk' F y.2 (H (left y.1) y.2) =
          TotalSpace.mk' F y.2 (J (right y.1) y.2)
        rw [hleft, hright, hH1, hJ0])
    apply h.congr
    intro y
    change (if (y.1 : ℝ) ≤ 1/2 then TotalSpace.mk' F y.2 (H (left y.1) y.2)
      else TotalSpace.mk' F y.2 (J (right y.1) y.2)) = _
    unfold K
    split <;> rfl
  · intro t x
    dsimp only [K]
    split <;> first | apply hHun | apply hJun
  · intro x
    have hleft : left 0 = 0 := by norm_num [left]
    simpa [K, hleft] using hH0 x
  · intro x
    have hright : right 1 = 1 := by norm_num [right]
    norm_num [K, hright, hJ1]

/-- Unit sections on the pullback along the interval projection are homotopic
as soon as their zero slices are homotopic. The output is jointly continuous
in the genuine pullback total space. No compactness assumption is needed. -/
theorem exists_pullback_interval_unit_homotopy
    {A : Type*} [TopologicalSpace A] {F : Type*} {E : A → Type*}
    [∀ a, Norm (E a)] [TopologicalSpace (TotalSpace F E)]
    (u v : (z : A × I) → E z.1)
    (hu : Continuous (fun z : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) z (u z)))
    (hv : Continuous (fun z : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) z (v z)))
    (hunitU : ∀ z, ‖u z‖ = 1) (hunitV : ∀ z, ‖v z‖ = 1)
    (H₀ : I → (a : A) → E a)
    (hH₀ : Continuous (fun y : I × A => TotalSpace.mk' F y.2 (H₀ y.1 y.2)))
    (hunit₀ : ∀ t a, ‖H₀ t a‖ = 1)
    (hstart : ∀ a, H₀ 0 a = u (a, 0)) (hend : ∀ a, H₀ 1 a = v (a, 0)) :
    ∃ H : I → (z : A × I) → E z.1,
      Continuous (fun y : I × (A × I) =>
        TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) y.2 (H y.1 y.2)) ∧
      (∀ t z, ‖H t z‖ = 1) ∧ (∀ z, H 0 z = u z) ∧ ∀ z, H 1 z = v z := by
  let p : A × I → A := Prod.fst
  let eu : (z : A × I) → (p *ᵖ E) z := u
  let ev : (z : A × I) → (p *ᵖ E) z := v
  let : ∀ z : A × I, Norm ((p *ᵖ E) z) := fun z => inferInstanceAs (Norm (E (p z)))
  have liftContinuous (f : I → (z : A × I) → E z.1)
      (hf : Continuous (fun y : I × (A × I) => TotalSpace.mk' F y.2.1 (f y.1 y.2))) :
      Continuous (fun y : I × (A × I) =>
        TotalSpace.mk' F (E := p *ᵖ E) y.2 (f y.1 y.2)) :=
    (inducing_pullbackTotalSpaceEmbedding F E p).continuous_iff.mpr (continuous_snd.prodMk hf)
  have hu' : Continuous (fun z : A × I => TotalSpace.mk' F z.1 (u z)) :=
    (Pullback.continuous_lift F E p).comp hu
  have hv' : Continuous (fun z : A × I => TotalSpace.mk' F z.1 (v z)) :=
    (Pullback.continuous_lift F E p).comp hv
  let u₀ : (z : A × I) → (p *ᵖ E) z := fun z => u (z.1, 0)
  let v₀ : (z : A × I) → (p *ᵖ E) z := fun z => v (z.1, 0)
  have down : unitSectionHomotopic (E := p *ᵖ E) F eu u₀ := by
    refine ⟨fun t z => u (z.1, min (σ t) z.2), liftContinuous (fun t z => u (z.1, min (σ t) z.2)) ?_, fun _ _ => hunitU _, ?_, ?_⟩
    · exact hu'.comp ((continuous_fst.comp continuous_snd).prodMk
        ((unitInterval.continuous_symm.comp continuous_fst).min
          (continuous_snd.comp continuous_snd)))
    · intro z
      exact congrArg (β := E z.1) (fun d : I => u (z.1, d))
        (show min (σ 0) z.2 = z.2 by rw [unitInterval.symm_zero, min_eq_right unitInterval.le_one'])
    · intro z
      exact congrArg (β := E z.1) (fun d : I => u (z.1, d))
        (show min (σ 1) z.2 = 0 by rw [unitInterval.symm_one, min_eq_left unitInterval.nonneg'])
  have middle : unitSectionHomotopic (E := p *ᵖ E) F u₀ v₀ := by
    exact ⟨fun t z => H₀ t z.1,
      liftContinuous (fun t z => H₀ t z.1) (hH₀.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))),
      fun t z => hunit₀ t z.1, fun z => hstart z.1, fun z => hend z.1⟩
  have up : unitSectionHomotopic (E := p *ᵖ E) F v₀ ev := by
    refine ⟨fun t z => v (z.1, min t z.2), liftContinuous (fun t z => v (z.1, min t z.2)) ?_, fun _ _ => hunitV _, ?_, ?_⟩
    · exact hv'.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.min (continuous_snd.comp continuous_snd)))
    · intro z
      exact congrArg (β := E z.1) (fun d : I => v (z.1, d))
        (show min 0 z.2 = 0 from min_eq_left unitInterval.nonneg')
    · intro z
      exact congrArg (β := E z.1) (fun d : I => v (z.1, d))
        (show min 1 z.2 = z.2 from min_eq_right unitInterval.le_one')
  exact unitSectionHomotopic_trans (E := p *ᵖ E)
    (unitSectionHomotopic_trans (E := p *ᵖ E) down middle) up

end CriticalEmbedding.NewBatch05
