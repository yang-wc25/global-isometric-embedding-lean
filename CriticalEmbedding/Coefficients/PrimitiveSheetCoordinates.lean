import CriticalEmbedding.Coefficients.OrientationTotalPullback
import CriticalEmbedding.Coefficients.SplitRoomHomology
import CriticalEmbedding.Coefficients.MarkedRectangleRestrictions

/-! Calibrating the two coordinates of a complete normal rectangle by
its actual integral class. A continuous primitive reading is an
equivariant bijection on each two-point fiber. Its inverse is constructed
continuously without a connectedness assumption on the base. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.PrimitiveSheetCoordinates
open Set Filter Function CategoryTheory IntegralOrientationCover
open scoped Classical Topology

def plus : Sheet := ⟨1,Or.inl rfl⟩

private def switch (v x : Sheet) : Sheet := if v=plus then x else flip x

private theorem switch_twice (v x : Sheet) : switch v (switch v x)=x := by
  by_cases h : v=plus <;> simp only [switch,h,ite_true,ite_false,IntegralOrientationCover.flip_flip]

private theorem switch_plus (v : Sheet) : switch v plus=v := by
  by_cases h : v=plus
  · simp [switch,h]
  · rw [switch,if_neg h]
    apply Subtype.ext
    rcases v.property with hv|hv
    · exact (h (Subtype.ext hv)).elim
    · exact hv.symm

private theorem switch_flip (v x : Sheet) : switch v (flip x)=flip (switch v x) := by
  by_cases h : v=plus <;> simp only [switch,h,ite_true,ite_false]

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  (τ : X → X) (e : X ≃ₜ B × Sheet)
  (de : ∀ x,e (τ x)=((e x).1,flip (e x).2))
  (χ : C(X,Sheet)) (odd : ∀ x,χ (τ x)=flip (χ x))

private def refSign : C(B,Sheet) :=
  ⟨fun b => χ (e.symm (b,plus)),χ.continuous.comp
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩

private def adjust (v : C(B,Sheet)) : B × Sheet ≃ₜ B × Sheet where
  toFun z := (z.1,switch (v z.1) z.2)
  invFun z := (z.1,switch (v z.1) z.2)
  left_inv z := Prod.ext rfl (switch_twice _ _)
  right_inv z := Prod.ext rfl (switch_twice _ _)
  continuous_toFun := continuous_fst.prodMk ((continuous_of_discreteTopology
    (f := fun w : Sheet×Sheet => switch w.1 w.2)).comp ((v.continuous.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk ((continuous_of_discreteTopology
    (f := fun w : Sheet×Sheet => switch w.1 w.2)).comp ((v.continuous.comp continuous_fst).prodMk continuous_snd))

def calibrated : X ≃ₜ B × Sheet := e.trans (adjust (refSign e χ))

include de odd in
theorem calibrated_read (x : X) : calibrated e χ x=((e x).1,χ x) := by
  apply Prod.ext
  · rfl
  let b := (e x).1
  let y := e.symm (b,plus)
  have atY : e y=(b,plus) := e.apply_symm_apply _
  change switch (χ y) (e x).2=χ x
  rcases (e x).2.property with pos|neg
  · have hs : (e x).2=plus := Subtype.ext pos
    have xy : x=y := by
      apply e.injective
      rw [atY]
      apply Prod.ext
      · rfl
      · exact hs
    rw [hs,switch_plus,xy]
  · have hs : (e x).2=flip plus := Subtype.ext neg
    have xy : x=τ y := by
      apply e.injective
      rw [de,atY]
      apply Prod.ext
      · rfl
      · exact hs
    rw [hs,switch_flip,switch_plus,←odd,←xy]

section OriginalCover
variable {M D : Type} [TopologicalSpace M] [TopologicalSpace D]
  {O : M → Type} [∀ x,AddCommGroup (O x)] {I : Type*}
  (T : Atlas (ι := I) O) (μ : C(D,M)) (i : I) (V : Set D)
  (whole : ∀ x∈V,μ x∈T.domain i)
local notation "Lift" => Atlas.PullbackTotal T μ
local notation "within" => ({w : Lift | Prod.fst (Subtype.val w)∈V ∧ μ (Prod.fst (Subtype.val w))∈T.domain i} : Set Lift)
local notation "S" => T.pulled μ μ.continuous
local notation "ch" => FiberBundleCore.localTriv (Atlas.core S) i
local notation "w₀" => Atlas.pullbackHomeomorph T μ μ.continuous
local notation "foot" => (fun w : Lift => Prod.fst (Subtype.val w))

private def restrictAll : within ≃ₜ {w : Lift // foot w∈V} where
  toFun w := ⟨w.val,w.property.1⟩
  invFun w := ⟨w.val,w.property,whole _ w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

include whole in
private theorem contain : V ⊆ (S).domain i := fun v hv => whole v hv

local notation "all₀" => restrictAll T μ i V whole
local notation "localE" => Bundle.Trivialization.preimageHomeomorph ch (s := V) (contain T μ i V whole)
local notation "pre" => SplitRoomHomology.restrictedCover (Homeomorph.symm w₀) foot (Atlas.proj S) (fun _ => rfl) V

def markedCoordinates : within ≃ₜ V × Sheet := (all₀).trans ((pre).trans localE)

theorem markedCoordinates_base (w : within) : ((markedCoordinates T μ i V whole w).1).val=foot w.val := by
  rfl

local notation "τ₀" => (fun w : within => (⟨Atlas.pullbackNeg T μ (Subtype.val w),Subtype.property w⟩ : within))
local notation "mc" => markedCoordinates T μ i V whole

theorem markedCoordinates_flip (w : within) : mc (τ₀ w)=((mc w).1,flip (mc w).2) := by
  apply Prod.ext
  · apply Subtype.ext
    exact (markedCoordinates_base T μ i V whole (τ₀ w)).trans
      (markedCoordinates_base T μ i V whole w).symm
  · have read (u : within) : (mc u).2=((ch) ((w₀).symm u.val)).2 :=
      rfl
    have deckPoint : (w₀).symm (τ₀ w).val=(S).deck ((w₀).symm w.val) := rfl
    calc
      (mc (τ₀ w)).2 = ((ch) ((w₀).symm (τ₀ w).val)).2 := read _
      _ = ((ch) ((S).deck ((w₀).symm w.val))).2 := congrArg (fun y : (S).Total => ((ch) y).2) deckPoint
      _ = flip ((ch) ((w₀).symm w.val)).2 := (S).chart_deck i _
      _ = flip (mc w).2 := congrArg IntegralOrientationCover.flip (read w).symm

end OriginalCover
#print axioms calibrated_read
#print axioms markedCoordinates_flip
end CriticalEmbedding.Coefficients.PrimitiveSheetCoordinates

