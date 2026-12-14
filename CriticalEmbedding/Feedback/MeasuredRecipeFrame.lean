import CriticalEmbedding.Endpoint.RealizedShapeHistory
import CriticalEmbedding.Convergence.PhysicalTerminalFrameStrength

/-!
# Material for the terminal frame from the actual post-pulse chart

The paid fields are the transported, ungained axes and the ordinary
cutoffs. The same ratio determines their width in the terminal history.
Pulse and spare rows require no ordinary cutoff.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Filter Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
  CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
  Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  Endpoint Installation Installation.PolarGap Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.FiniteInstallationFamily
open scoped ContDiff BigOperators Topology InnerProductSpace NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n d p q : ℕ} {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]
local notation "Model" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E p
local notation "Q" => CriticalEmbedding.E q
local notation "Win" => Window Reg Lab Donor Copy n d p
local notation "basis" => EuclideanSpace.basisFun (Fin q) ℝ

private theorem measured_previous_width {j : ℕ} {K U : Set Model}
    {initial : MainPacket.Event Lab d → ℝ} {hist : ShapePrices} {w : Win} {f : OldFrame n p q}
    (history : ShapeInputs j K U initial hist w f) (r : Installation.TerminalMetricBudget.Scale)
    (ratio : w.t = (w.scale:ℝ)/(r:ℝ)) : history.previousWidth = r := by
  have eq := (div_eq_div_iff history.previousWidth.property.ne' r.property.ne').mp
    (history.ratio.symm.trans ratio)
  exact Subtype.ext (mul_left_cancel₀ w.scale.property.ne' eq.symm)

variable {M Rest : Type*} {m k : ℕ} [Fintype Rest] [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- The actual axes in the chart produce the terminal operator material at
any already purchased order. The observation set may be smaller than the
open domain on which the physical readings hold. -/
theorem measured_recipe_frame_material (w : Win) (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (accel F : M → Y)
    (seed : ∀ x, Q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,Model)) F x)
    (st : State M p) (carry : Carries (n:=n) F st) (post : State Model p)
    (e : OpenPartialHomeomorph M Model) (U : Set Model) (chart : st.InChart post e U)
    (r : Installation.TerminalMetricBudget.Scale) (ratio : w.t=(w.scale:ℝ)/(r:ℝ))
    {J j : ℕ} (order : j ≤ J) {K : Set Model} {initial : MainPacket.Event Lab d → ℝ}
    {hist : ShapePrices} (axes cuts : ℝ≥0)
    (raw : ∀ i : Fin q, let axis := fun z ↦ (seed (e.symm z) (basis i)).val
      ContDiffOn ℝ ∞ (post.read axis) U ∧ WeightedJetBound J r U (post.read axis) axes)
    (smooth : ∀ a : Fin m, ContDiffOn ℝ ∞ (χ a ∘ (e.symm : Model → M)) U)
    (cutPrice : ∀ (a : Fin m) (S : Set Model), S ⊆ U →
      JetBudget J r U S (χ a ∘ (e.symm : Model → M)) cuts) :
    let pa := fun y ↦ recipeCarriedAxes F seed st carry (e.symm (w.point y))
    let frame := recipeTerminalFrame names data χ e.symm w.point pa accel
    ShapeInputs j K U initial hist w frame →
    TerminalOldOperatorMaterials j w.domain w.observations frame (fun _ ↦ axes) (fun _ ↦ cuts) := by
  intro pa frame history
  have same := measured_previous_width history r ratio
  have observed : w.point '' w.observations ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact history.valid.material (history.valid.observed hy)
  apply TerminalOldOperatorMaterials.of_performed_fields history
  · intro i
    rw [same]
    let axis := fun z ↦ (seed (e.symm z) (basis i)).val
    have h := raw i
    refine ⟨post.read axis,h.1,?_,h.1.of_le (by simp),h.2.1,?_⟩
    · intro y hy
      have col : frame.frame y (basis i) = post.read axis (w.point y) :=
        congrArg (fun T : Y →L[ℝ] Y ↦ T ((seed (e.symm (w.point y)) (basis i)).val))
          (chart.operator_eq (history.valid.material hy))
      simpa only [EuclideanSpace.basisFun_apply,Function.comp_apply] using col
    · exact fun l hl y hy ↦ h.2.2 l (hl.trans order) y (observed hy)
  · intro i ordinary
    rw [same]
    rcases tag : names i with a | (u | b)
    · have h := cutPrice a _ observed
      refine ⟨χ a ∘ (e.symm : Model → M),smooth a,?_,(smooth a).of_le (by simp),h.2.1,?_⟩
      · intro y _
        simp only [frame,recipeTerminalFrame,tag,Function.comp_apply]
      · exact fun l hl y hy ↦ h.2.2 l (hl.trans order) y hy
    · simp [frame,recipeTerminalFrame,recipeKind,tag] at ordinary
    · simp [frame,recipeTerminalFrame,recipeKind,tag] at ordinary

#print axioms measured_recipe_frame_material
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
