import CriticalEmbedding.Convergence.PhysicalSpatialReturnPurchase
import CriticalEmbedding.Feedback.RadialPaymentInputs

/-! Prices of a quadratic, cubic and quartic return with separate depths.

Each observation pays both modal sums from the gain in the active
source estimate. The complete physical mean is charged independently
at the original movement and comparison rates, which may be unbounded
as the book varies. All four chosen fields are retained. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {κ «ι» J S F Cut M : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M]
variable (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

section Stage
variable {L : MixedPhysicalSite κ «ι» n M} {R : MixedInverseRates} {c : MixedStageRates} {m depth : ℕ}
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3} {cover : MixedPrimaryCover L U}

/-- The modal part costs one after discount. The normal part is
measured on the actual site at the stage's own undiscounted price. -/
theorem componentSolve_of_paid_modes
    (S₀ : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R c m depth U V Z i cover)
    (paid : mixedModeFitsFour (q:=q) j β basis L R c m depth i cover.countRate cover.loss)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    QuarticComponentSolve L.chart L.obs i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
        ((c.meanMovement:ℝ)+1) ((c.meanError:ℝ)+1) {(S₀.output j β basis).weight} := by
  obtain ⟨tight,discount⟩ := paid
  let fees := mixedUnitFees (κ:=κ) («ι»:=«ι») (q:=q) (M:=M) j β basis R m depth
  let «D» := S₀.data j β basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j β basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H L.scale L.reference
    L.smooth L.slope L.δ m P (S₀.paidMean j β basis)
  have sums (b : «ι») (z : CriticalEmbedding.E n) (hz : z ∈ L.obs b) (k : ℕ) (hk : k ≤ m) := by
    have spec := mixedUnitFees_spec (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R m depth
    have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ fees.2 := spec.2.1
    have hT : 0 ≤ L.transition m := zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
    have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
      dsimp only [mixedMovementPrice,packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
      dsimp only [mixedLastPrice,packetTransportPrice]; positivity
    have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv spec.1 K₀
      c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le) S₀.band S₀.meanValue S₀.meanError b z
    let B := (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^(i.val+2)*c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a+x)*L.amplitude^(3/160:ℝ) ≤ 1) :
        x*L.amplitude^(3/160:ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg L.positive.le _)).trans hf
    exact registered_mode_sums (r := i.val) (L := depth) L.positive L.small
      L.exponent_nonneg L.exponent_small (by omega)
      (show 0 ≤ B by dsimp only [B]; positivity)
      nonnegM nonnegE tight S₀.depthGain
      (discounted _ _ c.meanMovement.property discount.1)
      (discounted _ _ c.meanError.property discount.2)
      (S₀.seedSum j β basis b z hz priorB priorC) bound.1 (bound.2 k hk)
  refine ⟨S₀.count,«D»,{P},fun _ a ↦ {modes a},?_,?_,?_,⟨P,rfl,physicalMean⟩,?_⟩
  · rintro W ⟨P',hp,V',hv',eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv' a
    subst P' V'
    exact eq
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (S₀.meanMovement b z hz)
      (sums b z hz 0 (Nat.zero_le m)).1).trans_eq (add_mul _ _ _).symm
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _),mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk)
      (sums b z hz k hk).2).trans_eq (add_mul _ _ _).symm
  · intro _ _ _ a
    exact ⟨modes a,rfl,(S₀.paidModes j β basis a).1⟩

#print axioms componentSolve_of_paid_modes
end Stage

/-- Spend the three individual payments on successive returned fields,
with the same primary and the actual second and third output as inputs.
The primary may already use its full executed allowance. -/
theorem feedbackComponents_of_paid_modes
    {L : MixedPhysicalSite κ «ι» n M} {m d d₂ d₃ d₄ : ℕ}
    {U : MixedPhysicalWeight κ n M} {cover : MixedPrimaryCover L U}
    {R₂ R₃ R₄ : MixedInverseRates} {c₂ c₃ c₄ : MixedStageRates}
    {K fee : Fin 4 → ℝ≥0} {K₀ fee₀ : ℝ≥0}
    (primary : PrimaryFeedbackComponents L m K₀ fee₀) (same : primary.selected = U)
    (second : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R₂ c₂ (quarticFeedbackBase m d 0) d₂ U U U 0 cover)
    (third : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R₃ c₃ (quarticFeedbackBase m d 1) d₃
      U (second.output j β basis) U 1 cover)
    (fourth : MixedStageInput (Cut:=Cut) (q:=q) j β basis L R₄ c₄ (quarticFeedbackBase m d 2) d₄
      U (second.output j β basis) (third.output j β basis) 2 cover)
    (pay₂ : mixedModeFitsFour (q:=q) j β basis L R₂ c₂ (quarticFeedbackBase m d 0) d₂ 0 cover.countRate cover.loss)
    (pay₃ : mixedModeFitsFour (q:=q) j β basis L R₃ c₃ (quarticFeedbackBase m d 1) d₃ 1 cover.countRate cover.loss)
    (pay₄ : mixedModeFitsFour (q:=q) j β basis L R₄ c₄ (quarticFeedbackBase m d 2) d₄ 2 cover.countRate cover.loss)
    (initial : (K₀:ℝ) ≤ (K 0:ℝ) ∧ (fee₀:ℝ) ≤ (fee 0:ℝ))
    (secondFee : (c₂.meanMovement:ℝ)+1 ≤ (K 1:ℝ) ∧ (c₂.meanError:ℝ)+1 ≤ (fee 1:ℝ))
    (thirdFee : (c₃.meanMovement:ℝ)+1 ≤ (K 2:ℝ) ∧ (c₃.meanError:ℝ)+1 ≤ (fee 2:ℝ))
    (fourthFee : (c₄.meanMovement:ℝ)+1 ≤ (K 3:ℝ) ∧ (c₄.meanError:ℝ)+1 ≤ (fee 3:ℝ)) :
    ∃ parts : FeedbackComponentWeights L m K fee,
      parts.weights = ![U.weight,(second.output j β basis).weight,(third.output j β basis).weight,
        (fourth.output j β basis).weight] := by
  subst U
  have width : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  have use₂ := second.uses_source j β basis
  have use₃ := third.uses_source j β basis
  have s₂ := componentSolve_of_paid_modes j β basis second pay₂ (fun h ↦ by omega) (fun h ↦ by omega)
  have s₃ := componentSolve_of_paid_modes j β basis third pay₃ (fun _ ↦ use₂) (fun h ↦ by omega)
  have s₄ := componentSolve_of_paid_modes j β basis fourth pay₄ (fun _ ↦ use₂) (fun _ ↦ use₃)
  apply feedbackComponents_of_fixed_weights
  intro i
  fin_cases i
  · exact quarticComponentSolve_retain_field primary.componentSolve le_rfl L.positive.le width
      initial.1 initial.2 rfl
  · exact quarticComponentSolve_retain_field s₂ (quarticFeedbackBase_ge m d 0) L.positive.le width
      secondFee.1 secondFee.2 rfl
  · exact quarticComponentSolve_retain_field s₃ (quarticFeedbackBase_ge m d 1) L.positive.le width
      thirdFee.1 thirdFee.2 rfl
  · exact quarticComponentSolve_retain_field s₄ (quarticFeedbackBase_ge m d 2) L.positive.le width
      fourthFee.1 fourthFee.2 rfl

#print axioms feedbackComponents_of_paid_modes
end CriticalEmbedding.Convergence
end
