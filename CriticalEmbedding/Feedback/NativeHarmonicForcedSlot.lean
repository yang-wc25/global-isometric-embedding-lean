import CriticalEmbedding.Feedback.NormalReaderJets

/-!
# The forced first visit in a single registered return

Only the first visit carries the folded stress. Remove its two normal
components before applying the zero-source profile estimate. The subtraction
is performed on the actual pair of representatives at the original phase.
The two correction fields are measured *before* multiplication by the carrier.
-/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1
open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n dim : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {r : ℝ // 0 < r}

private theorem native_harmonic_remove_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → E dim →L[ℝ] Y)
    (cut : X → X) (R I : X → StrongDual ℝ S) (r s : X → ℝ) (x : X) :
    let str := fun _ : X => ContinuousLinearMap.id ℝ (E dim)
    let row := physicalMaterialShapeRow j μ G frame str x
    let normal := fun T : X → StrongDual ℝ S =>
      frame x (registeredRiesz dim (metricRowCoefficient met row ((1/2:ℝ) • T x)))
    registeredSlotVector j met μ G frame str cut (fun y => r y • R y + s y • I y) x =
      registeredSlotVector j met μ G frame str cut 0 x - (r x • normal R + s x • normal I) := by
  let str := fun _ : X => ContinuousLinearMap.id ℝ (E dim)
  let row := physicalMaterialShapeRow j μ G frame str x
  let normal := fun T : X → StrongDual ℝ S =>
    frame x ((InnerProductSpace.toDual ℝ (E dim)).symm
      (metricRowCoefficient met row ((1/2:ℝ) • T x)))
  change registeredSlotVector j met μ G frame str cut (fun y => r y • R y + s y • I y) x =
    registeredSlotVector j met μ G frame str cut 0 x - (r x • normal R + s x • normal I)
  simp only [registeredSlotVector, normal, row, str, ContinuousLinearMap.id_apply,
    metricRowCoefficient, Pi.zero_apply, smul_zero, sub_zero, smul_add,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.add_comp,
    map_sub, map_smul, map_add]
  module

/-- The coefficient of the two normal corrections depends only on the
purchased row and the derivative order. -/
def nativeHarmonicForceFee (dim J : ℕ) (B₁ invoice : ℝ) : ℝ :=
  (2:ℝ)^J * 2 * (‖registeredRiesz dim‖ *
    ((2:ℝ)^J * |(1/2:ℝ)| * registeredCompFee J (max 1 B₁) invoice))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {F : M → CriticalEmbedding.E (criticalDim n)}
  {ob : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}

/-- The auxiliary pair has exactly the zero-source representative required by
the weighted profile estimate. No regularity outside the chart is needed for
that pair. The original fields differ by the displayed normal corrections. -/
theorem native_harmonic_forced_slot
    {J ord p : ℕ} (N₁ : NormalMeanChart S dim F ob σ)
    (c : X) (hc : c ∈ N₁.domain) (met : S ≃L[ℝ] StrongDual ℝ S) (metric : N₁.metric c = met)
    {Ω O window : Set X} {d : Pos} {τ B₁ invoice amount radius : ℝ}
    (target : Ω ⊆ ob.target) (op : IsOpen O) (inside : O ⊆ Ω)
    (dom : O ⊆ N₁.domain) (room : O ⊆ window) (fit : (d:ℝ) ≤ 2*τ) (order : J ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (smooth : ContDiffOn ℝ ∞ (F ∘ (ob.symm : X → M)) O)
    (χ : X → ℝ) (cov : X → X × X) (carrier : X → ℂ) (R I : X → StrongDual ℝ S)
    (realPart : ForcingJet J d O O R (amount/radius^p))
    (imagPart : ForcingJet J d O O I (amount/radius^p))
    (U V : M → Y) :
    let G := F ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (E dim)
    let price := nativeHarmonicForceFee dim J B₁ invoice * amount / radius^p
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ G N₁.frame str ob Ω χ cov
      carrier R I U V →
    ∃ (U₀ V₀ : M → Y) (re im : X → Y),
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) σ G N₁.frame str ob Ω χ cov
        carrier 0 0 U₀ V₀ ∧
      ForcingJet J d O O re price ∧ ForcingJet J d O O im price ∧
      ∀ x ∈ O,
        U (ob.symm x) = U₀ (ob.symm x) - ((carrier x).re • re x + (-(carrier x).im) • im x) ∧
        V (ob.symm x) = V₀ (ob.symm x) - ((carrier x).im • re x + (carrier x).re • im x) := by
  intro G str price reps
  let zeroSlot := fun cut => registeredSlotVector N₁.stress (N₁.metric c) σ G N₁.frame str cut 0
  let C := fun x => χ x • (cov x).1
  let D₁ := fun x => χ x • (cov x).2
  let normal := fun (T : X → StrongDual ℝ S) x =>
    N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) ((1/2:ℝ) • T x)))
  have positive : ∀ v : S, v ≠ 0 → 0 < met v v := by
    rw [← metric]
    exact N₁.positive c hc
  have fee (T : X → StrongDual ℝ S) (paid : ForcingJet J d O O T (amount/radius^p)) :
      ForcingJet J d O O (normal T) price := by
    have jet := registered_fine_position_normal N₁ met op dom room fit order rows positive _
      (ForcingJet.scale op Subset.rfl (1/2:ℝ) paid)
    apply jet.increase
    apply le_of_eq
    unfold price nativeHarmonicForceFee
    ring
  refine ⟨zeroSlot C ∘ ob,zeroSlot D₁ ∘ ob,normal R,normal I,?_,fee R realPart,fee I imagPart,?_⟩
  · constructor
    · intro x hx
      simp only [Function.comp_apply, ob.right_inv (target hx), Pi.zero_apply, smul_zero,
        sub_zero, zeroSlot, C]
      rfl
    · intro x hx
      simp only [Function.comp_apply, ob.right_inv (target hx), Pi.zero_apply, smul_zero,
        add_zero, zeroSlot, D₁]
      rfl
  intro x hx
  have hit := inside hx
  have formula (cut : X → X) (r s : X → ℝ) :
      registeredSlotVector N₁.stress (N₁.metric c) σ G N₁.frame str cut
        (fun y => r y • R y + s y • I y) x =
      (zeroSlot cut ∘ ob) (ob.symm x) - (r x • normal R x + s x • normal I x) := by
    rw [Function.comp_apply, ob.right_inv (target hit)]
    unfold normal
    rw [normalChart_physical_shape N₁ x (dom hx) (smooth.contDiffAt (op.mem_nhds hx)), ← metric]
    exact native_harmonic_remove_rows N₁.stress (N₁.metric c) σ G N₁.frame cut R I r s x
  constructor
  · have real := formula C (fun y => (carrier y).re) (fun y => -(carrier y).im)
    have signs : (fun y => (carrier y).re • R y + (-(carrier y).im) • I y) =
        (fun y => (carrier y).re • R y - (carrier y).im • I y) := by
      funext y
      apply ContinuousLinearMap.ext
      intro v
      change (carrier y).re * R y v + (-(carrier y).im) * I y v =
        (carrier y).re * R y v - (carrier y).im * I y v
      rw [neg_mul,sub_eq_add_neg]
    rw [signs] at real
    exact (reps.1 hit).trans real
  · exact (reps.2 hit).trans (formula D₁ (fun y => (carrier y).im) (fun y => (carrier y).re))

#print axioms native_harmonic_forced_slot

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
