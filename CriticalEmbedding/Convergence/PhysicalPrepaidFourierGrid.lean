import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder
import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds

/-! Fourier mean of the prepaid mixed grid. The finite stress duals and
the carrier are fixed by the old weights and the partition. The new seed
is an upper bound used by the inverse. It multiplies the two packet fees
at unit seed, including the chart and width costs. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance ppfgDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ppfgDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance ppfgChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ppfgChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» M S F : Type*} {n q : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- Replacing the size attached to the same folded covectors does not
move the material carrier, body, local quadratures or last slow row. -/
theorem MixedIntegerWord.setSeed_actual_rows (W : Word) (seed : ℝ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e : OpenPartialHomeomorph M X) (G : M → Y) (μ h : ℝ) (depth : ℕ) :
    let «D» := {W with seed := seed}
    let solve := «D».geometry j e G μ h
    let old := W.geometry j e G μ h
    «D».body = W.body ∧ «D».carrier = W.carrier ∧ «D».forcing = W.forcing ∧
      integerReturnPrincipal j «D».forcing = integerReturnPrincipal j W.forcing ∧
      solve.positions «D».forcing «D».carrier = old.positions W.forcing W.carrier ∧
      integerReturnCovectors «D».B solve.mixed (solve.rows «D».forcing depth) =
        integerReturnCovectors W.B old.mixed (old.rows W.forcing depth) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The velocity ledger sums every return, while the error ledger reads
only the last return. Both are homogeneous in the elected seed. -/
theorem MixedIntegerWord.setSeed_fees (W : Word) (seed : ℝ) (depth : ℕ) (μ h C K : ℝ) :
    let «D» := {W with seed := seed}
    let unit := {W with seed := 1}
    «D».velocity depth μ h C K = seed*unit.velocity depth μ h C K ∧
      «D».error depth h C K = seed*unit.error depth h C K := by
  intro «D» unit
  constructor
  · dsimp only [«D»,unit,MixedIntegerWord.velocity]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold integerReturnRawVelocity
    ring
  · dsimp only [«D»,unit,MixedIntegerWord.error,integerReturnRawError]
    ring

private theorem grid_nativePrice_scale (w δ : ℝ) (grade : ℕ) (v t r : ℝ) (hr : 0 ≤ r) :
    integerModeNativePrice w δ grade (r*v) (r*t) = r*integerModeNativePrice w δ grade v t := by
  let A := integerModeWidthCost w δ grade
  change max (r*v) (A*(r*t)) = r*max v (A*t)
  rw [show A*(r*t) = r*(A*t) by ring]
  rcases le_total v (A*t) with le | le
  · rw [max_eq_right le,max_eq_right (mul_le_mul_of_nonneg_left le hr)]
  · rw [max_eq_left le,max_eq_left (mul_le_mul_of_nonneg_left le hr)]

/-- Equality of the complete component record, with the new numeric fees
expressed in terms of the same unit word. The indicator of the closed
body, the observation chart, its width cost and the terminal grade all
belong to the same word on both sides. -/
theorem mixedComponentData_setSeed {N : ℕ} (W : Fin N → Word) (seed : Fin N → ℝ) (nonneg : ∀ a, 0 ≤ seed a)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (chart : «ι» → OpenPartialHomeomorph M X)
    (depth m : ℕ) (μ h C K T δ : ℝ) (meanValue : «ι» → X → ℝ) (meanError : «ι» → X → ℕ → ℝ) :
    let original := mixedComponentData W j chart depth m μ h C K T δ meanValue meanError
    let unit := mixedComponentData (fun a ↦ {(W a) with seed := 1}) j chart depth m μ h C K T δ meanValue meanError
    let after := mixedComponentData (fun a ↦ {(W a) with seed := seed a}) j chart depth m μ h C K T δ meanValue meanError
    after = { original with
      packetValue := fun b z a ↦ seed a*unit.packetValue b z a
      packetError := fun b z k a ↦ seed a*unit.packetError b z k a } := by
  classical
  intro original unit after
  have up (a : Fin N) := (W a).setSeed_fees (seed a) depth μ h C K
  have movement : after.packetValue = fun b z a ↦ seed a*unit.packetValue b z a := by
    funext b z a
    let u := {(W a) with seed := 1}
    let v := {(W a) with seed := seed a}
    let w := h^(W a).exponent
    let present := (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body
    change (if present then packetTransitionPrice T (m+2) * integerModeNativePrice w δ (m+2)
        (v.velocity depth μ h C K) (v.velocity depth μ h C K) else 0) =
      seed a*(if present then packetTransitionPrice T (m+2) * integerModeNativePrice w δ (m+2)
        (u.velocity depth μ h C K) (u.velocity depth μ h C K) else 0)
    by_cases ha : present
    · simp only [if_pos ha]
      rw [(up a).1,grid_nativePrice_scale _ _ _ _ _ _ (nonneg a)]
      ring
    · simp only [if_neg ha,mul_zero]
  have last : after.packetError = fun b z k a ↦ seed a*unit.packetError b z k a := by
    funext b z k a
    let u := {(W a) with seed := 1}
    let v := {(W a) with seed := seed a}
    let w := h^(W a).exponent
    let present := (chart b).symm z ∈ (chart (W a).source).symm '' (W a).body
    change (if present then packetTransportPrice T k*(integerModeWidthCost w δ (m+2)*v.error depth h C K) else 0) =
      seed a*(if present then packetTransportPrice T k*(integerModeWidthCost w δ (m+2)*u.error depth h C K) else 0)
    by_cases ha : present
    · simp only [if_pos ha]
      rw [(up a).2]
      ring
    · simp only [if_neg ha,mul_zero]
  calc
    _ = {original with packetValue := after.packetValue,packetError := after.packetError} := rfl
    _ = _ := by rw [movement,last]

namespace MixedFourierCells
variable {Cut : Type*} [Fintype Cut]
variable (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ) (U V Z : MixedPhysicalWeight κ n M) (i : Fin 3)
local notation "Lₚ" => site.withMaterialPhases phase wave
variable (G : MixedFourierCells (Cut := Cut) (S := S) (F := F) (q := q) (site.withMaterialPhases phase wave) U V Z i)
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
local notation "labels" => (fun c ↦ selectedReturnWordSet (G.palette c) (i.val+2) (G.window c) ((Lₚ).forcing U V Z i (G.origin c)))
local notation "slots" => Fintype.card (MixedGridEntries labels)
local notation "raw" => mixedGridWord Lₚ labels G.origin G.geometry
local notation "mask" => (fun (a : Fin slots) (y : X) ↦ G.partition (mixedGridCell labels a) (((Lₚ).chart (raw a).source).symm y))
local notation "old" => G.words site phase wave U V Z i j

variable (order : ℕ) (cut primary second third : ForcingSeedRate) (τ : ℝ)
local notation "paidWord" => (fun a : Fin slots ↦ (raw a).prepaidMaterialCell j Lₚ U V Z i (mask a)
  order cut primary second third τ)
local notation "budget" => (foldedPhysicalSeedRate j order 1 cut primary second third i).positiveRate.value
  (Lₚ).amplitude (Lₚ).δ τ i.val

/-- This equality retains the chart, domain, exact masked forcing and
both material phases of the grid slot after purchasing a seed. -/
theorem prepaid_word_eq (a : Fin slots) : paidWord a = {(old a) with seed := budget} := rfl

variable (d m : ℕ) (C K T δ : ℝ) (value : «ι» → E n → ℝ) (error : «ι» → E n → ℕ → ℝ)
local notation "data" => mixedComponentData paidWord j (Lₚ).chart d m (Lₚ).slope (Lₚ).amplitude C K T δ value error
local notation "baseData" => mixedComponentData old j (Lₚ).chart d m (Lₚ).slope (Lₚ).amplitude C K T δ value error
local notation "unitData" => mixedComponentData (fun a ↦ {(old a) with seed := 1}) j (Lₚ).chart d m
  (Lₚ).slope (Lₚ).amplitude C K T δ value error
local notation "Qₚ" => mixedChartSelection (Lₚ).demand U V Z (Lₚ).phase (Lₚ).wavelength i
local notation "Kₚ" => mixedChartLift Lₚ U V Z i

include j value error

theorem prepaid_component_symbols :
    (data).wavelength = (baseData).wavelength ∧ (data).carrier = (baseData).carrier ∧
    (data).principal = (baseData).principal ∧ (data).meanValue = (baseData).meanValue ∧ (data).meanError = (baseData).meanError :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem prepaid_component_fees :
    data = { baseData with
      packetValue := fun b z a ↦ budget*(unitData).packetValue b z a
      packetError := fun b z k a ↦ budget*(unitData).packetError b z k a } :=
  mixedComponentData_setSeed old (fun _ ↦ budget)
    (fun _ ↦ ForcingSeedRate.value_nonneg _ (Lₚ).positive.le (Real.rpow_nonneg (Lₚ).positive.le _) _ _)
    j (Lₚ).chart d m (Lₚ).slope (Lₚ).amplitude C K T δ value error

/-- The first term of the three-error split of the prepaid record
vanishes in the entire observation chart, including off the cut bodies. -/
theorem prepaid_principal_remainder (b : «ι») (u v : X) :
    EqOn (fun z ↦ (Qₚ).observed b ((Lₚ).chart b) z u v-(Kₚ).formalMean b ((Lₚ).chart b) u v z-
      ∑ a, ((data).carrier b a z*(data).principal b a u v z).re) 0 ((Lₚ).chart b).target :=
  G.principal_remainder site phase wave U V Z i j d m C K T δ value error b u v

theorem prepaid_principal_derivatives (b : «ι») (z u v : X) (hz : z ∈ ((Lₚ).chart b).target) (k : ℕ) :
    let r := fun y ↦ (Qₚ).observed b ((Lₚ).chart b) y u v-(Kₚ).formalMean b ((Lₚ).chart b) u v y-
      ∑ a, ((data).carrier b a y*(data).principal b a u v y).re
    iteratedFDeriv ℝ k r z = 0 ∧ iteratedFDerivWithin ℝ k r ((Lₚ).chart b).target z = 0 :=
  G.principal_remainder_derivatives site phase wave U V Z i j d m C K T δ value error b z u v hz k

/-- The prepaid stage reads the mean in exactly the selected chart and
the same two tangent slots. All prices in the remaining two errors are
the continuum and normal-sampling prices of those actual means. -/
theorem prepaidGrid_fourierMeanErrorBounds {α : Type*} (σ : ℝ) (I : Finset α) (means : α → QuarticMeanField n M)
    (remaining : G.RemainingMeanErrors site phase wave U V Z i j d m C K T δ value error σ I means) :
    FourierMeanErrorBounds Qₚ data (Lₚ).chart (Lₚ).obs (Lₚ).G σ δ m I means :=
  G.fourierMeanErrorBounds site phase wave U V Z i j d m C K T δ value error σ I means remaining

theorem prepaidGrid_meanReady {α : Type*} (hδ : 0 ≤ δ) (I : Finset α) (means : α → QuarticMeanField n M)
    (movement : ∀ b, ∀ z ∈ (Lₚ).obs b,
      meanObservationPrice ((finiteNormalMean I means).field ∘ (((Lₚ).chart b).symm : X → M)) z m δ ≤ value b z)
    (remaining : G.RemainingMeanErrors site phase wave U V Z i j d m C K T δ value error (Lₚ).slope I means) :
    (data).MeanReady (Lₚ).chart (Lₚ).obs (Qₚ).tensor (Lₚ).G (Lₚ).slope δ m (finiteNormalMean I means) :=
  G.meanReady_of_remaining_errors site phase wave U V Z i j d m C K T δ value error hδ I means movement remaining

end MixedFourierCells

#print axioms MixedIntegerWord.setSeed_actual_rows
#print axioms mixedComponentData_setSeed
#print axioms MixedFourierCells.prepaid_component_fees
#print axioms MixedFourierCells.prepaid_principal_derivatives
#print axioms MixedFourierCells.prepaidGrid_fourierMeanErrorBounds
#print axioms MixedFourierCells.prepaidGrid_meanReady

end CriticalEmbedding.Convergence
end
