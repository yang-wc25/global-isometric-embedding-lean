import CriticalEmbedding.Feedback.ActualPrimaryOrders
import CriticalEmbedding.Feedback.ActualPrimaryInitialPrice
import CriticalEmbedding.Feedback.ActualPrimaryMoment
import CriticalEmbedding.Feedback.FineSlowJets

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

section InputOrders
variable {n stage J ℓ d a material degree : ℕ} {par : PhysicalFeedbackParameters n stage}
  {power : {s : ℝ // 0 < s}} {ids : ℕ → ℕ → Finset (ℕ × ℕ)}

/-- The same reserve fits the clock derivative and both coordinates of
each actual inverse request, including the added singleton slots. -/
theorem RegisteredHermiteBudget.actual_input_orders
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree) :
    let K := registeredPrimaryReserve ids 7 J ℓ
    let grade := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J
    let slots := registeredFineSlots ids
    K+1 ≤ J+registeredFineMoments par ∧
      ∀ i : Fin ℓ,
        let m := grade (ℓ-(i.val+1))
        let request := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) m
        m+2 ≤ K ∧ request.sup Prod.fst ≤ K ∧ request.sup Prod.snd ≤ K := by
  intro K grade slots
  refine ⟨(Nat.succ_le_of_lt paid.fine_depth_paid.2.1).trans (Nat.le_add_left _ _),?_⟩
  intro i m request
  obtain ⟨room,radial,deriv,atVisit,reserved⟩ := registered_actual_primary_orders ids J ℓ i
  have previous := atVisit.trans reserved
  exact ⟨room.trans previous,radial.trans previous,deriv.trans previous⟩

/-- The coefficient of the projected half source for two equal velocity
bills. The scalar arguments are the mask price, stress norm, two complex
inclusion norms, projection price and velocity coefficient. -/
def registeredActualSeedFee (m : ℕ) (C S re im T F : ℝ) : ℝ :=
  let row := (2:ℝ)^m*C*(S*((2:ℝ)^m*F*F))
  (2:ℝ)^m*(re*row+im*row)*T/2

/-- Exact weighted seminorms and the common price on every requested
rectangle, all evaluated on the same kernel seed. -/
abbrev RegisteredActualInputBounds (par : PhysicalFeedbackParameters n stage)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J ℓ : ℕ) (h H fee : ℝ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (seed : SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ)) : Prop :=
  let K := registeredPrimaryReserve ids 7 J ℓ
  let grade := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J
  let slots := registeredFineSlots ids
  let value := H^K*fee*h^(-(3*par.η))
  (∀ k l : ℕ, l ≤ K →
    SchwartzMap.seminorm ℝ k l seed ≤ H^k*fee*h^(-((k:ℝ)*par.β+2*par.η))) ∧
  (∀ k l : ℕ, k ≤ K → l ≤ K → SchwartzMap.seminorm ℝ k l seed ≤ value) ∧
  (∀ rect : Finset (ℕ × ℕ), rect.sup Prod.snd ≤ K → ∀ tests : Fin 2 → V,
    RegisteredFineReading rect tests seed
      (H^(rect.sup Prod.fst)*fee*h^(-(((rect.sup Prod.fst:ℕ):ℝ)*par.β+2*par.η)))) ∧
  ∀ i : Fin ℓ, ∀ tests : Fin 2 → V,
    let m := grade (ℓ-(i.val+1))
    let request := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) m
    RegisteredFineReading request tests seed value

/-- Keep every radial moment at its own exponent. On the original
reserve the radial loss is at most one spectral factor. The other two
factors come from the two velocities in the actual quadratic row. -/
theorem RegisteredHermiteBudget.actual_initial_moments
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (seed : SchwartzMap (CriticalEmbedding.E n) (V →L[ℝ] ℂ))
    {h H R : ℝ} (hp : 0 < h) (small : h ≤ 1) (one : 1 ≤ H)
    (radius : ∀ k : ℕ, R^k ≤ H^k*h^(-((k:ℝ)*par.β)))
    (C S re im T F bill : ℝ) (scale : bill = F*h^(-par.η)) :
    let K := registeredPrimaryReserve ids 7 J ℓ
    let row := (2:ℝ)^K*C*(S*((2:ℝ)^K*bill*bill))
    let raw := re*row+im*row
    let fee := registeredActualSeedFee K C S re im T F
    RegisteredActualKernelMoments seed K R raw T →
      RegisteredActualInputBounds par ids J ℓ h H fee seed := by
  intro K row raw fee moments
  unfold RegisteredActualInputBounds
  intro K₀ grade slots value
  let charge := (2:ℝ)^K*raw*T/2
  have nn : 0 ≤ charge := by
    have zero := moments.1 0 0 (Nat.zero_le _)
    rw [pow_zero,one_mul] at zero
    exact (apply_nonneg _ _).trans zero
  have split : charge = fee*h^(-par.η)*h^(-par.η) := by
    dsimp only [charge,raw,row,fee,registeredActualSeedFee]
    rw [scale]
    ring
  have each (k : ℕ) : R^k*charge ≤ H^k*fee*h^(-((k:ℝ)*par.β+2*par.η)) := by
    apply (mul_le_mul_of_nonneg_right (radius k) nn).trans_eq
    rw [split,show -((k:ℝ)*par.β+2*par.η) = -((k:ℝ)*par.β)+(-par.η + -par.η) by ring,
      Real.rpow_add hp,Real.rpow_add hp]
    ring
  have uniform (k : ℕ) (hk : k ≤ K) : R^k*charge ≤ value := by
    have reserved : (K:ℝ)*par.β < par.η := paid.2.2.2.2.1
    have low : (k:ℝ)*par.β ≤ par.η :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) par.beta_pos.le).trans reserved.le
    have cap : R^k ≤ H^K*h^(-par.η) :=
      (radius k).trans (mul_le_mul (pow_le_pow_right₀ one hk)
        (Real.rpow_le_rpow_of_exponent_ge hp small (neg_le_neg low))
        (Real.rpow_nonneg hp.le _) (pow_nonneg (zero_le_one.trans one) _))
    apply (mul_le_mul_of_nonneg_right cap nn).trans_eq
    unfold value
    rw [split,show -(3*par.η) = -par.η + (-par.η + -par.η) by ring,
      Real.rpow_add hp,Real.rpow_add hp]
    ring
  refine ⟨fun k l hl => (moments.1 k l hl).trans (each k),
    fun k l hk hl => (moments.1 k l hl).trans (uniform k hk),
    fun rect low tests => (moments.2 rect low tests).increase (each _),?_⟩
  intro i tests m request
  obtain ⟨_,radial,deriv⟩ := paid.actual_input_orders.2 i
  exact (moments.2 request deriv tests).increase (uniform _ radial)

#print axioms RegisteredHermiteBudget.actual_input_orders
#print axioms registeredActualSeedFee
#print axioms RegisteredActualInputBounds
#print axioms RegisteredHermiteBudget.actual_initial_moments

end InputOrders

section InitialSeed

open Set Manifold IsManifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence.Smoothing SignedPencils.P04
open scoped ContDiff Topology

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Site" => MixedPhysicalSite (ℕ⊕ℕ) L n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- The price of the original seed uses the registered stress tensor
and the chart comparison constants. Only the offset radius depends on
the anchor. The reserve is fixed by the supplied Hermite schedule. -/
abbrev RegisteredActualInitialSeedPrice (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (_P : MaterialHaarRoom law body N₁ yc) (anchor : M)
    (bill : ℝ) (fullJ N : ℕ) (B I : ℝ) (c : X) (d₀ : Pos) (A F : ℝ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J ℓ : ℕ)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) : Prop :=
  let h := site.amplitude
  let mesh := Real.sqrt (h^blockExponent stage)
  let A₀ := (original_charged_chart_displacement_near site.atlas
    ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
  let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
  let radius := 2*(A₀*((2*((n:ℝ)+1))*mesh))
  let R := max 1 ((radius+dist (site.chart o anchor) c)/(d₀:ℝ))
  let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
  let K := registeredPrimaryReserve ids 7 J ℓ
  let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
  let S := ‖integerFeedbackStressRead (registeredMaterialTensor n)‖
  let rawRe := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) Complex.ofRealCLM
  let rawIm := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let T := registeredActualProjectionPrice n K B I
  let fee := registeredActualSeedFee K C S ‖rawRe‖ ‖rawIm‖ T F
  bill = F*h^(-par.η) ∧ K ≤ fullJ ∧
    (∀ k : ℕ, R^k ≤ H^k*h^(-((k:ℝ)*par.β))) ∧
    (K ≤ N → RegisteredActualInputBounds par ids J ℓ h H fee seed)

/-- Specialize the full kernel receipt at the common reserve. The
anchor, harmonic width and seed are those of the original reading. -/
theorem registered_actual_initial_seed_price (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (anchor : M)
    (bill : ℝ) (N : ℕ) (B I : ℝ) (c : X) (d₀ : Pos) (A F : ℝ)
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (J ℓ : ℕ)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    {d a material degree : ℕ} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (tensor : N₁.stress = registeredMaterialTensor n)
    {x : ℝ} (width : (d₀:ℝ) = Real.sqrt (site.amplitude^x))
    (moment : RegisteredActualSlotMomentBound site par A x c (site.chart o anchor))
    (scale : bill = F*site.amplitude^(-par.η))
    (high : RegisteredActualFullKernelSeedPrice site par o P anchor bill
      (J+registeredFineMoments par-1) N B I c d₀ seed) :
    RegisteredActualInitialSeedPrice site par o P anchor bill
      (J+registeredFineMoments par-1) N B I c d₀ A F ids J ℓ seed := by
  unfold RegisteredActualInitialSeedPrice
  intro h mesh A₀ factor radius R H K C S rawRe rawIm T fee
  have full : K+1 ≤ J+registeredFineMoments par := paid.actual_input_orders.1
  have fit : K ≤ J+registeredFineMoments par-1 := by omega
  have powers : ∀ k : ℕ, R^k ≤ H^k*h^(-((k:ℝ)*par.β)) := by
    unfold R
    rw [width]
    exact moment.2.2
  refine ⟨scale,fit,powers,?_⟩
  intro maskOrder
  let row := (2:ℝ)^K*C*(‖integerFeedbackStressRead N₁.stress‖*((2:ℝ)^K*bill*bill))
  have kernel : RegisteredActualKernelMoments seed K R (‖rawRe‖*row+‖rawIm‖*row) T :=
    high K maskOrder fit
  unfold row at kernel
  rw [tensor] at kernel
  exact paid.actual_initial_moments seed site.positive site.small moment.1 powers
    C S ‖rawRe‖ ‖rawIm‖ T F bill scale kernel

#print axioms RegisteredActualInitialSeedPrice
#print axioms registered_actual_initial_seed_price

end InitialSeed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
