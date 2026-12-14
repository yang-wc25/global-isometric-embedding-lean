import CriticalEmbedding.Coefficients.NativeMaterialHaarReadings

/-! On each frozen material centre, the original angular purchase
controls every contracted point of the same physical sheet. No factor
of inverse sampling radius occurs in the angular derivative price. -/


set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function MeasureTheory Module Manifold GlobalEmbedding.Paper
open scoped Classical ContDiff Topology NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Phase1 SignedPencils.P04
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open scoped NativeRadialOperators

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg]
  [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}


local notation "Model" => CriticalEmbedding.E n
variable {y : CriticalEmbedding.E n}

/-- At each fixed material center the full Gaussian parameter tuple is
smooth on one neighborhood of all booked angular segments. The derivative
order here is purely angular; it does not increase the order of the
material row or frame. -/
def MaterialHaarRoom.FrozenAngularJets {H₀:Type*}
    {law:H₀→∀k,Measure (NativeMarkSource 96 k)} {body:H₀→∀k,Set (NativeMarkSource 96 k)}
    {N₀:NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} (P:MaterialHaarRoom law body N₀ y)
    (J:ℕ) (price:ℝ) : Prop :=
  ∀j:Fin P.count,∀c∈P.window,∃U:Set (NativeMarkSource 96 (P.arity j)),IsOpen U ∧
    ContDiffOn ℝ ∞ ((P.original j).gaussianParameters c) U ∧
    ∀θ:body (P.sheet j) (P.arity j),∀a∈Icc (0:ℝ) P.samplingRadius,
      a • θ.val∈U ∧ ∀k≤J,‖iteratedFDeriv ℝ k ((P.original j).gaussianParameters c) (a • θ.val)‖≤price

#print axioms MaterialHaarRoom.FrozenAngularJets

/-- Read the actual angular segment, including zero, with the price
paid for the original room and the same floor as its polynomial mark. -/
theorem MaterialHaarRoom.FrozenAngularJets.sampled_rays
    {H₀ : Type*} {law : H₀ → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H₀ → ∀ k, Set (NativeMarkSource 96 k)}
    {N₀ : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {P : MaterialHaarRoom law body N₀ y}
    {J : ℕ} {price radius rate value : ℝ} (paid : P.FrozenAngularJets J price)
    (cap : P.samplingRadius ≤ radius) (old : P.PolynomialGaussianBounds radius rate value)
    (j : Fin P.count) (z : Model) (hz : z ∈ P.window)
    (θ : body (P.sheet j) (P.arity j)) (t : ℝ) (ht : t ∈ Icc 0 P.samplingRadius) :
    let f := (P.original j).gaussianParameters z
    let p := t • θ.val
    ContDiffAt ℝ ∞ f p ∧ (∀ k ≤ J, ‖iteratedFDeriv ℝ k f p‖ ≤ price) ∧
      (∀ u : Model, rate*‖u‖^2 ≤ (f p).2.1 u u) ∧ ‖f p‖ ≤ value := by
  intro f p
  obtain ⟨U,opened,smooth,all⟩ := paid j z hz
  have point := all θ t ht
  have bound := old z hz j t ⟨ht.1,ht.2.trans cap⟩ θ 0
  have params := P.sheetPolynomial_parameters j z p 0
  refine ⟨smooth.contDiffAt (opened.mem_nhds point.1),point.2,?_,?_⟩
  · intro u
    have damp := congrArg (fun w : RadialGaussianTuple n => w.2.1 u u) params
    exact (bound.1 u).trans_eq damp
  · exact (congrArg norm params).symm.trans_le bound.2

#print axioms MaterialHaarRoom.FrozenAngularJets.sampled_rays

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
