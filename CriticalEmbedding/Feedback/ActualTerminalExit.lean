import CriticalEmbedding.Feedback.ActualTerminalDelayed
import CriticalEmbedding.Feedback.ActualTerminalPayment
import CriticalEmbedding.Feedback.ActualTerminalClock

/-! Pass from the terminal source of the delayed iteration to the
physical strain on the original owner chart. The two physical sums
and the full folded row are the ones in the placement identity. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Metric MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open Correction.Phase1 Correction.IntegerCarriers GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical ContDiff Topology BigOperators TensorProduct
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false

variable {n depth : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Stress₀" => StressCoordinateModel n

/-- Both terminal allowances include the first pullback to the sample
grid. The second pullback is the transport price inside each entry. -/
theorem registered_terminal_charged_packet (J : ℕ) (j : Stress₀ ≃ₗ[ℝ] SymmetricSquare X)
    (price T N loss A B γ : ℝ) (pn : 0 ≤ price) (tn : 0 ≤ T)
    (gap : 17/5 < γ-loss) (late : 17/5 < γ) :
    let reader := forcingTransitionPrice T J*registeredTerminalReaderPrice j price
    let harmonic := registeredTerminalEntry J T reader 1 0 A B γ γ (5/4)
    let counted := registeredTerminalEntry J T reader N loss A B γ γ (9/8)
    let cut := min (harmonic:ℝ) (counted:ℝ)
    0 < cut ∧ 5/4 < min γ γ ∧ 0 < min γ γ-loss-9/8 ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cut →
    ∀ x e : ℝ, x ≤ e →
    let d := Real.sqrt (h^x)
    let δ := h^e
    let E := A*h^γ+B*h^γ
    0 ≤ E → h ≤ (harmonic:ℝ) ∧
      ∀ k ≤ J, ∀ count : ℕ, (count:ℝ) ≤ N*h^(-loss) →
        let fee := packetTransportPrice T k * (max 1 ((δ/d^2)^k) * (reader*E))
        (count:ℝ)*fee ≤ h^(9/8:ℝ) ∧
        (Real.sqrt h)^2*((count:ℝ)*fee) ≤ h^(2+1/8:ℝ) := by
  intro reader harmonic counted cut
  have transition : 0 ≤ forcingTransitionPrice T J := by
    unfold forcingTransitionPrice
    apply Finset.sum_nonneg
    intro k _
    unfold packetTransportPrice
    positivity
  have held : 0 ≤ reader := mul_nonneg transition (registered_terminal_reader_nonneg j pn)
  have one : 5/4 < min γ γ := by rw [min_self]; linarith only [late]
  have many : 9/8+loss < min γ γ := by rw [min_self]; linarith only [gap]
  have paid := registered_terminal_quadratic_payment J T reader N loss A B γ γ tn held many
  refine ⟨lt_min harmonic.property counted.property,one,paid.1,?_⟩
  intro h hp small entered x e band d δ E en
  obtain ⟨ha,hb⟩ := le_min_iff.mp entered
  exact ⟨ha,paid.2 h hp small hb x e band E en le_rfl⟩

/-- Keep the actual center, physical width and projection window.
The source jet and the placement equation use the same balance,
increments, gate, and physical fields. The two coefficients have the
same absolute exponent, with both final increments included in B₂. -/
theorem registered_terminal_charged_strain
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart Stress₀ (criticalDim n-n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    {ord : ℕ} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J+1 ≤ ord) (w : Pos) (fit : (w:ℝ) ≤ 2*t)
    (scale : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    {A x : ℝ} {c z : X} (moment : RegisteredActualSlotMomentBound site par A x c z)
    (band : Real.sqrt (site.amplitude^x) ≤ Real.sqrt (site.amplitude^blockExponent stage))
    {owner : X} {space : ℝ} (center : c ∈ closedBall owner space)
    (buffer : closedBall owner space ⊆ P.window) (D₀ : ℝ) (nonneg : 0 ≤ D₀)
    (B₁ B₂ : ℝ) :
    let h := site.amplitude
    let d : Pos := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let mesh := Real.sqrt (h^blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let O := ball z (2*(A₀*((2*((n:ℝ)+1))*mesh)))
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let C := registeredActualProjectionPrice n (J+1) B I
    let T := registeredTerminalTestPrice n Stress₀ J C
    let cut := min (fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2))
      (fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2))
    let price := registeredTerminalStrainPrice J D₀ T
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    let K := (N₁.row c).ker
    let γ := registeredTerminalLateExponent par depth
    let E₀ := B₁*h^γ+B₂*h^γ
    0 ≤ price ∧ 0 < cut ∧ (O ⊆ closedBall owner space → h ≤ cut →
      ∀ (seed : SchwartzMap X (K →L[ℝ] ℂ)) (inc : ℕ → SchwartzMap X (K →L[ℝ] ℂ))
        (balance : Fin (depth+1+1) → SchwartzMap X (K →L[ℝ] ℂ))
        (actual phase : X → ℂ) (gate : X → ℝ),
      let pref := fun i : Fin (depth+1+1) => registeredDelayedPrefix inc i.val
      let atEnd := Fin.last (depth+1)
      let last := registeredDelayedRemainder seed balance pref atEnd
      ((∀ y, gate (c+(d:ℝ) • y) • last y = last y) ∧
        ForcingJet J d univ univ (fun y => last ((d:ℝ)⁻¹ • (y-c))) E₀) →
      EqOn actual phase (tsupport gate) → ForcingJet J δ O O phase D₀ →
      ∀ (U V : Fin (depth+1) → M → Y)
        (rows : (X → StrongDual ℝ Stress₀) × (X → StrongDual ℝ Stress₀)),
      let strain := fun (f : M → Y) u v y => quarticPacketComponent (site.chart o) u v
        (linearStrain (I:=IM) site.σ site.reference f) y
      let defect := fun u v y =>
        let s := N₁.stress.symm (symmetricSquareProduct X u v)
        (strain (∑ i, U i) u v y : ℂ)+Complex.I*(strain (∑ i, V i) u v y : ℂ) -
          actual y*((rows.1 y s : ℂ)+Complex.I*(rows.2 y s : ℂ))
      (∀ y ∈ O, ∀ u v : X,
        let s := N₁.stress.symm (symmetricSquareProduct X u v)
        ∀ q : K, proj y q.val = proj y s →
          let a := (d:ℝ)⁻¹ • (y-c)
          defect u v y = -(2*(actual y*(balance atEnd a q+(seed a q-pref atEnd a q))))) →
      0 ≤ E₀ ∧ ∀ u v : X,
        let s := N₁.stress.symm (symmetricSquareProduct X u v)
        ForcingJet J δ O O (defect u v) (price*E₀*‖s‖)) := by
  intro h d δ mesh A₀ factor O H C T cut price proj K γ E₀
  obtain ⟨nn,positive,pay⟩ := registered_actual_terminal_strain site par o P metricEq paid
    J order w fit scale moment band center buffer D₀ nonneg
  refine ⟨nn,positive,?_⟩
  intro inside entered seed inc balance actual phase gate pref atEnd last source same osc
    U V rows strain defect read
  refine ⟨source.2.budget.2.1,?_⟩
  intro u v s
  refine pay inside entered J le_rfl (last : X → K →L[ℝ] ℂ) E₀ actual phase gate
    source.1 same source.2 osc s (defect u v) ?_
  intro y hy q eq
  exact read y hy u v q eq

#print axioms registered_terminal_charged_packet
#print axioms registered_terminal_charged_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
