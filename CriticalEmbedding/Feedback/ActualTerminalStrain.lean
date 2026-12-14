import CriticalEmbedding.Feedback.ActualTerminalProjection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Metric MeasureTheory
open CriticalEmbedding.Phase1 Convergence Endpoint Installation SignedPencils.P04
open scoped Classical ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The two Leibniz factors pay for the moving test and the phase.
The factor two undoes the normalization of the projected source. -/
def registeredTerminalStrainPrice (J : ℕ) (phase test : ℝ) : ℝ :=
  2*((2:ℝ)^J*phase*((2:ℝ)^J*test))

/-- The identity is read on the entire open set before differentiating.
The terminal operator and the moving test both contribute derivatives.
The phase of the actual placement need only match the priced phase on
the support of the last gate. -/
theorem registered_terminal_strain_jet {J m : ℕ} (grade : J ≤ m)
    {U : Set X} (op : IsOpen U) (c : X) (d : Pos) (small : (d:ℝ) ≤ 1)
    {K : Submodule ℝ S} (A : X → S →L[ℝ] S) (v : S)
    (dst : X → K →L[ℝ] ℂ) (actual phase defect : X → ℂ) (gate : X → ℝ)
    {T D₀ E₀ : ℝ}
    (kept : ∀ y, gate (c+(d:ℝ) • y) • dst y = dst y)
    (same : EqOn actual phase (tsupport gate))
    (last : ForcingJet m d univ univ (fun x => dst ((d:ℝ)⁻¹ • (x-c))) E₀)
    (read : ∀ x ∈ U, ∀ q : K, A x q.val = A x v →
      defect x = -(2*(actual x * dst ((d:ℝ)⁻¹ • (x-c)) q))) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    ForcingJet J δ U U phase D₀ →
    (∃ q : X → K, ForcingJet J δ U U q (T*‖v‖) ∧ ∀ x ∈ U, A x (q x).val = A x v) →
    ForcingJet J δ U U defect (registeredTerminalStrainPrice J D₀ T*E₀*‖v‖) := by
  intro δ osc test
  obtain ⟨q,jet,matchTest⟩ := test
  let y := fun x : X => (d:ℝ)⁻¹ • (x-c)
  have fits : (δ:ℝ) ≤ d := by
    change (d:ℝ)^2 ≤ d
    rw [pow_two]
    exact mul_le_of_le_one_right d.property.le small
  have moved : ForcingJet J δ U U (fun x => dst (y x)) E₀ := by
    simpa only [max_eq_left ((div_le_one d.property).mpr fits),one_pow,one_mul] using
      last.change_width (v:=δ) grade (subset_univ U) (subset_univ U)
  have eval : ForcingJet J δ U U (fun x => dst (y x) (q x)) ((2:ℝ)^J*E₀*(T*‖v‖)) :=
    ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (K →L[ℝ] ℂ))
      ContinuousLinearMap.norm_id_le moved jet
  have product : ForcingJet J δ U U (fun x => phase x * dst (y x) (q x))
      ((2:ℝ)^J*D₀*((2:ℝ)^J*E₀*(T*‖v‖))) :=
    ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) osc eval
  have paid := ForcingJet.neg op Subset.rfl (ForcingJet.add op Subset.rfl product product)
  refine ForcingJet.congr op Subset.rfl (paid.increase ?_) ?_
  · apply le_of_eq
    unfold registeredTerminalStrainPrice
    ring
  intro x hx
  have equal : actual x * dst (y x) (q x) = phase x * dst (y x) (q x) := by
    by_cases hit : x ∈ tsupport gate
    · rw [same hit]
    · have back : c+(d:ℝ) • y x = x := by
        unfold y
        rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
      have zero := kept (y x)
      rw [back,image_eq_zero_of_notMem_tsupport hit,zero_smul] at zero
      have vanish : dst (y x) (q x) = 0 :=
        congrArg (fun L : K →L[ℝ] ℂ => L (q x)) zero.symm
      rw [vanish,mul_zero,mul_zero]
  change defect x = -(phase x * dst (y x) (q x) + phase x * dst (y x) (q x))
  rw [read x hx (q x) (matchTest x hx),two_mul,← equal]

#print axioms registeredTerminalStrainPrice
#print axioms registered_terminal_strain_jet

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

private theorem terminal_clock_fit {stage : ℕ} (par : PhysicalFeedbackParameters n stage) :
    let cut := fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2)
    0 < cut ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cut → ∀ d w : Pos,
      (d:ℝ) ≤ Real.sqrt (h^blockExponent stage) →
      (w:ℝ) = 33*h^(blockExponent stage/2-blockExponent stage/640)/128 →
      (d:ℝ) ≤ 1 ∧ (d:ℝ)^2 ≤ w := by
  intro cut
  have paid := registered_terminal_radius par (H:=1) (C:=1) le_rfl zero_le_one
  refine ⟨paid.1,?_⟩
  intro h hp small entered d w band width
  have low : (d:ℝ) ≤ 1 := band.trans (Real.sqrt_le_one.mpr
    (Real.rpow_le_one hp.le small (blockExponent_pos stage).le))
  have cap := paid.2 h hp entered d w band width
  rw [one_mul,one_mul] at cap
  have price : 1 ≤ h^(-par.β) := by
    rw [Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr
      (Real.rpow_le_one hp.le small par.beta_pos.le)
  refine ⟨low,?_⟩
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left (low.trans price) d.property.le).trans
    ((div_le_one w.property).mp (cap.trans (by norm_num)))

/-- Use the purchased geometry for both physical bands. The common cut
and coefficient precede the path, its terminal value and the fixed stress
test. The value itself is charged once, with no projection remainder. -/
theorem registered_actual_terminal_strain
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ => registeredStressCoordinateMetric n)
    {ord : ℕ} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J+1 ≤ ord) (w : Pos) (fit : (w:ℝ) ≤ 2*t)
    (scale : (w:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    {A x : ℝ} {c z : X} (moment : RegisteredActualSlotMomentBound site par A x c z)
    (band : Real.sqrt (site.amplitude^x) ≤ Real.sqrt (site.amplitude^blockExponent stage))
    {owner : X} {space : ℝ} (center : c ∈ closedBall owner space)
    (buffer : closedBall owner space ⊆ P.window) (D₀ : ℝ) (nonneg : 0 ≤ D₀) :
    let h := site.amplitude
    let d : Pos := ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property 2⟩
    let mesh := Real.sqrt (h^blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let U := ball z (2*(A₀*((2*((n:ℝ)+1))*mesh)))
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let C := registeredActualProjectionPrice n (J+1) B I
    let T := registeredTerminalTestPrice n (StressCoordinateModel n) J C
    let cut := min (fixedSourceThreshold (C*H*(128/33)) (blockExponent stage/640-par.β) (1/2))
      (fixedSourceThreshold (1*1*(128/33)) (blockExponent stage/640-par.β) (1/2))
    let price := registeredTerminalStrainPrice J D₀ T
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    0 ≤ price ∧ 0 < cut ∧
    (U ⊆ closedBall owner space → h ≤ cut →
      ∀ (m : ℕ), J ≤ m → ∀ (dst : X → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ)
        (actual phase : X → ℂ) (gate : X → ℝ),
      (∀ y, gate (c+(d:ℝ) • y) • dst y = dst y) →
      EqOn actual phase (tsupport gate) →
      ForcingJet m d univ univ (fun y => dst ((d:ℝ)⁻¹ • (y-c))) E₀ →
      ForcingJet J δ U U phase D₀ →
      ∀ (v : StressCoordinateModel n) (defect : X → ℂ),
      (∀ y ∈ U, ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        defect y = -(2*(actual y * dst ((d:ℝ)⁻¹ • (y-c)) q))) →
      ForcingJet J δ U U defect (price*E₀*‖v‖)) := by
  intro h d δ mesh A₀ factor U H C T cut price proj
  obtain ⟨nn,positive,test⟩ := registered_actual_terminal_projection site par o P metricEq paid
    J order w fit scale moment band center buffer
  have clock := terminal_clock_fit par
  have nt : 0 ≤ T := nn
  have np : 0 ≤ price := by
    unfold price registeredTerminalStrainPrice
    positivity
  refine ⟨np,lt_min positive clock.1,?_⟩
  intro home entered m grade dst E₀ actual phase gate kept same last osc v defect read
  obtain ⟨left,right⟩ := le_min_iff.mp entered
  obtain ⟨small,narrow⟩ := clock.2 h site.positive site.small right d w band scale
  exact registered_terminal_strain_jet grade isOpen_ball c d small proj v dst actual phase defect
    gate kept same last read osc (test home left δ narrow v)

#print axioms registered_actual_terminal_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
