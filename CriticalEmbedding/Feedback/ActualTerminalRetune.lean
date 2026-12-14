import CriticalEmbedding.Feedback.ActualTerminalStrain

/-! The original owner geometry still pays for its moving kernel
test. Work at the smaller of the old width and the solving width,
then enlarge the completed strain once. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Metric MeasureTheory
open CriticalEmbedding.Phase1 Convergence Endpoint Installation SignedPencils.P04
open scoped Classical ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

private theorem terminal_retune_last {V : Type*} [SMul ℝ V]
    (c : X) (u d : Pos) (gate : X → ℝ) (last : X → V)
    (kept : ∀ y, gate (c+(u:ℝ) • y) • last y = last y) :
    let moved := fun y : X => last (((d:ℝ)/(u:ℝ)) • y)
    (∀ y, gate (c+(d:ℝ) • y) • moved y = moved y) ∧
    ∀ z, moved ((d:ℝ)⁻¹ • (z-c)) = last ((u:ℝ)⁻¹ • (z-c)) := by
  intro moved
  constructor
  · intro y
    have read := kept (((d:ℝ)/(u:ℝ)) • y)
    rw [smul_smul,mul_div_cancel₀ _ u.property.ne'] at read
    exact read
  · intro z
    have ratio : ((d:ℝ)/(u:ℝ))*(d:ℝ)⁻¹ = (u:ℝ)⁻¹ := by
      rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ d.property.ne',one_mul]
    unfold moved
    rw [smul_smul,ratio]

private theorem terminal_retune_restrict {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ℕ}
    {d u : Pos} {Ω : Set X} {f : X → V} {C : ℝ} (le : (d:ℝ) ≤ u)
    (jet : ForcingJet J u Ω Ω f C) : ForcingJet J d Ω Ω f C := by
  simpa only [max_eq_left ((div_le_one u.property).mpr le),one_pow,one_mul] using
    jet.change_width (v:=d) (le_refl J) (Subset.refl Ω) (Subset.refl Ω)

/-- The pulse need only satisfy the upper harmonic bound. The two
jets on the right are those of the actual solver. The inverse test
is the original one at the elected squared width. -/
theorem registered_terminal_retuned_jet {J m : ℕ} (grade : J ≤ m)
    {U : Set X} (op : IsOpen U) (c : X) (d u : Pos) (small : (d:ℝ) ≤ 1)
    {k : ℤ} (hi : k ≤ 4) (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2)
    {K : Submodule ℝ S} (A : X → S →L[ℝ] S) (v : S)
    (dst : X → K →L[ℝ] ℂ) (actual phase defect : X → ℂ) (gate : X → ℝ)
    {T D₀ E₀ : ℝ}
    (kept : ∀ y, gate (c+(u:ℝ) • y) • dst y = dst y)
    (same : EqOn actual phase (tsupport gate))
    (last : ForcingJet m u univ univ (fun z => dst ((u:ℝ)⁻¹ • (z-c))) E₀)
    (read : ∀ z ∈ U, ∀ q : K, A z q.val = A z v →
      defect z = -(2*(actual z * dst ((u:ℝ)⁻¹ • (z-c)) q))) :
    let δ : Pos := ⟨(d:ℝ)^2,sq_pos_of_pos d.property⟩
    let η : Pos := ⟨(u:ℝ)^2,sq_pos_of_pos u.property⟩
    ForcingJet J η U U phase D₀ →
    (∃ q : X → K, ForcingJet J δ U U q (T*‖v‖) ∧ ∀ z ∈ U, A z (q z).val = A z v) →
    ForcingJet J δ U U defect
      (((2:ℝ)^J*registeredTerminalStrainPrice J D₀ T)*E₀*‖v‖) := by
  intro δ η osc test
  let r : Pos := ⟨min (d:ℝ) (u:ℝ),lt_min d.property u.property⟩
  let b : Pos := ⟨(r:ℝ)^2,sq_pos_of_pos r.property⟩
  have rd : (r:ℝ) ≤ d := min_le_left _ _
  have ru : (r:ℝ) ≤ u := min_le_right _ _
  have bd : (b:ℝ) ≤ δ := pow_le_pow_left₀ r.property.le rd 2
  have bu : (b:ℝ) ≤ η := pow_le_pow_left₀ r.property.le ru 2
  have enlarge : (δ:ℝ) ≤ 2*(b:ℝ) := by
    change (d:ℝ)^2 ≤ 2*(min (d:ℝ) (u:ℝ))^2
    rcases le_total (d:ℝ) (u:ℝ) with le | le
    · rw [min_eq_left le]
      linarith only [sq_nonneg (d:ℝ)]
    · rw [min_eq_right le]
      have cap : (k:ℝ) ≤ 4 := by exact_mod_cast hi
      linarith only [pulse,mul_le_mul_of_nonneg_right cap (sq_nonneg (u:ℝ))]
  let moved := fun y : X => dst (((r:ℝ)/(u:ℝ)) • y)
  obtain ⟨fixed,point⟩ := terminal_retune_last c u r gate dst kept
  have identity : (fun z => moved ((r:ℝ)⁻¹ • (z-c))) = fun z => dst ((u:ℝ)⁻¹ • (z-c)) :=
    funext point
  have paid : ForcingJet m r univ univ (fun z => moved ((r:ℝ)⁻¹ • (z-c))) E₀ := by
    rw [identity]
    exact terminal_retune_restrict ru last
  obtain ⟨q,tested,eq⟩ := test
  have atBand : ForcingJet J b U U defect (registeredTerminalStrainPrice J D₀ T*E₀*‖v‖) := by
    refine registered_terminal_strain_jet grade op c r (rd.trans small) A v moved actual phase
      defect gate fixed same paid ?_ (terminal_retune_restrict bu osc)
      ⟨q,terminal_retune_restrict bd tested,eq⟩
    intro z hz p hit
    rw [show moved ((r:ℝ)⁻¹ • (z-c)) = dst ((u:ℝ)⁻¹ • (z-c)) from point z]
    exact read z hz p hit
  rw [mul_assoc ((2:ℝ)^J) _ E₀,mul_assoc ((2:ℝ)^J)]
  exact atBand.change_width_of_le_mul (B:=2) (by norm_num) enlarge

#print axioms registered_terminal_retuned_jet

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

/-- The moment, owner ball, inverse test and projection price are
the ones purchased at the elected width d. The physical identity
and both jets use the actual harmonic width u. -/
theorem registered_actual_terminal_retuned_strain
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
    let price := (2:ℝ)^J*registeredTerminalStrainPrice J D₀ T
    let proj := fun y => metricKernelProjection (N₁.metric y) (N₁.row y)
    0 ≤ price ∧ 0 < cut ∧
    (U ⊆ closedBall owner space → h ≤ cut →
      ∀ k : ℤ, k ≤ 4 → ∀ u : Pos, (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2 →
      let η : Pos := ⟨(u:ℝ)^2,sq_pos_of_pos u.property⟩
      ∀ (m : ℕ), J ≤ m → ∀ (dst : X → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ)
        (actual phase : X → ℂ) (gate : X → ℝ),
      (∀ y, gate (c+(u:ℝ) • y) • dst y = dst y) →
      EqOn actual phase (tsupport gate) →
      ForcingJet m u univ univ (fun y => dst ((u:ℝ)⁻¹ • (y-c))) E₀ →
      ForcingJet J η U U phase D₀ →
      ∀ (v : StressCoordinateModel n) (defect : X → ℂ),
      (∀ y ∈ U, ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        defect y = -(2*(actual y * dst ((u:ℝ)⁻¹ • (y-c)) q))) →
      ForcingJet J δ U U defect (price*E₀*‖v‖)) := by
  intro h d δ mesh A₀ factor U H C T cut price proj
  obtain ⟨nn,positive,test⟩ := registered_actual_terminal_projection site par o P metricEq paid
    J order w fit scale moment band center buffer
  have clock := registered_terminal_radius par (H:=1) (C:=1) le_rfl zero_le_one
  have nt : 0 ≤ T := nn
  have np : 0 ≤ price := by
    unfold price registeredTerminalStrainPrice
    positivity
  refine ⟨np,lt_min positive clock.1,?_⟩
  intro home entered k hi u pulse η m grade dst E₀ actual phase gate kept same last osc v defect read
  obtain ⟨left,right⟩ := le_min_iff.mp entered
  have small : (d:ℝ) ≤ 1 := band.trans (Real.sqrt_le_one.mpr
    (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le))
  have narrow : (δ:ℝ) ≤ w := by
    have cap := clock.2 h site.positive right d w band scale
    rw [one_mul,one_mul] at cap
    have large : 1 ≤ h^(-par.β) := by
      rw [Real.rpow_neg site.positive.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
        (Real.rpow_le_one site.positive.le site.small par.beta_pos.le)
    change (d:ℝ)^2 ≤ w
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left (small.trans large) d.property.le).trans
      ((div_le_one w.property).mp (cap.trans (by norm_num)))
  exact registered_terminal_retuned_jet grade isOpen_ball c d u small hi pulse proj v dst
    actual phase defect gate kept same last read osc (test home left δ narrow v)

#print axioms registered_actual_terminal_retuned_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
