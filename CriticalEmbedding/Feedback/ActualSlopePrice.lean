import CriticalEmbedding.Feedback.ActualNormalCharges

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredSlopeEstimates
set_option backward.isDefEq.respectTransparency false
variable {h : ℕ} {L : Type*} [Fintype L] {S : Type} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
open Filter GlobalEmbedding.Upgrade GlobalEmbedding.Paper.SymmetricSquareNorms Installation.PolarGap
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)

/-- The third derivative and above cost the original inverse slope.
The order-two Hessian is paired with the actual slow tangent lift. -/
def RegisteredHighSlopeRows (A : BufferedScalarAtlas L n M) (c : L → X) (s : Pos)
    (F : M → Y) (μ : ℝ) (J : ℕ) (Q : ℝ) : Prop :=
  ∀ o y, y ∈ A.observationSet c s o → ∀ j, 2 ≤ j → j ≤ J →
    ‖iteratedFDeriv ℝ (j+1) (nativeReferenceMap A c s F o) y‖ ≤ μ*Q

theorem registered_high_slope_of_terminal (A : BufferedScalarAtlas L n M)
    (c : L → X) (s : Pos) (F : M → Y) (μ : ℝ) (J : ℕ) (Q : ℝ)
    (paid : TerminalReferenceSlopeJets A c s F μ J Q) :
    RegisteredHighSlopeRows A c s F μ J Q :=
  fun o y hy j lo hi => paid o y hy j (by omega) hi

def registeredSlopePrice (A : BufferedScalarAtlas L n M) (m depth : ℕ)
    (weight Q room : ℝ) : ℝ :=
  max (max 1 weight)
    (Q + (exists_smoothed_displacement_first_array_gain A m (depth+1)).choose * room)

def RegisteredSlopeRows (site : Site) (depth : ℕ) (x price : ℝ) : Prop :=
  let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  ∀ k < depth, ∀ (o : L) (Z : Set X), Z ⊆ site.obs o →
    let F := fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M))
    registeredWindowCost k δ Z (fderiv ℝ F) ≤ (site.scale:ℝ)*price ∧
      registeredWindowCost k δ Z (fderiv ℝ (fderiv ℝ F)) ≤ site.σ*price

set_option maxHeartbeats 48000000 in
/-- Derivative k+3 of the true smoothed displacement costs b^(-k),
reimbursed by the squared period on either physical band. -/
theorem RegisteredFailedStage.registered_slope_rows
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap) (J : ℕ) (enough : depth+1 ≤ J) (Q : ℝ)
    (terminal : RegisteredHighSlopeRows atlas centers e Fout μ J Q)
    (buffer : 2*(failed.state.width*failed.state.amplitude^(chosen.block failed.stage).ε) ≤ atlas.radius)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β) :
    RegisteredSlopeRows roomSite depth x
      (registeredSlopePrice atlas (chosen.block failed.stage).grade depth weightL Q room) := by
  let site := roomSite
  let p := failed.state
  let block := chosen.block failed.stage
  let b := p.width*p.amplitude^block.ε
  let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  let C := (exists_smoothed_displacement_first_array_gain atlas block.grade (depth+1)).choose
  let R₀ := registeredSlopePrice atlas block.grade depth weightL Q room
  have cp : 0 ≤ C := (exists_smoothed_displacement_first_array_gain atlas block.grade (depth+1)).choose_spec.1
  have windows := failed.standard.feedback_windows exp P (C:=1)
    (Δ:=p.amplitude^P.detLoss) one_pos (by rw [one_mul] <;> exact le_rfl) band
  have fits : (d:ℝ) ≤ b := windows.2.2.1
  have one : b ≤ 1 := windows.2.2.2.1
  have bp : 0 < b := d.property.trans_le fits
  have thin : (δ:ℝ) ≤ b := by
    change (d:ℝ)^2 ≤ b
    rw [pow_two]
    exact (mul_le_of_le_one_right d.property.le (fits.trans one)).trans fits
  have buf : 2*b ≤ atlas.radius := buffer
  have low : ‖atlas.lowPosition centers e p.position p.smooth‖ ≤ room := failed.low.le
  let sw := atlas.smoothMap centers e block.grade b p.position
  have reg : ContMDiff IM 𝓘(ℝ,Y) ∞ sw := atlas.smoothMap_contMDiff centers e block.grade b p.smooth
  have comparison : site.reference = installedPosition Fout sw ((e:ℝ)*μ) := by
    refine (physicalMixedSite_sourceComparison (κ:=Key) atlas geometry centers e small block g
      Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width p phase₀ wave₀).1.trans ?_
    dsimp only [physicalSourceComparison,sw]
    rw [atlas.smoothMap_eq_physical centers e block.grade bp p.position]
  unfold RegisteredSlopeRows
  intro d₁ δ₁ k hk o Z seen F
  have baseRow := RegisteredFailedStage.registered_strain_comparison_price (aux:=aux) failed smooth
    hμ hμ₁ P geometry phase₀ wave₀ exp source k (by omega) band o Z seen
  have first : max 1 weightL ≤ R₀ := le_max_left _ _
  refine ⟨baseRow.1.trans (mul_le_mul_of_nonneg_left first e.property.le),?_⟩
  let ob := (atlas.nativeCharts centers e o).symm
  let u := sw ∘ (ob : X → M)
  let init := nativeReferenceMap atlas centers e Fout o
  let f := site.reference ∘ (ob : X → M)
  have same : f = (e:ℝ) • init + ((e:ℝ)*μ) • u := by
    funext z
    change site.reference (ob z) = (e:ℝ) • ((e:ℝ)⁻¹ • Fout (ob z)) + ((e:ℝ)*μ) • sw (ob z)
    rw [comparison,smul_smul,mul_inv_cancel₀ e.property.ne',one_smul] <;> rfl
  have mp := mul_pos e.property hμ
  have good : 0 ≤ site.σ*R₀ :=
    mul_nonneg mp.le (zero_le_one.trans ((le_max_left _ _).trans first))
  unfold registeredWindowCost
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  intro t ht
  rcases ht with rfl | ⟨l,hl,y,hy,rfl⟩
  · exact good
  simp only [F,norm_iteratedFDeriv_fderiv]
  change (δ:ℝ)^l * ‖iteratedFDeriv ℝ (l+2+1) f y‖ ≤ site.σ*R₀
  have bound := (exists_smoothed_displacement_first_array_gain atlas block.grade (depth+1)).choose_spec.2
    centers e small b bp one buf p.position p.smooth (l+2) (by omega) (by omega) o y (seen hy)
  rw [Nat.add_sub_cancel] at bound
  have move : (δ:ℝ)^l * ‖iteratedFDeriv ℝ (l+2+1) u y‖ ≤ C*room :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ.property.le thin l) (norm_nonneg _)).trans
      (bound.trans (mul_le_mul_of_nonneg_left low cp))
  have base : (δ:ℝ)^l*‖iteratedFDeriv ℝ (l+2+1) init y‖ ≤ μ*Q :=
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ δ.property.le (thin.trans one))).trans
      (terminal o y (seen hy) (l+2) (by omega) (by omega))
  have sf : ContDiffAt ℝ (l+2+1:ℕ) init y :=
    (nativeReferenceMap_smooth atlas centers e Fout smooth o y (seen hy)).of_le (by simp)
  have su : ContDiffAt ℝ (l+2+1:ℕ) u y := by
    have coord := contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (atlas.smoothChart o) (centers o) e)
      (nativeOuterCutoff_support_in_chart (atlas.supportCutoff o) (centers o) e (seen hy))
    exact (reg.contMDiffAt.comp y coord).contDiffAt.of_le (by simp)
  rw [same,iteratedFDeriv_add_apply (f:=(e:ℝ) • init) (g:=((e:ℝ)*μ) • u) (sf.const_smul (e:ℝ)) (su.const_smul ((e:ℝ)*μ)),
    iteratedFDeriv_const_smul_apply' sf,iteratedFDeriv_const_smul_apply' su]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg δ.property.le _)).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg e.property.le,Real.norm_of_nonneg mp.le,mul_add,
    mul_left_comm ((δ:ℝ)^l) (e:ℝ),mul_left_comm ((δ:ℝ)^l) ((e:ℝ)*μ)]
  calc
    _ ≤ (e:ℝ)*(μ*Q)+((e:ℝ)*μ)*(C*room) :=
      add_le_add (mul_le_mul_of_nonneg_left base e.property.le) (mul_le_mul_of_nonneg_left move mp.le)
    _ = ((e:ℝ)*μ)*(Q+C*room) := by ring
    _ ≤ ((e:ℝ)*μ)*R₀ := mul_le_mul_of_nonneg_left (le_max_right _ _) mp.le

#print axioms registered_high_slope_of_terminal
#print axioms RegisteredFailedStage.registered_slope_rows

/-- The two derivative orders have distinct prices until the physical
normalization and the tangent lift have both been applied. -/
def registeredSplitStrainTariff (k : ℕ) (ref ref₂ sig value P K σ : ℝ) : ℝ :=
  let fast := (2:ℝ)^(k+1)*(max 1 value)^(k+1)*(sig+sig)
  let slow := (2:ℝ)^k*(max 1 value)^k*(sig+sig)
  let tail := ((2:ℝ)^k)^2*fast*(ref₂*(value+value)+ref*(P+P+2*(value*P+value*P)))
  |σ⁻¹|*(tail+tail) + (K*slow+K*slow) + (K*slow+K*slow)

theorem registered_divided_strain_tariff (site : Site) (pos : 0 < site.slope)
    (k : ℕ) (ref sig value P K : ℝ) :
    registeredSplitStrainTariff k ((site.scale:ℝ)*ref) (site.σ*ref)
      sig value (|site.slope|*P) K site.σ =
      registeredStrainTariff k ref sig value P K 1 := by
  have ep := site.scale.property
  dsimp only [registeredSplitStrainTariff,registeredStrainTariff,MixedPhysicalSite.σ]
  rw [abs_of_pos (inv_pos.mpr (mul_pos ep pos)),abs_of_pos pos,inv_one,abs_one]
  field_simp <;> ring

#print axioms registered_divided_strain_tariff

set_option maxHeartbeats 98000000 in
theorem registered_split_gauge_support_price_le (N : ℕ) (O Z : Set X)
    (op : IsOpen O) (compact : IsCompact Z)
    (F : X → X →L[ℝ] Y) (sf : ContDiffOn ℝ ∞ F O)
    (A B C₀ C₁ : Y) (L₀ L₁ : X →L[ℝ] Y)
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (χ : X → ℝ) (regular : ContDiff ℝ ∞ χ)
    (d : Pos) (small : (d:ℝ) ≤ 1) (z : X) (b : Fin 2 → StrongDual ℝ X)
    (σ ρ ref ref₂ sig value P K : ℝ) (wide : (d:ℝ) ≤ ρ)
    (cover : Z ⊆ Metric.closedBall z ρ) (inside : Metric.closedBall z ρ ⊆ O)
    (freq : ‖m.frequency‖ ≤ value) (n₀ : ‖A‖ ≤ value) (n₁ : ‖B‖ ≤ value)
    (p₀ : ‖C₀‖ ≤ P) (p₁ : ‖C₁‖ ≤ P) (l₀ : ‖L₀‖ ≤ value*P) (l₁ : ‖L₁‖ ≤ value*P)
    (price : max ‖b 0‖ ‖b 1‖ ≤ K)
    (signal : ∀ j, ForcingJet (N+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
      (registeredGaugeSignal m χ j) sig)
    (u v : X) :
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let ball := Metric.closedBall z ρ
    registeredWindowCost N δ ball (fderiv ℝ F) ≤ ref →
    registeredWindowCost N δ ball (fderiv ℝ (fderiv ℝ F)) ≤ ref₂ →
    registeredGaugeSupportPrice N Z F (F z) (fderiv ℝ F z) A B C₀ C₁ L₀ L₁ m χ d z b σ u v ≤
      ρ^2 * registeredSplitStrainTariff N ref ref₂ sig value P K σ * (‖u‖*‖v‖) := by
  intro δ ball first second
  have dp : 0 < (d:ℝ) := d.property
  have rp := dp.le.trans wide
  have step : (δ:ℝ) ≤ ρ := by
    change (d:ℝ)^2 ≤ ρ
    rw [pow_two]
    exact (mul_le_of_le_one_right dp.le small).trans wide
  have rn := (registered_window_cost_nonneg N δ ball (fderiv ℝ F)).trans first
  have rn₂ := (registered_window_cost_nonneg N δ ball (fderiv ℝ (fderiv ℝ F))).trans second
  have sn := (signal false).budget.2.1
  have k₀ : ‖b 0‖ ≤ K := (le_max_left _ _).trans price
  have k₁ : ‖b 1‖ ≤ K := (le_max_right _ _).trans price
  have kn : 0 ≤ K := (norm_nonneg (b 0)).trans k₀
  let fast := (2:ℝ)^(N+1)*(max 1 value)^(N+1)*(sig+sig)
  let slow := (2:ℝ)^N*(max 1 value)^N*(sig+sig)
  let tail := ((2:ℝ)^N)^2*fast*(ref₂*(value+value)+ref*(P+P+2*(value*P+value*P)))
  let κ (j : Bool) := registeredWindowCost (N+1) ⟨1,one_pos⟩ (GaussianPrimary.offset z d '' Z)
    (registeredGaugeSignal m χ j)
  have so : ContDiff ℝ ∞ (GaussianPrimary.offset z d) := (contDiff_id.sub contDiff_const).const_smul _
  have cap (j : Bool) : κ j ≤ sig := (registered_window_jet (N+1) ⟨1,one_pos⟩
    (GaussianPrimary.offset z d '' Z) univ (registeredGaugeSignal m χ j)
    (compact.image so.continuous) isOpen_univ (subset_univ _) (signal j).smooth).2 sig (signal j)
  have κnn (j : Bool) : 0 ≤ κ j := registered_window_cost_nonneg (N+1) ⟨1,one_pos⟩
    (GaussianPrimary.offset z d '' Z) (registeredGaugeSignal m χ j)
  have knn := add_nonneg (κnn false) (κnn true)
  have fpos : (0:ℝ) ≤ max 1 ‖m.frequency‖ := zero_le_one.trans (le_max_left _ _)
  have vpos : (0:ℝ) ≤ max 1 value := zero_le_one.trans (le_max_left _ _)
  have p2 (k : ℕ) : (0:ℝ) ≤ 2^k := by positivity
  have scale (k : ℕ) :
      (2:ℝ)^k*(max 1 ‖m.frequency‖)^k*(κ false+κ true) ≤
        2^k*(max 1 value)^k*(sig+sig) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ fpos (max_le_max (le_refl (1:ℝ)) freq) k) (p2 k))
      (add_le_add (cap false) (cap true)) knn (mul_nonneg (p2 k) (pow_nonneg vpos k))
  have carrier (j : Bool) :
      registeredWindowCost (N+1) δ Z (registeredGroundCarrier m χ 1 d z j) ≤ (δ:ℝ)*fast :=
    (registered_gauge_carrier_cost m χ regular d small z Z compact (N+1) j).trans
      (mul_le_mul_of_nonneg_left (scale (N+1)) δ.property.le)
  have coord := registered_gauge_coordinate_cost N δ z ρ step Z compact cover
  obtain ⟨r₁,r₂⟩ := registered_gauge_reference_cost N δ z ρ step O Z op compact cover inside F sf
  have one := r₁.trans (mul_le_mul_of_nonneg_left first rp)
  have two := r₂.trans (mul_le_mul_of_nonneg_left second (sq_nonneg ρ))
  have tariff : registeredGaugeTailPrice N ref ref₂ fast A B C₀ C₁ L₀ L₁ ≤ tail := by
    have fnn : 0 ≤ fast :=
      mul_nonneg (mul_nonneg (p2 (N+1)) (pow_nonneg vpos (N+1))) (add_nonneg sn sn)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add n₀ n₁) rn₂)
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add p₀ p₁)
          (mul_le_mul_of_nonneg_left (add_le_add l₀ l₁) (by norm_num : (0:ℝ) ≤ 2))) rn))
      (mul_nonneg (sq_nonneg ((2:ℝ)^N)) fnn)
  let radiusCost := registeredWindowCost N δ Z (fun x => x-z)
  let rem₁ := registeredWindowCost N δ Z (fun x => F x-F z)
  let rem₂ := registeredWindowCost N δ Z (fun x => F x-F z-fderiv ℝ F z (x-z))
  let fee (j : Bool) := registeredWindowCost (N+1) δ Z (registeredGroundCarrier m χ 1 d z j)
  have hr : 0 ≤ radiusCost := registered_window_cost_nonneg N δ Z (fun x => x-z)
  have h₁ : 0 ≤ rem₁ := registered_window_cost_nonneg N δ Z (fun x => F x-F z)
  have h₂ : 0 ≤ rem₂ := registered_window_cost_nonneg N δ Z
    (fun x => F x-F z-fderiv ℝ F z (x-z))
  have hfee (j : Bool) : 0 ≤ fee j :=
    registered_window_cost_nonneg (N+1) δ Z (registeredGroundCarrier m χ 1 d z j)
  let cost := registeredGaugeTailCost N δ radiusCost rem₁ rem₂ (fee false) (fee true)
    A B C₀ C₁ L₀ L₁
  have pay (w t : X) : cost w t ≤ ρ^2*tail*‖w‖*‖t‖ := by
    have raw := registered_gauge_tail_cost_le N δ ρ radiusCost rem₁ rem₂ (fee false) (fee true)
      ref ref₂ fast A B C₀ C₁ L₀ L₁ w t step hr h₁ h₂ (hfee false) (hfee true)
      coord one two (carrier false) (carrier true)
    exact raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left tariff (sq_nonneg ρ)) (norm_nonneg w)) (norm_nonneg t))
  let W := fun w : X => (d:ℝ)^3*2^N*(max 1 ‖m.frequency‖)^N*‖w‖*(κ false+κ true)
  have cube : (d:ℝ)^3 ≤ ρ^2 := by
    change (d:ℝ)^(2+1) ≤ ρ^2
    rw [pow_succ (d:ℝ) 2]
    exact (mul_le_of_le_one_right (sq_nonneg (d:ℝ)) small).trans (pow_le_pow_left₀ dp.le wide 2)
  let rawSlow := (2:ℝ)^N*(max 1 ‖m.frequency‖)^N*(κ false+κ true)
  have rawNN : 0 ≤ rawSlow :=
    mul_nonneg (mul_nonneg (p2 N) (pow_nonneg fpos N)) knn
  have row (w : X) : W w = (d:ℝ)^3*rawSlow*‖w‖ := by
    dsimp only [W,rawSlow]
    ring
  have slowCap (w : X) : W w ≤ ρ^2*slow*‖w‖ := by
    rw [row w]
    exact mul_le_mul_of_nonneg_right (mul_le_mul cube (scale N) rawNN (sq_nonneg ρ))
      (norm_nonneg w)
  have channel (j : Fin 2) (hj : ‖b j‖ ≤ K) (w t : X) :
      |b j t| * W w ≤ (K*‖t‖)*(ρ^2*slow*‖w‖) := by
    have term : |b j t| ≤ K*‖t‖ := by
      rw [← Real.norm_eq_abs]
      exact ((b j).le_opNorm t).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg t))
    have wp : 0 ≤ W w := by
      rw [row w]
      exact mul_nonneg (mul_nonneg (pow_nonneg dp.le 3) rawNN) (norm_nonneg w)
    exact mul_le_mul term (slowCap w) wp (mul_nonneg kn (norm_nonneg t))
  have pair (w t : X) := add_le_add (channel 1 k₁ w t) (channel 0 k₀ w t)
  change |σ⁻¹|*(cost u v+cost v u) +
      (|b 1 v|*W u+|b 0 v|*W u) + (|b 1 u|*W v+|b 0 u|*W v) ≤
    ρ^2*(|σ⁻¹|*(tail+tail)+(K*slow+K*slow)+(K*slow+K*slow))*(‖u‖*‖v‖)
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (pay u v) (pay v u)) (abs_nonneg σ⁻¹)) (pair u v)) (pair v u)).trans ?_
  exact le_of_eq (by ring)

#print axioms registered_split_gauge_support_price_le

set_option maxHeartbeats 98000000 in
theorem ReachedGaussianPartition.registered_divided_strain_jet_of_reference
    (order k : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (hz : z ∈ (E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (T U : FixedGaussianMaterial site)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {weight α K : ℝ} (ha : 0 < α) (right : (R i.val).packet.RightPrice K)
    (floor : (site.scale:ℝ)⁻¹ • fderiv ℝ (site.reference ∘
      ((site.chart (owner i.val)).symm : X → M)) z ∈ Installation.FirstJetClass.firstJets weight α)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (admitted : E₀.admitsBand R order par x site.amplitude i a)
    (w : Pos) (within : Real.sqrt (site.amplitude^x) ≤ (w:ℝ)) (bumps : E₀.PhysicalBumps R w) (M₀ : ℝ) (slopePos : 0 < site.slope) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := site.amplitude^par.β
    let ρ := 2*(d:ℝ)/τ
    let fee := registeredStrainTariff k M₀
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K 1
    let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
    let J := fderiv ℝ (site.reference ∘ ((site.chart (owner i.val)).symm : X → M))
    (registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ J) ≤ (site.scale:ℝ)*M₀ ∧
      registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ (fderiv ℝ J)) ≤ site.σ*M₀) →
    T.cutoff = (fun y => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
      (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y)) →
    T.source = owner i.val →
    E₀.RegisteredActualStrain R order i a z d θ T U →
    ∀ u v : X, ForcingJet k ⟨(d:ℝ)^2,pow_pos d.property _⟩ U.chart.target U.body
      (U.spatialSite.sourceProjection site.reference site.σ u v) (ρ^2*fee*(‖u‖*‖v‖)) := by
  intro d τ ρ fee δ J refPaid masked home strain u v
  have tp : 0 < τ := Real.rpow_pos_of_pos site.positive _
  have tone : τ ≤ 1 := Real.rpow_le_one site.positive.le site.small par.beta_pos.le
  have small : (d:ℝ) ≤ 1 := admitted.1
  have wide : (d:ℝ) ≤ ρ := (le_div_iff₀ tp).mpr
    ((mul_le_of_le_one_right d.property.le tone).trans
      (le_mul_of_one_le_left d.property.le (by norm_num)))
  have cover := E₀.registered_masked_body_ball R order i a z d θ T U τ tp masked strain
  obtain ⟨inside,_⟩ := E₀.registered_admitted_ball R order i a z hz par cut admitted
  have charts : T.chart = site.chart (owner i.val) := congrArg site.chart home
  have source : U.source = T.source := by
    obtain ⟨src,_⟩ := strain
    exact src
  have same : U.chart = T.chart := congrArg site.chart source
  have into : Metric.closedBall z ρ ⊆ U.chart.target := by
    rw [same,charts]
    exact inside
  let F := fderiv ℝ (site.reference ∘ (T.chart.symm : X → M))
  have paidRef : registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ F) ≤ (site.scale:ℝ)*M₀ ∧
      registeredWindowCost k δ (Metric.closedBall z ρ) (fderiv ℝ (fderiv ℝ F)) ≤ site.σ*M₀ := by
    unfold F
    rw [charts]
    exact refPaid
  let Z := GaussianPrimary.offset z d '' U.body
  let m := ((E₀.gaussian R order i).menu a).mark θ ((d:ℝ),z)
  have sig (b : Bool) : ForcingJet (k+1) ⟨1,one_pos⟩ univ Z (registeredGaugeSignal m T.cutoff b)
      (registeredNodeSignalPrice site rate value positive (k+1)) := by
    rw [masked]
    exact E₀.registered_gauge_signal R order (k+1) i a cut rate value positive early d w small within
      bumps site.smallScale τ ⟨tp.le,tone⟩ z hz θ Z b
  let A := R i.val
  let field := A.packet.original a
  let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
  let N := fun k => field.angular.realGround k pt
  let ξ := m.frequency
  let b := field.angular.right pt
  let lift := registeredSlowColumn (site:=site) (owner i.val) z
  let C := fun k => lift (b k)
  let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
  let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
  have size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value :=
    ((R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
      (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨z,hz⟩ (d:ℝ)).2
  simp only [Prod.norm_def,max_le_iff] at size
  have paid : ∀ β, ‖lift β‖ ≤ |site.slope| * (‖β‖/α) :=
    fun β => (registered_slow_column (site:=site) (owner i.val) z β ha floor).1
  have uniform : |site.slope|*(max ‖b 0‖ ‖b 1‖/α) ≤ |site.slope|*(K/α) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (right z (A.subset hz) a (A.packet.key a θ)).2 ha.le)
      (abs_nonneg _)
  obtain ⟨v₀,h₀⟩ := registered_node_lift ha size.1 (le_max_left ‖b 0‖ ‖b 1‖) lift paid
  obtain ⟨v₁,h₁⟩ := registered_node_lift ha size.1 (le_max_right ‖b 0‖ ‖b 1‖) lift paid
  have hn := mul_le_mul_of_nonneg_left uniform ((norm_nonneg _).trans size.1)
  have gate : A.ground.gate z = 1 := (A.ground.plateau z (subset_closure hz)).eq_of_nhds
  have rc : m.realCoeff 0 = N 0 := by
    change A.ground.gate z • N 0 = N 0
    rw [gate,one_smul]
  have ic : m.imagCoeff 0 = N 1 := by
    change A.ground.gate z • N 1 = N 1
    rw [gate,one_smul]
  have ca : ‖N 0‖ ≤ value := by
    rw [← rc]
    exact size.2.2.2.1
  have cb : ‖N 1‖ ≤ value := by
    rw [← ic]
    exact size.2.2.2.2
  have price : max ‖b 0‖ ‖b 1‖ ≤ K := (right z (A.subset hz) a (A.packet.key a θ)).2
  apply (E₀.registered_actual_support_cost R order k i a z d θ T U small strain u v).increase
  have eq : fee = registeredSplitStrainTariff k ((site.scale:ℝ)*M₀) (site.σ*M₀)
      (registeredNodeSignalPrice site rate value positive (k+1)) value (|site.slope|*(K/α)) K site.σ :=
    (registered_divided_strain_tariff site slopePos k M₀ _ value (K/α) K).symm
  rw [eq]
  exact registered_split_gauge_support_price_le k U.chart.target U.body U.chart.open_target
    (primaryCutoffBody_compact U.cutoff U.compact U.center U.width)
    F (registered_reference_fderiv_on_target T U source) (N 0) (N 1) (C 0) (C 1) L₀ L₁
    m T.cutoff T.regular d small z b site.σ ρ ((site.scale:ℝ)*M₀) (site.σ*M₀)
    (registeredNodeSignalPrice site rate value positive (k+1)) value (|site.slope|*(K/α)) K wide cover into
    size.1 ca cb (v₀.trans uniform) (v₁.trans uniform) (h₀.trans hn) (h₁.trans hn) price sig
    u v paidRef.1 paidRef.2

#print axioms ReachedGaussianPartition.registered_divided_strain_jet_of_reference

set_option maxHeartbeats 98000000 in
theorem RegisteredFailedStage.registered_masked_strain_rows_divided
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β)
    (Hpay : ℝ) (support : RegisteredSlopeRows roomSite depth x Hpay) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
    ∀ (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step))),
      let Q := atoms i l
      let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
      let a := loc.1
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let strength := ((rooms i.val).packet.density a:ℝ)*max 0 (part.actualStrength rooms order p scalar i a d z)
      let frozen := part.chargedGridPrimary rooms order p scalar P band i d step l
      ∃ T U : Fin Q.count → FixedGaussianMaterial site,
        (∀ j, (T j).cutoff = fun y =>
          materialChartPart (site.chart (own i.val)) (part.amplitude rooms i) (z+(d:ℝ) • y) *
            (rooms i.val).ground.cut (site.amplitude^P.β • y)) ∧
        (∀ j k, Q.point j = Q.point k → U j = U k) ∧
        (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
          (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
          (T j).source = own i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (part.amplitude rooms i) ∧
          (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
          (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
          (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
          (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
          (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
          ∀ (k:ℕ) (u v:X),
            let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
            ForcingJet k d univ univ (raw (T j) - raw (U j))
              ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
        (∀ j, part.RegisteredActualStrain rooms order i a z d (Q.point j) (T j) (U j)) ∧
        ∀ (j : Fin Q.count) (k : ℕ), k < depth → ∀ u v : X,
          let δ : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
          let ρ := 2*(d:ℝ)/site.amplitude^P.β
          let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
          let fee := registeredStrainTariff k Hpay
            (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K 1
          let cost := ρ^2*fee*(‖u‖*‖v‖)
          ForcingJet k δ (U j).chart.target (U j).body
            ((U j).spatialSite.sourceProjection site.reference site.σ u v) cost ∧
          ForcingJet k δ (U j).chart.target (U j).body
            (fun y => chartTensorField (U j).chart (linearStrain (I:=IM) site.σ site.reference
              ((Q.positions (prim i l)).realPosition j)) y u v) (|amp|*cost) := by
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid i l Q loc a z d jac strength frozen
  obtain ⟨T,U,masked,agree,info,strain⟩ := grid i l
  refine ⟨T,U,masked,agree,info,strain,?_⟩
  intro j k enough u v δ ρ amp fee cost
  have hzBall : z ∈ Metric.closedBall (rooms i.val).center (part.width i.val) :=
    (mem_physicalLatticeSites (Metric.closedBall (rooms i.val).center (part.width i.val))
      (isCompact_closedBall _ _) step _).mp loc.2.property
  have hz : z ∈ (part.equation rooms i).domain :=
    (part.buffer i.val).2.trans inter_subset_left hzBall
  have observed := part.registered_admitted_ball_observed rooms order i a z hzBall P (cut i)
    (admitted i a) (congrFun width i.val) (seen i.val)
  have floor := RegisteredFailedStage.radial_slow_floor_with_prices (aux:=aux) failed smooth
    hμ hμ₁ P geometry phase₀ wave₀ source (own i.val) z (seen i.val hz)
  have refs := support k enough (own i.val) (Metric.closedBall z ρ) observed
  obtain ⟨_,_,home,_,_,_,_,re,_,_⟩ := info j
  have jet := part.registered_divided_strain_jet_of_reference rooms order k i a z hz
    (Q.point j) (T j) (U j) (cut i) rate value positive (early i) ha (right i) floor P band
    (admitted i a) w within bumps Hpay hμ refs (masked j) home (strain j) u v
  exact ⟨jet,registered_strain_on_position (U j) k δ u v amp cost
    ((Q.positions (prim i l)).realPosition j) re jet⟩

#print axioms RegisteredFailedStage.registered_masked_strain_rows_divided

section RegisteredSlopeProfileRead
open Metric

set_option maxHeartbeats 98000000 in
theorem RegisteredFailedStage.registered_masked_strain_read_divided
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β)
    (Hpay : ℝ) (support : RegisteredSlopeRows roomSite depth x Hpay) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
      let τ := site.amplitude^P.β
      ∀ (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        let Q := atoms i l
        let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
        let a := loc.1
        let z := physicalLatticeSite (step:ℝ) loc.2.val
        let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let jac := ((step:ℝ)/(d:ℝ))^n
        let strength := ((rooms i.val).packet.density a:ℝ)*max 0 (part.actualStrength rooms order p scalar i a d z)
        let frozen := part.chargedGridPrimary rooms order p scalar P band i d step l
        ∃ T U : Fin Q.count → FixedGaussianMaterial site,
          (∀ j, (T j).cutoff = fun y =>
            materialChartPart (site.chart (own i.val)) (part.amplitude rooms i) (z+(d:ℝ) • y) *
              (rooms i.val).ground.cut (site.amplitude^P.β • y)) ∧
          (∀ j k, Q.point j = Q.point k → U j = U k) ∧
          (∀ j, let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
            (U j).source = (T j).source ∧ (U j).body = (T j).body ∧
            (T j).source = own i.val ∧ (T j).chart.symm '' (T j).body ⊆ tsupport (part.amplitude rooms i) ∧
            (∀ y ∈ (T j).body, ∀ k, |(y-z) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) ∧
            (Q.positions frozen).realPosition j = amp • (T j).onManifold (T j).nativeReal ∧
            (Q.positions frozen).imagPosition j = amp • (T j).onManifold (T j).nativeImag ∧
            (Q.positions (prim i l)).realPosition j = amp • (U j).onManifold (U j).nativeReal ∧
            (Q.positions (prim i l)).imagPosition j = amp • (U j).onManifold (U j).nativeImag ∧
            ∀ (k:ℕ) (u v:X),
              let raw := fun (B : FixedGaussianMaterial site) (y : X) => registeredNativeGram (site:=site) B y u v
              ForcingJet k d univ univ (raw (T j) - raw (U j))
                ((d:ℝ)^2*F k*(‖u‖*‖v‖))) ∧
          (∀ j, part.RegisteredActualStrain rooms order i a z d (Q.point j) (T j) (U j)) ∧
          ∀ j,
            let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
            let V := U j
            let Z := part.chargedGridBody rooms order P (x:=x) site.positive i a z
            let m := ((part.gaussian rooms order i).menu a).mark (Q.point j) ((d:ℝ),z)
            V.source = own i.val ∧ V.body ⊆ Z ∧
            (∀ k : ℕ,
              let η := registeredReturnTariff k
                (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α)
              ∃ f g : X → Y,
                V.nativeReal = GaussianPrimary.realPosition m.frequency f g z d ∧
                V.nativeImag = GaussianPrimary.imagPosition m.frequency f g z d ∧
                ForcingJet (k+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
                  (fun y => GaussianPrimary.envelope y • f y) η ∧
                ForcingJet (k+1) ⟨1,one_pos⟩ univ (GaussianPrimary.offset z d '' Z)
                  (fun y => GaussianPrimary.envelope y • g y) η) ∧
            ∀ gain : ℝ,
              let B := Q.positions ((prim i l).reweight (fun _ => gain))
              let magnitude := Real.sqrt gain*amp
              B.realPosition j = magnitude • V.onManifold V.nativeReal ∧
              B.imagPosition j = magnitude • V.onManifold V.nativeImag ∧
              (∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
                ∀ y ∈ ob.target, ob.symm y ∈ V.chart.source →
                let t := (V.chart : M → X) ∘ ob.symm
                ∀ u v : X, B.chartMean ob j y u v =
                  (max 0 gain * (jac * (Q.weight j * strength))) *
                    registeredNativeGram V (t y) (fderiv ℝ t y u) (fderiv ℝ t y v)) ∧
              ∀ k < depth, ∀ (o : L) (y : X), y ∈ site.obs o → ∀ u v : X,
                let ρ := 2*(d:ℝ)/τ
                let fee := registeredStrainTariff k Hpay
                  (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K 1
                let T₀ := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
                let charge := if (site.chart o).symm y ∈ V.chart.symm '' V.body
                  then T₀*(ρ^2*fee) else 0
                ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                  (fun t => chartTensorField (site.chart o)
                    (linearStrain (I:=IM) site.σ site.reference (B.realPosition j)) t u v)
                  (|magnitude|*(charge*(‖u‖*‖v‖))) := by
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid τ
  have floor (i : ↥part.labels) (z : X) (hz : z ∈ (part.equation rooms i).domain) :=
    RegisteredFailedStage.radial_slow_floor_with_prices (aux:=aux) failed smooth hμ hμ₁
      P geometry phase₀ wave₀ source (own i.val) z (seen i.val hz)
  intro i l Q loc a z d jac strength frozen
  obtain ⟨T,U,masked,agree,info,strain,paid⟩ :=
    RegisteredFailedStage.registered_masked_strain_rows_divided (h:=h) (tensor:=tensor)
      (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r) (aux:=aux)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source depth band Hpay support (own:=own) rooms part
      seen width order p scalar step atoms w within bumps cut rate value positive early K ha
      right admitted prim F grid i l
  refine ⟨T,U,masked,agree,info,strain,?_⟩
  intro j amp V Z m
  have hz : z ∈ (part.equation rooms i).domain :=
    (part.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (Metric.closedBall (rooms i.val).center (part.width i.val))
        (isCompact_closedBall _ _) step _).mp loc.2.property)
  obtain ⟨_,_,home,held,_,_,_,re,im,_⟩ := info j
  have profiles (k : ℕ) :=
    part.registered_actual_profiles rooms order k i a z hz (Q.point j) (T j) V (cut i) rate value
      positive (early i) ha (right i) (floor i z hz) P band w within bumps (masked j) home held (strain j)
  refine ⟨(profiles 0).1,(profiles 0).2.1,fun k => (profiles k).2.2,?_⟩
  intro gain B magnitude
  obtain ⟨er,ei,mean⟩ := Q.registered_reweighted_position (prim i l) j V step d
    ((rooms i.val).packet.density a) (part.actualStrength rooms order p scalar i a d z) gain re im
  refine ⟨er,ei,mean,?_⟩
  intro k hk o y hy u v ρ fee T₀ charge
  have narrow : site.δ ≤ (d:ℝ)^2 := (registered_strain_band_scale site P rfl band).1
  exact registered_reweighted_strain_observer V (B.realPosition j) magnitude er k
    ⟨(d:ℝ)^2,pow_pos d.property _⟩ narrow (ρ^2*fee)
    (fun a b => (paid j k hk a b).1) o y hy u v

#print axioms RegisteredFailedStage.registered_masked_strain_read_divided

set_option maxHeartbeats 98000000 in
theorem RegisteredFailedStage.registered_indexed_strain_divided
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β)
    (Hpay : ℝ) (support : RegisteredSlopeRows roomSite depth x Hpay) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
      let τ := site.amplitude^P.β
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let layout := Σ q : part.registeredSheetIndex rooms step, Fin 1 × Fin (atoms q.1 q.2).count
      let enum := (Fintype.equivFin layout).symm
      ∃ src : Fin (Fintype.card layout) → FixedGaussianMaterial site,
      ∀ gain : part.registeredSheetIndex rooms step → ℝ,
        let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
        let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
          ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
        ∀ a : Fin W.weight.count,
          let node := enum a
          let i := node.1.1
          let l := node.1.2
          let Q := atoms i l
          let j := node.2.2
          let loc := (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm l
          let z := physicalLatticeSite (step:ℝ) loc.2.val
          let intensity := Q.weight j * (((rooms i.val).packet.density loc.1:ℝ) *
            max 0 (part.actualStrength rooms order p scalar i loc.1 d z))
          let magnitude := Real.sqrt (gain node.1)*(Real.sqrt jac*Real.sqrt intensity)
          let V := src a
          V.source = own i.val ∧ V.center = z ∧ V.width = d ∧
          V.body ⊆ part.chargedGridBody rooms order P (x:=x) site.positive i loc.1 z ∧
          W.weight.realField a = magnitude • V.onManifold V.nativeReal ∧
          W.weight.imagField a = magnitude • V.onManifold V.nativeImag ∧
          (∀ (tab : WeightCarrierTable W.weight) (ob : OpenPartialHomeomorph M X),
            ob ∈ maximalAtlas IM ∞ M → ∀ y ∈ ob.target, ob.symm y ∈ V.chart.source →
            let t := (V.chart : M → X) ∘ ob.symm
            ∀ u v : X, fourierHermitianPair
              (weightFourierVelocity W.weight tab.phase ob (some a) y u)
              (weightFourierVelocity W.weight tab.phase ob (some a) y v) =
              (max 0 (gain node.1)*(jac*intensity)) *
                registeredNativeGram V (t y) (fderiv ℝ t y u) (fderiv ℝ t y v)) ∧
          (∀ N : ℕ,
            let signal := registeredNodeSignalPrice site rate value positive (N+1)
            let profile := registeredReturnTariff N signal value (K/α)
            let price := packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile
            ∀ o y, y ∈ site.obs o →
            NativePacketBound (site.chart o) y N site.δ (W.weight.realField a)
              (magnitude * (if (site.chart o).symm y ∈ V.chart.symm '' V.body then price else 0))) ∧
          ∀ k < depth, ∀ (o : L) (y : X), y ∈ site.obs o → ∀ u v : X,
            let ρ := 2*(d:ℝ)/τ
            let fee := registeredStrainTariff k Hpay
              (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K 1
            let T₀ := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
            let charge := if (site.chart o).symm y ∈ V.chart.symm '' V.body then T₀*(ρ^2*fee) else 0
            ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
              (fun t => chartTensorField (site.chart o)
                (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
              (|magnitude|*(charge*(‖u‖*‖v‖))) := by
  classical
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid τ
  have slots :=
    RegisteredFailedStage.registered_masked_strain_read_divided (h:=h) (tensor:=tensor)
      (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r) (aux:=aux)
      failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source depth grade band Hpay support (own:=own) rooms part
      seen width order p scalar step atoms w within bumps cut rate value positive early K ha right admitted prim F grid
  intro d jac layout enum
  let src := fun a : Fin (Fintype.card layout) =>
    (slots (enum a).1.1 (enum a).1.2).choose_spec.choose (enum a).2.2
  refine ⟨src,?_⟩
  intro gain fresh W a node i l Q j loc z intensity magnitude V
  obtain ⟨_,_,_,strain,paid⟩ := (slots i l).choose_spec.choose_spec
  obtain ⟨_,center,wd,_⟩ := strain j
  obtain ⟨home,inside,profiles,all⟩ := paid j
  obtain ⟨re,im,mean,jet⟩ := all (gain node.1)
  obtain ⟨realField,imagField,_,_,_,_,pair⟩ :=
    part.registered_return_layout rooms order step d atoms prim gain a
  refine ⟨home,center,wd,inside,realField.trans re,imagField.trans im,?_,?_,?_⟩
  · intro tab ob maximal y hy live t u v
    exact (pair tab ob y u v).trans (mean ob maximal y hy live u v)
  · intro N signal profile price o y hy
    let m := ((part.gaussian rooms order i).menu loc.1).mark (Q.point j) ((d:ℝ),z)
    have hz : z ∈ (part.equation rooms i).domain :=
      (part.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (Metric.closedBall (rooms i.val).center (part.width i.val))
          (isCompact_closedBall _ _) step _).mp loc.2.property)
    have size : ‖(m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))‖ ≤ value :=
      ((rooms i.val).gaussian_mark_bounds (materialChartPart (site.chart (own i.val)) (part.part i))
        (part.charts i).1 (part.charts i).2.1 (part.charts i).2.2.1 order rate value
        (early i) loc.1 (Q.point j) ⟨z,hz⟩ (d:ℝ)).2
    simp only [Prod.norm_def,max_le_iff] at size
    have nn : 0 ≤ magnitude := by dsimp only [magnitude]; positivity
    exact registered_native_profile_position V N d z m.frequency value profile _ inside
      (admitted i loc.1).1 (registered_strain_band_scale site P rfl band).1 size.1
      (profiles N) _ magnitude (realField.trans re) nn o y hy
  · intro k hk o y hy u v ρ fee T₀ charge
    rw [realField]
    exact jet k hk o y hy u v

#print axioms RegisteredFailedStage.registered_indexed_strain_divided

end RegisteredSlopeProfileRead

set_option maxHeartbeats 98000000 in
theorem RegisteredFailedStage.registered_grid_strain_divided
    {weightL α : ℝ} {orderCap : ℕ} {aux : ℕ → TransferBlock}
    (exp : (chosen.block failed.stage).ε = blockExponent failed.stage/2048)
    (source : PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) g Fout μ weightL α room
      failed.stage orderCap failed.state)
    (depth : ℕ) (grade : depth+1 ≤ orderCap)
    {x : ℝ} (band : x = blockExponent failed.stage ∨ x = blockExponent failed.stage+2*P.β)
    (Hpay : ℝ) (support : RegisteredSlopeRows roomSite depth x Hpay) :
    let site := physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
      g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    ∀ {own : M → L} (rooms : ∀ y : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (own y))
        site (own y) tensor metric (laws (own y)) (body (own y)) r y)
      (part : ReachedGaussianPartition rooms),
      (∀ y, (rooms y).active ⊆ site.obs (own y)) →
      part.width = (fun y => (rooms y).radius/2) →
      ∀ (order p : ℕ) (scalar : ℝ) (step : Pos)
        (atoms : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          OriginalAngularAtoms (part.gaussian rooms order i).law₀)
        (w : Pos), Real.sqrt (site.amplitude^x) ≤ (w:ℝ) → part.PhysicalBumps rooms w →
      (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
      ∀ (rate value : ℝ) (positive : 0 < rate),
      (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds r rate value) →
      ∀ K : ℝ, 0 < α → (∀ i : ↥part.labels, (rooms i.val).packet.RightPrice K) →
      (∀ i a, part.admitsBand rooms order P x site.amplitude i a) →
      ∀ (prim : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
        (F : ℕ → ℝ), part.RegisteredMaskedGrid rooms order p scalar step atoms P band prim F →
      (step:ℝ) = Real.sqrt (site.amplitude^x)*site.amplitude^P.β →
      ∀ (sheets angles : ℕ), (∀ i : ↥part.labels, (rooms i.val).packet.count ≤ sheets) →
        (∀ i l, (atoms i l).count ≤ angles) →
      ∀ (J : ℕ) (fees : ℕ → ℝ × ℝ) (mass sheet : ℝ≥0),
        (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ mass) →
        (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ sheet) →
        (∀ (i : ↥part.labels) a j, j ≤ p → WeightedJetBound (J-j) w (part.equation rooms i).domain
          (fun t => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead rooms part order j scalar i a t)
          (fees j).2) →
      ∀ (gain : part.registeredSheetIndex rooms step → ℝ) (η : ℝ),
        η < 1/2 → (∀ i, |gain i-1| ≤ η/(1-η)) →
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let fresh := fun i l => (prim i l).reweight (fun _ => gain ⟨i,l⟩)
      let W : Weight := ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d:ℝ)^2),sampledPrimaryLabel⟩
      let tags := physicalMaterialOverlap (n:=n) M L*sheets*angles
      let radius := registeredStrainRadius mass sheet p fees
      let power := x-2*P.β-spatialPrimaryLoss n P.β P.β
      let total := spatialPrimaryTotalPrice n tags 1 2 radius
      let native := fun (N : ℕ) =>
        let profile := registeredReturnTariff N (registeredNodeSignalPrice site rate value positive (N+1))
          value (K/α)
        packetTransitionPrice (site.transition N) N * spatialPrimaryNativePrice N value profile
      let coeff := fun (k : ℕ) =>
        let fee := registeredStrainTariff k Hpay
          (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K 1
        let T := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
        total*(4*Real.sqrt 2*(T*|fee|))
      (∀ m o y, y ∈ site.obs o →
        (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤
          total*(Real.sqrt 2*|native (m+2)|)*site.amplitude^(-spatialPrimaryLoss n P.β P.β)) ∧
      (∀ k < depth,
        let cap := coeff k*site.amplitude^power
        ∀ o y, y ∈ site.obs o →
          (∃ cost : Fin W.weight.count → ℝ, (∑ a, cost a) ≤ cap ∧
            ∀ (a : Fin W.weight.count) (u v : X),
              ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                (fun t => chartTensorField (site.chart o)
                  (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
                (cost a*(‖u‖*‖v‖))) ∧
          ∀ u v : X, ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
            (fun t => chartTensorField (site.chart o)
              (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
            (cap*(‖u‖*‖v‖))) ∧
      ∀ m < depth, ∀ (phase : Key → M → ℝ) (wave : Key → ℝ),
        let movement := total*(Real.sqrt 2*|native (m+2)|)*site.amplitude^(1/40-spatialPrimaryLoss n P.β P.β)
        let comparison := ((Finset.range (m+1)).sup' Finset.nonempty_range_add_one coeff)*
          site.amplitude^(power-13/8)
        ∃ primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m movement comparison,
          primary.selected = W ∧ ∀ o, primary.data.carrier o =
            (registeredPrimaryCarrierTable (site.withMaterialPhases phase wave) primary.selected o).phase := by
  classical
  intro site own rooms part seen width order p scalar step atoms w within bumps cut rate value
    positive early K ha right admitted prim F grid spacing sheets angles hsheets hangles
    J fees mass sheet hm hs prices gain η low close d fresh W tags radius power total native coeff
  let layout := Σ q : part.registeredSheetIndex rooms step, Fin 1 × Fin (atoms q.1 q.2).count
  let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let patch := fun a => (enum a).1.1
  let pick := fun a => (Fintype.equivFin (part.chargedGridIndex rooms (patch a) step)).symm (enum a).1.2
  let center := fun a => physicalLatticeSite (step:ℝ) (pick a).2.val
  let intensityAt := fun a => (atoms (patch a) (enum a).1.2).weight (enum a).2.2 *
    (((rooms (patch a).val).packet.density (pick a).1:ℝ) *
      max 0 (part.actualStrength rooms order p scalar (patch a) (pick a).1 d (center a)))
  let g₀ := fun a => gain (enum a).1
  obtain ⟨src,read⟩ := RegisteredFailedStage.registered_indexed_strain_divided (h:=h) (tensor:=tensor)
    (metric:=metric) (H:=H) (laws:=laws) (body:=body) (r:=r) (aux:=aux)
    failed smooth hμ hμ₁ P geometry phase₀ wave₀ exp source depth grade band Hpay support (own:=own)
    rooms part seen width order p scalar step atoms w within bumps cut rate value positive early
    K ha right admitted prim F grid
  have count := part.registered_strain_active_count rooms order P (x:=x)
    step spacing w bumps sheets angles hsheets atoms hangles src (fun a => (read gain a).1)
    (fun a => (read gain a).2.2.2.1)
  have intensity (a : Fin W.weight.count) : intensityAt a ≤ (radius:ℝ)^2 := by
    have hz : center a ∈ (part.equation rooms (patch a)).domain := by
      apply (part.buffer (patch a).val).2.trans inter_subset_left
      exact (mem_physicalLatticeSites (Metric.closedBall (rooms (patch a).val).center
        (part.width (patch a).val)) (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact part.registered_strain_intensity rooms (patch a) order p J scalar (pick a).1 d w within
      (center a) hz fees (prices _ _) mass sheet (hm _) (hs _ _) (atoms (patch a) (enum a).1.2) (enum a).2.2
  have bounded (a : Fin W.weight.count) : g₀ a ≤ 2 := by
    have lim : η/(1-η) ≤ 1 := (div_le_one (by linarith : 0 < 1-η)).mpr (by linarith)
    have le : g₀ a - 1 ≤ 1 := ((le_abs_self _).trans (close (enum a).1)).trans lim
    linarith only [le]
  let jac := ((step:ℝ)/(d:ℝ))^n
  let magnitude := fun a => Real.sqrt (g₀ a)*(Real.sqrt jac*Real.sqrt (intensityAt a))
  have move (m : ℕ) (o : L) (y : X) (hy : y ∈ site.obs o) :
      (∑ a, registeredPrimaryPositionPrice site W m o y a) ≤
        total*(Real.sqrt 2*|native (m+2)|)*site.amplitude^(-spatialPrimaryLoss n P.β P.β) := by
    have sum := registered_grid_live_price site P (x:=x) step spacing src o y tags radius
      intensityAt g₀ intensity bounded (count o y) (native (m+2))
    refine le_trans ?_ sum
    apply Finset.sum_le_sum
    intro a _
    have nn : 0 ≤ magnitude a := by dsimp only [magnitude]; positivity
    change registeredPrimaryPositionPrice site W m o y a ≤
      |magnitude a|*(if (site.chart o).symm y ∈ (src a).chart.symm '' (src a).body
        then native (m+2) else 0)
    rw [abs_of_nonneg nn]
    exact (registered_primary_position_price_le site W m o y a _).mpr
      ((read gain a).2.2.2.2.2.2.2.1 (m+2) o y hy)
  have rows : ∀ k < depth,
        let cap := coeff k*site.amplitude^power
        ∀ o y, y ∈ site.obs o →
          (∃ cost : Fin W.weight.count → ℝ, (∑ a, cost a) ≤ cap ∧
            ∀ (a : Fin W.weight.count) (u v : X),
              ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
                (fun t => chartTensorField (site.chart o)
                  (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
                (cost a*(‖u‖*‖v‖))) ∧
          ∀ u v : X, ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
            (fun t => chartTensorField (site.chart o)
              (linearStrain (I:=IM) site.σ site.reference W.weight.field) t u v)
            (cap*(‖u‖*‖v‖)) := by
    intro k hk cap o y hy
    let fee := registeredStrainTariff k Hpay
      (registeredNodeSignalPrice site rate value positive (k+1)) value (K/α) K 1
    let T := gaussianProjectionFactor site.atlas site.window site.closed site.inside k
    let ρ := 2*(d:ℝ)/site.amplitude^P.β
    let charge := fun a => if (site.chart o).symm y ∈ (src a).chart.symm '' (src a).body
      then T*(ρ^2*fee) else 0
    let cost := fun a => |magnitude a|*charge a
    have bound : (∑ a, cost a) ≤ cap :=
      registered_strain_live_power site P rfl band step spacing src o y tags radius intensityAt g₀
        intensity bounded (count o y) k fee
    have paid (a : Fin W.weight.count) (u v : X) :
        ForcingJet k ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ (site.chart o).target {y}
          (fun t => chartTensorField (site.chart o)
            (linearStrain (I:=IM) site.σ site.reference (W.weight.realField a)) t u v)
          (cost a*(‖u‖*‖v‖)) := by
      dsimp only [cost]
      rw [mul_assoc (|magnitude a|)]
      exact (read gain a).2.2.2.2.2.2.2.2 k hk o y hy u v
    exact ⟨⟨cost,bound,paid⟩,fun u v => registered_strain_weight_field site W rfl
      k o y hy u v cost cap bound (fun a => paid a u v)⟩
  refine ⟨move,rows,?_⟩
  intro m hm phase wave movement comparison
  exact registered_primary_with_carrier_of_aggregate_strain (site.withMaterialPhases phase wave)
    W rfl m movement comparison (fun k => coeff k*site.amplitude^power)
    (fun k hk o y hy => (rows k (hk.trans_lt hm) o y hy).2)
    (by
      intro o y hy
      refine (move m o y hy).trans_eq ?_
      change _ = movement*site.amplitude^(-1/40:ℝ)
      dsimp only [movement]
      rw [mul_assoc _ (site.amplitude^(1/40-spatialPrimaryLoss n P.β P.β)),← Real.rpow_add site.positive,
        show (1/40-spatialPrimaryLoss n P.β P.β)+(-1/40) = -spatialPrimaryLoss n P.β P.β by ring])
    (by
      intro k hk
      have cap : coeff k ≤ (Finset.range (m+1)).sup' Finset.nonempty_range_add_one coeff :=
        Finset.le_sup' coeff (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      refine (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg site.positive.le power)).trans_eq ?_
      change _ = comparison*site.amplitude^(13/8:ℝ)
      dsimp only [comparison]
      rw [mul_assoc _ (site.amplitude^(power-13/8)),← Real.rpow_add site.positive,
        show power-13/8+13/8 = power by ring])

#print axioms RegisteredFailedStage.registered_grid_strain_divided

set_option maxHeartbeats 12000000 in
/-- Homogeneity in the incoming tensor. This keeps the actual inverse,
normal and transition coefficients in the original price. -/
theorem registered_normal_move_homogeneous (h k : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (B K C : ℝ) :
    registeredFourthFieldPrice h k tensor atlas geometry B K C =
      registeredFourthFieldPrice h k tensor atlas geometry B K 1 * |C| := by
  let a := materialNativeAmplitudePrice atlas geometry k
  let τ := registeredOwnerTransition atlas geometry k
  let riesz : StrongDual ℝ (CriticalEmbedding.E h) →L[ℝ] CriticalEmbedding.E h :=
    (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := fun t : ℝ =>
    let cov := (2:ℝ)^k*(2^k*a*a)*(‖integerFeedbackStressRead tensor‖*(materialTensorPullbackPrice k τ*t))
    let comp := ∑ i ∈ Finset.range (k+1), (i.factorial:ℝ)*|K|*|max 1 B|^i
    (2:ℝ)^k*2*(‖riesz‖*(|(-1/2:ℝ)|*(2^k*cov*comp)))
  let count : ℝ := physicalMaterialOverlap (n:=n) M L
  have lin : f C = f 1 * C := by dsimp only [f]; ring
  change count * (∑ i ∈ Finset.range (k+1), (i.factorial:ℝ)*|f C|*|τ|^i) =
    count * (∑ i ∈ Finset.range (k+1), (i.factorial:ℝ)*|f 1|*|τ|^i) * |C|
  rw [lin,abs_mul,mul_assoc count,Finset.sum_mul]
  apply congrArg (fun z : ℝ => count*z)
  exact Finset.sum_congr rfl (fun _ _ => by ring)

#print axioms registered_normal_move_homogeneous

/-- Uniform gain remaining in the half movement allowance, after
including the coarse-band discrepancy between its period and delta. -/
theorem registered_normal_move_gain {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (x : ℝ) (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (reserve : spatialPrimaryLoss n par.β par.β ≤ 1/160) :
    (1/80:ℝ)+1/200 ≤ x-2*par.β-spatialPrimaryLoss n par.β par.β-
      (blockExponent stage+2*par.β)+1/40 := by
  rcases band with rfl | rfl <;>
    linarith only [reserve,par.fine_width,blockExponent_le stage,par.beta_pos]

#print axioms registered_normal_move_gain

/-- A threshold depending only on the chosen coefficient. -/
def registeredNormalMoveEntry (F : ℝ) : Pos :=
  ⟨fixedSourceThreshold |F| (1/80) (1/2),
    (fixedSourceThreshold_spec (abs_nonneg F) (by norm_num : (0:ℝ)<1/80)
      (by norm_num : (0:ℝ)<1/2)).1⟩

theorem registered_normal_move_entry {h F : ℝ} (hp : 0 < h)
    (low : h ≤ (registeredNormalMoveEntry F:ℝ)) :
    |F| * h^(1/80:ℝ) ≤ 1/2 := by
  have gate := (fixedSourceThreshold_spec (abs_nonneg F) (by norm_num : (0:ℝ)<1/80)
    (by norm_num : (0:ℝ)<1/2)).2.2 h 1 hp low one_pos le_rfl 1 le_rfl
      |F| (abs_nonneg _) le_rfl
  rw [one_mul,pow_one,mul_comm] at gate
  exact gate

/-- Remove the amplitude power from the real masked-grid strain
before electing any stage threshold. -/
def registeredSlopeCoefficient (A : BufferedScalarAtlas L n M)
    (win : MixedPriceGeometry A) (k tags : ℕ) (Hpay rate value K α : ℝ)
    (hr : 0 < rate) (radius : ℝ≥0) : ℝ :=
  let total := spatialPrimaryTotalPrice n tags 1 2 radius
  let signal := (2:ℝ)^(k+1)*materialNativeAmplitudePrice A win (k+1)*
    ((groundParameterMenu n rate value hr).positionPrice (k+1):ℝ)
  let fee := registeredStrainTariff k Hpay signal value (K/α) K 1
  let T := gaussianProjectionFactor A win.window win.closed win.inside k
  total*(4*Real.sqrt 2*(T*|fee|))

set_option maxHeartbeats 13000000 in
theorem registered_slope_normal_half (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (x : ℝ) (fine : site.exponent = blockExponent stage+2*par.β)
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (reserve : spatialPrimaryLoss n par.β par.β ≤ 1/160)
    (h k : ℕ) (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (A : BufferedScalarAtlas L n M) (win : MixedPriceGeometry A)
    (B K F : ℝ)
    (low : site.amplitude ≤
      (registeredNormalMoveEntry (registeredFourthFieldPrice h k tensor A win B K F):ℝ)) :
    registeredFourthFieldPrice h k tensor A win B K
      (F * site.amplitude^(x-2*par.β-spatialPrimaryLoss n par.β par.β)) / site.δ ≤
        (1/2:ℝ)*site.amplitude^(-1/40:ℝ) := by
  let C := registeredFourthFieldPrice h k tensor A win B K F
  let a := x-2*par.β-spatialPrimaryLoss n par.β par.β
  have hp := site.positive
  have eq : registeredFourthFieldPrice h k tensor A win B K (F * site.amplitude^a) =
      C * site.amplitude^a := by
    dsimp only [C]
    rw [registered_normal_move_homogeneous h k tensor A win B K (F * site.amplitude^a),
      registered_normal_move_homogeneous h k tensor A win B K F,
      abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),mul_assoc]
  have surplus : 1/80 ≤ a-site.exponent+1/40 := by
    rw [fine]
    dsimp only [a]
    linarith only [registered_normal_move_gain par x band reserve]
  have step := Real.rpow_le_rpow_of_exponent_ge hp site.small surplus
  have room := (mul_le_mul_of_nonneg_left step (abs_nonneg C)).trans
    (registered_normal_move_entry hp low)
  change registeredFourthFieldPrice h k tensor A win B K (F * site.amplitude^a) /
    site.amplitude^site.exponent ≤ _
  rw [eq,mul_div_assoc,← Real.rpow_sub hp]
  calc
    _ ≤ |C| * site.amplitude^(a-site.exponent) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _)
    _ = (|C| * site.amplitude^(a-site.exponent+1/40))*site.amplitude^(-1/40:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hp,show a-site.exponent+1/40+(-1/40) = a-site.exponent by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right room (Real.rpow_nonneg hp.le _)

#print axioms registered_slope_normal_half

end RegisteredSlopeEstimates

end ActualPaidPalette

end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
