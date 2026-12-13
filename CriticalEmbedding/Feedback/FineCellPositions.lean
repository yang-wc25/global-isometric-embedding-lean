import CriticalEmbedding.Feedback.FineAssembly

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
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}
section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}
section RegisteredReadPaid
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

section RegisteredFineVelocity
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

/-- Sum the position charges of all visits before taking one physical
derivative. Every visit carries its own spectral loss. The common count
is paid once by the same Hermite receipt. -/
theorem RegisteredHermiteBudget.fine_speed
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (h initial : ℝ) (hp : 0 < h) (small : h ≤ 1) (start : 0 ≤ initial) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let vals := registeredFineValues fee h par.η gain initial
    let base := ∑ p, solution p*unit p.val
    let raw := ∑ p, solution p*h^(-par.η)*vals p.val
    0 ≤ base ∧ raw*h^(-(4*C*(par.β+par.η))) ≤ base*h^(-(1:ℝ)/160) := by
  intro C gain unit vals base raw
  have ng : 0 ≤ gain := by
    have e := blockExponent_pos k
    unfold gain
    positivity
  obtain ⟨nn,lo,hi⟩ := registered_fine_prefix_sum fee solution nf ns h par.η gain initial
    hp small par.eta_pos.le ng start
  have pre : raw ≤ base*(h^(-par.η))^(ℓ+1) := by
    apply le_of_mul_le_mul_right _ (pow_pos (Real.rpow_pos_of_pos hp gain) (ℓ+1))
    rw [mul_assoc base,← mul_pow]
    exact lo.trans hi
  have count : (h^(-par.η))^(ℓ+1)*h^(-(4*C*(par.β+par.η))) ≤ h^(-(1:ℝ)/160) := by
    have bill := paid.product (fun _ => 1) (fun _ => 0) h 1 (ℓ+1) hp small zero_le_one
      (fun _ => le_rfl) (fun _ => Nat.zero_le _) (by
        intro _ b
        simp only [one_pow,one_mul]
        rw [← Real.rpow_zero h]
        exact Real.rpow_le_rpow_of_exponent_ge hp small
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le))) le_rfl
    simpa only [one_pow,Finset.prod_const_one,one_mul] using bill
  refine ⟨nn,(mul_le_mul_of_nonneg_right pre (Real.rpow_nonneg hp.le _)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left count nn

#print axioms RegisteredHermiteBudget.fine_speed

/-- Take the finite sum on the actual chart. The price of the position
still contains the full squared profile width. -/
theorem registered_fine_position_sum {ℓ J : ℕ}
    (e : OpenPartialHomeomorph M X) (U : ℕ → M → Y) (d₀ : Pos)
    (bill : Fin (ℓ+1) → ℝ) (P : ℝ) {O : Set X} (op : IsOpen O) :
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    (∀ i : Fin (ℓ+1), ForcingJet J δₚ O O (U i.val ∘ (e.symm : X → M))
      (P*(d₀:ℝ)^2*bill i)) →
    let speed := P*∑ i, bill i
    0 ≤ speed ∧ ForcingJet J δₚ O O ((∑ i ∈ Finset.range (ℓ+1), U i) ∘ (e.symm : X → M))
      ((d₀:ℝ)^2*speed) := by
  intro δₚ jets speed
  have total := ForcingJet.sum op Subset.rfl Finset.univ
    (fun (i : Fin (ℓ+1)) => U i.val ∘ (e.symm : X → M))
    (fun i => P*(d₀:ℝ)^2*bill i) (fun i _ => jets i)
  rw [← Finset.mul_sum,mul_comm P ((d₀:ℝ)^2),mul_assoc] at total
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos d₀.2)
    rw [mul_zero]
    exact total.budget.2.1
  apply ForcingJet.congr op Subset.rfl total
  intro x _
  simp only [Function.comp_apply,Finset.sum_apply]
  rw [Fin.sum_univ_eq_sum_range]

#print axioms registered_fine_position_sum

/-- The original primary clock is one half of the carrier scale used
by the two-row solver. A single derivative uses precisely the squared
width in the position estimate. -/
theorem registered_fine_native_packet {m : ℕ} (e : OpenPartialHomeomorph M X)
    (U : M → Y) (d₀ : Pos) {δ speed : ℝ} (pos : 0 ≤ δ)
    (fits : δ ≤ (d₀:ℝ)^2) (small : (d₀:ℝ) ≤ 1) :
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    ForcingJet (m+3) δₚ e.target e.target (U ∘ (e.symm : X → M)) ((d₀:ℝ)^2*speed) →
    ∀ z ∈ e.target, NativePacketBound e z (m+2) δ U speed := by
  intro δₚ jet z hz
  have ns : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ δₚ.property
    rw [mul_zero]
    exact jet.budget.2.1
  constructor
  · have val := jet.budget.2.2 0 (Nat.zero_le _) z hz
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at val
    exact val.trans (mul_le_of_le_one_left ns (pow_le_one₀ d₀.2.le small))
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  apply le_of_mul_le_mul_left _ δₚ.property
  rw [← mul_assoc]
  have coeff : (δₚ:ℝ)*δ^i ≤ (δₚ:ℝ)^(i+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos fits i) δₚ.property.le
  exact (mul_le_mul_of_nonneg_right coeff (norm_nonneg _)).trans
    (jet.budget.2.2 (i+1) (Nat.add_le_add_right hi 1) z hz)

#print axioms registered_fine_native_packet

/-- Transport one summed field from the owner to every observer,
keeping the exact support test of the native packet. -/
theorem registered_fine_native_observed
    {L : Type*} [Fintype L] (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (o : L) (m : ℕ) (U : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (held : tsupport U ⊆ site.window o) (d₀ : Pos)
    (fits : site.δ ≤ (d₀:ℝ)^2) (small : (d₀:ℝ) ≤ 1) {speed : ℝ} :
    let ob := site.chart o
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside m
    let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
    ForcingJet (m+3) δₚ ob.target ob.target (U ∘ (ob.symm : X → M)) ((d₀:ℝ)^2*speed) →
    ∀ b, ∀ z ∈ site.obs b, NativePacketBound (site.chart b) z (m+2) site.δ U
      (if (site.chart b).symm z ∈ tsupport U then packetTransitionPrice T (m+2)*speed else 0) := by
  intro ob T δₚ jet b z hz
  have obs : z ∈ (site.chart b).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
  by_cases hit : (site.chart b).symm z ∈ tsupport U
  · rw [if_pos hit]
    have inside := held hit
    have home := site.inside o inside
    have atlas (i : L) : site.chart i ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
    have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have ds : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m
    exact nativePacketBound_chart_transition ob (site.chart b) (atlas o) (atlas b) U su z
      obs home (m+2) site.δ dp.le ds T _ tr.1
      (tr.2 site.center site.scale site.smallScale o b z hz inside)
      (registered_fine_native_packet ob U d₀ dp.le fits small jet _ (ob.map_source home))
  rw [if_neg hit]
  exact nativePacketBound_off_support U (site.chart b) z obs hit (m+2) site.δ

#print axioms registered_fine_native_observed

/-- Spend the gap of 3/160 before choosing the amplitude. Both
sums use the same profile constants and the same chart allowance.
No change in the carrier width enters the derivative estimate. -/
theorem RegisteredHermiteBudget.fine_velocity_pair
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial : ℝ) (start : 0 ≤ initial) (P : ℝ) (np : 0 ≤ P)
    (transport : ℝ) (nt : 0 ≤ transport) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cap →
      ∀ (e : OpenPartialHomeomorph M X) (U V : ℕ → M → Y) (d₀ : Pos),
      let vals := registeredFineValues fee h par.η gain initial
      let δₚ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property 2⟩
      (∀ i : Fin (ℓ+1),
        let price := P*(d₀:ℝ)^2*(solution i*h^(-par.η)*vals i.val)
        ForcingJet J δₚ e.target e.target (U i.val ∘ (e.symm : X → M)) price ∧
        ForcingJet J δₚ e.target e.target (V i.val ∘ (e.symm : X → M)) price) →
      ∃ speed : ℝ, 0 ≤ speed ∧
        transport*speed*h^(-(4*C*(par.β+par.η))) ≤ h^(-(1:ℝ)/40) ∧
        ForcingJet J δₚ e.target e.target
          ((∑ i ∈ Finset.range (ℓ+1), U i) ∘ (e.symm : X → M)) ((d₀:ℝ)^2*speed) ∧
        ForcingJet J δₚ e.target e.target
          ((∑ i ∈ Finset.range (ℓ+1), V i) ∘ (e.symm : X → M)) ((d₀:ℝ)^2*speed) := by
  intro C gain
  let unit := registeredFineValues fee 1 par.η gain initial
  let base := ∑ p : Fin (ℓ+1), solution p*unit p.val
  let K := transport*(P*base)
  have gap : (0:ℝ) < 3/160 := by norm_num
  have cut := fixedSourceThreshold_spec (abs_nonneg K) gap one_pos
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro h hp small entered e U V d₀ vals δₚ jets
  let bill := fun i => solution i*h^(-par.η)*vals i.val
  have left := registered_fine_position_sum (J:=J) e U d₀ bill P e.open_target (fun i => (jets i).1)
  have right := registered_fine_position_sum (J:=J) e V d₀ bill P e.open_target (fun i => (jets i).2)
  refine ⟨P*∑ i, bill i,left.1,?_,left.2,right.2⟩
  have discount : |K|*h^((3:ℝ)/160) ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      cut.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl |K| (abs_nonneg _) le_rfl
  calc
    _ ≤ K*h^(-(1:ℝ)/160) := by
      unfold K
      rw [mul_assoc transport,mul_assoc transport,mul_assoc P,mul_assoc P]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (paid.fine_speed fee solution nf ns h initial hp small start).2 np) nt
    _ ≤ |K|*h^(-(1:ℝ)/160) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _)
    _ = |K|*h^((3:ℝ)/160)*h^(-(1:ℝ)/40) := by
      rw [mul_assoc,← Real.rpow_add hp,
        show (3:ℝ)/160 + -(1:ℝ)/40 = -(1:ℝ)/160 by norm_num]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) discount

#print axioms RegisteredHermiteBudget.fine_velocity_pair

/-- The per-field certificate can be used on an arbitrary finite
active set, including the empty one. -/
theorem registered_fine_velocity_entry {Idx : Type*} (A : Finset Idx)
    (value : Idx → ℝ) {h count : ℝ} (hp : 0 < h) (card : (A.card:ℝ) ≤ count)
    (paid : ∀ i ∈ A, 0 ≤ value i ∧ value i*count ≤ h^(-(1:ℝ)/40)) :
    (∑ i ∈ A, value i) ≤ h^(-(1:ℝ)/40) := by
  rcases A.eq_empty_or_nonempty with empty | live
  · rw [empty,Finset.sum_empty]
    exact Real.rpow_nonneg hp.le _
  have cp : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr live
  apply le_of_mul_le_mul_left _ cp
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ A, h^(-(1:ℝ)/40) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left card (paid i hi).1).trans (paid i hi).2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

#print axioms registered_fine_velocity_entry

end RegisteredFineVelocity

section RegisteredFineCovectors

open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 36000000
set_option synthInstance.maxSize 4096

/-- The cutoff and the two carrier projections are charged before the
choice of scale and profiles. -/
def registeredFineGatedPrice (J : ℕ) (Cχ D₀ Bβ : ℝ) : ℝ :=
  (2:ℝ)^(J+1)*Cχ*registeredFineCovectorPrice J D₀ Bβ

#print axioms registeredFineGatedPrice

/-- The actual representatives use vectors, while the coordinate
estimate prices their Riesz images. The inverse is a contraction even
in dimension zero. -/
theorem registered_fine_covector_vector
    {J : ℕ} {δₚ : Pos} {U : Set X} (op : IsOpen U) (v : X → X) {B : ℝ}
    (jet : ForcingJet J δₚ U U (fun x => InnerProductSpace.toDual ℝ X (v x)) B) :
    ForcingJet J δₚ U U v B := by
  let dual := InnerProductSpace.toDual ℝ X
  let sharp := dual.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have bound : ‖sharp‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (dual.symm.norm_map x).le
  refine ForcingJet.congr op Subset.rfl
    ((ForcingJet.linear op Subset.rfl sharp jet).increase
      (mul_le_of_le_one_left jet.budget.2.1 bound)) ?_
  intro x _
  exact (dual.symm_apply_apply (v x)).symm

#print axioms registered_fine_covector_vector

/-- Read the zero moment from the same four solved profiles at visit i.
Both vector components retain the fourth power of d after gating. -/
theorem registered_fine_cov
    (c : X) (d₀ : Pos) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : ℕ → X → ℝ) (grade : ℕ → ℕ)
    {J L₀ : ℕ} (solution : Fin (L₀+1) → ℝ) (vals : ℕ → ℝ) (i : Fin (L₀+1))
    {mesh δₚ : Pos} {U₀ : Set X} {Bβ D₀ Cχ h₀ η : ℝ}
    (op : IsOpen U₀) (order : J ≤ grade i.val)
    (fits : (d₀:ℝ) ≤ mesh) (small : (d₀:ℝ) ≤ 1) (sq : (δₚ:ℝ) = (d₀:ℝ)^2)
    (right : ‖β‖ ≤ Bβ) (phase : ForcingJet (J+1) δₚ U₀ U₀ carrier D₀)
    (cut : ForcingJet (grade i.val+1) mesh U₀ U₀ (χ i.val) Cχ)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val))) :
    let cov := ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val)
    let bill := solution i*h₀^(-η)*vals i.val
    let raw := registeredFineCovectorPrice J D₀ Bβ*(d₀:ℝ)^4*bill
    let gated := registeredFineGatedPrice J Cχ D₀ Bβ*(d₀:ℝ)^4*bill
    0 ≤ bill ∧
    ForcingJet (J+1) δₚ U₀ U₀ (fun x => (cov x).1) raw ∧
    ForcingJet (J+1) δₚ U₀ U₀ (fun x => (cov x).2) raw ∧
    ForcingJet (J+1) δₚ U₀ U₀ (fun x => χ i.val x • (cov x).1) gated ∧
    ForcingJet (J+1) δₚ U₀ U₀ (fun x => χ i.val x • (cov x).2) gated := by
  intro cov bill raw gated
  have fit : (δₚ:ℝ) ≤ d₀ := by
    rw [sq,pow_two]
    exact mul_le_of_le_one_right d₀.property.le small
  have mask : ForcingJet (J+1) δₚ U₀ U₀ (χ i.val) Cχ := by
    simpa only [max_eq_left ((div_le_one mesh.2).mpr (fit.trans fits)),one_pow,one_mul] using
      cut.change_width (v:=δₚ) (Nat.succ_le_succ order) Subset.rfl Subset.rfl
  have cost := profiles 0 (Nat.zero_le _)
  have nn : 0 ≤ bill := by
    have value : 0 ≤ solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val) :=
      (apply_nonneg _ _).trans ((cost.2 0 (Nat.zero_le _)).2.1)
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 3)
    rw [mul_zero]
    exact value.trans_eq (by unfold bill; ring)
  have price : (d₀:ℝ)*registeredFineCovectorPrice J D₀ Bβ*
      (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)/(1:ℝ)^0) = raw := by
    rw [pow_zero,div_one]
    unfold raw bill
    ring
  obtain ⟨re,im⟩ := registered_fine_covector_jets c d₀ β carrier
    (A i.val) (B i.val) (a i.val) (b i.val) op Subset.rfl order fit small
    right phase cost (show (0:ℝ) < 1 from one_pos) (Or.inl rfl)
  have r := registered_fine_covector_vector op (fun x => (cov x).1) (re.increase price.le)
  have s := registered_fine_covector_vector op (fun x => (cov x).2) (im.increase price.le)
  have pay : (2:ℝ)^(J+1)*Cχ*raw ≤ gated := by
    unfold raw gated registeredFineGatedPrice
    exact le_of_eq (by ring)
  exact ⟨nn,r,s,(ForcingJet.product op Subset.rfl mask r).increase pay,
    (ForcingJet.product op Subset.rfl mask s).increase pay⟩

#print axioms registered_fine_cov

/-- One differentiated covector consumes exactly two physical powers.
This includes the connection term, priced in the divided chart. -/
theorem registered_fine_cov_stress_scale (j : S ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ)
    {d₀ δₚ : Pos} (sq : (δₚ:ℝ) = (d₀:ℝ)^2) (cG G₀ L₁ bill : ℝ) :
    registeredSlotStressFee j J δₚ cG G₀ (L₁*(d₀:ℝ)^4*bill) =
      registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁*(d₀:ℝ)^2*bill := by
  dsimp only [registeredSlotStressFee]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1
  · rw [sq,div_one]
    field_simp [d₀.property.ne']
    <;> ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [sq,div_one]
    field_simp [d₀.property.ne']
    <;> ring

#print axioms registered_fine_cov_stress_scale

/-- Use the original chart for the stress and only the divided chart
for the geometric estimates. Either gated vector at the visit suffices. -/
theorem registered_fine_cov_stress
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y)
    (scale : ℝ) (nz : scale ≠ 0) (same : F = scale • G)
    {dim ord J : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z U₀ : Set X} {d₀ δₚ : Pos} {μ ℓ Δ cG G₀ R₀ R_B F₀ E₀ L₁ bill : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (sq : (δₚ:ℝ) = (d₀:ℝ)^2)
    (hc : 0 < cG) (hg : 0 ≤ G₀) (v : X → X)
    (field : ForcingJet (J+1) δₚ U₀ U₀ v (L₁*(d₀:ℝ)^4*bill)) :
    ForcingJet J δₚ U₀ U₀ (homogeneousStress j F v)
      (registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁*(d₀:ℝ)^2*bill) := by
  have fit : (δₚ:ℝ) ≤ d₀ := by
    rw [sq,pow_two]
    exact mul_le_of_le_one_right d₀.property.le small
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp δₚ
  have one : (max 1 ((δₚ:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr (fit.trans narrow)),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have conn := PhysicalSourceRowGeometry.harmonic_connection (N:=J) (b:=δₚ) (w:=δₚ)
    geom op Subset.rfl hc hg le_rfl
  rw [← registered_fine_cov_stress_scale j J sq]
  exact ForcingJet.harmonic_covector_stress j F op Subset.rfl field
    (fun i => ForcingJet.congr op Subset.rfl (conn (EuclideanSpace.basisFun (Fin n) ℝ i))
      (registered_offset_connection_scale j F G scale nz same op geom.smooth geom.immersion
        (EuclideanSpace.basisFun (Fin n) ℝ i)))

#print axioms registered_fine_cov_stress

end RegisteredFineCovectors

section RegisteredFinePosition

open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 48000000
set_option synthInstance.maxSize 4096

def registeredFineTangentPrice (J : ℕ) (cG G₀ : ℝ) : ℝ :=
  (2:ℝ)^J*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^J*G₀^2) J

/-- A single position price determined before the scale and the visit.
The purchased derivatives of the metric right inverse include order zero. -/
def registeredFinePositionPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (dim J : ℕ)
    (cG G₀ Cχ D₀ Bβ B₁ invoice : ℝ) : ℝ :=
  let L₁ := registeredFineGatedPrice J Cχ D₀ Bβ
  let H := registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁
  let T := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  |(2:ℝ)^J*T*L₁ + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))|

theorem registered_fine_position_nonneg (j : S ≃ₗ[ℝ] SymmetricSquare X) (dim J : ℕ)
    (cG G₀ Cχ D₀ Bβ B₁ invoice : ℝ) :
    0 ≤ registeredFinePositionPrice j dim J cG G₀ Cχ D₀ Bβ B₁ invoice := abs_nonneg _

#print axioms registeredFineTangentPrice
#print axioms registeredFinePositionPrice
#print axioms registered_fine_position_nonneg

/-- The row and frame receipts apply on the same open cell. Read the
outer derivatives at the moving row, before composing with the row jets. -/
theorem registered_fine_position_normal
    {dim J ord : ℕ} {F : M → Y} {ob : OpenPartialHomeomorph M X} {σ : ℝ}
    (N₁ : NormalMeanChart S dim F ob σ) (met : S ≃L[ℝ] StrongDual ℝ S)
    {U₀ window : Set X} {δₚ : Pos} {τ B₁ invoice H : ℝ}
    (op : IsOpen U₀) (dom : U₀ ⊆ N₁.domain) (inside : U₀ ⊆ window)
    (fit : (δₚ:ℝ) ≤ 2*τ) (order : J ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (positive : ∀ p : S, p ≠ 0 → 0 < met p p)
    (force : X → StrongDual ℝ S) (jet : ForcingJet J δₚ U₀ U₀ force H) :
    ForcingJet J δₚ U₀ U₀
      (fun x => N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) (force x))))
      ((2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*registeredCompFee J (max 1 B₁) invoice))) := by
  have data := rows.2 δₚ fit U₀ inside
  let R := fun x => metricRowRightInverse met (N₁.row x)
  have atPoint (z : X) (hz : z ∈ U₀) : ForcingJet J δₚ U₀ {z} R
      (registeredCompFee J (max 1 B₁) invoice) := by
    have row : WeightedJetBound J δₚ {z} N₁.row B₁ := by
      refine ⟨data.1.1,?_⟩
      intro k hk x hx
      rw [mem_singleton_iff.mp hx]
      exact data.1.2 k (hk.trans order) z hz
    exact registered_right_inverse met positive N₁.row op hz (N₁.rowSmooth.mono dom)
      (fun y hy => N₁.onto y (dom hy)) (order.trans (Nat.le_add_right _ 513))
      row (rows.1 z (inside hz))
  have sm : ContDiffOn ℝ ∞ R U₀ := fun z hz => (atPoint z hz).smooth z hz
  have inverse : ForcingJet J δₚ U₀ U₀ R (registeredCompFee J (max 1 B₁) invoice) :=
    ⟨sm,sm.of_le (by simp),registered_comp_nn _ _ _,
      fun k hk z hz => (atPoint z hz).budget.2.2 k hk z (mem_singleton _)⟩
  have frame : ForcingJet J δₚ U₀ U₀ N₁.frame 2 :=
    ⟨N₁.frameSmooth.mono dom,(N₁.frameSmooth.mono dom).of_le (by simp),data.2.2.1,
      fun k hk => data.2.2.2 k (hk.trans order)⟩
  have coeff := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.compL ℝ (CriticalEmbedding.E dim) S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ (CriticalEmbedding.E dim) S ℝ) jet inverse
  exact ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le frame (ForcingJet.linear op Subset.rfl (registeredRiesz dim) coeff)

#print axioms registered_fine_position_normal

/-- Pay one of the two actual representatives. The tangent lift absorbs
the scale of the reference map, and the normal part uses the original
row of the same chart. -/
private theorem registered_fine_position_at
    {dim J ord : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain)
    (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ δₚ : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ D₀ Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (sq : (δₚ:ℝ) = (d₀:ℝ)^2) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (nn : 0 ≤ bill) (v : X → X)
    (field : ForcingJet (J+1) δₚ U₀ U₀ v (registeredFineGatedPrice J Cχ D₀ Bβ*(d₀:ℝ)^4*bill))
    (T : X → StrongDual ℝ S) (zero : ∀ x, T x = 0) (f : M → Y)
    (form : EqOn (f ∘ ((site.chart o).symm : X → M))
      (registeredSlotVector N₁.stress (N₁.metric c) site.σ (site.reference ∘ ((site.chart o).symm : X → M))
        N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) v T) Ω) :
    ForcingJet J δₚ U₀ U₀ (f ∘ ((site.chart o).symm : X → M))
      (registeredFinePositionPrice N₁.stress dim J cG G₀ Cχ D₀ Bβ B₁ invoice*(d₀:ℝ)^2*bill) := by
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  let a := (site.scale:ℝ)
  let L₁ := registeredFineGatedPrice J Cχ D₀ Bβ
  let H := registeredSlotStressFee N₁.stress J ⟨1,one_pos⟩ cG G₀ L₁
  let P := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  have nz : a ≠ 0 := site.scale.property.ne'
  have same : F = a • G := by
    funext x
    exact (smul_inv_smul₀ nz (F x)).symm
  have ds : (δₚ:ℝ) ≤ d₀ := by
    rw [sq,pow_two]
    exact mul_le_of_le_one_right d₀.property.le small
  have smaller := ds.trans narrow
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp δₚ
  have one : (max 1 ((δₚ:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr smaller),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) U₀ := geom.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) U₀ U₀ op Subset.rfl reg geom.immersion J δₚ cG G₀ δₚ.2 cg hg geom.gram
    (fun k hk x hx => by rw [norm_iteratedFDeriv_fderiv]; exact geom.position k (hk.trans (Nat.le_succ _)) x hx)
  have pn : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr cg.le) (by positivity) J)
  have lift : ForcingJet J δₚ U₀ U₀ (fun x => freeGramRightInverse (fderiv ℝ G x)) P :=
    ⟨sr,sr.of_le (by simp),pn,paid⟩
  have vn : 0 ≤ L₁*(d₀:ℝ)^2*bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 2)
    rw [mul_zero]
    exact field.budget.2.1.trans_eq (by unfold L₁; ring)
  have low : ForcingJet J δₚ U₀ U₀ v (L₁*(d₀:ℝ)^2*bill) := by
    apply (registered_lower_jet field).increase
    calc
      _ = (d₀:ℝ)^2*(L₁*(d₀:ℝ)^2*bill) := by unfold L₁; ring
      _ ≤ _ := mul_le_of_le_one_left vn (sq.symm.trans_le (ds.trans small))
  have scaled := (ForcingJet.scale op Subset.rfl site.slope low).increase
    (mul_le_of_le_one_left vn site.slope_le)
  have tangent := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le lift scaled
  have positive : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← metric]
    exact N₁.positive c hc
  have stress := registered_fine_cov_stress N₁.stress F G a nz same geo op inside sample order
    narrow small sq cg hg v field
  have normal := registered_fine_position_normal N₁ met op dom room (smaller.trans fit)
    ((Nat.le_succ J).trans order) rows positive _ stress
  have total := ForcingJet.add op Subset.rfl tangent normal
  let coeff := (2:ℝ)^J*P*L₁ + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))
  have cost : (2:ℝ)^J*P*(L₁*(d₀:ℝ)^2*bill) +
      (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*(H*(d₀:ℝ)^2*bill)*R)) ≤
      |coeff|*(d₀:ℝ)^2*bill := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self coeff) (sq_nonneg _)) nn)
    unfold coeff
    ring
  refine ForcingJet.congr op Subset.rfl (total.increase cost) ?_
  intro x hx
  have sf : ContDiffOn ℝ ∞ F U₀ := by
    rw [same]
    exact geom.smooth.const_smul a
  have row := normalChart_physical_shape N₁ x (dom hx) (sf.contDiffAt (op.mem_nhds hx))
  have first : fderiv ℝ F x = a • fderiv ℝ G x := by
    rw [same,fderiv_const_smul_field]
    <;> rfl
  have scaledLift : freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) =
      freeGramRightInverse (fderiv ℝ G x) (site.slope • v x) := by
    change freeGramRightInverse (fderiv ℝ F x) ((a*site.slope) • v x) = _
    rw [first,← smul_smul,map_smul,registered_offset_lift_scale _ (geom.immersion x hx) a nz]
  rw [form (inside hx)]
  change freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) +
    N₁.frame x (registeredRiesz dim (metricRowCoefficient (N₁.metric c)
      (physicalMaterialShapeRow N₁.stress site.σ F N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) x)
      (homogeneousStress N₁.stress F v x - (1/2:ℝ) • T x))) = _
  rw [← row,metric,zero,smul_zero,sub_zero,scaledLift]
  <;> rfl

#print axioms registered_fine_position_at

/-- A lifted field and its derivatives vanish locally outside the
open cell, within the observer's target. -/
private theorem registered_fine_position_outer (ob : OpenPartialHomeomorph M X)
    {U₀ : Set X} (op : IsOpen U₀) (sub : U₀ ⊆ ob.target)
    (f : M → Y) (supp : tsupport f ⊆ ob.symm '' U₀) {J : ℕ} {δₚ : Pos} {B : ℝ}
    (paid : ForcingJet J δₚ U₀ U₀ (f ∘ (ob.symm : X → M)) B) :
    ForcingJet J δₚ ob.target ob.target (f ∘ (ob.symm : X → M)) B := by
  let g := f ∘ (ob.symm : X → M)
  have dead (x : X) (hx : x ∈ ob.target) (out : x ∉ U₀) :
      g =ᶠ[𝓝 x] fun _ => (0:Y) := by
    have off : ob.symm x ∉ tsupport f := by
      intro h
      obtain ⟨y,hy,eq⟩ := supp h
      have same : y = x := (ob.right_inv (sub hy)).symm.trans
        ((congrArg (fun q => ob q) eq).trans (ob.right_inv hx))
      exact out (same ▸ hy)
    have nearby : ∀ᶠ y in 𝓝 x, ob.symm y ∉ tsupport f :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hx)).preimage_mem_nhds
        ((isClosed_tsupport f).isOpen_compl.mem_nhds off)
    exact nearby.mono fun _ hy => image_eq_zero_of_notMem_tsupport hy
  have sm : ContDiffOn ℝ ∞ g ob.target := by
    intro x hx
    by_cases h : x ∈ U₀
    · exact (paid.smooth.contDiffAt (op.mem_nhds h)).contDiffWithinAt
    · have zero : ContDiffAt ℝ ∞ g x := contDiffAt_const.congr_of_eventuallyEq (dead x hx h)
      exact zero.contDiffWithinAt
  refine ⟨sm,sm.of_le (by simp),paid.budget.2.1,?_⟩
  intro k hk x hx
  by_cases h : x ∈ U₀
  · exact paid.budget.2.2 k hk x h
  change (δₚ:ℝ)^k * ‖iteratedFDeriv ℝ k g x‖ ≤ B
  rw [((dead x hx h).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,
    Pi.zero_apply,norm_zero,mul_zero]
  exact paid.budget.2.1

#print axioms registered_fine_position_outer

/-- Both physical positions of the same visit, first on the cell and
then on the full observer chart. No second solution is chosen. -/
theorem registered_fine_positions
    {dim J ord L₀ : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ δₚ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ D₀ Bβ h₀ η : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (sq : (δₚ:ℝ) = (d₀:ℝ)^2) (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (right : ‖β‖ ≤ Bβ) (phase : ForcingJet (J+1) δₚ U₀ U₀ carrier D₀)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : ℕ → X → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (hi : J ≤ grade i.val)
    (cut : ForcingJet (grade i.val+1) mesh U₀ U₀ (χ i.val) Cχ)
    (held : tsupport (χ i.val) ⊆ U₀)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)))
    (U V : M → Y) (ku : tsupport U ⊆ (site.chart o).symm '' tsupport (χ i.val))
    (kv : tsupport V ⊆ (site.chart o).symm '' tsupport (χ i.val))
    (reps : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) (site.chart o) Ω (χ i.val)
      (ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val))
      carrier 0 0 U V) :
    let ob := site.chart o
    let price := registeredFinePositionPrice j dim J cG G₀ Cχ D₀ Bβ B₁ invoice
    let bill := solution i*h₀^(-η)*vals i.val
    let fee := price*(d₀:ℝ)^2*bill
    ForcingJet J δₚ U₀ U₀ (U ∘ (ob.symm : X → M)) fee ∧
    ForcingJet J δₚ U₀ U₀ (V ∘ (ob.symm : X → M)) fee ∧
    ForcingJet J δₚ ob.target ob.target (U ∘ (ob.symm : X → M)) fee ∧
    ForcingJet J δₚ ob.target ob.target (V ∘ (ob.symm : X → M)) fee := by
  intro ob price bill fee
  obtain ⟨nn,_,_,re,im⟩ := registered_fine_cov c d₀ β carrier A B a b χ grade solution vals i
    (h₀:=h₀) (η:=η) op hi fits small sq right phase cut profiles
  let cov := ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val)
  have equal : registeredFinePositionPrice N₁.stress dim J cG G₀ Cχ D₀ Bβ B₁ invoice = price := by
    rw [tensor] <;> rfl
  have left : ForcingJet J δₚ U₀ U₀ (U ∘ (ob.symm : X → M)) fee := by
    unfold fee
    rw [← equal]
    exact registered_fine_position_at (site:=site) (o:=o) N₁ met c hc metric geo op inside sample
      dom room order narrow small fit sq cg hg rows nn (fun x => χ i.val x • (cov x).1) re
      (fun x => (carrier x).re • (0 : StrongDual ℝ S) - (carrier x).im • (0 : StrongDual ℝ S))
      (by intro x; simp) U reps.1
  have rightJet : ForcingJet J δₚ U₀ U₀ (V ∘ (ob.symm : X → M)) fee := by
    unfold fee
    rw [← equal]
    exact registered_fine_position_at (site:=site) (o:=o) N₁ met c hc metric geo op inside sample
      dom room order narrow small fit sq cg hg rows nn (fun x => χ i.val x • (cov x).2) im
      (fun x => (carrier x).im • (0 : StrongDual ℝ S) + (carrier x).re • (0 : StrongDual ℝ S))
      (by intro x; simp) V reps.2
  have sub : U₀ ⊆ ob.target := dom.trans N₁.inside
  exact ⟨left,rightJet,
    registered_fine_position_outer ob op sub U (ku.trans (image_mono held)) left,
    registered_fine_position_outer ob op sub V (kv.trans (image_mono held)) rightJet⟩

#print axioms registered_fine_positions

end RegisteredFinePosition

end RegisteredReadPaid
end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
