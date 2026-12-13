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
private theorem registered_fine_covector_vector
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
private theorem registered_fine_position_normal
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

section RegisteredFineSlowRotation
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 36000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- Differentiate the exact double carrier, keeping the clock separate
from the Gaussian width. -/
theorem registered_fine_slow_clock (c : X) (d₀ : Pos) (ξ : StrongDual ℝ X) (x : X) :
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let α := (2/(d₀:ℝ)^2) • ξ
    let r := fun y => (carrier y).re
    let s := fun y => (carrier y).im
    HasFDerivAt r ((-s x) • α) x ∧ HasFDerivAt s (r x • α) x := by
  intro φ wave carrier α r s
  have clock (y : X) : carrier y = Complex.exp (((α y-α c:ℝ):ℂ)*Complex.I) := by
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
      (Finsupp.single () (2:ℤ)) φ wave) y
    have eq : carrier y = Complex.exp (Complex.I*(((2:ℝ)*ξ (y-c)/(d₀:ℝ)^2:ℝ):ℂ)) := by
      simpa [carrier,materialIntegerPhase,Finsupp.prod,φ,wave] using value
    have angle : α y-α c = (2:ℝ)*ξ (y-c)/(d₀:ℝ)^2 := by
      simp only [α,ContinuousLinearMap.smul_apply,smul_eq_mul,map_sub]
      ring
    rw [eq,angle,mul_comm Complex.I]
  have re : r = fun y => Real.cos (α y-α c) := by
    funext y
    exact (congrArg Complex.re (clock y)).trans (Complex.exp_ofReal_mul_I_re _)
  have im : s = fun y => Real.sin (α y-α c) := by
    funext y
    exact (congrArg Complex.im (clock y)).trans (Complex.exp_ofReal_mul_I_im _)
  rw [re,im]
  exact ⟨(α.hasFDerivAt.sub_const (α c)).cos,(α.hasFDerivAt.sub_const (α c)).sin⟩

#print axioms registered_fine_slow_clock

/-- Remove the measured carrier from both representatives without
selecting any new fields. The phase term acts on the opposite column. -/
theorem registered_fine_slow_rotate
    {dim : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E dim →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim)
    (ob : OpenPartialHomeomorph M X) (Ω : Set X)
    (c : X) (d₀ : Pos) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (U V : M → Y) :
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
    let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
    let C := fun y => χ y • (cov y).1
    let Dᵢ := fun y => χ y • (cov y).2
    let lift := registeredHarmonicSynthesis j met μ G frame strength
    let R := fun y => homogeneousStress j G C y - registeredPhaseStress j α Dᵢ y
    let I := fun y => homogeneousStress j G Dᵢ y + registeredPhaseStress j α C y
    RegisteredSlotRepresentatives j met μ G frame strength ob Ω χ
      (ordinaryReturnCovectors c d₀ β carrier A B a b) carrier 0 0 U V →
    ∀ x ∈ Ω, DifferentiableAt ℝ C x → DifferentiableAt ℝ Dᵢ x →
      U (ob.symm x) = (carrier x).re • lift C R x + (-(carrier x).im) • lift Dᵢ I x ∧
      V (ob.symm x) = (carrier x).im • lift C R x + (carrier x).re • lift Dᵢ I x := by
  intro φ wave carrier α cov C Dᵢ lift R I fields x hx dc dd
  let r := fun z => (carrier z).re
  let s := fun z => (carrier z).im
  have rotate : ordinaryReturnCovectors c d₀ β carrier A B a b =
      fun z => (r z • (cov z).1 + (-s z) • (cov z).2,
        s z • (cov z).1 + r z • (cov z).2) := by
    funext z
    let y := (d₀:ℝ)⁻¹ • (z-c)
    exact registered_harmonic_profile_rotation (d₀:ℝ) (carrier z) (A y) (B y) β (a y) (b y)
  rw [rotate] at fields
  obtain ⟨dr,ds⟩ := registered_fine_slow_clock c d₀ ξ x
  have neg : HasFDerivAt (fun z => -s z) ((-r x) • α x) x := by
    convert ds.neg using 1
    exact neg_smul (r x) (α x)
  have realVec : (fun z => χ z • (r z • (cov z).1 + (-s z) • (cov z).2)) =
      fun z => r z • C z + (-s z) • Dᵢ z := by
    funext z
    dsimp only [C,Dᵢ]
    module
  have imagVec : (fun z => χ z • (s z • (cov z).1 + r z • (cov z).2)) =
      fun z => s z • C z + r z • Dᵢ z := by
    funext z
    dsimp only [C,Dᵢ]
    module
  have ur := registered_rotating_quadrature j met μ G frame strength C Dᵢ 0 0
    r (fun z => -s z) α x dr neg dc dd
  have vi := registered_rotating_quadrature j met μ G frame strength C Dᵢ 0 0
    s r α x ds dr dc dd
  constructor
  · refine (fields.1 hx).trans ?_
    change registeredSlotVector j met μ G frame strength
      (fun z => χ z • (r z • (cov z).1 + (-s z) • (cov z).2))
      (fun z => r z • (0 : StrongDual ℝ S) - s z • (0 : StrongDual ℝ S)) x = _
    rw [realVec]
    simpa only [registeredSlotVector,registeredHarmonicSynthesis,Pi.zero_apply,
      smul_zero,sub_zero,add_zero,lift,R,I,r,s] using ur
  · refine (fields.2 hx).trans ?_
    change registeredSlotVector j met μ G frame strength
      (fun z => χ z • (s z • (cov z).1 + r z • (cov z).2))
      (fun z => s z • (0 : StrongDual ℝ S) + r z • (0 : StrongDual ℝ S)) x = _
    rw [imagVec]
    simpa only [registeredSlotVector,registeredHarmonicSynthesis,Pi.zero_apply,
      smul_zero,sub_zero,add_zero,lift,R,I,r,s] using vi

#print axioms registered_fine_slow_rotate

end RegisteredFineSlowRotation

section RegisteredFineSlowJets
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 36000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The slow covectors use the constant phase. The spectral cost
still comes from the same two-column solution at the same visit. -/
theorem registered_fine_slow_cov
    (c : X) (d₀ : Pos) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {J grade : ℕ} {mesh : Pos} {U₀ : Set X} {Bβ Cχ bill : ℝ}
    (op : IsOpen U₀) (order : J ≤ grade) (fits : (d₀:ℝ) ≤ mesh) (small : (d₀:ℝ) ≤ 1)
    (right : ‖β‖ ≤ Bβ) (cut : ForcingJet (grade+1) mesh U₀ U₀ χ Cχ)
    (cost : RegisteredProfileCosts grade 0 A B a b ((d₀:ℝ)^3*bill)) :
    let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) A B a b
    let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
    0 ≤ bill ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).1) (L₁*(d₀:ℝ)^4*bill) ∧
    ForcingJet (J+1) d₀ U₀ U₀ (fun x => χ x • (cov x).2) (L₁*(d₀:ℝ)^4*bill) := by
  intro cov L₁
  have mask : ForcingJet (J+1) d₀ U₀ U₀ χ Cχ := by
    simpa only [max_eq_left ((div_le_one mesh.2).mpr fits),one_pow,one_mul] using
      cut.change_width (v:=d₀) (Nat.succ_le_succ order) Subset.rfl Subset.rfl
  have nn : 0 ≤ bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 3)
    rw [mul_zero]
    exact (apply_nonneg _ _).trans ((cost.2 0 (Nat.zero_le _)).2.1)
  have phase : ForcingJet (J+1) d₀ U₀ U₀ (fun _ => (1:ℂ)) ‖(1:ℂ)‖ := ForcingJet.const _
  obtain ⟨re,im⟩ := registered_fine_covector_jets c d₀ β (fun _ => 1)
    A B a b op Subset.rfl order le_rfl small right phase cost one_pos (Or.inl rfl)
  have price : (2:ℝ)^(J+1)*Cχ*((d₀:ℝ)*registeredFineCovectorPrice J ‖(1:ℂ)‖ Bβ*
      ((d₀:ℝ)^3*bill/(1:ℝ)^0)) ≤ L₁*(d₀:ℝ)^4*bill := by
    unfold L₁ registeredFineGatedPrice
    exact le_of_eq (by ring)
  exact ⟨nn,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).1) re)).increase price,
    (ForcingJet.product op Subset.rfl mask
      (registered_fine_covector_vector op (fun x => (cov x).2) im)).increase price⟩

#print axioms registered_fine_slow_cov

/-- A slow derivative costs only one inverse power of the Gaussian
width. This identity precedes the estimate of the phase derivative. -/
theorem registered_fine_slow_stress_scale (j : S ≃ₗ[ℝ] SymmetricSquare X) (J : ℕ)
    (d₀ : Pos) (cG G₀ L₁ bill : ℝ) :
    registeredSlotStressFee j J d₀ cG G₀ (L₁*(d₀:ℝ)^4*bill) =
      registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁*(d₀:ℝ)^3*bill := by
  dsimp only [registeredSlotStressFee]
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
  congr 1
  · rw [div_one]
    field_simp [d₀.property.ne']
    <;> ring
  · apply Finset.sum_congr rfl
    intro l _
    rw [div_one]
    field_simp [d₀.property.ne']
    <;> ring

#print axioms registered_fine_slow_stress_scale

def registeredFineSlowStressPrice (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (cG G₀ L₁ freq : ℝ) : ℝ :=
  let read := (contractionKernelCovectorOperator j.toLinearMap).comp
    (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
  registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁ + (2:ℝ)^J*(2*freq)*(‖read‖*L₁)

#print axioms registeredFineSlowStressPrice

/-- At width d₀ the derivative of the carrier has been removed from
the argument. It appears once in the explicit phase stress. -/
theorem registered_fine_slow_residual
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (F G : X → Y)
    (scale : ℝ) (nz : scale ≠ 0) (same : F = scale • G)
    {dim ord J : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z U₀ : Set X} {d₀ : Pos} {μ ℓ Δ cG G₀ R₀ R_B F₀ E₀ L₁ bill freq : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (hc : 0 < cG) (hg : 0 ≤ G₀)
    (ξ : StrongDual ℝ X) (hf : ‖ξ‖ ≤ freq) (C Dᵢ : X → X)
    (left : ForcingJet (J+1) d₀ U₀ U₀ C (L₁*(d₀:ℝ)^4*bill))
    (right : ForcingJet (J+1) d₀ U₀ U₀ Dᵢ (L₁*(d₀:ℝ)^4*bill)) :
    let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
    let R := fun y => homogeneousStress j F C y - registeredPhaseStress j α Dᵢ y
    let I := fun y => homogeneousStress j F Dᵢ y + registeredPhaseStress j α C y
    let H := registeredFineSlowStressPrice j J cG G₀ L₁ freq
    ForcingJet J d₀ U₀ U₀ R (H*(d₀:ℝ)^2*bill) ∧
    ForcingJet J d₀ U₀ U₀ I (H*(d₀:ℝ)^2*bill) := by
  intro α R I H
  let S₀ := registeredSlotStressFee j J ⟨1,one_pos⟩ cG G₀ L₁
  let read := (contractionKernelCovectorOperator j.toLinearMap).comp
    (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp d₀
  have one : (max 1 ((d₀:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr narrow),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have conn := PhysicalSourceRowGeometry.harmonic_connection (N:=J) (b:=d₀) (w:=d₀)
    geom op Subset.rfl hc hg le_rfl
  have slow (v : X → X) (jet : ForcingJet (J+1) d₀ U₀ U₀ v (L₁*(d₀:ℝ)^4*bill)) :
      ForcingJet J d₀ U₀ U₀ (homogeneousStress j F v) (S₀*(d₀:ℝ)^3*bill) := by
    unfold S₀
    rw [← registered_fine_slow_stress_scale j J d₀ cG G₀ L₁ bill]
    exact ForcingJet.harmonic_covector_stress j F op Subset.rfl jet
      (fun i => ForcingJet.congr op Subset.rfl (conn (EuclideanSpace.basisFun (Fin n) ℝ i))
        (registered_offset_connection_scale j F G scale nz same op geom.smooth geom.immersion
          (EuclideanSpace.basisFun (Fin n) ℝ i)))
  have twice : ‖(2/(d₀:ℝ)^2) • ξ‖ ≤ 2/(d₀:ℝ)^2*freq := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2/(d₀:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have phase : ForcingJet J d₀ U₀ U₀ α (2/(d₀:ℝ)^2*freq) :=
    (ForcingJet.const _).increase twice
  have weaken : S₀*(d₀:ℝ)^3*bill ≤ S₀*(d₀:ℝ)^2*bill := by
    have nn : 0 ≤ S₀*(d₀:ℝ)^2*bill := by
      apply le_of_mul_le_mul_left _ d₀.property
      rw [mul_zero]
      exact (slow C left).budget.2.1.trans_eq (by ring)
    exact (le_of_eq (by ring : S₀*(d₀:ℝ)^3*bill = (d₀:ℝ)*(S₀*(d₀:ℝ)^2*bill))).trans
      (mul_le_of_le_one_left nn small)
  have sum : S₀*(d₀:ℝ)^2*bill + (2:ℝ)^J*(2/(d₀:ℝ)^2*freq)*
      (‖read‖*(L₁*(d₀:ℝ)^4*bill)) ≤ H*(d₀:ℝ)^2*bill := by
    unfold H registeredFineSlowStressPrice S₀ read
    apply le_of_eq
    field_simp [d₀.property.ne']
    <;> ring
  exact ⟨(ForcingJet.sub op Subset.rfl ((slow C left).increase weaken)
      (registeredPhaseStress_jet j op Subset.rfl phase (registered_lower_jet right))).increase sum,
    (ForcingJet.add op Subset.rfl ((slow Dᵢ right).increase weaken)
      (registeredPhaseStress_jet j op Subset.rfl phase (registered_lower_jet left))).increase sum⟩

#print axioms registered_fine_slow_residual

end RegisteredFineSlowJets

section RegisteredFineSlowLift

open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 48000000
set_option synthInstance.maxSize 4096


/-- The constant for one unmodulated field depends on the early
frequency and right-column bounds, with no scale or sample argument. -/
def registeredFineSlowLiftPrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (dim J : ℕ)
    (cG G₀ Cχ freq Bβ B₁ invoice : ℝ) : ℝ :=
  let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
  let H := registeredFineSlowStressPrice j J cG G₀ L₁ freq
  let T := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  |(2:ℝ)^J*T*L₁ + (2:ℝ)^J*2*(‖registeredRiesz dim‖*((2:ℝ)^J*H*R))|

#print axioms registeredFineSlowLiftPrice

/-- Lift the slow vector and the shifted normal stress at the same
Gaussian width. The original metric inverse comes from the purchased
row, and the tangent inverse uses the divided chart. -/
private theorem registered_fine_slow_lift
    {dim J ord : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain)
    (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (nn : 0 ≤ bill) (v : X → X)
    (field : ForcingJet (J+1) d₀ U₀ U₀ v (registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ*(d₀:ℝ)^4*bill))
    (residual : X → StrongDual ℝ S)
    (stress : ForcingJet J d₀ U₀ U₀ residual
      (registeredFineSlowStressPrice N₁.stress J cG G₀
        (registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ) freq*(d₀:ℝ)^2*bill)) :
    ForcingJet J d₀ U₀ U₀
      (registeredHarmonicSynthesis N₁.stress met site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) v residual)
      (registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice*(d₀:ℝ)^2*bill) := by
  let F := site.reference ∘ ((site.chart o).symm : X → M)
  let G := site.G ∘ ((site.chart o).symm : X → M)
  let a := (site.scale:ℝ)
  let L₁ := registeredFineGatedPrice J Cχ ‖(1:ℂ)‖ Bβ
  let H := registeredFineSlowStressPrice N₁.stress J cG G₀ L₁ freq
  let P := registeredFineTangentPrice J cG G₀
  let R := registeredCompFee J (max 1 B₁) invoice
  have nz : a ≠ 0 := site.scale.property.ne'
  have same : F = a • G := by
    funext x
    exact (smul_inv_smul₀ nz (F x)).symm
  have wp := d₀.2.trans_le narrow
  have geom := registered_slot_geometry geo inside sample order wp d₀
  have one : (max 1 ((d₀:ℝ)/ℓ))^(J+1) = 1 := by
    rw [max_eq_left ((div_le_one wp).mpr narrow),one_pow]
  simp only [one,one_mul,abs_of_nonneg hg] at geom
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) U₀ := geom.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) U₀ U₀ op Subset.rfl reg geom.immersion J d₀ cG G₀ d₀.2 cg hg geom.gram
    (fun k hk x hx => by rw [norm_iteratedFDeriv_fderiv]; exact geom.position k (hk.trans (Nat.le_succ _)) x hx)
  have pn : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr cg.le) (by positivity) J)
  have lift : ForcingJet J d₀ U₀ U₀ (fun x => freeGramRightInverse (fderiv ℝ G x)) P :=
    ⟨sr,sr.of_le (by simp),pn,paid⟩
  have vn : 0 ≤ L₁*(d₀:ℝ)^2*bill := by
    apply le_of_mul_le_mul_left _ (pow_pos d₀.property 2)
    rw [mul_zero]
    exact field.budget.2.1.trans_eq (by unfold L₁; ring)
  have low : ForcingJet J d₀ U₀ U₀ v (L₁*(d₀:ℝ)^2*bill) := by
    apply (registered_lower_jet field).increase
    calc
      _ = (d₀:ℝ)^2*(L₁*(d₀:ℝ)^2*bill) := by unfold L₁; ring
      _ ≤ _ := mul_le_of_le_one_left vn (pow_le_one₀ d₀.2.le small)
  have scaled := (ForcingJet.scale op Subset.rfl site.slope low).increase
    (mul_le_of_le_one_left vn site.slope_le)
  have tangent := ForcingJet.bilinear op Subset.rfl (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le lift scaled
  have positive : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← metric]
    exact N₁.positive c hc
  have normal := registered_fine_position_normal N₁ met op dom room (narrow.trans fit)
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
  change freeGramRightInverse (fderiv ℝ F x) (site.σ • v x) +
    N₁.frame x (registeredRiesz dim (metricRowCoefficient met
      (physicalMaterialShapeRow N₁.stress site.σ F N₁.frame
        (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) x)
      (residual x))) = _
  rw [← row,scaledLift]
  <;> rfl

#print axioms registered_fine_slow_lift

/-- For the actual two fields the unmodulated pair is constructed on
the occupied cell at the full profile width. Its price has two powers
of the profile width, independent of the derivative order. -/
theorem registered_fine_slow_fields
    {dim J ord L₀ : ℕ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {o : L}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {d₀ mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ h₀ η : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J+1 ≤ ord)
    (fits : (d₀:ℝ) ≤ mesh) (narrow : (d₀:ℝ) ≤ ℓ) (small : (d₀:ℝ) ≤ 1) (fit : ℓ ≤ 2*τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (χ : ℕ → X → ℝ) (grade : ℕ → ℕ) (solution : Fin (L₀+1) → ℝ)
    (vals : ℕ → ℝ) (i : Fin (L₀+1)) (hi : J ≤ grade i.val)
    (cut : ForcingJet (grade i.val+1) mesh U₀ U₀ (χ i.val) Cχ)
    (profiles : ∀ k ≤ grade i.val, RegisteredProfileCosts (grade i.val) k
      (A i.val) (B i.val) (a i.val) (b i.val) (solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val)))
    (U V : M → Y) :
    let ob := site.chart o
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let G := site.reference ∘ (ob.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
    let bill := solution i*h₀^(-η)*vals i.val
    let price := registeredFineSlowLiftPrice j dim J cG G₀ Cχ freq Bβ B₁ invoice
    let fee := price*(d₀:ℝ)^2*bill
    RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω (χ i.val)
      (ordinaryReturnCovectors c d₀ β carrier (A i.val) (B i.val) (a i.val) (b i.val))
      carrier 0 0 U V →
    ∃ re im : X → Y,
      ForcingJet J d₀ U₀ U₀ re fee ∧ ForcingJet J d₀ U₀ U₀ im fee ∧
      ∀ x ∈ U₀,
        U (ob.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
        V (ob.symm x) = (carrier x).im • re x + (carrier x).re • im x := by
  intro ob φ wave carrier G str bill price fee reps
  let cov := ordinaryReturnCovectors c d₀ β (fun _ => 1) (A i.val) (B i.val) (a i.val) (b i.val)
  let C := fun x => χ i.val x • (cov x).1
  let Dᵢ := fun x => χ i.val x • (cov x).2
  let α := fun _ : X => (2/(d₀:ℝ)^2) • ξ
  let R := fun y => homogeneousStress N₁.stress G C y - registeredPhaseStress N₁.stress α Dᵢ y
  let I := fun y => homogeneousStress N₁.stress G Dᵢ y + registeredPhaseStress N₁.stress α C y
  let lift := registeredHarmonicSynthesis N₁.stress met site.σ G N₁.frame str
  have cost : RegisteredProfileCosts (grade i.val) 0
      (A i.val) (B i.val) (a i.val) (b i.val) ((d₀:ℝ)^3*bill) := by
    rw [show (d₀:ℝ)^3*bill = solution i*h₀^(-η)*((d₀:ℝ)^3*vals i.val) by unfold bill; ring]
    exact profiles 0 (Nat.zero_le _)
  obtain ⟨nn,cr,di⟩ := registered_fine_slow_cov c d₀ β (χ i.val)
    (A i.val) (B i.val) (a i.val) (b i.val) op hi fits small right cut cost
  let divided := site.G ∘ (ob.symm : X → M)
  have same : G = (site.scale:ℝ) • divided := by
    funext x
    exact (smul_inv_smul₀ site.scale.property.ne' (G x)).symm
  obtain ⟨hR,hI⟩ := registered_fine_slow_residual N₁.stress G divided
    (site.scale:ℝ) site.scale.property.ne' same geo op inside sample order narrow small cg hg ξ hf C Dᵢ cr di
  have eq : registeredFineSlowLiftPrice N₁.stress dim J cG G₀ Cχ freq Bβ B₁ invoice = price := by
    rw [tensor] <;> rfl
  refine ⟨lift C R,lift Dᵢ I,?_,?_,?_⟩
  · unfold fee
    rw [← eq]
    exact registered_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
      N₁ met c hc metric geo op inside sample dom room order narrow small fit cg hg rows nn C cr R hR
  · unfold fee
    rw [← eq]
    exact registered_fine_slow_lift (site:=site) (o:=o) (J:=J) (Cχ:=Cχ) (Bβ:=Bβ) (freq:=freq)
      N₁ met c hc metric geo op inside sample dom room order narrow small fit cg hg rows nn Dᵢ di I hI
  intro x hx
  have pair := registered_fine_slow_rotate N₁.stress (N₁.metric c) site.σ G N₁.frame str ob Ω
    c d₀ ξ β (χ i.val) (A i.val) (B i.val) (a i.val) (b i.val) U V reps x (inside hx)
    ((cr.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((di.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  rw [metric] at pair
  exact pair

#print axioms registered_fine_slow_fields

end RegisteredFineSlowLift

section RegisteredFineSlowTable
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 36000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- All visits share the same physical clock. Sum the unmodulated
positions at width d₀ before differentiating either column. -/
theorem registered_fine_slow_sum {ℓ J : ℕ}
    (e : OpenPartialHomeomorph M X) (U V : ℕ → M → Y) (d₀ : Pos)
    (carrier : X → ℂ) (bill : Fin (ℓ+1) → ℝ) (P : ℝ)
    {O : Set X} (op : IsOpen O)
    (rows : ∀ i : Fin (ℓ+1),
      let fee := P*(d₀:ℝ)^2*bill i
      ∃ re im : X → Y, ForcingJet J d₀ O O re fee ∧ ForcingJet J d₀ O O im fee ∧
        ∀ x ∈ O,
          U i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
          V i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) :
    let speed := P*∑ i, bill i
    let fee := (d₀:ℝ)^2*speed
    0 ≤ speed ∧ ∃ re im : X → Y,
      ForcingJet J d₀ O O re fee ∧ ForcingJet J d₀ O O im fee ∧
      ∀ x ∈ O,
        (∑ i ∈ Finset.range (ℓ+1), U i) (e.symm x) =
          (carrier x).re • re x + (-(carrier x).im) • im x ∧
        (∑ i ∈ Finset.range (ℓ+1), V i) (e.symm x) =
          (carrier x).im • re x + (carrier x).re • im x := by
  intro speed fee
  choose re im paid using rows
  have both (f : Fin (ℓ+1) → X → Y)
      (jets : ∀ i, ForcingJet J d₀ O O (f i) (P*(d₀:ℝ)^2*bill i)) :
      ForcingJet J d₀ O O (∑ i, f i) fee := by
    have bound := ForcingJet.sum op Subset.rfl Finset.univ f
      (fun i => P*(d₀:ℝ)^2*bill i) (fun i _ => jets i)
    rw [← Finset.mul_sum,mul_comm P ((d₀:ℝ)^2),mul_assoc] at bound
    apply ForcingJet.congr op Subset.rfl bound
    intro x _
    simp only [Finset.sum_apply] <;> rfl
  have r := both re (fun i => (paid i).1)
  have s := both im (fun i => (paid i).2.1)
  refine ⟨?_,∑ i, re i,∑ i, im i,r,s,?_⟩
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos d₀.2)
    rw [mul_zero]
    exact r.budget.2.1
  intro x hx
  have eq (f : ℕ → M → Y) (u v : ℝ)
      (given : ∀ i : Fin (ℓ+1), f i.val (e.symm x) = u • re i x + v • im i x) :
      (∑ i ∈ Finset.range (ℓ+1), f i) (e.symm x) =
        u • (∑ i, re i) x + v • (∑ i, im i) x := by
    simp only [Finset.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
    let term := fun i => f i (e.symm x)
    have toRange : (∑ i : Fin (ℓ+1), term i.val) = ∑ i ∈ Finset.range (ℓ+1), term i := by
      rw [Fin.sum_univ_eq_sum_range]
    exact toRange.symm.trans (Finset.sum_congr rfl fun i _ => given i)
  exact ⟨eq U _ _ (fun i => ((paid i).2.2 x hx).1),
    eq V _ _ (fun i => ((paid i).2.2 x hx).2)⟩

#print axioms registered_fine_slow_sum

/-- Demodulate the actual velocity of the two given fields. Only the
carrier on the cell is used, allowing any smooth extension elsewhere.
The inverse square in the phase derivative is cancelled by the same
squared width in the position bound. -/
theorem registered_fine_slow_table {J : ℕ} {W : QuarticWeight n M}
    (tab : WeightCarrierTable W) (e : OpenPartialHomeomorph M X)
    (chart : e ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (c : X) (d₀ : Pos) (ξ : StrongDual ℝ X) {freq speed : ℝ}
    (hf : ‖ξ‖ ≤ freq) (ns : 0 ≤ speed) (small : (d₀:ℝ) ≤ 1)
    {O : Set X} (op : IsOpen O) (target : O ⊆ e.target)
    (re im : X → Y)
    (left : ForcingJet (J+1) d₀ O O re ((d₀:ℝ)^2*speed))
    (right : ForcingJet (J+1) d₀ O O im ((d₀:ℝ)^2*speed)) :
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let m := Finsupp.single () (2:ℤ)
    let carrier := materialIntegerPhase m φ wave
    let fee := (1 + (2:ℝ)^J*(2*freq))*speed
    EqOn (tab.phase i) carrier O →
    (∀ x ∈ O,
      W.realField i (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
      W.imagField i (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
    ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) fee ∧
    ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) fee := by
  intro φ wave m carrier fee same rotate
  let base := WeightCarrierTable.integer W (fun _ => m) φ wave
  let w := (d₀:ℝ)^2
  have positive : 0 < w := pow_pos d₀.property _
  have smooth (l : Unit) (_ : l ∈ m.support) : ContDiffOn ℝ ∞ (φ l) O :=
    (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have phase (l : Unit) (_ : l ∈ m.support) :
      ForcingJet J d₀ O O (fderiv ℝ (φ l)) freq := by
    apply ForcingJet.congr op Subset.rfl ((ForcingJet.const ξ).increase hf)
    intro x _
    have eq : φ l = fun y => ξ y - ξ c := funext fun _ => map_sub _ _ _
    rw [eq]
    exact (ξ.hasFDerivAt.sub_const (ξ c)).fderiv
  let raw := (d₀:ℝ)⁻¹*(w*speed) + (2:ℝ)^J*
    (∑ l ∈ m.support, |(m l:ℝ)*(w/wave l)|*freq)*(w⁻¹*(w*speed))
  have bound : raw ≤ fee := by
    have value : (∑ l ∈ m.support, |(m l:ℝ)*(w/wave l)|*freq) = 2*freq := by
      simp [m,wave,w,div_self (pow_ne_zero 2 d₀.2.ne')]
    unfold raw fee
    rw [value,inv_mul_cancel_left₀ positive.ne',add_mul,one_mul]
    exact add_le_add (le_trans
      (le_of_eq (by unfold w; field_simp [d₀.2.ne'] <;> ring :
        (d₀:ℝ)⁻¹*(w*speed) = (d₀:ℝ)*speed)) (mul_le_of_le_one_left ns small)) le_rfl
  have jets :
      ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators base e x (some i)).1) raw ∧
      ForcingJet J d₀ O O (fun x => (fullIntegerVelocityOperators base e x (some i)).2) raw := by
    refine fullIntegerVelocityOperators_of_envelope_germ base e chart i m φ wave w positive rfl
      (fun _ _ => le_rfl) J d₀ O O op Subset.rfl target re im (fun _ => freq) _ _
      (ForcingEnvelopePrices.of_slow_jets op Subset.rfl positive left right) smooth phase ?_
    intro y hy t
    filter_upwards [op.mem_nhds hy] with x hx
    obtain ⟨ur,vi⟩ := rotate x hx
    change (W.realField i (e.symm x) t:ℂ) + Complex.I*(W.imagField i (e.symm x) t:ℂ) =
      carrier x * integerComplexEnvelope re im t x
    rw [ur,vi]
    apply Complex.ext <;> simp [integerComplexEnvelope,Complex.mul_re,Complex.mul_im,
      PiLp.smul_apply,smul_eq_mul] <;> ring
  have eq (x : X) (hx : x ∈ O) : fullIntegerVelocityOperators tab e x (some i) =
      fullIntegerVelocityOperators base e x (some i) := by
    have seen : tab.phase i x = base.phase i x := same hx
    simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,seen]
  exact ⟨ForcingJet.congr op Subset.rfl (jets.1.increase bound) (fun _ hx => congrArg Prod.fst (eq _ hx)),
    ForcingJet.congr op Subset.rfl (jets.2.increase bound) (fun _ hx => congrArg Prod.snd (eq _ hx))⟩

#print axioms registered_fine_slow_table

end RegisteredFineSlowTable

section RegisteredFineSlowRead
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 42000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The first harmonic with its original clock agrees on the
occupied cell with the double carrier of the auxiliary solve. -/
theorem registered_fine_slow_first {κ : Type*} [DecidableEq κ]
    (l : κ) (ψ : κ → X → ℝ) (w : κ → ℝ) (c : X) (v : Pos)
    (ξ : StrongDual ℝ X) (O : Set X) (width : w l = (v:ℝ)^2)
    (affine : EqOn (ψ l) (fun x => ξ (x-c)) O) :
    let d₀ := registeredPrimaryWidth v
    let φ := fun _ : Unit => fun y => ξ (y-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    EqOn (materialIntegerPhase (Finsupp.single l (1:ℤ)) ψ w)
      (materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave) O := by
  intro d₀ φ wave x hx
  have left := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
    (Finsupp.single l (1:ℤ)) ψ w) x
  have right := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
    (Finsupp.single () (2:ℤ)) φ wave) x
  rw [left,right]
  have phase : ψ l x = ξ (x-c) := affine hx
  have eq : 2*ξ (x-c)/(d₀:ℝ)^2 = ξ (x-c)/(v:ℝ)^2 := by
    rw [show (d₀:ℝ)^2 = 2*(v:ℝ)^2 from registeredPrimaryWidth_sq v]
    field_simp [v.2.ne']
  simp [wave,φ,width,phase,eq]

#print axioms registered_fine_slow_first

/-- An owner can read the demodulated derivatives of the actual pair
in any table carrying these two fields and the same local phase. -/
def RegisteredFineSlowMotion (ob : OpenPartialHomeomorph M X)
    (J : ℕ) (d₀ : Pos) (carrier : X → ℂ) (U V : M → Y)
    (guard : Set X) (h count : ℝ) : Prop :=
  ∃ (O : Set X) (price : ℝ), IsOpen O ∧ guard ⊆ O ∧ O ⊆ ob.target ∧
    0 ≤ price ∧ price*count ≤ h^(-(1:ℝ)/40) ∧
    ∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
      W.realField i = U → W.imagField i = V →
      ∀ {B : Set X}, IsOpen B → B ⊆ O → EqOn (tab.phase i) carrier B →
      ∀ k : ℕ, k+1 ≤ J →
      ForcingJet k d₀ B B (fun x => (fullIntegerVelocityOperators tab ob x (some i)).1) price ∧
      ForcingJet k d₀ B B (fun x => (fullIntegerVelocityOperators tab ob x (some i)).2) price

#print axioms RegisteredFineSlowMotion

/-- The slow velocity price is selected before the amplitude. The
spectral loss and active count are the ones used for the raw pair. -/
theorem RegisteredHermiteBudget.fine_slow_velocity
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (fee solution : Fin (ℓ+1) → ℝ) (nf : ∀ p, 0 ≤ fee p) (ns : ∀ p, 0 ≤ solution p)
    (initial : ℝ) (start : 0 ≤ initial) (P freq : ℝ) (np : 0 ≤ P) (ng : 0 ≤ freq) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
    let gain := 7*(blockExponent k/5120)
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cap →
      ∀ (e : OpenPartialHomeomorph M X), e ∈ maximalAtlas IM ∞ M →
      ∀ (U V : ℕ → M → Y) (d₀ : Pos), (d₀:ℝ) ≤ 1 →
      ∀ (c : X) (ξ : StrongDual ℝ X), ‖ξ‖ ≤ freq →
      ∀ {O guard : Set X}, IsOpen O → guard ⊆ O → O ⊆ e.target →
      let vals := registeredFineValues fee h par.η gain initial
      let φ := fun _ : Unit => fun x => ξ (x-c)
      let wave := fun _ : Unit => (d₀:ℝ)^2
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
      (∀ i : Fin (ℓ+1),
        let price := P*(d₀:ℝ)^2*(solution i*h^(-par.η)*vals i.val)
        ∃ re im : X → Y, ForcingJet J d₀ O O re price ∧ ForcingJet J d₀ O O im price ∧
          ∀ x ∈ O,
            U i.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
            V i.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
      RegisteredFineSlowMotion e J d₀ carrier
        (∑ i ∈ Finset.range (ℓ+1), U i) (∑ i ∈ Finset.range (ℓ+1), V i)
        guard h (h^(-(4*C*(par.β+par.η)))) := by
  intro C gain
  let unit := registeredFineValues fee 1 par.η gain initial
  let base := ∑ p : Fin (ℓ+1), solution p*unit p.val
  let A := 1 + (2:ℝ)^J*(2*freq)
  have na : 0 ≤ A := by unfold A; positivity
  let K := A*(P*base)
  have gap : (0:ℝ) < 3/160 := by norm_num
  have cut := fixedSourceThreshold_spec (abs_nonneg K) gap one_pos
  refine ⟨⟨_,cut.1⟩,?_⟩
  intro h hp small entered e chart U V d₀ short c ξ hf O guard op held target vals φ wave carrier jets
  let bill := fun i => solution i*h^(-par.η)*vals i.val
  let speed := P*∑ i, bill i
  obtain ⟨nn,re,im,left,right,rotate⟩ :=
    registered_fine_slow_sum (J:=J) e U V d₀ carrier bill P op jets
  refine ⟨O,A*speed,op,held,target,mul_nonneg na nn,?_,?_⟩
  · have discount : |K|*h^((3:ℝ)/160) ≤ 1 := by
      simpa only [one_mul,mul_one,pow_one,mul_comm] using
        cut.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl |K| (abs_nonneg _) le_rfl
    calc
      _ ≤ K*h^(-(1:ℝ)/160) := by
        unfold K speed
        rw [mul_assoc A,mul_assoc A,mul_assoc P,mul_assoc P]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (paid.fine_speed fee solution nf ns h initial hp small start).2 np) na
      _ ≤ |K|*h^(-(1:ℝ)/160) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hp.le _)
      _ = |K|*h^((3:ℝ)/160)*h^(-(1:ℝ)/40) := by
        rw [mul_assoc,← Real.rpow_add hp,
          show (3:ℝ)/160 + -(1:ℝ)/40 = -(1:ℝ)/160 by norm_num]
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) discount
  intro W tab i r s B opened sub phase l order
  have lower {f : X → Y} (jet : ForcingJet J d₀ O O f ((d₀:ℝ)^2*speed)) :
      ForcingJet (l+1) d₀ B B f ((d₀:ℝ)^2*speed) :=
    ⟨jet.smooth.mono sub,(jet.smooth.mono sub).of_le (by simp),jet.budget.2.1,
      fun j hj x hx => jet.budget.2.2 j (hj.trans order) x (sub hx)⟩
  have row := registered_fine_slow_table tab e chart i c d₀ ξ hf nn short opened (sub.trans target)
    re im (lower left) (lower right) phase (by rw [r,s]; exact fun x hx => rotate x (sub hx))
  have enough : (1+(2:ℝ)^l*(2*freq))*speed ≤ A*speed :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        ((Nat.le_succ _).trans order)) (by positivity))) nn
  exact ⟨row.1.increase enough,row.2.increase enough⟩

#print axioms RegisteredHermiteBudget.fine_slow_velocity

end RegisteredFineSlowRead

end RegisteredReadPaid
end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
