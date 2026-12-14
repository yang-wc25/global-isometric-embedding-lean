import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Feedback.CarrierDifference
import CriticalEmbedding.Feedback.FineVelocity
import CriticalEmbedding.Feedback.FineCellPositions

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

section RegisteredFineSharpVelocity
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 72000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

/-- The old threshold also works when the sharper quote is installed as
the actual price. The count is paid only once, together with one loss. -/
theorem RegisteredHermiteBudget.fine_sharp_count
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree)
    (K : ℝ) :
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d)
      (fun _ => power)) : ℝ)
    let cap := fixedSourceThreshold |K| ((3:ℝ)/160) 1
    0 < cap ∧ ∀ h : ℝ, 0 < h → h ≤ cap →
      K*h^(-par.η)*h^(-(4*C*(par.β+par.η))) ≤ h^(-(1:ℝ)/40) := by
  intro C cap
  have cut := fixedSourceThreshold_spec (abs_nonneg K) (by norm_num : (0:ℝ) < 3/160) one_pos
  refine ⟨cut.1,?_⟩
  intro h hp entered
  have small : h ≤ 1 := entered.trans cut.2.1.le
  have count : h^(-par.η)*h^(-(4*C*(par.β+par.η))) ≤ h^(-(1:ℝ)/160) := by
    have bill := paid.product (fun _ => 1) (fun _ => 0) h 1 1 hp small zero_le_one
      (fun _ => le_rfl) (fun _ => Nat.zero_le _) (by
        intro _ b
        simp only [one_pow,one_mul]
        rw [← Real.rpow_zero h]
        exact Real.rpow_le_rpow_of_exponent_ge hp small
          (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le))) (by omega)
    simpa only [one_pow,Finset.prod_const_one,one_mul,pow_one] using bill
  have discount : |K|*h^((3:ℝ)/160) ≤ 1 := by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      cut.2.2 h 1 hp entered one_pos le_rfl 1 le_rfl |K| (abs_nonneg _) le_rfl
  rw [mul_assoc]
  calc
    _ ≤ |K|*h^(-(1:ℝ)/160) :=
      mul_le_mul (le_abs_self K) count
        (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)) (abs_nonneg _)
    _ = |K|*h^((3:ℝ)/160)*h^(-(1:ℝ)/40) := by
      rw [mul_assoc,← Real.rpow_add hp,
        show (3:ℝ)/160 + -(1:ℝ)/40 = -(1:ℝ)/160 by norm_num]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) discount

#print axioms RegisteredHermiteBudget.fine_sharp_count

/-- Every actual visit has a successor rectangle. Only the terminal
remainder needs the output order without the extra moments. -/
theorem registered_fine_visit_order (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) (p : Fin (ℓ+1)) :
    let extra := registeredPrimarySectionSlots ids
    let grade := fun i => registeredPrimaryOrder ids extra N J (ℓ+1-i)
    let need := registeredPrimaryOrder ids extra N J (ℓ+1+1)
    J+N ≤ grade p.val ∧ grade p.val+1 ≤ need := by
  intro extra grade need
  have all := (registered_primary_profile_orders ids N J (ℓ+1)).2.1
  have step : grade (p.val+1)+N ≤ grade p.val :=
    ((registered_primary_orders ids extra N J (ℓ+1)).2.2 p.val p.isLt).2.2.1
  exact ⟨(Nat.add_le_add_right (all (p.val+1)).1 N).trans step,(all p.val).2⟩

#print axioms registered_fine_visit_order

/-- The first rectangle sees the whole chain of radial losses. -/
theorem registered_fine_reserve_depth (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (J ℓ : ℕ) : J + 7*ℓ ≤ registeredPrimaryReserve ids 7 J ℓ := by
  let extra := registeredPrimarySectionSlots ids
  let grade := fun i => registeredPrimaryOrder ids extra 7 J i
  have high (i : ℕ) : J+7*i ≤ grade i := by
    induction i with
    | zero => simp [grade,registeredPrimaryOrder]
    | succ i ih =>
      have step := ((registered_primary_orders ids extra 7 J (i+1)).2.2 0
        (Nat.succ_pos i)).2.2.1
      have add : grade i + 7 ≤ grade (i+1) := by
        simpa only [grade,Nat.sub_zero,Nat.add_sub_cancel] using step
      omega
  let rect := registeredPrimaryRectangles ids 7 J ℓ
  have mem : (grade ℓ,grade ℓ+1) ∈ rect 0 :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have fst : grade ℓ ≤ (rect 0).sup Prod.fst := Finset.le_sup (f:=Prod.fst) mem
  exact (high ℓ).trans (fst.trans (Finset.single_le_sum
    (f:=fun i => (rect i).sup Prod.fst) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)))

#print axioms registered_fine_reserve_depth

/-- The early radial reserve and the later Gaussian moment count use
the same positive beta. In particular every source order is funded. -/
theorem RegisteredHermiteBudget.fine_depth_paid
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J ℓ k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (paid : RegisteredHermiteBudget ids 7 J ℓ par d power a material degree) :
    let K := registeredPrimaryReserve ids 7 J ℓ
    let N := registeredFineMoments par
    J + 7*ℓ ≤ K ∧ K < N ∧ J+7*ℓ+1 ≤ N := by
  intro K N
  have reserve : (K:ℝ)*par.β < par.η := paid.2.2.2.2.1
  have margin : par.η ≤ physicalFeedbackMargin k/4 :=
    (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
        par.determinant_loss
  have gain : par.η ≤ 7*(blockExponent k/5120) := by
    unfold physicalFeedbackMargin at margin
    linarith only [margin,blockExponent_pos k]
  have actual : (K:ℝ)*par.β < (N:ℝ)*par.β :=
    (reserve.trans_le gain).trans (registered_fine_moments par)
  have late : K < N := Nat.cast_lt.mp (lt_of_mul_lt_mul_right actual par.beta_pos.le)
  have first : J+7*ℓ ≤ K := registered_fine_reserve_depth ids J ℓ
  exact ⟨first,late,Nat.succ_le_of_lt (first.trans_lt late)⟩

#print axioms RegisteredHermiteBudget.fine_depth_paid

/-- The first source attains the uniform order. The final unit is the
derivative used to read a velocity. -/
theorem registered_fine_sharp_order_eq (grade depth : ℕ) :
    quarticFeedbackSourceOrder grade depth 0 = quarticFeedbackOrder grade depth ∧
    quarticFeedbackOrder grade depth + 1 =
      quarticFeedbackBase grade depth 0 + 3 + (depth + 1) := by
  have first : quarticFeedbackSourceOrder grade depth 0 = quarticFeedbackOrder grade depth :=
    (quarticFeedbackSourceOrder_values grade depth).1
  refine ⟨first, ?_⟩
  exact (congrArg Nat.succ first.symm).trans
    (Nat.add_assoc (quarticFeedbackBase grade depth 0 + 3) depth 1)

#print axioms registered_fine_sharp_order_eq

theorem registered_fine_sharp_sources (grade depth : ℕ) :
    ∀ i : Fin 3, quarticFeedbackSourceOrder grade depth i + 1 ≤
      quarticFeedbackBase grade depth 0 + 3 + (depth + 1) := by
  intro i
  rw [← (registered_fine_sharp_order_eq grade depth).2]
  exact Nat.succ_le_succ (quarticFeedbackSourceOrder_le grade depth i)

#print axioms registered_fine_sharp_sources

/-- All three source reads fit the actual visits, including the extra
derivative to pass from a position to its velocity. -/
theorem RegisteredHermiteBudget.fine_all_sources
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {k : ℕ} {par : PhysicalFeedbackParameters n k}
    {d : ℕ} {power : Pos} {a material degree : ℕ}
    (grade depth : ℕ)
    (paid : RegisteredHermiteBudget ids 7 (quarticFeedbackBase grade depth 0+3)
      (2*depth+1) par d power a material degree) :
    let J := quarticFeedbackBase grade depth 0+3
    let N := registeredFineMoments par
    let slots := registeredFineSlots ids
    let extra := registeredPrimarySectionSlots slots
    let level := fun i => registeredPrimaryOrder slots extra N J (2*depth+1+1-i)
    let need := registeredPrimaryOrder slots extra N J (2*depth+1+1+1)
    depth+1 ≤ N ∧ quarticFeedbackOrder grade depth+1 ≤ J+N ∧
    (∀ i : Fin 3, quarticFeedbackSourceOrder grade depth i+1 ≤ J+N) ∧
    ∀ p : Fin (2*depth+1+1), J+N ≤ level p.val ∧ level p.val+1 ≤ need := by
  intro J N slots extra level need
  have spare : J+7*(2*depth+1)+1 ≤ N := paid.fine_depth_paid.2.2
  have gap : depth+1 ≤ N := by omega
  have limit : quarticFeedbackOrder grade depth+1 ≤ J+N :=
    (registered_fine_sharp_order_eq grade depth).2.le.trans (Nat.add_le_add_left gap J)
  exact ⟨gap,limit,fun i => (Nat.succ_le_succ
    (quarticFeedbackSourceOrder_le grade depth i)).trans limit,
    registered_fine_visit_order slots N J (2*depth+1)⟩

#print axioms RegisteredHermiteBudget.fine_all_sources

end RegisteredFineSharpVelocity

/-- The price is common to the selected band and is chosen before
querying a cell or a mark. The open set may depend on the cell. -/
def RegisteredFineSharpClock (e : OpenPartialHomeomorph M X)
    (J : ℕ) (d₀ : Pos) (carrier : X → ℂ) (U V : M → Y) (guard : Set X) (price : ℝ) : Prop :=
  ∃ O : Set X, IsOpen O ∧ guard ⊆ O ∧ O ⊆ e.target ∧ 0 ≤ price ∧
    ∀ {W : QuarticWeight n M} (tab : WeightCarrierTable W) (i : Fin W.count),
      W.realField i = U → W.imagField i = V →
      ∀ {B : Set X}, IsOpen B → B ⊆ O → EqOn (tab.phase i) carrier B →
      ∀ k : ℕ, k+1 ≤ J →
      ForcingJet k d₀ B B (fun x => (fullIntegerVelocityOperators tab e x (some i)).1) price ∧
      ForcingJet k d₀ B B (fun x => (fullIntegerVelocityOperators tab e x (some i)).2) price

#print axioms RegisteredFineSharpClock

end RegisteredFineSlowRead

end RegisteredReadPaid
end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
