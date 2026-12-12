import CriticalEmbedding.SignedPencils.P04.RegisteredMarkedResidualJet
import CriticalEmbedding.SignedPencils.P04.RegisteredGraphResidualBudget

/-! # Physical optional columns on a registered material window

The optional inventory keeps all old labels. The formula uses the
two harmonic modes in the actual transported window and the elected
character on the native torus. Only the marked material point needs
to realize the independent torus coordinates.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Module Set Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.FiniteInstallationFamily CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalShapeBudget CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.Stress
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances InnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar
variable {n m k q rest s t p : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M] [T2Space M] [CompactSpace M]
private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hp : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hp)) :=
  Fintype.ofFinite _
local notation "IM" => 𝓘(ℝ,Eu n)
local notation "Modes" => (Fin 2 × Fin (count n))
variable {Ord Ax Site Donor Copy : Type*} [Fintype Donor] [Fintype Copy]

/-- All primitive residuals of the actual packet, including labels
with zero mask. The prescribed basis may be the local frame already
chosen for the simultaneous raw election. -/
theorem registered_carried_optional_primitive
    («D» : NativeInventory IM M n pos) (raw : «D».Inputs → M → ℝ) {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (foot : Eu n → M)
    {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)]
    [∀ x, CompleteSpace (Fib x)] (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (B : OldLine n → (x : Eu n) → Eu 4 →L[ℝ] Fib x)
    (base : FourPartData Ord (OldLabel n) Ax Modes Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × Fib x) →ₗᵢ[ℝ] Eu p) (recv : Ax → Fin (m+1))
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (basis : ∀ x, Eu rest ≃ₗᵢ[ℝ] Fib x)
    (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (y : Eu n) :
    let F := registeredElectedFourier «D» raw z T foot
    let four := registeredOptionalInventory «D» sf ds foot base
    ∀ w : Window (Register n) (Label four) Donor Copy n p p,
      w.main=carriedMainPacket (registeredFourSlotData F B) four L recv →
      (∀ i, axes y (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
        terminalWeakReader (L (w.point y)) (basis (w.point y) (EuclideanSpace.basisFun (Fin rest) ℝ i))) →
      let f := recipeTerminalFrame names data χ foot w.point axes accel
      ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
        (H : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ),
      let a := registeredNamedGroupData names order w f rows slots b H first y
      let x := w.point y
      let φ := fun j => installedOptionalScalar «D» raw z j ∘ foot
      let β := fun j => fderiv ℝ (φ j) x
      let mask := fun j => installedOptionalMask «D» sf ds j (foot x)
      let angle := fun j => ((φ j x / (w.scale:ℝ) : ℝ) : Real.Angle)
      let G := fun j => (basis x).symm (B j x (fourHarmonicAccelerationColumn (angle j)))
      ∀ h, registeredPrimitiveResidual a h = ∑ j : OldLine n,
        originalMaskedSquareEntry (terminalCovectorBasis b) β mask j h • G j := by
  intro F four w hw shared f rows slots b H first a x φ β mask angle G h
  have hv := registered_carried_weak_vector names order data χ foot axes accel (registeredFourSlotData F B)
    four L recv w hw basis y shared rows slots b H first h
  have full := registered_four_slot_vector F B four w y b basis h
  rw [← registeredPrimitiveResidual_single]
  refine hv.trans (full.trans ?_)
  have hφ (j : OldLine n) : F.read (F.residualRow j)=φ j :=
    registered_elected_residual_scalar «D» raw z T foot j
  let term := fun j : OldLine n => originalMaskedSquareEntry (terminalCovectorBasis b) β mask j h • G j
  change (∑ l : ↥four.residual, _) = ∑ j, term j
  calc
    _ = ∑ l : ↥four.residual, term l := by
      apply Finset.sum_congr rfl
      intro l _
      change originalMaskedSquareEntry (terminalCovectorBasis b)
        (fun j : ↥four.residual => fderiv ℝ (F.read (F.residualRow j)) x)
        (fun j : ↥four.residual => mask j) l h • (basis x).symm
          (B l x (fourHarmonicAccelerationColumn (((w.scale:ℝ)⁻¹ • F.read (F.residualRow l) x : ℝ) : Real.Angle))) = term l
      simp only [term,originalMaskedSquareEntry,β,G,angle,hφ,smul_eq_mul,div_eq_inv_mul]
    _ = ∑ j, term j := Finset.sum_coe_sort Finset.univ term

/-- Restrict the physical column sum to the chart and torus mark in the
elected finite atlas. The output is the original masked-square table
used by the signed group election. -/
theorem registered_optional_sum_at_paid_mark
    («D» : NativeInventory IM M n pos) (raw : «D».Inputs → M → ℝ) {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) {lo hi : ℝ}
    (T : NativeCompactMarkAtlas «D».atlas n lo hi) (i : T.ids)
    (a : HeldChartMark (Eu n) (n/20)) (ha : a∈T.K i) (scale : ℝ)
    (physical : (T.decode i a).2.1 = physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      scale (T.decode i a).1)
    {Fib : Eu n → Type*} (src : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (b : Basis (Fin n) ℝ (Eu n)) (x : Eu n) (hx : x=a.1)
    (V : OldLine n → Eu 4 →L[ℝ] Eu rest) :
    let c := (T.center i:M)
    let foot := (extChartAt IM c).symm
    let φ := fun j => installedOptionalScalar «D» raw z j ∘ foot
    let β := fun j => fderiv ℝ (φ j) x
    let mask := fun j => installedOptionalMask «D» sf ds j (foot x)
    let θ := fun j => ((φ j x/scale : ℝ) : Real.Angle)
    let β₀ := nativeChartTerminalLabel «D» raw z b c (terminalCovectorBasis b) a.1
    let mask₀ := nativeChartTerminalMask «D» c sf ds a.1
    ∀ h : Fin ((n+1).choose 2),
      (∑ j : OldLine n, originalMaskedSquareEntry (terminalCovectorBasis b) β mask j h •
        V j (fourHarmonicAccelerationColumn (θ j))) =
      ∑ j : OldLine n, originalMaskedSquareEntry (terminalCovectorBasis b) β₀ mask₀ j h •
        V j (nativeFiniteAccelerationRows z a j 0) := by
  subst x
  intro c foot φ β mask θ β₀ mask₀ h
  let F := registeredElectedFourier «D» raw z src foot
  have cov (j : OldLine n) : β j=β₀ j := by
    have he : F.read (F.residualRow j)=φ j := registered_elected_residual_scalar «D» raw z src foot j
    rw [show β j=fderiv ℝ (F.read (F.residualRow j)) a.1 from congrArg (fun g => fderiv ℝ g a.1) he.symm]
    exact registered_optional_chart_covector «D» raw z src b c a.1 j
  have hpoint : (T.decode i a).1=foot a.1 := (T.decode_values i a ha).1
  have eqAngle (j : OldLine n) : nativeFiniteMarkedAngle z a j=θ j := by
    simpa only [hpoint,θ,φ,Function.comp_apply] using native_finite_acceleration_material_angle «D» z raw T i a ha scale physical j
  apply Finset.sum_congr rfl
  intro j _
  change originalMaskedSquareEntry (terminalCovectorBasis b) β mask j h • _ =
    originalMaskedSquareEntry (terminalCovectorBasis b) β₀ mask₀ j h • V j (fourHarmonicAccelerationColumn (nativeFiniteMarkedAngle z a j))
  rw [show β=β₀ from funext cov,eqAngle] <;> rfl

/-- The same registered datum and the same graph-fiber coordinates give
the primitive table required by the signed election at the physical mark. -/
theorem registered_carried_native_primitive_at
    («D» : NativeInventory IM M n pos) (raw : «D».Inputs → M → ℝ) {Nmin : Fin 2 → ℕ}
    (z : NativeInteger n pos Nmin) (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) {lo hi : ℝ}
    (atlas : NativeCompactMarkAtlas «D».atlas n lo hi) (i : atlas.ids)
    (a₀ : HeldChartMark (Eu n) (n/20)) (ha : a₀∈atlas.K i)
    {Fib : Eu n → Type*} [∀ x, NormedAddCommGroup (Fib x)] [∀ x, InnerProductSpace ℝ (Fib x)]
    [∀ x, CompleteSpace (Fib x)] (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (B : OldLine n → (x : Eu n) → Eu 4 →L[ℝ] Fib x)
    (base : FourPartData Ord (OldLabel n) Ax Modes Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × Fib x) →ₗᵢ[ℝ] Eu p) (recv : Ax → Fin (m+1))
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin rest)) (order : Fin (verticalSlotCount n) ≃ Fin (m+1))
    (data : Recipe M m k) (χ : Fin m → M → ℝ) (basis : ∀ x, Eu rest ≃ₗᵢ[ℝ] Fib x)
    (axes : Eu n → Eu q →ₗᵢ[ℝ] Eu p) (accel : M → Eu p) (y : Eu n) :
    let foot := (extChartAt IM (atlas.center i:M)).symm
    let F := registeredElectedFourier «D» raw z T foot
    let four := registeredOptionalInventory «D» sf ds foot base
    ∀ w : Window (Register n) (Label four) Donor Copy n p p,
      w.main=carriedMainPacket (registeredFourSlotData F B) four L recv →
      (∀ i, axes y (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
        terminalWeakReader (L (w.point y)) (basis (w.point y) (EuclideanSpace.basisFun (Fin rest) ℝ i))) →
      w.point y=a₀.1 →
      (atlas.decode i a₀).2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
        (w.scale:ℝ) (atlas.decode i a₀).1 →
      let f := recipeTerminalFrame names data χ foot w.point axes accel
      ∀ (rows : OrdinaryFramePosition f → Fin m) (slots : Fin m → Fin s) (b : Basis (Fin n) ℝ (Eu n))
        (H : Eu n → Matrix (Fin n) (Fin t) ℝ) (first : Fin s → Fin t → ℝ),
      let a := registeredNamedGroupData names order w f rows slots b H first y
      let x := w.point y
      let db := terminalCovectorBasis b
      let β := nativeChartTerminalLabel «D» raw z b (atlas.center i:M) db a₀.1
      let mask := nativeChartTerminalMask «D» (atlas.center i:M) sf ds a₀.1
      let G := fun j => (basis x).symm (B j x (nativeFiniteAccelerationRows z a₀ j 0))
      ∀ h, registeredPrimitiveResidual a h = ∑ j : OldLine n, originalMaskedSquareEntry db β mask j h • G j := by
  intro foot F four w hw shared point physical f rows slots b H first a x db β mask G h
  let C : OldLine n → Eu 4 →L[ℝ] Eu rest := fun j => (basis x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (B j x)
  exact (registered_carried_optional_primitive «D» raw z sf ds foot T B base L recv names order data χ basis
    axes accel y w hw shared rows slots b H first h).trans
    (registered_optional_sum_at_paid_mark «D» raw z sf ds atlas i a₀ ha (w.scale:ℝ) physical T b x point C h)

end CriticalEmbedding.SignedPencils.P04
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_optional_primitive
#print axioms CriticalEmbedding.SignedPencils.P04.registered_optional_sum_at_paid_mark
#print axioms CriticalEmbedding.SignedPencils.P04.registered_carried_native_primitive_at
