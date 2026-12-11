import CriticalEmbedding.Coefficients.FullEnergyDiscriminant
import CriticalEmbedding.Coefficients.PhysicalMarkedChartChange
import CriticalEmbedding.Coefficients.MarkedNormalFrameReading

/-!
# The full energy-sphere and polynomial equation in its marked determinant

The energy and polynomial variables give one intrinsic functional on
the recorded projective line and the actual held kernel. Its coordinates
are the original nominated rows on the entire hemisphere chart.
At the center, the determinant is taken with the derivative of precisely
these rows, first in the full space and then with polynomial fixed.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private theorem energy_fixed_second_derivative {P Q Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : P × Q → Y) (x : P) (u : Q) (hF : DifferentiableAt ℝ F (x,u)) :
    fderiv ℝ (fun t : P => F (t,u)) x =
      (fderiv ℝ F (x,u)).comp (ContinuousLinearMap.inl ℝ P Q) := by
  exact (HasFDerivAt.comp (𝕜 := ℝ) (f := fun t : P => (t,u)) (g := F) x
    hF.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) x u)).fderiv

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,Subtype.val s) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (f := f) (lo := lo) (hi := hi) x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

variable (R : OldLine n → ℝ) (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
local notation "Tg" => EnergyTangentProduct (Subtype.val a)
local notation "Par" => (Tg × Pol)
variable (basis : Module.Basis (Fin (n-1)) ℝ (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) (pivot : Fin (n-1))

local notation "Marks" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
local notation "Eqn" => spherePolynomialEquation (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a basis pivot

open IncidenceOrientation ResidualMarkedSplitting MarkedNormalFrameReading
local notation:max "L₀" k:arg => markLine (SparseIntegerCharacters.oldRows z) k
local notation "width" => Fin (2*n-1)
local notation "ι" => Fin (n/20+(n-1-1))
local notation "κ" => Fin (n+1-n/20)
local notation "ephys" => originalStressFrame b x x (mem_extChartAt_source (I := I₀) x)

/-- Both independent energy and arbitrary polynomial enter the very
same original compression. -/
def energyEquationFiber (B : HostCoeffs) (u : Pol) (k : Marks) : equationFiber (SparseIntegerCharacters.oldRows z) K k :=
  let L : K k.val.1 →ₗ[ℝ] Nrm x := fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c B u k.val.1
  { toFun := fun l => ((innerSL ℝ (l:Nrm x)).toLinearMap).comp L
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro Q
      change inner ℝ ((v : Nrm x) + (w : Nrm x)) (L Q) =
        inner ℝ (v : Nrm x) (L Q) + inner ℝ (w : Nrm x) (L Q)
      exact inner_add_left _ _ _
    map_smul' := by
      intro t v
      apply LinearMap.ext
      intro Q
      change inner ℝ (t • (v : Nrm x)) (L Q) = t • inner ℝ (v : Nrm x) (L Q)
      exact real_inner_smul_left _ _ _ }

local notation "physical" => energyEquationFiber (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

theorem energyEquationFiber_value (B : HostCoeffs) (u : Pol) (k : Marks) (l : L₀ k) (Q : K k.val.1) :
    physical B u k l Q=inner ℝ (l:Nrm x)
      (originalFourierResidual (I := I₀) (M := M) (n := n) «D» raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) k.val.1 Q.val+
        angularPolynomialValue c u k.val.1 Q.val) := rfl

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))

include hf in
theorem energy_equation_coordinates (fr : Fr) (t : Par) (k : Model) (m₀ : Marks)
    (eq : chartMark (SparseIntegerCharacters.oldRows z) basis pivot k=m₀) (W : Basis width ℝ (K m₀.val.1))
    (actual : ∀ i,(W i : Old x)=ephys (fr i (yAt k.1))) :
    equationAtRecord (SparseIntegerCharacters.oldRows z) K basis pivot k m₀ eq W
      (physical (energyHemisphereFamily R a.val t.1) t.2 m₀)=Eqn fr (t,k) := by
  subst m₀
  let B := energyHemisphereFamily R a.val t.1
  let A := fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)
  have coeff : (fun i => fourEnergyColumns (A i))=B := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
  funext j
  change chartEquationEquiv (SparseIntegerCharacters.oldRows z) basis pivot k K W (physical B t.2 _) j=_
  rw [chartEquation_value,energyEquationFiber_value,actual]
  have full := originalNominated_entry (M := M) (n := n) (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b hf fr k.1 (chartLeft basis pivot k.2) A t.2 j
  rw [coeff] at full
  exact full.symm

variable (fr : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n)
  (u : J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (k : ProjectorModel n (n-1))
  («G» : RegularProjectionGerm
    (spherePolynomialEquation (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a basis pivot fr)
    (0,u) k)

def centerMarkDerivative := fderiv ℝ (fun z₀ => Eqn fr ((0,u),z₀)) k
local notation "B₀" => centerMarkDerivative (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a basis pivot fr u k

theorem centerMarkRegular : Bijective («G».read.comp B₀) := by
  have iden : «G».read.comp B₀=ContinuousLinearMap.id ℝ Model :=
    ContinuousLinearMap.ext fun v => «G».read_mark_derivative v
  rw [iden]
  exact Function.bijective_id

local notation "valid" => centerMarkRegular (f := f) (lo := lo) (hi := hi) «D» raw z sf ds x s c b R a basis pivot fr u k «G»
local notation "dim₀" => Module.finrank ℝ «G».read.toLinearMap.ker=n+1-n/20

def energyNormalCoefficient (m₀ : Marks) (eq : chartMark (SparseIntegerCharacters.oldRows z) basis pivot k=m₀)
    (W : Basis width ℝ (K m₀.val.1)) (dim : dim₀) :
    markOrientation (SparseIntegerCharacters.oldRows z) K ι κ m₀ ≃+ OrientationLattice κ «G».read.toLinearMap.ker :=
  let t := tangentAtRecord (SparseIntegerCharacters.oldRows z) basis pivot k m₀ eq
  let D₀ := equationAtRecord (SparseIntegerCharacters.oldRows z) K basis pivot k m₀ eq W
  let z₀ := (Module.finBasis ℝ Model).reindex (finCongr (projector_model_dimension n (n-1)))
  let r₀ := (Module.finBasis ℝ «G».read.toLinearMap.ker).reindex (finCongr dim)
  (relativeTransport («ι» := ι) («κ» := κ)
      (U := tangentFiber (SparseIntegerCharacters.oldRows z) m₀)
      (V := equationFiber (SparseIntegerCharacters.oldRows z) K m₀)
      (X := Model) (Y := Fin (2*n-1) → ℝ) t.symm D₀).trans (determinant «G».read B₀ valid z₀ r₀)

theorem energyNormalCoefficient_read (m₀ : Marks) (eq : chartMark (SparseIntegerCharacters.oldRows z) basis pivot k=m₀)
    (W : Basis width ℝ (K m₀.val.1)) (dim : dim₀)
    (v : markOrientation (SparseIntegerCharacters.oldRows z) K ι κ m₀) :
    let z₀ := (Module.finBasis ℝ Model).reindex (finCongr (projector_model_dimension n (n-1)))
    let r₀ := (Module.finBasis ℝ «G».read.toLinearMap.ker).reindex (finCongr dim)
    let t := tangentAtRecord (SparseIntegerCharacters.oldRows z) basis pivot k m₀ eq
    let D₀ := equationAtRecord (SparseIntegerCharacters.oldRows z) K basis pivot k m₀ eq W
    (energyNormalCoefficient (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R a basis pivot fr u k «G» m₀ eq W dim v).val r₀=
      v.val (z₀.map t,(visible «G».read B₀ valid z₀ r₀).map D₀.symm) := by
  intro z₀ r₀ t D₀
  exact read_visible «G».read B₀ valid z₀ r₀ (relativeTransport («ι» := ι) («κ» := κ)
      (U := tangentFiber (SparseIntegerCharacters.oldRows z) m₀)
      (V := equationFiber (SparseIntegerCharacters.oldRows z) K m₀)
      (X := Model) (Y := Fin (2*n-1) → ℝ) t.symm D₀ v)

/-- The two true parameter sources have the same marked quotient at
the central sphere and polynomial. The fixed polynomial leaves the
mark derivative and the held equation coordinates unchanged. -/
theorem energy_normal_derivatives (v : Par) (w : Tg) :
    trueQuotient «G».read B₀ valid
        ((B₀).toLinearMap.range.mkQ (fderiv ℝ (fun p => Eqn fr (p,k)) (0,u) v))=
        fderiv ℝ «G».residual (0,u) v ∧
      trueQuotient «G».read B₀ valid
        ((B₀).toLinearMap.range.mkQ (fderiv ℝ (fun t : Tg => Eqn fr ((t,u),k)) 0 w))=
        fderiv ℝ (fun t : Tg => «G».residual (t,u)) 0 w := by
  have mv : «G».mark (0,u)=k := «G».mark_at
  have regular : Bijective («G».read.comp (fderiv ℝ (fun v => Eqn fr ((0,u),v)) («G».mark (0,u)))) := by
    rw [mv]; exact valid
  have all := residual_on_quotient (Eqn fr) «G».mark «G».read «G».residual (0,u)
    (by rw [mv]; exact «G».section_smooth.differentiableAt (by simp))
    («G».mark_smooth.differentiableAt (by simp)) («G».residual_smooth.differentiableAt (by simp)) «G».equation_on_graph regular
  revert regular all
  rw [mv]
  intro regular all
  refine ⟨all v,?_⟩
  let inc : Tg →L[ℝ] Par := ContinuousLinearMap.inl ℝ Tg Pol
  have dsect : DifferentiableAt ℝ (fun p : Par => Eqn fr (p,k)) (0,u) :=
    differentiableAt_fixed_mark (F := Eqn fr) (p := ((0,u) : Par)) (q := k)
      («G».section_smooth.differentiableAt (by simp))
  have hs₁ : fderiv ℝ (fun t : Tg => Eqn fr ((t,u),k)) 0 =
      (fderiv ℝ (fun p : Par => Eqn fr (p,k)) (0,u)).comp inc :=
    energy_fixed_second_derivative (P := Tg) (Q := Pol)
      (fun p : Par => Eqn fr (p,k)) 0 u dsect
  have hs₂ : fderiv ℝ (fun t : Tg => «G».residual (t,u)) 0 =
      (fderiv ℝ «G».residual (0,u)).comp inc :=
    energy_fixed_second_derivative (P := Tg) (Q := Pol) «G».residual 0 u
      («G».residual_smooth.differentiableAt (by simp))
  rw [hs₁,hs₂]
  exact all (w,0)

#print axioms energyEquationFiber
#print axioms energyEquationFiber_value
#print axioms energy_equation_coordinates
#print axioms centerMarkDerivative
#print axioms centerMarkRegular
#print axioms energyNormalCoefficient
#print axioms energyNormalCoefficient_read
#print axioms energy_normal_derivatives

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

