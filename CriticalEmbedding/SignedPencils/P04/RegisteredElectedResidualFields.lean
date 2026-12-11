import CriticalEmbedding.SignedPencils.P04.RegisteredOriginalResidualColumns
import CriticalEmbedding.SignedPencils.P03.NativeFiniteAngularReadings

/-! # Elected residual labels and their genuine chart firsts

The original optional inventory determines both the integer character
and the material cutoff. The same restored Fourier datum used by the
held outputs reads that character on the whole material chart.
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
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

variable («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
  {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)

/-- Install every optional line, including the lines whose actual old
mask vanishes. The master inventory and its donor field are retained. -/
def registeredOptionalInventory {Ord Ax Mode Site : Type*} (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (foot : Eu n → M)
    (base : FourPartData Ord (OldLabel n) Ax Mode Site (Eu n)) :
    FourPartData Ord (OldLabel n) Ax Mode Site (Eu n) :=
  {base with residual := Finset.univ, residualMask := fun j x => installedOptionalMask «D» sf ds j (foot x)}

/-- The old register of the actual funded terminal array uses D's original
integer row, on the same slow functions as both public master blocks. -/
theorem registered_elected_residual_scalar {Fib : Eu n → Type*}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib) (foot : Eu n → M)
    (j : OldLabel n) :
    let F := registeredElectedFourier «D» raw z T foot
    F.read (F.residualRow j) = installedOptionalScalar «D» raw z j ∘ foot := by
  intro F
  funext x
  change dotProduct (fun k => (z.oldRows j k : ℝ)) (masterSlowMap (fundedTorusAxis n) raw (foot x)) = _
  exact (oldScalar_eq_integer_read (fundedTorusAxis n) z raw j (foot x)).symm

section Chart
variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀] [IsManifold 𝓘(ℝ,Eu n) ∞ M₀]
  [T2Space M₀] [CompactSpace M₀]

/-- The covector occurring in the registered square is the same object
as the reconstructed native optional character in the chart's own basis. -/
theorem registered_optional_chart_covector («D» : NativeInventory 𝓘(ℝ,Eu n) M₀ n pos)
    (raw : «D».Inputs → M₀ → ℝ) {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    {Fib : Eu n → Type*} (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (b : Basis (Fin n) ℝ (Eu n)) (center : M₀) (x : Eu n) (j : OldLabel n) :
    let foot := (extChartAt 𝓘(ℝ,Eu n) center).symm
    let F := registeredElectedFourier «D» raw z T foot
    fderiv ℝ (F.read (F.residualRow j)) x =
      nativeChartTerminalLabel «D» raw z b center (terminalCovectorBasis b) x j := by
  intro foot F
  rw [registered_elected_residual_scalar «D» raw z T foot j]
  apply (terminalCovectorBasis b).equivFun.injective
  rw [nativeChartTerminalLabel_coordinates]
  funext i
  exact terminalCovectorBasis_apply b _ i

/-- The native chart hypotheses for both covector slots and the original
mask follow from the elected slow fields at every interior material point. -/
theorem registered_optional_chart_regularity («D» : NativeInventory 𝓘(ℝ,Eu n) M₀ n pos)
    (raw : «D».Inputs → M₀ → ℝ) {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (hr : ∀ i, ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ) ∞ (raw i))
    (sf : OldLine n → M₀ → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M₀ → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ) ∞ (sf i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ) ∞ (ds i))
    {Fib : Eu n → Type*} (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (center : M₀) (x : Eu n) (hx : x ∈ (extChartAt 𝓘(ℝ,Eu n) center).target) (j : OldLabel n) :
    let foot := (extChartAt 𝓘(ℝ,Eu n) center).symm
    let F := registeredElectedFourier «D» raw z T foot
    let φ := F.read (F.residualRow j)
    DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (fderiv ℝ φ) x ∧
      DifferentiableAt ℝ (installedOptionalMask «D» sf ds j ∘ foot) x := by
  intro foot F φ
  let e := extChartAt 𝓘(ℝ,Eu n) center
  have op : IsOpen e.target := isOpen_extChartAt_target center
  have hφ : ContDiffOn ℝ ∞ φ e.target := by
    rw [show φ = installedOptionalScalar «D» raw z j ∘ foot from registered_elected_residual_scalar «D» raw z T foot j]
    exact ((installedOptionalScalar_smooth «D» raw z hr j).comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn
  have hmask : ContDiffOn ℝ ∞ (installedOptionalMask «D» sf ds j ∘ foot) e.target :=
    ((installedOptionalMask_smooth «D» sf ds hf hd j).comp_contMDiffOn (contMDiffOn_extChartAt_symm center)).contDiffOn
  exact ⟨(hφ.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp),
    ((hφ.fderiv_of_isOpen op (by simp) : ContDiffOn ℝ ∞ (fderiv ℝ φ) e.target).contDiffAt
      (op.mem_nhds hx)).differentiableAt (by simp),(hmask.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)⟩

end Chart

/-- A single angular core contains the physical phases of the entire
elected Fourier inventory simultaneously, at the original pulse and width. -/
theorem registered_optional_phase_cover {Fib : Eu n → Type*}
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (foot : Eu n → M) {lo hi : ℝ} (atlas : NativeCompactMarkAtlas «D».atlas n lo hi)
    (x : Eu n) (scale : ℝ) (pulse : Icc lo hi) :
    let F := registeredElectedFourier «D» raw z T foot
    ∃ (i : atlas.ids) (y : HeldChartMark E (n/20)), y∈atlas.K i ∧
      atlas.decode i y = registeredPhysicalPaidMark «D» raw (foot x) scale pulse ∧
      ∀ j, nativeFiniteMarkedAngle z y j = ((F.read (F.residualRow j) x / scale : ℝ) : Real.Angle) := by
  intro F
  obtain ⟨i,y,mem,atMark,angles⟩ := native_finite_acceleration_material_cover «D» z raw atlas (foot x) scale pulse
  refine ⟨i,y,mem,atMark,?_⟩
  intro j
  rw [registered_elected_residual_scalar «D» raw z T foot j]
  exact angles j

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_optional_chart_covector
#print axioms CriticalEmbedding.SignedPencils.P04.registered_optional_phase_cover
