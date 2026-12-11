import CriticalEmbedding.SignedPencils.P04.RegisteredElectedFourier

/-! # Native chart firsts of the registered scalar fields

A single linear identification gives the Euclidean chart used by the
packet and identifies its primal basis with the native material basis.
Applying the native chart derivative formula gives all finite primary
reads. It applies at the same point to each solved ordinary or pulse
scalar as well.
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
open CriticalEmbedding.Reference CriticalEmbedding.SignedPencils.P03
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

/-- The actual inverse material chart in model coordinates, preceded by
the fixed identification of the registered Euclidean chart. -/
def registeredMaterialChartMap (c : M) (L : Eu n ≃L[ℝ] E) : Eu n → M :=
  (extChartAt I c).symm ∘ L

/-- Compute the derivative of a genuine material scalar in this chart.
The two bases are linked by the one fixed linear map. -/
theorem registered_material_chart_first (c : M) (L : Eu n ≃L[ℝ] E)
    (b : Basis (Fin n) ℝ E) (x : Eu n) (hx : L x ∈ (extChartAt I c).target)
    (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) :
    let foot := registeredMaterialChartMap (I:=I) c L
    let primal := b.map L.symm.toLinearEquiv
    let physical := materialChartBasis b ((extChartAt I c).map_target hx)
    DifferentiableAt ℝ (g ∘ foot) x ∧ ∀ k, fderiv ℝ (g ∘ foot) x (primal k) =
      mvfderiv I g (foot x) (physical k) := by
  intro foot primal physical
  let e := extChartAt I c
  have hd : DifferentiableAt ℝ (g ∘ e.symm) (L x) :=
    (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn (L x) hx).contDiffAt
      ((isOpen_extChartAt_target (I:=I) c).mem_nhds hx)).differentiableAt (by simp)
  have hfun : g ∘ foot = (g ∘ e.symm) ∘ L := rfl
  rw [hfun]
  refine ⟨hd.comp x L.differentiableAt,?_⟩
  intro k
  rw [fderiv_comp x hd L.differentiableAt,L.fderiv]
  have bmap : L (primal k) = b k := L.apply_symm_apply _
  change fderiv ℝ (g ∘ e.symm) (L x) (L (primal k)) = _
  rw [bmap]
  have value := (materialChartBasis_first b (e.map_target hx) g hg k).symm
  dsimp only [foot,registeredMaterialChartMap,Function.comp_apply]
  have hrw : (extChartAt I c) (e.symm (L x)) = L x := e.right_inv hx
  rw [hrw] at value
  exact value

/-- The equalities consumed by each bank and receiver of the funded
held table. All three tests use the very same native raw array, chart,
point, terminal radius and pulse scalar. -/
theorem registered_elected_chart_primaries («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
    (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    {Fib : Eu n → Type*} (source : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (c : M) (L : Eu n ≃L[ℝ] E) (b : Basis (Fin n) ℝ E) (x : Eu n)
    (hx : L x ∈ (extChartAt I c).target) (s : ℝ) {lo hi : ℝ} (pulse : Icc lo hi)
    (a : Fin 2) (l : Fin (count n)) (h : Fin 2) :
    let foot := registeredMaterialChartMap (I:=I) c L
    let F := registeredElectedFourier «D» raw z source foot
    let φ := F.read (F.masterRow ((a,l),h.castSucc))
    let primal := b.map L.symm.toLinearEquiv
    let physical := materialChartBasis b ((extChartAt I c).map_target hx)
    let mark := registeredPhysicalPaidMark «D» raw (foot x) s pulse
    DifferentiableAt ℝ φ x ∧
      ((φ x/s : ℝ) : Real.Angle) = publicAngle (fundedTorusAxis n) z.elementary a l h mark.2.1 ∧
      ∀ k, fderiv ℝ φ x (primal k) = mvfderiv I (publicScalar (fundedTorusAxis n) z raw a l h) mark.1 (physical k) := by
  intro foot F φ primal physical mark
  let g := publicScalar (fundedTorusAxis n) z raw a l h
  have hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g := linearMaterialPotential_smooth _ _ (fun _ => hr _)
  obtain ⟨smooth,first⟩ := registered_material_chart_first c L b x hx g hg
  have eqn : φ = g ∘ foot := registered_elected_primary_scalar «D» raw z source foot a l h
  exact ⟨eqn.symm ▸ smooth,registered_elected_primary_angle «D» raw z source foot a l h x s pulse,
    fun k => by rw [eqn]; exact first k⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_material_chart_first
#print axioms CriticalEmbedding.SignedPencils.P04.registered_elected_chart_primaries
