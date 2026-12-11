import CriticalEmbedding.SignedPencils.P04.RegisteredResidualCoordinates
import CriticalEmbedding.SignedPencils.P04.RegisteredElectedResidualFields
import CriticalEmbedding.SignedPencils.P03.NativeFiniteNormalReadings

/-! # The original residual on every independent torus mark

On the prescribed finite atlas the original primitive column is a
linear observer of the same ambient normal spray. The family extends
through all torus values, and its angular slot is the elected integer
character on each core. Physical marks use the original packet angle.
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

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {pos : 0<n} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance (h : ℕ) : Fintype (RetainedPlanePoint h) := Fintype.ofFinite _
private local instance (h : ℕ) (hpos : 0<h) : Fintype (RetainedFlag (RetainedPlanePoint h) (oldRetainedLines h hpos)) :=
  Fintype.ofFinite _

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    IsClosed (symmetricSquareRelations X : Set (X ⊗[ℝ] X)) := Submodule.closed_of_finiteDimensional _

private local instance {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] :
    NormedAddCommGroup (SymmetricSquare X) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations X)

variable («D» : NativeInventory I M n pos) (raw : «D».Inputs → M → ℝ)
  {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Col" => (Eu 4 →L[ℝ] Eu N)

theorem registered_marked_original_residual_jet (sf : OldLine n → M → ℝ)
    (ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ E)
    (hr : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (raw i)) {lo hi : ℝ}
    (T : NativeCompactMarkAtlas «D».atlas n lo hi) (i : T.ids) (a : HeldChartMark E (n/20)) (ha : a∈T.K i)
    (f : M → Eu N) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → Col)
    (ν : Eu N →L[ℝ] V) (primal : Basis (Fin n) ℝ (Eu n)) (h : Fin ((n+1).choose 2)) :
    let Ω := referenceNormalSprayGlobalFamily (I:=I) f (Prod.fst : M × ℝ → M) R χ A
    let p := T.decode i a
    let hx := (T.K_point i a ha).1
    let slow := nativeFiniteSlowPoint «D» T i a
    let db := terminalCovectorBasis primal
    let β := nativeChartTerminalLabel «D» raw z b (T.center i:M) db a.1
    let mask := nativeChartTerminalMask «D» (T.center i:M) sf ds a.1
    let dir := fun j => nativeFiniteAccelerationRows z a j 0
    let score := fun j => originalMaskedSquareEntry db β mask j h
    let read := registeredRawResidualRead ν dir score
    let field := fun q : OldLine n → Col => Ω q slow
    let col := fun q : OldLine n → Col => NativeStress.residualPrimitiveColumn «D» raw z sf ds b hx
      (fun j => (ν.comp (Ω q slow j)).toLinearMap) p.2.1 h
    col = read ∘ field ∧
      (((∀ j, 0 < R j slow) ∧ (∀ j, χ j slow = 1)) →
        HasFDerivAt col (read.comp (fderiv ℝ field 0)) 0 ∧
          ∀ Z : OldLine n → Col, (∀ j v, Z j v ∈ normalSpace (I:=I) f slow.1) →
            (∀ j, (∑ k : Fin 4, ⟪A j slow (EuclideanSpace.single k 1),Z j (EuclideanSpace.single k 1)⟫_ℝ) = 0) →
            fderiv ℝ col 0 Z = ∑ j, score j • ν (Z j (dir j))) := by
  intro Ω p hx slow db β mask dir score read field col
  have same : col = read ∘ field := by
    funext q
    rw [Function.comp_apply,show read (field q) = _ from registeredRawResidualRead_apply ν dir score (field q)]
    exact (native_finite_original_residual_primitive «D» z raw sf ds b hr db T i a ha
      (fun j => (ν.comp (Ω q slow j)).toLinearMap) h).symm
  refine ⟨same,?_⟩
  rintro ⟨positive,plateau⟩
  obtain ⟨hs,fix⟩ := referenceNormalSprayGlobalFamily_fderiv_fixes_normal_tangents (I:=I) f
    (Prod.fst : M × ℝ → M) R χ A slow positive plateau
  have jet : HasFDerivAt col (read.comp (fderiv ℝ field 0)) 0 := by
    rw [same]
    exact read.hasFDerivAt.comp 0 hs
  refine ⟨jet,?_⟩
  intro Z hn hrad
  rw [jet.fderiv,ContinuousLinearMap.comp_apply,show fderiv ℝ field 0 Z=Z from fix Z hn hrad]
  exact registeredRawResidualRead_apply ν dir score Z

section PhysicalRestriction

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace (Eu n) M₀] [IsManifold 𝓘(ℝ,Eu n) ∞ M₀]
    [T2Space M₀] [CompactSpace M₀]

/-- Restriction of the independent-angle model to the actual terminal
torus. Its left-hand side is the first-column expression obtained from
the carried registered packet, evaluated in the supplied normal reader. -/
theorem registered_original_residual_on_material_core («D» : NativeInventory 𝓘(ℝ,Eu n) M₀ n pos)
    (raw : «D».Inputs → M₀ → ℝ) {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin)
    (sf : OldLine n → M₀ → ℝ) (ds : RetainedSite n («D».beforePulse+1) → M₀ → ℝ)
    (b : Basis (Fin n) ℝ (Eu n)) (hr : ∀ i, ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ) ∞ (raw i))
    {lo hi : ℝ} (atlas : NativeCompactMarkAtlas «D».atlas n lo hi) (i : atlas.ids)
    (a : HeldChartMark (Eu n) (n/20)) (ha : a∈atlas.K i) (scale : ℝ)
    (physical : (atlas.decode i a).2.1 = physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw)
      scale (atlas.decode i a).1)
    {Fib : Eu n → Type*} (src : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) (Eu n) Fib)
    (C : OldLine n → Eu 4 →L[ℝ] V) (h : Fin ((n+1).choose 2)) :
    let p := atlas.decode i a
    let hx := (atlas.K_point i a ha).1
    let foot := (extChartAt 𝓘(ℝ,Eu n) (atlas.center i:M₀)).symm
    let F := registeredElectedFourier «D» raw z src foot
    let φ := fun j => F.read (F.residualRow j)
    let β := fun j => fderiv ℝ (φ j) a.1
    let mask := fun j => installedOptionalMask «D» sf ds j (foot a.1)
    let r := fun j => fourHarmonicAccelerationColumn ((φ j a.1 / scale : ℝ) : Real.Angle)
    (∑ j : OldLine n, originalMaskedSquareEntry (terminalCovectorBasis b) β mask j h • C j (r j)) =
      NativeStress.residualPrimitiveColumn «D» raw z sf ds b hx (fun j => (C j).toLinearMap) p.2.1 h := by
  intro p hx foot F φ β mask r
  let e := extChartAt 𝓘(ℝ,Eu n) (atlas.center i:M₀)
  have hxcoord : e p.1 = a.1 := (atlas.K_point i a ha).2.1
  have point : foot a.1 = p.1 := hxcoord ▸ e.left_inv hx
  have cov : β = nativeChartTerminalLabel «D» raw z b (atlas.center i:M₀) (terminalCovectorBasis b) a.1 :=
    funext fun j => registered_optional_chart_covector «D» raw z src b (atlas.center i:M₀) a.1 j
  have angular (j : OldLine n) : r j = nativeFiniteAccelerationRows z a j 0 := by
    have hj := native_finite_acceleration_material_angle «D» z raw atlas i a ha scale physical j
    change fourHarmonicAccelerationColumn ((F.read (F.residualRow j) a.1/scale : ℝ) : Real.Angle) =
      fourHarmonicAccelerationColumn (nativeFiniteMarkedAngle z a j)
    rw [registered_elected_residual_scalar «D» raw z src foot j,Function.comp_apply,point,hj]
  rw [cov]
  simp_rw [angular]
  exact native_finite_original_residual_primitive «D» z raw sf ds b hr (terminalCovectorBasis b)
    atlas i a ha (fun j => (C j).toLinearMap) h

end PhysicalRestriction

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.registered_marked_original_residual_jet
