import CriticalEmbedding.SignedPencils.P03.NativeExactColumnElection
import CriticalEmbedding.SignedPencils.P04.RegisteredMarkedResidualJet

/-! # Physical restriction of an elected native residual -/

noncomputable section

set_option quotPrecheck false
namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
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
open SignedPencilScratch
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin («D».beforePulse+1))

variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi


local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Erase" => (31*n+9)/10
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Paid" => PaidMark n M lo hi

variable (sf : OldLine n → M → ℝ) (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))


variable {Reg Lab Donor Copy S F Y : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {q r s v d₁ p₁ : ℕ}
local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F Y n q r s v d₁ p₁
local notation "Jcost" => 13603*(Nat.sqrt n+1)

/-- A physical residual agrees on every stress once its actual
registered primitive columns agree with the original masked squares. -/
theorem registered_residual_eq_exact_columns {Label : Type*} [Fintype Label]
    (A : Data) (β : Label → Cov) (mask : Label → ℝ)
    (G : Label → Y) (hcol : ∀ h : Fin ((n+1).choose 2), registeredPrimitiveResidual A h =
      ∑ j, originalMaskedSquareEntry (terminalCovectorBasis A.primal) β mask j h • G j) :
    A.residual=(exactColumnResidual (terminalCovectorBasis A.primal) β mask G).toLinearMap := by
  classical
  let L := (exactColumnResidual (terminalCovectorBasis A.primal) β mask G).toLinearMap
  apply LinearMap.ext
  intro x
  have hx : ∑ h : Fin ((n+1).choose 2), x h • Pi.single h (1:ℝ)=x := by
    funext h
    simp [Finset.sum_apply,Pi.single_apply]
  have hsingle (h : Fin ((n+1).choose 2)) : A.residual (Pi.single h 1)=L (Pi.single h 1) :=
    (registeredPrimitiveResidual_single A h).trans ((hcol h).trans (exactColumnResidual_single _ _ _ _ h).symm)
  change A.residual x=L x
  calc
    _ = A.residual (∑ h, x h • Pi.single h (1:ℝ)) := congrArg A.residual hx.symm
    _ = L (∑ h, x h • Pi.single h (1:ℝ)) := by simp only [map_sum,map_smul,hsingle]
    _ = _ := congrArg L hx

/-- Only this material point must come from the carried window. The
election on independent torus marks is already complete. Its full model
residual restricts to exactly this registered stack. -/
theorem native_exact_registered_groups_at (T : Atlas) (i : T.ids) (a : Marks) (ha : a∈T.K i)
    (A : Data) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (G : OldLine n → Y)
    (term : nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha A.primal)
    (hheld : A.held=Rows T i a) (honto : Function.Surjective (Rows T i a)) :
    let db := terminalCovectorBasis A.primal
    let β := nativeChartTerminalLabel «D» raw z b (T.center i:M) db a.1
    let mask := nativeChartTerminalMask «D» (T.center i:M) sf ds a.1
    let B := Rows T i a
    (∀ h : Fin ((n+1).choose 2), registeredPrimitiveResidual A h=∑ j, originalMaskedSquareEntry db β mask j h • G j) →
    measuredSignedPatchConclusion (measuredHeldForms db B)
      (measuredHeldResidual db B ((exactColumnResidual db β mask G).toLinearMap.domRestrict B.ker))
      β mask n Jcost (n/20) Erase (n/20) →
    RegisteredSignedGroupPair A j β mask := by
  intro db β mask B hcol hm
  obtain ⟨hβ,hmask,_,inputs,indices,_,_,_,_,_⟩ := term
  have hR := registered_residual_eq_exact_columns A β mask G hcol
  have hp : measuredSignedPatchConclusion (measuredHeldForms db A.held)
      (measuredHeldResidual db A.held (A.residual.domRestrict A.held.ker)) β mask n Jcost (n/20) Erase (n/20) := by
    rwa [hheld,hR]
  have hall := registered_groups_of_measured_patch A j β mask Jcost (n/20) Erase (n/20)
    (hheld.symm ▸ honto) hp
  have hb := hheld.trans (nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i a ha)
  dsimp only [β,mask,db] at hall ⊢
  rw [hβ,hmask] at hall ⊢
  exact native_registered_signed_groups_at «D» raw z m ρ sf θ d ds b δ C code ε (T.decode i a) (T.center i)
    (T.K_point i a ha).1 A j hb inputs indices hall

end Actual
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_exact_registered_groups_at
