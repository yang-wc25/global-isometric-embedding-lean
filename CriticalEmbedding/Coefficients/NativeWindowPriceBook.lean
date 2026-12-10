import CriticalEmbedding.Coefficients.NativeFourierElection
import CriticalEmbedding.Incidence.CoupledQuintuplePayment
import CriticalEmbedding.Installation.TerminalMetricBudget

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Filter Bundle Manifold GlobalEmbedding.Paper
open Installation Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))
private abbrev OldWidth := {r : ℝ // 0<r}

open Coefficients Coefficients.FlagStarRows Coefficients.Continuation
open Coefficients.DenseRewrittenFunding Coefficients.DenseFundedCharacters
open Incidence Incidence.FundedGraph Incidence.FundedInventory Incidence.MasterGroup
open Incidence.OldRows Incidence.OldClassification Incidence.DetectorElection
open Incidence.PhysicalRegister Incidence.FundedBaseline Incidence.SharpBaseline
open Installation.ElectedHarmonics Matrix
open scoped AtlasParameterInstances

private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable {n d k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M] [CompactSpace M] {pos : 0<n}
  («D» : NativeInventory (IM n) M n pos) {Ord : Type*} {Nmin : Fin 2 → ℕ}
local notation "Ax" => Fin («D».beforePulse+1)
open Coefficients.DirectedMasterFunding

variable {Q Ax' Site' : Type*}

/-- The original slow scalar on a funded label. Every occurrence of the
same old row or bank character has the same material phase. -/
def fundedMaterialPhase (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (inv : Eu n → M) (H : SlowDebit.FourPartData Q (OldLabel n) Ax' (PublicMode n) Site' (Eu n)) :
    Label H → Eu n → ℝ :=
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  Sum.elim (fun j => G (.inl (.inl j.val)) ∘ inv)
    (fun j => CoupledQuint.bankPotential G j.2.2.1.val.1
      (CoupledQuint.publicCoefficient (j.2.2.1.val.2,j.2.2.2)) ∘ inv)

theorem fundedMaterialPhase_smooth (z : NativeInteger n pos Nmin) (raw : «D».Inputs → M → ℝ)
    (smooth : ∀ i,ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw i))
    (H : SlowDebit.FourPartData Q (OldLabel n) Ax' (PublicMode n) Site' (Eu n))
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (inside : U⊆e.target) :
    ∀ i,ContDiffOn ℝ ∞ (fundedMaterialPhase «D» z raw e.symm H i) U := by
  let G := characterPhysicalFields (Iso:=Fin «D».ordinaryCount) (z.integerRead (fundedTorusAxis n))
    (fun j => raw (.inl j))
  have hg (i : PhysicalVertices n (Fin «D».ordinaryCount)) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun j => smooth (.inl j))
  have pull (g : M → ℝ) (reg : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ g) :
      ContDiffOn ℝ ∞ (g ∘ (e.symm : Eu n → M)) U :=
    ((reg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
  intro i
  cases i with
  | inl j => exact pull _ (hg _)
  | inr j => exact pull _ (linearMaterialPotential_smooth _ _ (fun k => hg (.inr (j.2.2.1.val.1,k))))

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
