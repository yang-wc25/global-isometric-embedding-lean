import CriticalEmbedding.Coefficients.NativePrefixChartReadings
import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport

/-! Transport from the literal critical graph to the unpermuted
horizontal and height graph. The original before/after charts, fitted
shape, lower first-jet radius and all measured, spare and weighted
weak fields use identical prices after this finite-index change. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Function Set Manifold Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Installation.FiniteStageMetricBudget
  Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  Endpoint NativeStress
open HistoryCoordinates
open scoped ContDiff Classical InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "X" => CriticalEmbedding.E n

/-- The equality of dimensions, with its actual finite-index isometry,
transports the chart operators as well as the norm of every derivative. -/
theorem reindex_prefix_chart_readings {a b m k : ℕ} (h : a=b)
    (data : Recipe M m k) (cols : InitialColumns M a m k) (F : M → CriticalEmbedding.E a)
    (chart : OpenPartialHomeomorph M X) (O : Set X) (J : ℕ)
    (w : Fin m → Installation.FiniteInstallationFamily.Scale) (p : Installation.FiniteInstallationFamily.Scale) (α : Fin m → ℝ) (μ L upper lower C cap : ℝ) :
    PrefixChartReadings data (reindexInitialColumns h cols) (blockIndexIsometry h ∘ F)
      chart O J w p α μ L upper lower C cap ↔ PrefixChartReadings data cols F chart O J w p α μ L upper lower C cap := by
  subst b
  rfl

/-- Unindexed terminal chart for the same original graph passed to the
physical terminal-validity theorem. The last graph uses the fixed
dimension isometry of the elected inventory. -/
theorem critical_prefix_chart_readings {pos : 0<n} («D» : NativeInventory IM M n pos) (h₇ : 7≤n)
    {k : ℕ} (data : Recipe M «D».beforePulse k) (cols : InitialColumns M ((2*n-1)+(«D».beforePulse+1)) «D».beforePulse k)
    (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
    (chart : OpenPartialHomeomorph M X) (O : Set X) (J : ℕ)
    (w : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (p : Installation.FiniteInstallationFamily.Scale) (α : Fin «D».beforePulse → ℝ) (μ L B a C cap : ℝ) :
    PrefixChartReadings data (criticalHistoryColumns «D» h₇ cols) (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
      chart O J w p α μ L B a C cap ↔
    PrefixChartReadings data cols (referenceGraph u (inventoryHeight «D» height) s)
      chart O J w p α μ L B a C cap := by
  have same : (blockIndexIsometry (inventory_target_size «D») ∘ referenceGraph u (inventoryHeight «D» height) s) =
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) := by
    exact (congrArg (fun A : CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1)) ≃ₗᵢ[ℝ]
        CriticalEmbedding.E (criticalDim n) => A ∘ referenceGraph u (inventoryHeight «D» height) s)
      (inventoryGraphCoordinates_index «D» h₇).symm).trans
        (funext (inventoryGraphCoordinates_graph «D» h₇ u height s))
  rw [←same]
  exact reindex_prefix_chart_readings (inventory_target_size «D») data cols
    (referenceGraph u (inventoryHeight «D» height) s) chart O J w p α μ L B a C cap

section Windows
variable {Reg Lab Donor Copy : Type*} [Fintype Reg] [Fintype Lab] [Fintype Donor] [Fintype Copy]
  {a b : ℕ} (h : a=b) (w : Window Reg Lab Donor Copy n a a)

/-- Both ambient indices of a physical terminal window label real
components. Move them together. -/
def reindexFundedWindow : Window Reg Lab Donor Copy n b b := h ▸ w

def reindexEventCharge (charge : MainPacket.Event Lab a → ℝ) : MainPacket.Event Lab b → ℝ := h ▸ charge

theorem reindexFundedWindow_valid (J : ℕ) (K U : Set X) (charge : MainPacket.Event Lab a → ℝ) :
    (reindexFundedWindow h w).Valid J K U (reindexEventCharge h charge) ↔ w.Valid J K U charge := by
  subst b
  rfl

theorem reindexFundedWindow_covers (H : HistoryPrices) :
    H.Covers (reindexFundedWindow h w) ↔ H.Covers w := by
  subst b
  rfl

theorem reindexFundedWindow_rates :
    (reindexFundedWindow h w).scale=w.scale ∧ (reindexFundedWindow h w).μ=w.μ ∧
    (reindexFundedWindow h w).eOld=w.eOld ∧ (reindexFundedWindow h w).t=w.t := by
  subst b
  exact ⟨rfl,rfl,rfl,rfl⟩

end Windows
#print axioms critical_prefix_chart_readings
#print axioms reindexFundedWindow_valid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
