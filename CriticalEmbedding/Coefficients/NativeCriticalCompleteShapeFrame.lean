import CriticalEmbedding.Coefficients.NativeFundedRecipeShapeInputs
import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates

/-! The complete normalized frame is transported by the actual finite
dimension equality. The old map, polar carries, frame reader and
differentiated full shape use the same finite-index isometry. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Function Set Manifold Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators Topology ContDiff InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.PolarGap Convergence Convergence.Smoothing
  Endpoint NativeStress SignedPencils.P04 Reference

local notation "Eu" n:arg => CriticalEmbedding.E n
variable {n a b m k q : ℕ} {M Rest : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "IM" => 𝓘(ℝ,Eu n)

section Frame

/-- Transport a given seed into the normal space of the actual target
map, using the equation identifying that map. -/
def reindexCompleteSeed (h : a=b) (F : M→Eu a) (G : M→Eu b)
    (placed : HistoryCoordinates.blockIndexIsometry h ∘ F=G)
    (S : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) :
    ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) G x := by
  subst G
  subst b
  exact S

theorem reindexCompleteSeed_value (h : a=b) (F : M→Eu a) (G : M→Eu b)
    (placed : HistoryCoordinates.blockIndexIsometry h ∘ F=G)
    (S : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) (x : M) (v : Eu q) :
    (reindexCompleteSeed h F G placed S x v).val=HistoryCoordinates.blockIndexIsometry h (S x v).val := by
  subst G
  subst b
  rfl

theorem reindexCompleteSeed_columns (h : a=b) (F : M→Eu a) (G : M→Eu b)
    (placed : HistoryCoordinates.blockIndexIsometry h ∘ F=G) (names : Fin q≃Fin m⊕(Unit⊕Rest))
    (S : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) (cols : InitialColumns M a m k)
    (reading : recipeInitialColumns names F S cols.weak=cols) :
    recipeInitialColumns names G (reindexCompleteSeed h F G placed S)
      (reindexInitialColumns h cols).weak = reindexInitialColumns h cols := by
  subst G
  subst b
  exact reading

def reindexCompleteFrame {n a b q : ℕ} (h : a=b) (frame : OldFrame n a q) : OldFrame n b q :=
  h ▸ frame

/-- The carried frame of the actual reindexed history agrees with the
reindexing of the entire source frame, including the radial pulse and
every transported horizontal basis vector. -/
theorem reindexCompleteSeed_carried (h : a=b) (F : M→Eu a) (G : M→Eu b)
    (placed : HistoryCoordinates.blockIndexIsometry h ∘ F=G) (names : Fin q≃Fin m⊕(Unit⊕Rest))
    (base : Recipe M m k) (χ : Fin m→M→ℝ) (C : ℝ)
    (S : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x) (weak : Fin k→M→Eu a)
    (r : Fin m→FiniteInstallationFamily.Scale) (slope : Fin m→ℝ) (pulse : FiniteInstallationFamily.Scale) (height : ℝ)
    (inv : Eu n→M) (point : Eu n→Eu n) :
    let seed := reindexCompleteSeed h F G placed S
    let weak' := fun j => HistoryCoordinates.blockIndexIsometry h ∘ weak j
    let data := strengthRecipe base χ C
    let oldCols := recipeInitialColumns names F S weak
    let cols := recipeInitialColumns names G seed weak'
    let oldRun := realize (n:=n) data oldCols F r slope pulse height
    let run := realize (n:=n) data cols G r slope pulse height
    ∀ (valid : oldCols.Valid (n:=n) data F)
      (doors : ∀ j≤m,ProjectionDoor (n:=n) (oldRun j).F (oldRun (j+1)).F),
      ∃ newValid : cols.Valid (n:=n) data G,
      ∃ newDoors : ∀ j≤m,ProjectionDoor (n:=n) (run j).F (run (j+1)).F,
        realizedRecipeFrame names base χ C G seed weak' r slope pulse height inv point newValid newDoors =
          reindexCompleteFrame h
            (realizedRecipeFrame names base χ C F S weak r slope pulse height inv point valid doors) := by
  subst G
  subst b
  intro seed weak' data oldCols cols oldRun run valid doors
  exact ⟨valid,doors,rfl⟩

/-- Reindexing the finite ordered target also transports the native
axes as full functions, before any material derivative is taken. -/
theorem reindexCompleteFrame_axes (h : a=b) (f : OldFrame n a q) (x : Eu n) (v : Eu q) :
    (reindexCompleteFrame h f).frame x v=HistoryCoordinates.blockIndexIsometry h (f.frame x v) := by
  subst b
  rfl

end Frame

section Physical

variable {Reg Lab Donor Copy : Type*}
  [Fintype Lab] [Fintype Donor] [Fintype Copy]
private def completeWindowCast (h : a=b) (w : Window Reg Lab Donor Copy n a a) :
    Window Reg Lab Donor Copy n b b := h ▸ w

private def completeEventCast (h : a=b) (charge : MainPacket.Event Lab a → ℝ) :
    MainPacket.Event Lab b → ℝ := h ▸ charge

variable {Stress : Type*} [NormedAddCommGroup Stress] [NormedSpace ℝ Stress] [FiniteDimensional ℝ Stress]

/-- Carry the entire certificate to the actual critical window. -/
def reindexShapeInputs (h : a=b) (w : Window Reg Lab Donor Copy n a a)
    (f : OldFrame n a q) (J : ℕ) (K Ω : Set (Eu n)) (bill : MainPacket.Event Lab a→ℝ)
    (price : ShapePrices) :
    ShapeInputs J K Ω bill price w f ≃
      ShapeInputs J K Ω (completeEventCast h bill) price
        (completeWindowCast h w) (reindexCompleteFrame h f) := by
  subst b
  exact Equiv.refl _

theorem reindexCompleteFrame_full_shapes (h : a=b) (w : Window Reg Lab Donor Copy n a a)
    (frame : OldFrame n a q) (j : Stress≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    let w' := completeWindowCast h w
    let f' := reindexCompleteFrame h frame
    terminalPhysicalShape j w' f'=terminalPhysicalShape j w frame ∧
    terminalModelShape j w' f'=terminalModelShape j w frame ∧
    ∀ y : Eu n, physicalShapeJetAt (terminalPhysicalShape j w' f') y=
        physicalShapeJetAt (terminalPhysicalShape j w frame) y ∧
      physicalShapeJetAt (terminalModelShape j w' f') y=
        physicalShapeJetAt (terminalModelShape j w frame) y := by
  subst b
  exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

end Physical

section Original

variable [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (hn : 7≤n)
local notation "R" => (2*n-1)+(«D».beforePulse+1)
local notation "H" => (n-2)*(n-1)/2
local notation "N" => criticalDim n
local notation "Rnormal" => Fin ((2*n-1)-n)

/-- The priced complete graph seed passes to the literal critical
initial map and the paid space of initial columns via its actual
inventory isometry. Smoothness is required only on the selected
original normal chart. -/
theorem critical_complete_seed (names : Fin q≃Fin «D».beforePulse⊕(Unit⊕Rnormal))
    (u : M→ReferenceAmbient n) (height : M→Eu H) (s : ℝ)
    (cols : InitialColumns M R «D».beforePulse k) (O : Set M) :
    let old := referenceGraph u (HistoryCoordinates.inventoryHeight «D» height) s
    let physical := criticalGraphCoordinates n hn ∘ referenceGraph u height s
    let paid := criticalHistoryColumns «D» hn cols
    let cast := HistoryCoordinates.inventoryGraphCoordinates «D» hn
    ∀ (S : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) old x),
      recipeInitialColumns names old S cols.weak=cols →
      (∀ i : Fin q,ContMDiffOn IM 𝓘(ℝ,Eu R) ∞
        (fun x => (S x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) O) →
      ∃ S' : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) physical x,
        recipeInitialColumns names physical S' paid.weak=paid ∧
        (∀ x v,(S' x v).val=cast (S x v).val) ∧
        ∀ i : Fin q, ContMDiffOn IM 𝓘(ℝ,Eu N) ∞
          (fun x => (S' x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) O := by
  intro old physical paid cast S eq smooth
  let h := inventory_target_size «D»
  have placed : HistoryCoordinates.blockIndexIsometry h ∘ old=physical := by
    rw [← inventoryGraphCoordinates_index «D» hn]
    exact funext (HistoryCoordinates.inventoryGraphCoordinates_graph «D» hn u height s)
  let S' := reindexCompleteSeed h old physical placed S
  have val (x : M) (v : Eu q) : (S' x v).val=cast (S x v).val := by
    rw [show cast=HistoryCoordinates.blockIndexIsometry h from inventoryGraphCoordinates_index «D» hn]
    exact reindexCompleteSeed_value h old physical placed S x v
  refine ⟨S',reindexCompleteSeed_columns h old physical placed names S cols eq,val,?_⟩
  intro i
  have jet := cast.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp_contMDiffOn (smooth i)
  exact jet.congr (fun x _ => val x _)

end Original
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
