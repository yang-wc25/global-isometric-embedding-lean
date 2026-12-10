import CriticalEmbedding.Coefficients.NativePolarSeedElection
import CriticalEmbedding.Coefficients.NativeFundedPayerRows
import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance

/-! Identification of the complete critical frame on the actual
funded terminal window, before differentiating any of its finite rows. -/

noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.DonorGramJets Installation.ElectedHarmonics Endpoint Stress NativeStress
  Incidence Incidence.FundedInventory Incidence.ActualCopies DenseFundedCharacters
  Convergence Convergence.Smoothing Reference GlobalEmbedding.NormalPolar DenseRewrittenFunding Incidence.FundedGraph
  Incidence.MasterGroup Incidence.OldRows Incidence.SharpBaseline Incidence.OldClassification
  Incidence.FundedBaseline Incidence.PhysicalRegister Incidence.DetectorElection Continuation
  CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
open Endpoint.InvoicePrimitives Installation.TerminalMetricBudget.InstalledPacket
open DirectedMasterFunding Installation.MasterSeparationWindow

local instance {d : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : CompleteSpace S :=
  FiniteDimensional.complete ℝ S

section PolarFields
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Width" => FiniteInstallationFamily.Scale
variable {n d m k : ℕ} {M : Type*}
local notation "Src" => Eu n
private def polarHistoryPhase (data : Recipe M m k) (inv : Src → M) (a : Fin (m+1)) : Src → ℝ :=
  Fin.lastCases (data.pulsePhase ∘ inv) (fun i => data.phase i ∘ inv) a

private def polarHistoryStrength (data : Recipe M m k) (cols : InitialColumns M (d+(m+1)) m k)
    (pre : State M (d+(m+1))) (rp : Width) (inv : Src → M) (a : Fin (m+1)) : Src → ℝ :=
  Fin.lastCases (fun x => data.pulseAmplitude (inv x) *
    ‖pulseK data cols pre (inv x,(rp:ℝ)⁻¹ * data.pulsePhase (inv x))‖)
    (fun i => data.amplitude i ∘ inv) a
end PolarFields

section Columns
variable {q m k n p : ℕ} {M Rest : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" => 𝓘(ℝ,Eu n)

/-- Replacing the initial columns also transports both proofs about the recursion. -/
private theorem polarFrame_withColumns (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (base : Recipe M m k)
    (χ : Fin m → M → ℝ) (C : ℝ) (F : M → Eu p) (seed : ∀ x, Eu q →ₗᵢ[ℝ] normalSpace (I := IM) F x)
    (weak : Fin k → M → Eu p) (cols : InitialColumns M p m k)
    (same : recipeInitialColumns names F seed weak = cols)
    (r : Fin m → FiniteInstallationFamily.Scale) (slope : Fin m → ℝ)
    (rp : FiniteInstallationFamily.Scale) (up : ℝ) (inv : Eu n → M) (point : Eu n → Eu n)
    (valid : cols.Valid (n := n) (strengthRecipe base χ C) F)
    (doors : ∀ i ≤ m, ProjectionDoor (n := n)
      (realize (n := n) (strengthRecipe base χ C) cols F r slope rp up i).F
      (realize (n := n) (strengthRecipe base χ C) cols F r slope rp up (i+1)).F) :
    let data := strengthRecipe base χ C
    let st := realize (n := n) data cols F r slope rp up
    let carried := realize_carries data cols F r slope rp up valid doors (m+1)
    realizedRecipeFrame names base χ C F seed weak r slope rp up inv point
      (by rw [same]; exact valid) (by rw [same]; exact doors) =
    recipeTerminalFrame names data χ inv point
      (fun y => recipeCarriedAxes F seed (st (m+1)) carried (inv (point y)))
      (fun x => pulseK data cols (st m) (x,(rp:ℝ)⁻¹*data.pulsePhase x)) := by
  subst cols
  rfl

end Columns

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Amb" => ReferenceAmbient n
local notation "Tgt" => CriticalEmbedding.E (criticalDim n)
local notation "H" => (n-2)*(n-1)/2
local notation "Rest" => Fin ((2*n-1)-n)

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n→M→ℝ)
  (θ : Fin 2→M→ℝ) (ds σ : RetainedSite n («D».beforePulse+1)→M→ℝ) (ε strength : ℝ)
  (weight : Fin 4→M→ℝ) {f : M→(ReferenceAmbient n)} (weak : Fin 4→M→(ReferenceAmbient n))
  (fields : ReferencePulseFields (f:=f) weight weak)
  (u : M→(ReferenceAmbient n)) (height : M→CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (h₇ : 7≤n)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) ∞ u) (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (hi : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) u x)) (door : ProjectionDoor (n:=n) f u)

private theorem payer_height_smooth (A : M → CriticalEmbedding.E H)
    (hA : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E H) ∞ A) :
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞
      (HistoryCoordinates.inventoryHeight «D» A) :=
  (HistoryCoordinates.blockIndexIsometry
    (HistoryCoordinates.inventory_height_count «D»).symm).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hA

local notation "data₁" => strengthRecipe
  (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
  (fun i => donorFraction σ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc i))
  strength
local notation "hh₁" => payer_height_smooth «D» height hh
local notation "hgt" => HistoryCoordinates.inventoryHeight «D» height
local notation "old" => referenceGraph u hgt s
local notation "physical" => criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
local notation "weakMem" => fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x
local notation "oldCols" => actualGraphColumns data₁ f u hgt s hi door weak weakMem
local notation "crit" => criticalHistoryColumns «D» h₇ oldCols
local notation "Nrm" => normalSpace (I:=IM) f

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  {q : ℕ} (names : Fin q≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))

variable (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
  u height s h₇ hu hh hi door rooms names)
  (width : Fin «D».beforePulse→FiniteInstallationFamily.Scale) (heightSlot : Fin «D».beforePulse→ℝ) (p : FiniteInstallationFamily.Scale) (up : ℝ)

local notation "baseRecipe" => originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
local notation "fraction" => (fun i : Fin «D».beforePulse => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i))
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))
local notation "oldRun" => realize (n:=n) data₁ oldCols old width heightSlot p up
local notation "run" => realize (n:=n) data₁ crit physical width heightSlot p up
local notation "count₁" => «D».beforePulse
variable (doors :
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    (fun i => donorFraction σ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n)))
      (Fin.castSucc i)) strength
  let vertical := HistoryCoordinates.inventoryHeight «D» height
  let columns := actualGraphColumns recipe f u vertical s hi door weak
    (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let st := realize (n := n) recipe columns (Reference.referenceGraph u vertical s) width heightSlot p up
  ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n) (st j).F (st (j+1)).F)

local notation "valid₀" => actualGraphColumns_valid data₁ f u hgt s hu hh₁ hi door weak weakMem
  bound₄ unit₄
local notation "valid₁" => (critical_history_valid «D» h₇ data₁ oldCols u height s).mpr valid₀
local notation "doors₁" => (critical_history_doors «D» h₇ data₁ oldCols u height s width heightSlot p up).mpr doors
local notation "oldCarries" => realize_carries data₁ oldCols old width heightSlot p up valid₀ doors (count₁+1)
local notation "newCarries" => realize_carries data₁ crit physical width heightSlot p up valid₁ doors₁ (count₁+1)
local notation "J₀" => HistoryCoordinates.inventoryGraphCoordinates «D» h₇
local notation "oldF" => (oldRun (count₁+1)).F
local notation "oldPulse" => (fun x => pulseK data₁ oldCols (oldRun count₁) (x,(p:ℝ)⁻¹*Recipe.pulsePhase data₁ x))
local notation "splitAt" => HistoryCoordinates.realizedTerminalSplit data₁ f u hgt s hu hh₁ hi door weak weakMem
  bound₄ unit₄ width heightSlot p up doors

include hh in
/-- The carried critical axes are the actual projected old axes
under the fixed index isometry, at every point and on every vector. -/
theorem OriginalPolarSeeds.carried_coordinates (a x : M) :
    recipeCarriedAxes physical (seeds.critical a) (run (count₁+1)) newCarries x =
      (J₀).toLinearIsometry.comp (recipeCarriedAxes old (seeds.original a) (oldRun (count₁+1)) oldCarries x) := by
  ext v : 1
  change (run (count₁+1)).G x (seeds.critical a x v).val =
    J₀ ((oldRun (count₁+1)).G x (seeds.original a x v).val)
  rw [seeds.critical_read]
  exact critical_history_operator «D» h₇ data₁ oldCols u height s width heightSlot p up (count₁+1) x _

/-- The original basis, actual first graph and pulse doors define this
complete critical frame, using the registered weak bank of the same graph. -/
def measuredPolarFrame (a : M) (inv : X→M) (point : X→X) :=
  realizedRecipeFrame names baseRecipe fraction strength physical (seeds.critical a) (crit).weak
    width heightSlot p up inv point
    (by change (recipeInitialColumns names physical (seeds.critical a) (crit).weak).Valid (n:=n) data₁ physical
        rw [seeds.critical_columns]; exact valid₁)
    (by change ∀ j≤count₁,ProjectionDoor (n:=n)
          ((realize (n:=n) data₁ (recipeInitialColumns names physical (seeds.critical a) (crit).weak)
            physical width heightSlot p up j).F)
          ((realize (n:=n) data₁ (recipeInitialColumns names physical (seeds.critical a) (crit).weak)
            physical width heightSlot p up (j+1)).F)
        rw [seeds.critical_columns]; exact doors₁)

include hh in
/-- Equality of the complete functions, including the pulse row,
for the critical-coordinate realization on a late material chart. -/
theorem measured_polar_frame_eq (a : M) (inv : X→M) (point : X→X) :
    measuredPolarFrame «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv point =
      recipeTerminalFrame names data₁ fraction inv point
        (fun y => (J₀).toLinearIsometry.comp
          (recipeCarriedAxes old (seeds.original a) (oldRun (count₁+1)) oldCarries (inv (point y))))
        (fun x => J₀ (oldPulse x)) := by
  have calcFrame := polarFrame_withColumns names baseRecipe fraction strength physical
    (seeds.critical a) (crit).weak crit (seeds.critical_columns a) width heightSlot p up inv point valid₁ doors₁
  dsimp only at calcFrame
  change measuredPolarFrame «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv point = _ at calcFrame
  rw [calcFrame]
  have axis := funext fun y => OriginalPolarSeeds.carried_coordinates «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a (inv (point y))
  have wave := funext fun x => critical_history_waveform «D» h₇ data₁ oldCols u height s width heightSlot p up
    count₁ x ((p:ℝ)⁻¹*Recipe.pulsePhase data₁ x)
  rw [axis,wave]

include hh in
/-- The weak coordinate of the measured critical frame has the spare tag
in the same row ordering used by the Gaussian transpose. -/
theorem measured_polar_weak_kind (a : M) (inv : X→M) (point : X→X) (i : Rest) :
    (measuredPolarFrame «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv point).kind
        (names.symm (.inr (.inr i)))=.spare := by
  rw [measured_polar_frame_eq «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
    hu hh hi door rooms names seeds width heightSlot p up doors a inv point]
  simp [recipeTerminalFrame, recipeKind]

include hh in
/-- Reinsert the four defining material fields into the exact elected
window. Its observations can already be the localized polar core. -/
theorem measured_polar_window_is_recipe {Ord : Type*} (a : M) (inv : X→M)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) X (fun x => Nrm (inv x)))
    (H₀ : SlowDebit.FourPartData Ord (OldLabel n) (Fin (count₁+1)) (PublicMode n)
      (RetainedSite n (count₁+1)) X)
    (start : Window (Register n) (Label H₀) (Fin count₁) (Fin 2) n (criticalDim n) (criticalDim n))
    (V K : Set X) :
    let L := fun x => (J₀).toLinearIsometry.comp (splitAt (inv x))
    let f₁ := (run (count₁+1)).F ∘ inv
    let v := jetWithNativeTangentLift (receiptCarriedWindow T H₀ L id id (polarHistoryPhase data₁ inv)
      (polarHistoryStrength data₁ oldCols (oldRun count₁) p inv) f₁ {start with C:=strength})
    let w := workingShapeWindow v V K
    recipeMaterialWindow w f₁ (measuredPolarFrame «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv w.point)
      (fun j => names.symm (.inl j))=w := by
  intro L f₁ v w
  rw [measured_polar_frame_eq «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv w.point]
  have physicalEq : f₁=(fun x => J₀ (oldF (inv x))) :=
    congrArg (fun F => F ∘ inv) (critical_history_map «D» h₇ data₁ oldCols u height s width heightSlot p up (count₁+1))
  have h := funded_payer_window_is_recipe («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ) (ds:=ds) (ε:=ε)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=hgt) (h₀:=s) (hu:=hu) (hh:=hh₁)
    (hi:=hi) (door:=door) (weak:=weak) (fields:=fields) (radii:=width) (slopes:=heightSlot)
    (rp:=p) (up:=up) (gap:=doors) (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
    (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a) J₀ inv T H₀ start V K
  dsimp only [w,v]
  rw [physicalEq]
  exact h

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
