import CriticalEmbedding.Coefficients.NativePolarSeedElection

/-! Identification of the complete critical frame on the actual
funded terminal window, before differentiating any of its finite rows. -/

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.DonorGramJets Installation.ElectedHarmonics Endpoint Stress NativeStress
  Incidence Incidence.FundedInventory Incidence.ActualCopies DenseFundedCharacters
  Convergence Convergence.Smoothing Reference SignedPencils.P04 GlobalEmbedding.NormalPolar

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Amb" => ReferenceAmbient n
local notation "Tgt" => CriticalEmbedding.E (criticalDim n)
local notation "H" => (n-2)*(n-1)/2
local notation "Rest" => Fin ((2*n-1)-n)

variable («D» : NativeInventory IM M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n→M→ℝ)
  (θ : Fin 2→M→ℝ) (ds σ : RetainedSite n («D».beforePulse+1)→M→ℝ) (ε strength : ℝ)
  (weight : Fin 4→M→ℝ) {f : M→Amb} (weak : Fin 4→M→Amb)
  (fields : ReferencePulseFields (f:=f) weight weak)
  (u : M→Amb) (height : M→CriticalEmbedding.E H) (s : ℝ) (h₇ : 7≤n)
  (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E H) ∞ height)
  (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u)

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "hh₁" => inventoryHeight_smooth «D» hh
local notation "hgt" => inventoryHeight «D» height
local notation "old" => referenceGraph u hgt s
local notation "physical" => criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
local notation "weakMem" => fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x
local notation "oldCols" => actualGraphColumns data₁ f u hgt s hi door weak weakMem
local notation "crit" => criticalHistoryColumns «D» h₇ oldCols
local notation "refRead" => graphRegisteredResidual data₁ f u hgt s hu hh₁ hi door weak weakMem
local notation "Nrm" => normalSpace (I:=IM) f

variable {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  {q : ℕ} (names : Fin q≃Fin «D».beforePulse⊕(Unit⊕Rest))

variable (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
  u height s h₇ hu hh hi door rooms names)
  (width : Fin «D».beforePulse→Scale) (heightSlot : Fin «D».beforePulse→ℝ) (p : Scale) (up : ℝ)
local notation "oldRun" => realize (n:=n) data₁ oldCols old width heightSlot p up
local notation "run" => realize (n:=n) data₁ crit physical width heightSlot p up
local notation "count₁" => «D».beforePulse
variable (doors : ∀ j≤count₁,ProjectionDoor (n:=n) (oldRun j).F (oldRun (j+1)).F)
local notation "valid₀" => actualGraphColumns_valid data₁ f u hgt s hu hh₁ hi door weak weakMem
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation "valid₁" => (critical_history_valid «D» h₇ data₁ oldCols u height s).mpr valid₀
local notation "doors₁" => (critical_history_doors «D» h₇ data₁ oldCols u height s width heightSlot p up).mpr doors
local notation "oldCarries" => realize_carries data₁ oldCols old width heightSlot p up valid₀ doors (count₁+1)
local notation "newCarries" => realize_carries data₁ crit physical width heightSlot p up valid₁ doors₁ (count₁+1)
local notation "J₀" => inventoryGraphCoordinates «D» h₇
local notation "oldF" => (oldRun (count₁+1)).F
local notation "oldPulse" => fun x => pulseK data₁ oldCols (oldRun count₁) (x,(p:ℝ)⁻¹*data₁.pulsePhase x)
local notation "fraction" => fun j : Fin count₁ => donorFraction σ upperSiteLabel j.castSucc
local notation "baseRecipe" => originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
local notation "splitAt" => realizedTerminalSplit data₁ f u hgt s hu hh₁ hi door weak weakMem
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1 width heightSlot p up doors

include hh in
/-- The carried critical axes are the actual projected old axes
under the fixed index isometry, at every point and on every vector. -/
theorem OriginalPolarSeeds.carried_coordinates (a x : M) :
    recipeCarriedAxes physical (seeds.critical a) (run (count₁+1)) newCarries x =
      J₀.toLinearIsometry.comp (recipeCarriedAxes old (seeds.original a) (oldRun (count₁+1)) oldCarries x) := by
  ext v
  change (run (count₁+1)).G x (seeds.critical a x v).val =
    J₀ ((oldRun (count₁+1)).G x (seeds.original a x v).val)
  rw [seeds.critical_read]
  exact critical_history_operator «D» h₇ data₁ oldCols u height s width heightSlot p up (count₁+1) x _

/-- The original basis, actual first graph and pulse doors define this
complete critical frame, using the registered weak bank of the same graph. -/
def measuredPolarFrame (a : M) (inv : X→M) (point : X→X) :=
  realizedRecipeFrame names baseRecipe fraction strength physical (seeds.critical a) crit.weak
    width heightSlot p up inv point
    (by change (recipeInitialColumns names physical (seeds.critical a) crit.weak).Valid (n:=n) data₁ physical
        rw [seeds.critical_columns]; exact valid₁)
    (by change ∀ j≤count₁,ProjectionDoor (n:=n)
          ((realize data₁ (recipeInitialColumns names physical (seeds.critical a) crit.weak)
            physical width heightSlot p up j).F)
          ((realize data₁ (recipeInitialColumns names physical (seeds.critical a) crit.weak)
            physical width heightSlot p up (j+1)).F)
        rw [seeds.critical_columns]; exact doors₁)

include hh in
/-- Equality of the complete functions, including the pulse row,
for the critical-coordinate realization on a late material chart. -/
theorem measured_polar_frame_eq (a : M) (inv : X→M) (point : X→X) :
    measuredPolarFrame «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv point =
      recipeTerminalFrame names data₁ fraction inv point
        (fun y => J₀.toLinearIsometry.comp
          (recipeCarriedAxes old (seeds.original a) (oldRun (count₁+1)) oldCarries (inv (point y))))
        (fun x => J₀ (oldPulse x)) := by
  have calcFrame := realizedRecipeFrame_withColumns names baseRecipe fraction strength physical
    (seeds.critical a) crit.weak crit (seeds.critical_columns a) width heightSlot p up inv point valid₁ doors₁
  change measuredPolarFrame «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a inv point = _ at calcFrame
  rw [calcFrame]
  have axis := funext fun y => OriginalPolarSeeds.carried_coordinates «D» raw z m ρ θ ds σ ε strength weight weak fields u height s h₇
      hu hh hi door rooms names seeds width heightSlot p up doors a (inv (point y))
  have wave := funext fun x => critical_history_waveform «D» h₇ data₁ oldCols u height s width heightSlot p up
    count₁ x ((p:ℝ)⁻¹*data₁.pulsePhase x)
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
  simp [recipeTerminalFrame]

include hh in
/-- Reinsert the four defining material fields into the exact elected
window. Its observations can already be the localized polar core. -/
theorem measured_polar_window_is_recipe {Ord : Type*} (a : M) (inv : X→M)
    (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) X (fun x => Nrm (inv x)))
    (H₀ : SlowDebit.FourPartData Ord (OldLabel n) (Fin (count₁+1)) (PublicMode n)
      (RetainedSite n (count₁+1)) X)
    (start : Window (Register n) (Label H₀) (Fin count₁) (Fin 2) n (criticalDim n) (criticalDim n))
    (V K : Set X) :
    let L := fun x => J₀.toLinearIsometry.comp (splitAt (inv x))
    let f₁ := (run (count₁+1)).F ∘ inv
    let v := withNativeTangentLift (carriedTerminalWindow T H₀ L id id (terminalHistoryPhase data₁ inv)
      (terminalHistoryStrength data₁ oldCols (oldRun count₁) p inv) f₁ {start with C:=strength})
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
  simpa only [w,v,physicalEq] using h

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
