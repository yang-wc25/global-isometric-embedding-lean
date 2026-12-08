import CriticalEmbedding.Coefficients.NativeFundedAxisPrices
import CriticalEmbedding.Coefficients.NativeCriticalCompleteShapeFrame

/-! Select the full normal seeds of one actual horizontal graph on
the finite, previously fixed polar covering. The same columns serve
as initial data for the normalized pulses in the critical target. -/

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

/-- The patch is determined by the original reference alone. -/
def referencePolarPatch (f : M→Amb) (a : M) : Set M :=
  {x | ‖(normalSpace (I:=IM) f x).starProjection-(normalSpace (I:=IM) f a).starProjection‖<1}

theorem exists_reference_polar_chart_cover {f : M→Amb}
    (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {ι : Type*} [Fintype ι] (atlas : BufferedScalarAtlas ι n M) {m : ℕ} (U : PrefixChartCollars atlas m) :
    Nonempty (FundedPolarChartCover atlas U (referencePolarPatch f)) := by
  apply exists_funded_polar_chart_cover
  · intro a
    exact isOpen_lt (((smooth_immersion_normal_projection (I:=IM) f hf hi).continuous.sub continuous_const).norm)
      continuous_const
  · intro x
    exact ⟨x,by simp [referencePolarPatch]⟩

variable (D : NativeInventory IM M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n→M→ℝ)
  (θ : Fin 2→M→ℝ) (ds σ : RetainedSite n (D.beforePulse+1)→M→ℝ) (ε strength : ℝ)
  (weight : Fin 4→M→ℝ) {f : M→Amb} (weak : Fin 4→M→Amb)
  (fields : ReferencePulseFields (f:=f) weight weak)
  (u : M→Amb) (height : M→CriticalEmbedding.E H) (s : ℝ) (h₇ : 7≤n)
  (hu : ContMDiff IM 𝓘(ℝ,Amb) ∞ u) (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E H) ∞ height)
  (hi : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) u x)) (door : ProjectionDoor (n:=n) f u)

local notation "data₁" => innerPulseRecipe D raw z m ρ θ ds σ ε strength weight
local notation "hh₁" => inventoryHeight_smooth D hh
local notation "hgt" => inventoryHeight D height
local notation "old" => referenceGraph u hgt s
local notation "physical" => criticalGraphCoordinates n h₇ ∘ referenceGraph u height s
local notation "weakMem" => fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x
local notation "oldCols" => actualGraphColumns data₁ f u hgt s hi door weak weakMem
local notation "crit" => criticalHistoryColumns D h₇ oldCols
local notation "refRead" => graphRegisteredResidual data₁ f u hgt s hu hh₁ hi door weak weakMem
local notation "Nrm" => normalSpace (I:=IM) f

variable {ι : Type*} [Fintype ι] {atlas : BufferedScalarAtlas ι n M} {U : PrefixChartCollars atlas D.beforePulse}
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  {q : ℕ} (names : Fin q≃Fin D.beforePulse⊕(Unit⊕Rest))

/-- Retain both realizations of the same normal basis. The comparison
with the original reference basis is later used to identify payer rows. -/
structure OriginalPolarSeeds where
  basis : ∀ a x : M,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x
  original : ∀ a x : M,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) old x
  critical : ∀ a x : M,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) physical x
  original_columns : ∀ a,recipeInitialColumns names old (original a) oldCols.weak=oldCols
  horizontal_read : ∀ a x (i : Rest),
    (original a x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr i))))).val =
      (refRead x (basis a x ((EuclideanSpace.basisFun Rest ℝ) i))).val
  critical_columns : ∀ a,recipeInitialColumns names physical (critical a) crit.weak=crit
  critical_read : ∀ a x y,(critical a x y).val=inventoryGraphCoordinates D h₇ (original a x y).val
  regular : ∀ a i,ContMDiffOn IM 𝓘(ℝ,Tgt) ∞
    (fun x => (critical a x ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val)
    (referencePolarPatch f (rooms.frame a))

theorem exists_original_polar_seeds (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    Nonempty (OriginalPolarSeeds D raw z m ρ θ ds σ ε strength weight weak fields
      u height s h₇ hu hh hi door rooms names) := by
  classical
  have oldAt (a : M) := (elected_smooth_graph_seed (D:=D) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ)
    (θ:=θ) (ds:=ds) (σ:=σ) (ε:=ε) (strength:=strength) (weight:=weight) (weak:=weak)
    (u:=u) (height:=hgt) (h₀:=s) (hu:=hu) (hh:=hh₁) (hi:=hi) (door:=door)
    (hw:=weakMem) (hw₁:=fun i x => (fields.2.1 i x).2) (hunit:=fields.2.2.2.2.1)
    names hf hiRef (rooms.frame a)).2.2
  choose B S bank horizontal smooth using oldAt
  have transport (a : M) := critical_complete_seed D h₇ names u height s oldCols
    (referencePolarPatch f (rooms.frame a)) (S a) (bank a) (smooth a)
  choose T finalBank value regular using transport
  exact ⟨⟨B,S,T,bank,horizontal,finalBank,value,regular⟩⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
