import CriticalEmbedding.Coefficients.NativeReachedPacketJets

/-! The same full operator and reference-normal observation on the
actual scaled terminal chart, including the current incoming pulse. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open NativeStress
open NativeStress.ElectedRows

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance reachedPacketObservationCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))


open CriticalEmbedding.Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open CriticalEmbedding.Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _
section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "bound₄" => (fun i x => And.right ((And.left (And.right fields)) i x))
local notation "unit₄" => And.left (And.right (And.right (And.right (And.right fields))))

local notation "data₁" => strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)
local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ (Fin.castSucc i)

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (same : let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    let columns := actualGraphColumns recipe f u height h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
    recipeInitialColumns names (Reference.referenceGraph u height h₀) S columns.weak = columns)
  (horizontal : ∀ x (j : Fin ((2*n-1)-n)), (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val =
    let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
    graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
        (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),
          basis x (EuclideanSpace.basisFun (Fin ((2*n-1)-n)) ℝ j))))

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*FiniteInstallationFamily.Recipe.pulsePhase data₁ x)
local notation "fullFrame" inv:max point:max => recipeTerminalFrame names data₁ fraction inv point
  (fun y => carried (inv (point y))) pulseVector

local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "time₁" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (pulse₁ x))
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i (Prod.fst v))
variable (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun i (v : M×ℝ) => Radii i (Prod.fst v)) baseField)
  (parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
local notation "electedField" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (frameRawDecode (n:=n) parameter) time₁
local notation "chartFourier" chartPoint:max => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (frameRawDecode (n:=n) parameter) time₁ chartPoint
local notation "debit" => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "decode₀" => frameRawDecode (n := n) parameter
local notation "preCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse
local notation "obs" b:arg c:arg j:arg s:arg anchor:arg =>
  centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField spray parameter c
    data₁ graphCols graph₀ prior graphValid preCarry rp j s anchor

local notation "Y" => StressCoordinateModel n
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw
local notation "O₀" b:arg c:arg => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code
  materialRad baseField spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp

open Convergence.Smoothing

section ChartCutoffs
variable {«ι» : Type*} [Fintype «ι»]
  (atlas : BufferedScalarAtlas «ι» n M) (c : «ι»→M)

/-- The original cutoff support as material points in a prescribed chart,
fixed before a polar refinement is selected. -/
def originalCutoffBody (i : «ι») : Set M := (extChartAt IM (c i)).symm '' tsupport (atlas.cutoff i)

theorem originalCutoffBody_compact (i : «ι»)
    (valid : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target) :
    IsCompact (originalCutoffBody atlas c i) :=
  (atlas.compactCutoff i).image_of_continuousOn
    ((contMDiffOn_extChartAt_symm (I:=IM) (n:=∞) (c i)).continuousOn.mono valid)

theorem originalCutoffBody_source (i : «ι»)
    (valid : tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target) :
    originalCutoffBody atlas c i⊆(extChartAt IM (c i)).source := by
  rintro _ ⟨z,hz,rfl⟩
  exact (extChartAt IM (c i)).map_target (valid hz)

/-- Choose one ratio from the fixed material chart supports and the
budget of the elected Gaussian menu. The polar cover and all its frame
prices are quantified after this choice. -/
theorem original_cutoff_ratio (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (b : Basis (Fin n) ℝ Model)
    (bounded : ∀ i x,|weight i x|≤1) (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hsol : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (valid : ∀ i,tsupport (atlas.cutoff i)⊆(extChartAt IM (c i)).target)
    (M₀ η : ℝ) (hM : 0≤M₀) (hη : 0<η) :
    let rates := fun i => fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bounded
      materialRad baseField spray parameter (c i) j smooth hf hd hflag hsite hsol (originalCutoffBody atlas c i)
      (originalCutoffBody_compact atlas c i (valid i)) (originalCutoffBody_source atlas c i (valid i))
    ∃ ratio>0,∀ (rooms : Finset M) (chart : M→«ι») (L : M→ℝ), (∀ a∈rooms,0≤L a) →
      ∃ last>0,∀ (s rp : Installation.FiniteInstallationFamily.Scale), (s:ℝ)/(rp:ℝ)<ratio → (s:ℝ)<last → ∀ a∈rooms,
        M₀*((rates (chart a)).1*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L a*(rates (chart a)).2)<η := by
  intro rates
  have positive (i : «ι») : 0<(rates i).1 ∧ 0<(rates i).2 :=
    fundedObservationPrices_positive b «D» raw z m ρ sf θ d ds ε δ C code weight bounded
      materialRad baseField spray parameter (c i) j smooth hf hd hflag hsite hsol (originalCutoffBody atlas c i)
      (originalCutoffBody_compact atlas c i (valid i)) (originalCutoffBody_source atlas c i (valid i))
  exact finite_original_packet_widths_on_menu (B:=M) M₀ η (fun i => (rates i).1) (fun i => (rates i).2)
    hM hη (fun i => (positive i).1.le) (fun i => (positive i).2.le)

end ChartCutoffs

section PolarRooms

local notation "H₀" => (n-2)*(n-1)/2
variable (materialHeight : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (heightSmooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ materialHeight)
  (h₇ : 7≤n) {«ι» : Type*} [Fintype «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {collar : PrefixChartCollars atlas «D».beforePulse}
  (rooms : FundedPolarChartCover atlas collar (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds σ ε strength weight weak fields
    u materialHeight h₀ h₇ hu heightSmooth hi door rooms names)
private theorem reachedHeightSmooth (h : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
    (hs : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ h) :
    ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ (HistoryCoordinates.inventoryHeight «D» h) :=
  (HistoryCoordinates.blockIndexIsometry
    (HistoryCoordinates.inventory_height_count «D»).symm).toContinuousLinearEquiv.contDiff.contMDiff.comp hs
local notation "materialHeight₀" => HistoryCoordinates.inventoryHeight «D» materialHeight
local notation "smoothHeight₀" => reachedHeightSmooth «D» materialHeight heightSmooth
local notation "polarGraph" => Reference.referenceGraph u materialHeight₀ h₀
local notation "polarCols" => actualGraphColumns data₁ f u materialHeight₀ h₀ hi door weak mem₄
local notation "polarStates" => realize (n:=n) data₁ polarCols polarGraph radii slopes rp up
variable (polarGap : ∀ k ≤ «D».beforePulse,
  let recipe := strengthRecipe (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    (fun i => donorFraction σ (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (Fin.castSucc i)) strength
  let hgt := HistoryCoordinates.inventoryHeight «D» materialHeight
  let columns := actualGraphColumns recipe f u hgt h₀ hi door weak (fun i x _ => fields.2.2.2.1 i x)
  let history := realize (n := n) recipe columns (Reference.referenceGraph u hgt h₀) radii slopes rp up
  ProjectionDoor (n := n) (history k).F (history (k+1)).F)

/-- Every observation in the elected polar room uses the same frame as the
realized graph. Differentiability of the terminal model is supplied by the
embedded seed and the centered observation. -/
theorem elected_polar_model_kernel_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) (room : M) :
    ∃ price>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      x∈K → x∈referencePolarPatch f (rooms.frame room) →
        ElectedKernelJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
          (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
          (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
          (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
          (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
          (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
          (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy price := by
  obtain ⟨P,hP,pay⟩ := elected_model_kernel_jet_price_of_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
      (same:=seeds.original_columns room) (horizontal:=seeds.horizontal_read room)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
  refine ⟨P,hP,?_⟩
  intro center s y hy x hx hp
  exact pay center s y hy hx (Or.inr (OriginalPolarSeeds.scaled_basis_differentiableAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds
    href imm room c center (s:ℝ) y hy hp))

/-- On a compact portion of an elected polar room, the whole physical jet
has a uniform estimate at every stress. The two packet prices can be
purchased before the incoming pulse. The seed price multiplies the absolute
terminal width. -/
theorem elected_polar_model_full_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) (room : M)
    (Z : Set Model) (compactZ : IsCompact Z) (inChart : Z⊆(extChartAt IM c).target)
    (inRoom : ∀ u∈Z,(extChartAt IM c).symm u∈referencePolarPatch f (rooms.frame room)) :
    let slowPurchase := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (actualGraphColumns_valid data₁ f u materialHeight₀ h₀ hu smoothHeight₀ hi door weak mem₄ bound₄ unit₄).weight_abs materialRad baseField spray parameter c j
      wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
    let valuePurchase := normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (actualGraphColumns_valid data₁ f u materialHeight₀ h₀ hu smoothHeight₀ hi door weak mem₄ bound₄ unit₄).weight_abs materialRad baseField spray parameter c j
      wSmooth hf hd hflag hsite hsolved K compact sub
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
        ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
          (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
          (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
          (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
          (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
          (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
          (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy slowPurchase.choose valuePurchase.choose L := by
  exact elected_full_jet_on_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
      (same:=seeds.original_columns room) (horizontal:=seeds.horizontal_read room)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
      Z compactZ (fun y hy => OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds href imm room c y (inChart hy) (inRoom y hy))

/-- Use the prices for the literal elected weights and measuring phase.
No previous graph or scale occurs in either number. -/
theorem elected_polar_model_prepaid_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) (room : M)
    (Z : Set Model) (compactZ : IsCompact Z) (inChart : Z⊆(extChartAt IM c).target)
    (inRoom : ∀ u∈Z,(extChartAt IM c).symm u∈referencePolarPatch f (rooms.frame room)) :
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight
      (fun i x => (fields.2.1 i x).2) materialRad baseField spray parameter c j
      smoothWeight hf hd hflag hsite hsolved K compact sub
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
        ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
          (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
          (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
          (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
          (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
          (names:=names) (S:=seeds.original room) (basis:=seeds.basis room)
          (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
          (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy rates.1 rates.2 L := by
  have smoothW : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i) := smoothWeight
  have smoothP : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase :=
    fundedObservationPhase_smooth «D» raw z m ρ θ ds ε hsolved
  exact elected_polar_model_full_jet_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothW smoothP
    c K compact sub room Z compactZ inChart inRoom

section SeedFramePrice
variable {«D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names}

/-- This price uses the elected original basis on the fixed material cut
and the late polar room. It takes no installation radii or previous states. -/
def OriginalPolarSeeds.positiveFramePrice
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) : {L : ℝ // 0<L} :=
  let i := rooms.chart a
  let e := extChartAt IM (c i)
  let Z := Metric.closedBall (atlas.chart i a) (rooms.radius a/8)
  let B := fun z : Model => (Nrm (e.symm z)).subtypeL.comp
    (seeds.basis a (e.symm z)).toContinuousLinearEquiv.toContinuousLinearMap
  let smooth : ∀ z∈Z,ContDiffAt ℝ ∞ B z := by
    intro pt₁ hz
    have inside := rooms.supported a pt₁ (Metric.closedBall_subset_closedBall
      (by linarith only [rooms.positive a] : rooms.radius a/8≤rooms.radius a) hz)
    have hz' : pt₁∈e.target := by
      change pt₁∈(extChartAt IM (c i)).target
      rw [←charts i]
      exact collar.patch_target i inside.1
    have same : (atlas.chart i).symm pt₁=e.symm pt₁ :=
      congrArg (fun t : PartialEquiv M Model => t.symm pt₁) (charts i)
    exact OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds href imm a (c i) pt₁ hz' (same ▸ inside.2.2)
  let pay := compact_observationReframe_first (m:=«D».beforePulse) B Z (isCompact_closedBall _ _) smooth
  ⟨pay.choose,pay.choose_spec.1⟩

/-- The absolute-scale frame price, with the seed already fixed. -/
def OriginalPolarSeeds.framePrice
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) : ℝ := (seeds.positiveFramePrice href imm c charts a).val

theorem OriginalPolarSeeds.framePrice_pos
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) : 0<seeds.framePrice href imm c charts a :=
  (seeds.positiveFramePrice href imm c charts a).property

end SeedFramePrice

/-- Each actual closed eighth-radius polar ball uses the price of its
original full chart cutoff, and its own late seed derivative price. -/
theorem funded_polar_cutoff_full_jet_at_seed_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) :
    let i := rooms.chart a
    let e := extChartAt IM (c i)
    let valid : tsupport (atlas.cutoff i)⊆e.target := by
      change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
      rw [←charts i]
      exact atlas.supportCutoff i
    let material := originalCutoffBody atlas c i
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved material
      (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
    let Z := Metric.closedBall (atlas.chart i a) (rooms.radius a/8)
    let L := seeds.framePrice href imm c charts a
    0<L ∧ ∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y∈e.target),
      center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) center s y hy rates.1 rates.2 L := by
  intro i e valid material rates Z L
  have inside (z : Model) (hz : z∈Z) :=
    rooms.supported a z (Metric.closedBall_subset_closedBall
      (by linarith only [rooms.positive a] : rooms.radius a/8≤rooms.radius a) hz)
  have support (u : Model) (hu : u∈Z) : u∈tsupport (atlas.cutoff i) :=
    subset_tsupport _ ((inside u hu).2.1.trans_ne one_ne_zero)
  have opened : Z⊆e.target := fun z hz => valid (support z hz)
  have room (u : Model) (hu : u∈Z) : e.symm u∈referencePolarPatch f (rooms.frame a) := by
    have same : (atlas.chart i).symm u=e.symm u := congrArg (fun t : PartialEquiv M Model => t.symm u) (charts i)
    exact same ▸ (inside u hu).2.2
  have reg (pt₁ : Model) (hz : pt₁∈Z) := OriginalPolarSeeds.basis_chart_smoothAt «D» raw z m ρ θ ds σ ε strength weight weak fields u materialHeight h₀ h₇ hu heightSmooth hi door rooms names seeds href imm a (c i) pt₁ (opened hz) (room pt₁ hz)
  have paid := elected_full_jet_at_purchased_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (same:=seeds.original_columns a) (horizontal:=seeds.horizontal_read a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite
      (show ∀ k,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight k) from smoothWeight)
      (show ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase from fundedObservationPhase_smooth «D» raw z m ρ θ ds ε hsolved)
      (c i) material (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
      Z (isCompact_closedBall _ _) reg
  refine ⟨paid.1,?_⟩
  intro center s y hy hz
  exact paid.2 center s y hy ⟨_,support _ hz,rfl⟩ hz

/-- Each actual closed eighth-radius polar ball uses the price of its
original full chart cutoff, and its own late seed derivative price. -/
theorem funded_polar_cutoff_full_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i)) (a : M) :
    let i := rooms.chart a
    let e := extChartAt IM (c i)
    let valid : tsupport (atlas.cutoff i)⊆e.target := by
      change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
      rw [←charts i]
      exact atlas.supportCutoff i
    let material := originalCutoffBody atlas c i
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved material
      (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
    let Z := Metric.closedBall (atlas.chart i a) (rooms.radius a/8)
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model) (hy : center+(s:ℝ) • y∈e.target),
      center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) center s y hy rates.1 rates.2 L := by
  exact ⟨seeds.framePrice href imm c charts a,
    funded_polar_cutoff_full_jet_at_seed_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothWeight c charts a⟩

/-- Choose the terminal base after fixing the seed. The incoming width and
all absolute scales are quantified only after the common base cap. -/
theorem OriginalPolarSeeds.original_terminal_width (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (b : Basis (Fin n) ℝ Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hsol : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i))
    (M₀ η : ℝ) (hM : 0≤M₀) (hη : 0<η) :
    let valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (c i)).target := by
      change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
      rw [←charts i]
      exact atlas.supportCutoff i
    let rates := fun i => fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
      materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsol (originalCutoffBody atlas c i)
      (originalCutoffBody_compact atlas c i (valid i)) (originalCutoffBody_source atlas c i (valid i))
    let early := original_cutoff_ratio («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii)
      (baseField:=baseField) (spray:=spray) (parameter:=parameter) atlas c j b bound₄
      smoothWeight hf hd hflag hsite hsol valid M₀ η hM hη
    0<early.choose ∧ ∃ last>0,∀ (s rp : Installation.FiniteInstallationFamily.Scale),(s:ℝ)/(rp:ℝ)<early.choose → (s:ℝ)<last →
      ∀ a∈rooms.centers, M₀*((rates (rooms.chart a)).1*((s:ℝ)+(s:ℝ)/(rp:ℝ))+
        (s:ℝ)*seeds.framePrice href imm c charts a*(rates (rooms.chart a)).2)<η := by
  intro valid rates early
  exact ⟨early.choose_spec.1,early.choose_spec.2 rooms.centers rooms.chart
    (seeds.framePrice href imm c charts) (fun a _ => (seeds.framePrice_pos href imm c charts a).le)⟩

/-- Every physical point is evaluated in a member of the original funded
polar cover. The center and terminal scale can be arbitrary later
choices; they change only the coordinate representative of that point. -/
theorem funded_polar_material_full_jet (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i))
    (x : M) :
    ∃ a∈rooms.centers,∀ (center : «ι»→Model) (s : Installation.FiniteInstallationFamily.Scale),∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (c i)
      let valid : tsupport (atlas.cutoff i)⊆e.target := by
        change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
        rw [←charts i]
        exact atlas.supportCutoff i
      let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
        materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved
        (originalCutoffBody atlas c i) (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
      ∃ hy : center i+(s:ℝ) • y∈e.target,
      center i+(s:ℝ) • y=atlas.chart i x ∧ e.symm (center i+(s:ℝ) • y)=x ∧
      atlas.chart i x∈Metric.ball (atlas.chart i a) (rooms.radius a/8) ∧
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy rates.1 rates.2 (seeds.framePrice href imm c charts a) := by
  obtain ⟨a,ha,source,core⟩ := rooms.covers x
  refine ⟨a,ha,?_⟩
  intro center s
  let i := rooms.chart a
  let y := (s:ℝ)⁻¹ • (atlas.chart i x-center i)
  have value : center i+(s:ℝ) • y=atlas.chart i x := by
    dsimp only [y]
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    abel
  refine ⟨y,?_⟩
  intro i' e valid rates
  have hy : center i+(s:ℝ) • y∈e.target := by
    change center i+(s:ℝ) • y∈(extChartAt IM (c i)).target
    rw [value,←charts i]
    exact (atlas.chart i).map_source source
  have coord : e.symm (center i+(s:ℝ) • y)=x := by
    change (extChartAt IM (c i)).symm (center i+(s:ℝ) • y)=x
    rw [value,←charts i]
    exact (atlas.chart i).left_inv source
  have pay := funded_polar_cutoff_full_jet_at_seed_price («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothWeight c charts a
  refine ⟨hy,value,coord,core,pay.2 (center i) s y hy ?_⟩
  rw [value]
  exact Metric.ball_subset_closedBall core

/-- The full operator estimate and both original row estimates hold in
one polar room at the same material point before the late center and scale
are chosen. -/
theorem funded_polar_material_operator_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : ElectedFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (smoothWeight : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i))
    (c : «ι»→M) (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (c i))
    (x : M) :
    ∃ a∈rooms.centers,∀ (center : «ι»→Model) (s : Installation.FiniteInstallationFamily.Scale),∃ y : Model,
      let i := rooms.chart a
      let e := extChartAt IM (c i)
      let valid : tsupport (atlas.cutoff i)⊆e.target := by
        change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
        rw [←charts i]
        exact atlas.supportCutoff i
      let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
        materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved
        (originalCutoffBody atlas c i) (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
      ∃ hy : center i+(s:ℝ) • y∈e.target,
      center i+(s:ℝ) • y=atlas.chart i x ∧ e.symm (center i+(s:ℝ) • y)=x ∧
      atlas.chart i x∈Metric.ball (atlas.chart i a) (rooms.radius a/8) ∧
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy rates.1 rates.2 (seeds.framePrice href imm c charts a) ∧
      ElectedFullOperatorAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy rates.1 rates.2 (seeds.framePrice href imm c charts a) := by
  obtain ⟨a,ha,pay⟩ := funded_polar_material_full_jet («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
    (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (materialHeight:=materialHeight) (h₀:=h₀) (h₇:=h₇)
    (hu:=hu) (heightSmooth:=heightSmooth) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
    (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (polarGap:=polarGap)
    (names:=names) (rooms:=rooms) (seeds:=seeds) (Radii:=Radii) (baseField:=baseField) (spray:=spray)
    (parameter:=parameter) (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
    j href hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite smoothWeight c charts x
  refine ⟨a,ha,?_⟩
  intro center s
  obtain ⟨y,hy,value,src,core,full⟩ := pay center s
  refine ⟨y,hy,value,src,core,full,?_⟩
  let i := rooms.chart a
  have valid : tsupport (atlas.cutoff i)⊆(extChartAt IM (c i)).target := by
    change tsupport (atlas.cutoff i) ⊆ (extChartAt IM (c i)).target
    rw [←charts i]
    exact atlas.supportCutoff i
  have pos := fundedObservationPrices_positive b «D» raw z m ρ sf θ d ds ε δ C code weight bound₄
    materialRad baseField spray parameter (c i) j smoothWeight hf hd hflag hsite hsolved
    (originalCutoffBody atlas c i) (originalCutoffBody_compact atlas c i valid) (originalCutoffBody_source atlas c i valid)
  exact ElectedFullJetReadAt.complete_operator («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=materialHeight₀) (h₀:=h₀)
      (hu:=hu) (hh:=smoothHeight₀) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=polarGap)
      (names:=names) (S:=seeds.original a) (basis:=seeds.basis a)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b (c i) (center i) s y hy _ _ _
    pos.1.le pos.2.le (seeds.framePrice_pos href imm c charts a).le full

/-- The finite Gaussian rows and the full shape operator use the same early
width. Its additional factor is determined by the original funded counts. -/
theorem full_packet_common_width {I B₀ : Type*} [Fintype I] (M₀ η : ℝ) (P A : I→ℝ)
    (hM : 0≤M₀) (hη : 0<η) (hP : ∀ i,0≤P i) (hA : ∀ i,0≤A i) :
    ∃ ratio>0,∀ (rooms : Finset B₀) (index : B₀→I) (L : B₀→ℝ), (∀ x∈rooms,0≤L x) →
      ∃ last>0,∀ s rp : Installation.FiniteInstallationFamily.Scale,(s:ℝ)/(rp:ℝ)<ratio → (s:ℝ)<last → ∀ x∈rooms,
        let fee := P (index x)*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L x*A (index x)
        M₀*fee<η ∧ completePacketOutputBound «D».beforePulse ((2*n-1)-n)*fee<η := by
  let carrier := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  let total := max M₀ carrier
  have ht : 0≤total := hM.trans (le_max_left _ _)
  obtain ⟨ratio,hr,pay⟩ := finite_original_packet_widths_on_menu (B:=B₀) total η P A ht hη hP hA
  refine ⟨ratio,hr,?_⟩
  intro rooms index L hL
  obtain ⟨last,hl,p⟩ := pay rooms index L hL
  refine ⟨last,hl,?_⟩
  intro s rp hs hlast x hx fee
  have cap : total*fee<η := p s rp hs hlast x hx
  have nonneg : 0≤fee := add_nonneg (mul_nonneg (hP _) (add_nonneg s.property.le (div_nonneg s.property.le rp.property.le)))
    (mul_nonneg (mul_nonneg s.property.le (hL x hx)) (hA _))
  exact ⟨(mul_le_mul_of_nonneg_right (le_max_left _ _) nonneg).trans_lt cap,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) nonneg).trans_lt cap⟩

end PolarRooms
end Complete
#print axioms originalCutoffBody_compact
#print axioms originalCutoffBody_source
#print axioms original_cutoff_ratio
#print axioms elected_polar_model_kernel_jet_price
#print axioms elected_polar_model_full_jet_price
#print axioms elected_polar_model_prepaid_jet_price
#print axioms OriginalPolarSeeds.framePrice_pos
#print axioms funded_polar_cutoff_full_jet_at_seed_price
#print axioms funded_polar_cutoff_full_jet_price
#print axioms OriginalPolarSeeds.original_terminal_width
#print axioms funded_polar_material_full_jet
#print axioms funded_polar_material_operator_price
#print axioms full_packet_common_width

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
