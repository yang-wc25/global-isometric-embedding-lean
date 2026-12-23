import CriticalEmbedding.Coefficients.NativeMaterialSpectralCharts

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold IsManifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
  SpectralRoomShared.relClosed SpectralRoomShared.sqNorm SpectralRoomShared.compactAngle
  SpectralRoomShared.oldNorm SpectralRoomShared.oldSpace SpectralRoomShared.oldFinite
  NewBatch05.realAngleChartedSpace SpectralRoomShared.sprayTorusChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n (ReferenceAmbient n)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n}

local notation "Nrm" => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Icc (0:ℝ) 1
local notation "UnitMark" => (M × Icc (0:ℝ) 1) × Torus (n/20)
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)
local notation "ChartSpace" => (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (CriticalEmbedding.E n →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)


section ReachedTime

open _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing SliceCoordinates NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open Installation.FiniteInstallationFamily hiding Scale
open CriticalEmbedding.ThirdBatch06
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype SpectralRoomShared.formAddGroup

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "angles₀" s:arg x:arg => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x
variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)
local notation "mem₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x => (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1

local notation "data₁" => innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak mem₄
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin «D».beforePulse → Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : Scale) (up : ℝ)
local notation "states" => realize (n := n) data₁ graphCols graph₀ radii slopes rp up
variable (gap : ∀ j ≤ «D».beforePulse,
  let data₀ := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
  let graph₁ := Reference.referenceGraph u height h₀
  let cols₀ := actualGraphColumns data₀ f u height h₀ hi door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
  let st₀ := realize (n := n) data₀ cols₀ graph₁ radii slopes rp up
  ProjectionDoor (n := n) (st₀ j).F (st₀ (j+1)).F)
local notation "prior" => states «D».beforePulse
local notation "pulse₁" => incomingPulseMark data₁ graphCols graph₀ prior graphValid
  (realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) (Reference.referenceGraph u height h₀) x)
  (basis : ∀ x, CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (ord : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField
local notation "fullAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg P₀:arg A₀:arg L₀:arg => ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ P₀ A₀ L₀
local notation "paidAt" j₀:arg b₀:arg c₀:arg pt₀:arg s₀:arg y₀:arg hy₀:arg e₀:arg k₀:arg => ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j₀ b₀ c₀ pt₀ s₀ y₀ hy₀ e₀ k₀

local notation "endState" => states («D».beforePulse+1)
local notation "endCarry" => realize_carries data₁ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "splitAt" => realizedTerminalSplit data₁ f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄ radii slopes rp up gap
local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "fraction" => fun i : Fin «D».beforePulse => donorFraction σ target₀ i.castSucc

local notation "carried" => recipeCarriedAxes graph₀ S endState endCarry
local notation "pulseVector" => fun x => pulseK data₁ graphCols prior (x,(rp:ℝ)⁻¹*(data₁).pulsePhase x)
local notation "fullFrame" inv₀:arg point₀:arg => recipeTerminalFrame names data₁ fraction inv₀ point₀
  (fun y => carried (inv₀ (point₀ y))) pulseVector

local notation "time₁" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (pulse₁ x))
local notation "electedField" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁
local notation "chartFourier" π₀:arg => electedChartFourier «D» raw z m ρ sf θ d ds ε δ C code seed
  ord₄ materialRad baseField spray (materialRawDecode parameter) time₁ π₀
local notation "debit" => electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
  Radii ord pulseRatio terminalRatio strength
local notation "Par" => Parameter

section OriginalNominalPacket

open Installation.FiniteInstallationFamily hiding Scale

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
local notation "RowCoord" => StressCoordinateModel n
local notation "Val₀" => ((RowCoord →L[ℝ] Paid₀)×(RowCoord →L[ℝ] Amb))
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "free₀" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
  weight bounded materialRad baseField spray parameter c
local notation "join₀" => joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
  (chartMaterialStressFrame j b c).symm.toContinuousLinearMap
local notation "Ω₀" => (chart₀).target ×ˢ (univ : Set (Vel×ℝ))

/-- The entire nominal value uses no terminal history, correction scale or
choice of output coordinates in the material normal fiber. -/
def nominalPacketShape (p : Host₀) : Fibre →L[ℝ] Obs₀ := join₀ (free₀ p)

/-- The unscaled angular derivative at the very same mark, acting on all
material tangents and all stress coordinates. -/
def nominalPacketDerivative (p : Host₀) : Model →L[ℝ] Fibre →L[ℝ] Obs₀ :=
  let insert := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
  let speed := fderiv ℝ (Φ ∘ (chart₀).symm) p.1
  (join₀).comp ((fderiv ℝ free₀ p).comp (insert.comp speed))

local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "D₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

theorem nominalPacket_smooth
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    ContDiffOn ℝ ∞ C₀ Ω₀ ∧ ContDiffOn ℝ ∞ D₀ Ω₀ := by
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have ds₀ : ContDiffOn ℝ ∞ (fderiv ℝ free₀) Ω₀ := ss.fderiv_of_isOpen oo (by simp)
  have phi : ContDiffOn ℝ ∞ (Φ ∘ (chart₀).symm) (chart₀).target :=
    ((masterSlowMap_smooth (fundedTorusAxis n) raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have pull : MapsTo (Prod.fst : Host₀→Model) Ω₀ (chart₀).target := fun _ hz => hz.1
  have dphi : ContDiffOn ℝ ∞ (fun p : Host₀ => fderiv ℝ (Φ ∘ (chart₀).symm) p.1) Ω₀ :=
    (phi.fderiv_of_isOpen (isOpen_extChartAt_target (I:=IM) c) (by simp)).comp contDiff_fst.contDiffOn pull
  constructor
  · exact (join₀).contDiff.comp_contDiffOn ss
  · exact contDiffOn_const.clm_comp (ds₀.clm_comp (contDiffOn_const.clm_comp dphi))

/-- The whole ambient full shape and the unscaled angular derivative have one
finite-order price on a compact material chart and both closed phase intervals.
The price is chosen before any output frame or transfer history. -/
theorem nominalPacket_compact_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t∈Icc (-Real.pi) Real.pi,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ‖iteratedFDeriv ℝ k (A i) w‖≤price ∧ ‖iteratedFDeriv ℝ k (P i) w‖≤price := by
  intro A P
  let box := Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi
  let B (i : J) : Set Host₀ := ((extChartAt IM (chart i)) '' K i) ×ˢ box
  let U (i : J) : Set Host₀ := (extChartAt IM (chart i)).target ×ˢ univ
  have comp (i : J) : IsCompact (B i) :=
    ((compact i).image_of_continuousOn ((continuousOn_extChartAt (I:=IM) (chart i)).mono (inside i))).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have opened (i : J) : IsOpen (U i) :=
    (isOpen_extChartAt_target (I:=IM) (chart i)).prod isOpen_univ
  have sub (i : J) : B i⊆U i := by
    rintro w ⟨⟨x,hx,same⟩,_⟩
    refine ⟨?_,mem_univ _⟩
    rw [←same]
    exact (extChartAt IM (chart i)).map_source (inside i hx)
  have reg (i : J) : ContDiffOn ℝ ∞ (A i) (U i) ∧ ContDiffOn ℝ ∞ (P i) (U i) :=
    nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j smooth hf hd hsf hds solved
  obtain ⟨p,hp,hA⟩ := compactChartFiniteOrders order A B U comp opened sub
    (fun i => (reg i).1.of_le (by simp))
  obtain ⟨q,hq,hP⟩ := compactChartFiniteOrders order P B U comp opened sub
    (fun i => (reg i).2.of_le (by simp))
  refine ⟨max p q,hp.trans_le (le_max_left _ _),?_⟩
  intro i x hx a ha t ht k hk w
  have mem : w∈B i := ⟨⟨x,hx,rfl⟩,ha,ht⟩
  exact ⟨(hA i k hk w mem).trans (le_max_left _ _),(hP i k hk w mem).trans (le_max_right _ _)⟩

/-- The same jets read in any orthonormal normal coordinates and in any actual
row ordering. The output map is frozen at the tested point. -/
theorem nominalPacket_frozen_output_jets (order : ℕ)
    {J : Type*} [Fintype J] (chart : J→M) (K : J→Set M)
    (compact : ∀ i, IsCompact (K i)) (inside : ∀ i,K i⊆(extChartAt IM (chart i)).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    let A := fun i => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    let P := fun i => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j
    ∃ price>0,∀ i (x : M),x∈K i → ∀ a∈Metric.closedBall (0:Vel) Real.pi,
      ∀ t∈Icc (-Real.pi) Real.pi,∀ k≤order,
      let w : Host₀ := ((extChartAt IM (chart i)) x,a,t)
      ∀ {h : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
        (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) (dirs : Fin k→Host₀)
        (u : Model) (Q : Fibre),
      let carrier := completeObservationMap names (Nrm x) frame
      let cost := price*(∏ l,‖dirs l‖)
      ‖carrier (((iteratedFDeriv ℝ k (A i) w) dirs) Q)‖≤cost*‖Q‖ ∧
        ‖carrier ((((iteratedFDeriv ℝ k (P i) w) dirs) u) Q)‖≤cost*‖u‖*‖Q‖ := by
  intro A P
  obtain ⟨p,hp,all⟩ := nominalPacket_compact_jets b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded j order chart K compact inside smooth hf hd hsf hds solved
  let cap := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  have pos : 0<cap := completePacketOutputBound_pos _ _
  refine ⟨cap*p,mul_pos pos hp,?_⟩
  intro i x hx a ha t ht k hk w h names frame dirs u Q carrier cost
  have price := all i x hx a ha t ht k hk
  let factor := ∏ l,‖dirs l‖
  have nn : 0≤factor := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have row : ‖carrier‖≤cap := (completeObservationMap_norm_le names (Nrm x) frame).trans_eq
    (completeObservationBound_eq_output names)
  let Aval := (iteratedFDeriv ℝ k (A i) w) dirs
  let Pval := (iteratedFDeriv ℝ k (P i) w) dirs
  have hA : ‖Aval‖≤p*factor := ((iteratedFDeriv ℝ k (A i) w).le_opNorm dirs).trans
    (mul_le_mul_of_nonneg_right price.1 nn)
  have hP : ‖Pval‖≤p*factor := ((iteratedFDeriv ℝ k (P i) w).le_opNorm dirs).trans
    (mul_le_mul_of_nonneg_right price.2 nn)
  have measure (v : Obs₀) {bound : ℝ} (good : ‖v‖≤bound) : ‖carrier v‖≤cap*bound :=
    (carrier.le_opNorm v).trans (mul_le_mul row good (norm_nonneg _) pos.le)
  have vA := (Aval.le_opNorm Q).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg Q))
  have vP := (Pval.le_opNorm u).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg u))
  have vPQ := ((Pval u).le_opNorm Q).trans (mul_le_mul_of_nonneg_right vP (norm_nonneg Q))
  constructor
  · calc
      _ ≤ cap*((p*factor)*‖Q‖) := measure (Aval Q) vA
      _ = cost*‖Q‖ := by dsimp only [cost,factor]; ring
  · calc
      _ ≤ cap*((p*factor*‖u‖)*‖Q‖) := measure (Pval u Q) vPQ
      _ = cost*‖u‖*‖Q‖ := by dsimp only [cost,factor]; ring

local notation "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t:arg => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation "cols₀" t:arg x:arg => (fun l => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)
local notation "held₀" => nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
local notation "res₀" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray decode₀

/-- The nominal value evaluates the elected held and Fourier operators
on the same original tensor at a free angle and pulse phase. -/
theorem nominalPacketShape_original (x : M) (hx : x∈(chart₀).source)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) (Q : Fibre) :
    let T := (originalChartTensorEquiv j hx).symm Q
    let φ := fun i => (a i : Real.Angle)
    let G := Hold (x,φ,pulseMark x t)
    let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
    C₀ (chart₀ x,a,t) Q=((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G T),(R T).val) := by
  intro T φ G R
  let y := (chartMaterialStressFrame j b c).symm Q
  have co : T=originalStressFrame b c x hx y := chartMaterialStressFrame_inverse j b hx Q
  have original : free₀ (chart₀ x,a,t) =
      (held₀ (chart₀ x,a,(pulseMark x t).val),res₀ (time₀ t) b c (chart₀ x,a,0)) := by
    apply Prod.ext
    · change held₀ (chart₀ x,a,(pulseMark ((chart₀).symm (chart₀ x)) t).val)=_
      rw [(chart₀).left_inv hx]
    · dsimp only [freeMaterialPacket,rotatedChartResidual]
      apply Finset.sum_congr rfl
      intro l _
      rfl
  change join₀ (free₀ (chart₀ x,a,t)) Q=_
  rw [original,co]
  apply Prod.ext
  · ext i
    exact nativeIntegerHeldChart_original b c «D» raw z m ρ θ d ds δ C code ε hf solved x hx a (pulseMark x t) y i
  · exact rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray decode₀
      (time₀ t) b c hf x hx a 0 y

/-- The full nominal derivative reads the exact angular speed covector
at every free mark. Its equality holds for every physical output row. -/
theorem nominalPacketDerivative_original (x : M) (hx : x∈(chart₀).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h→ℝ) (Q : Fibre) (v : Model) :
    let at₀ := (chart₀ x,a,t)
    let φ := fun i => (a i : Real.Angle)
    let T := (originalChartTensorEquiv j hx).symm Q
    let tangent := (chart_tangent_equiv hx).choose.symm v
    chartOutputCovector e (completeObservationMap names (Nrm x) frame (D₀ at₀ v Q)) =
      physicalFastCovector «D» raw z sf d ds δ C code x T φ (cols₀ t x) names frame e tangent := by
  intro at₀ φ T tangent
  let ω₀ := fderiv ℝ (Φ ∘ (chart₀).symm) (chart₀ x) v
  let arc := fun h : ℝ => a+h • ω₀
  let ins := fun a' : Vel => (chart₀ x,a',t)
  let reader := (chartOutputCovector e).comp (completeObservationMap names (Nrm x) frame)
  let evaluate : Val₀ →L[ℝ] ℝ := reader.comp ((ContinuousLinearMap.apply ℝ Obs₀ Q).comp join₀)
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have inΩ : at₀∈Ω₀ := ⟨(chart₀).map_source hx,mem_univ _⟩
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have base := (ss.contDiffAt (oo.mem_nhds inΩ)).differentiableAt (by simp)
  have vins := (hasFDerivAt_const (𝕜:=ℝ) (chart₀ x) a).prodMk
    ((hasFDerivAt_id (𝕜:=ℝ) a).prodMk (hasFDerivAt_const (𝕜:=ℝ) t a))
  have derivative := evaluate.hasFDerivAt.comp a (base.hasFDerivAt.comp a vins)
  have ds₀ : HasDerivAt arc ω₀ 0 := by
    apply hasDerivAt_pi.mpr
    intro j₀
    change HasDerivAt (fun h : ℝ => a j₀ + h • ω₀ j₀) (ω₀ j₀) 0
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (ω₀ j₀)).const_add (a j₀)
  have zero : arc 0=a := by simp [arc]
  have derAt : HasDerivAt (fun h : ℝ => evaluate (free₀ (ins (arc h))))
      (chartOutputCovector e (completeObservationMap names (Nrm x) frame (D₀ at₀ v Q))) 0 := by
    let J := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
    have vd : HasFDerivAt (fun y : Vel => evaluate (free₀ (ins y)))
        (evaluate.comp ((fderiv ℝ free₀ at₀).comp J)) (arc 0) := by
      rw [zero]
      exact derivative
    exact vd.comp_hasDerivAt 0 ds₀
  apply derAt.unique
  have true₀ := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord₄
    x (pulseMark x t) tangent φ T (cols₀ t x) names frame e
  apply true₀.congr_of_eventuallyEq
  filter_upwards with h
  have angle : (fun i => (((arc h) i:ℝ):Real.Angle))=torusLine φ ω₀ h :=
    funext fun i => Real.Angle.coe_add _ _
  have read := nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx hf solved (arc h) t Q
  change chartOutputCovector e (completeObservationMap names (Nrm x) frame (C₀ (chart₀ x,arc h,t) Q))=_
  rw [read,angle]
  rw [completeObservationMap_on_packet names (Nrm x) frame (Hold (x,torusLine φ ω₀ h,pulseMark x t)).toLinearMap
    (originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) (torusLine φ ω₀ h)) T]
  rw [chartOutputCovector_apply,
    show ω₀=mvfderiv IM Φ x tangent from masterSpeed_in_chart «D» raw hf c x hx v]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem gaussianValuePacket_apply_eq
    (mark : UnitMark) {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) (A : Old mark.1.1) :
    gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord₄)
      materialRad baseField mark labels basis parameter A =
      packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
        (originalFourierResidual «D» raw z sf ds mark.1.1
          (fun l => (materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2) A := by
  have hcol : (fun l => (gaussianValueColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) =
      (fun l => (materialMarkColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) :=
    funext fun l => congrArg (fun T : FourEnergy →L[ℝ] Amb => ((Nrm mark.1.1).orthogonalProjectionOnto.comp T).toLinearMap)
      (materialSpray_pullback (f := f) ord₄ materialRad baseField (materialRawDecode (n := n) parameter) mark.1 ((sprayLabel n).symm l))
  change packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
      (originalFourierResidual «D» raw z sf ds mark.1.1
        (fun l => (gaussianValueColumn (f := f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2) A = _
  rw [hcol]

private theorem nominalPacketShape_eq_chartNamedShape
    (mark : UnitMark) (hx : mark.1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=mark.2)
    (pulse : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2=pulseMark mark.1.1 t)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm mark.1.1) :
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
      materialRad baseField mark labels basis parameter
    fr.comp (C₀ z₀) = chartNamedShape j hx packet.toLinearMap := by
  intro x z₀ fr packet
  let T := originalChartTensorEquiv j hx
  have cols : cols₀ t x=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter := by
    funext l
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code (materialPulseInterval 4).2.1 materialRad baseField spray]
    apply ContinuousLinearMap.ext
    intro h
    apply Subtype.ext
    have hpt : (time₀ t) x = physicalPulseCoordinate (materialPulseInterval 4).2.1
        (sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2) :=
      congrArg (physicalPulseCoordinate (materialPulseInterval 4).2.1) pulse.symm
    simp only [SliceCoordinates.electedSliceColumn,ContinuousLinearMap.coe_codRestrict_apply,hpt]
    rfl
  apply ContinuousLinearMap.ext
  intro Q
  ext i
  have h1 : (fr.comp (C₀ z₀) Q) i =
      packetStratumRows labels basis (Hold (sprayMark ord₄ mark)).toLinearMap
        (originalFourierResidual «D» raw z sf ds x
          (fun l => (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2)
        (T.symm Q) i := by
    change (completeObservationMap labels (Nrm x) basis (C₀ z₀ Q)) i = _
    rw [nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray
      parameter bounded c j x hx hf solved a t Q, angular, ←pulse, cols]
    rw [completeObservationMap_on_packet labels (Nrm x) basis
      (Hold (x,mark.2,sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ mark.1.2)).toLinearMap
      (originalFourierResidual «D» raw z sf ds x
        (fun l => (materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter l).toLinearMap) mark.2)
      (T.symm Q)]
    rfl
  have h2 : (chartNamedShape j hx packet.toLinearMap Q) i = packet (T.symm Q) i :=
    (congrArg (fun R : Fibre => chartNamedShape j hx packet.toLinearMap R i) (T.apply_symm_apply Q).symm).trans
      (chartNamedShape_apply j hx packet.toLinearMap (T.symm Q) i)
  exact h1.trans ((congrFun (gaussianValuePacket_apply_eq «D» raw z m ρ sf θ d ds ε δ C code
    Radii baseField parameter mark labels basis (T.symm Q)) i).symm.trans h2.symm)

section Core

variable {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField μ}
  {old : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a₀ : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha₀ : (old,a₀)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
local notation "site₀" p₀:arg u₀:arg => (u₀,(P.rawRead (p₀,u₀)).2)
local notation "cmp₀" => P.cubicCompression b old (site₀ old a₀)
  (P.within_support (materialRawDecode old,a₀) ha₀) imm
variable {onto₀ : Surjective (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm)}
  {stress₀ : (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm).ker} {sign : ℝ}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a₀,(P.rawRead (old,a₀)).2)))
    (P.cubicCompression b old (a₀,(P.rawRead (old,a₀)).2) (P.within_support (materialRawDecode old,a₀) ha₀) imm) onto₀ stress₀ sign
    plane (Submodule.span ℝ (range (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)))) (originalMaterialPivot pivot)
    (P.cubicBeta (a₀,(P.rawRead (old,a₀)).2)) (P.cubicMask (a₀,(P.rawRead (old,a₀)).2)) n}
local notation "w₀" a:arg ξ:arg => ((parameter,a),ξ)
local notation "width₄" => (materialPulseInterval 4).2.1
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

/-- The signed point on the nominal full jet is purchased on the original
Gaussian core. All four contraction matrices are literally the elected
ones; neither a slow-jet error nor a cell-guard hypothesis enters here. -/
theorem MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledWeakCubicSuccess labels j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  intro mark x z₀ fr des σ₀
  let w := w₀ u ξ
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord:=ord₄)
    materialRad baseField mark labels basis parameter
  let shape := chartNamedShape j hx packet.toLinearMap
  let hs := P.within_support (materialRawDecode parameter,u) hp
  let cot := P.cotangentReindex (site₀ parameter u) hs
  let move := cot.trans (originalChartCotangentEquiv hx)
  let Y := fun i => P.gaussianLeftTensor b old a₀ ha₀ imm parameter u hp (L.left group w i)
  let T := originalChartTensorEquiv j hx
  let table := fun row => fullShapeJetTableFor j metric coords (shape,des) (move (L.u group w))
    (move (L.right group w row)) (fun i => T (Y i))
  let original := L.gaussianMatrices b P (completeOutputOrder «D».beforePulse (n-1))
    (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1) w group
  have timeEq : freePacketTime weight bounded (x,t)=mark.1.2 := by
    change physicalPulseCoordinate width₄ (pulseMark x t)=mark.1.2
    rw [←pulse]
    apply Subtype.ext
    change (lo₄+(hi₄-lo₄)*(mark.1.2:ℝ)-lo₄)/(hi₄-lo₄)=(mark.1.2:ℝ)
    field_simp [(sub_pos.mpr width₄).ne'] <;> ring
  have cols : cols₀ t x=materialMarkColumn (f:=f) ord₄ materialRad baseField mark parameter := by
    funext l
    rw [materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width₄ materialRad baseField spray]
    apply ContinuousLinearMap.ext
    intro h
    apply Subtype.ext
    have hpt : (time₀ t) x = physicalPulseCoordinate width₄ (sprayPulse lo₄ hi₄ ord₄ mark.1.2) :=
      congrArg (physicalPulseCoordinate width₄) pulse.symm
    simp only [SliceCoordinates.electedSliceColumn,ContinuousLinearMap.coe_codRestrict_apply,hpt]
    rfl
  have named : fr.comp (C₀ z₀)=shape :=
    nominalPacketShape_eq_chartNamedShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j mark hx a t angular pulse hf solved labels basis
  have matchEntry (ν row : Fin 2) (i k : Fin 96) :
      ((table ν).1.transpose*(table row).2) i k=((original.1 ν).transpose*original.2 row) i k := by
    let e := P.gaussianNormalRead parameter u hp labels basis (L.u group w) (L.right group w row)
    let tangent := originalStressTangent x (Y i) (cot (L.right group w ν))
    let chartV := (chart_tangent_equiv hx).choose tangent
    have left := L.terminal_contraction_apply w (sub hw) hp group ν row i k width₄ spray gonto
      labels basis j metric positive coords hx des
    have right := L.product_fast_read w (sub hw) hp group ν row i k width₄ spray hf gonto labels basis
    have equal := nominalPacketDerivative_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx smooth hf hd hsf hds solved a t labels basis e (T (Y k)) chartV
    change chartOutputCovector e (fr (D₀ z₀ chartV (T (Y k))))=physicalFastCovector «D» raw z sf d ds δ C code x
      (T.symm (T (Y k))) (fun i => (a i:Real.Angle)) (cols₀ t x) labels basis e
      ((chart_tangent_equiv hx).choose.symm chartV) at equal
    rw [LinearEquiv.symm_apply_apply,angular,cols] at equal
    have vv : (chart_tangent_equiv hx).choose.symm chartV=tangent :=
      (chart_tangent_equiv hx).choose.symm_apply_apply tangent
    rw [vv] at equal
    exact left.trans (equal.trans right.symm)
  have horg : original = P.movingGaussianMatrices b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
      (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
      parameter u hp (L.u group w) (L.right group w) (L.left group w) := dite_eq_left hp
  have sameOriginal : P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
      (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
      L.u L.right L.left w group=pairStructuredReading original :=
    (dite_eq_left hp).trans (congrArg pairStructuredReading horg.symm)
  have same : L.terminalGroupTarget w hp group labels basis j metric coords hx des=pairStructuredReading original :=
    (pairStructuredReading_prod (fun i => (table i).1) (fun i => (table i).2)).trans
      ((congrArg cubicStructuredReading (funext fun ν => funext fun row => Matrix.ext (matchEntry ν row))).trans
        (pairStructuredReading_prod original.1 original.2).symm)
  have eqTarget := same.trans sameOriginal.symm
  refine ⟨eqTarget,?_,?_⟩
  · have hdist : dist (L.terminalGroupTarget w hp group labels basis j metric coords hx des)
        (P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
          (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
          L.u L.right L.left w group) ≤ low :=
      (congrArg (fun z => dist z _) eqTarget).trans_le ((dist_self _).trans_le hlow)
    have stored := L.installed_rows_at_core_of_jet_distance (g:=g) width₄ spray group v K low core sub w hw hp gonto
      labels basis j metric coords hx des hdist
    have weak := L.high_named_weak_independent w (sub hw) hp group width₄ spray gonto labels basis j metric positive hx
    have hinst : InstalledWeakCubicSuccess labels j metric coords shape des (T σ₀) sign :=
      ⟨move (L.u group w),fun i => move (L.right group w i),fun i => T (Y i),stored,weak⟩
    exact Eq.subst (motive := fun S => InstalledWeakCubicSuccess labels j metric coords S des (T σ₀) sign) named.symm hinst
  · let X := P.cubicCompression b parameter (site₀ parameter u) hs imm
    let moved := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ)
    let N := P.nativeStressAtMark b parameter u hp imm
    have hphys := L.physical w (sub hw)
    have onto := hphys.choose_spec.2.2.2.2.choose
    have hpen := P.gaussian_full_shape_pencil b width₄ spray parameter u hp imm onto gonto labels basis j hx
    refine Exists.elim hpen.2 fun lift hlift => ?_
    have mat := hphys.choose_spec.1
    have rep : (N moved).val=P.heldTensor b (site₀ parameter u) hs moved.val := by
      apply original_polar_ext j hx
      intro l
      refine Exists.elim (cot.surjective l) fun k hk => ?_
      rw [←hk]
      exact (mat.2.1 moved k k).symm.trans (P.heldTensor_read b (site₀ parameter u) hs moved.val k k)
    have eqv : (lift moved).val=originalChartTensorEquiv j hx σ₀ :=
      (hlift.1 moved).trans (congrArg (originalChartTensorEquiv j hx) rep.symm)
    exact ((ContinuousLinearMap.congr_fun named (T σ₀)).trans (congrArg shape eqv.symm)).trans (lift moved).property

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign ∧
      (fr.comp (C₀ z₀)) (originalChartTensorEquiv j hx σ₀)=0 := by
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    L g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨ans.1,ans.2.1.forget,ans.2.2⟩

theorem MaterialKernelPatch.RawSignedProgram.nominal_core_installed
    (L : P.RawSignedProgram b old a₀ ha₀ imm F)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (group : Fin (n/(17*96))) (v : Fin 96→ℝ)
    (K : Set ((Par×ChartSpace)×CubicKernelCoordinates (cmp₀).ker)) (low : ℝ)
    (core : L.gaussianCoreReadings g group v K low) (hlow : 0≤low) (sub : K⊆L.region)
    (u : ChartSpace) (ξ : CubicKernelCoordinates (cmp₀).ker) (hw : w₀ u ξ∈K) (hp : (parameter,u)∈P.rawSource)
    (gonto : Surjective (Hold (sprayMark ord₄ (μ u))))
    (hx : (μ u).1.1∈(chart₀).source) (a : Vel) (t : ℝ)
    (angular : (fun i => (a i:Real.Angle))=(μ u).2)
    (pulse : sprayPulse lo₄ hi₄ ord₄ (μ u).1.2=pulseMark (μ u).1.1 t)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h r : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ u).1.1)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let mark := μ u
    let x := mark.1.1
    let z₀ := (chart₀ x,a,t)
    let fr := completeObservationMap labels (Nrm x) basis
    let des := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₀ z₀)
    let σ₀ := (P.nativeStressAtMark b parameter u hp imm
      (P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv (cmp₀).ker).symm ξ))).val
    L.terminalGroupTarget (w₀ u ξ) hp group labels basis j metric coords hx des =
      P.continuedGaussianTarget b old a₀ ha₀ imm (completeOutputOrder «D».beforePulse (n-1))
        (fun y => originalGaussianBasis (f:=f) imm (μ y).1.1) (fun y => originalGaussianTangent b (μ y).1.1)
        L.u L.right L.left (w₀ u ξ) group ∧
      InstalledCubicSuccess j metric coords (fr.comp (C₀ z₀)) des (originalChartTensorEquiv j hx σ₀) sign := by
  let h := MaterialKernelPatch.RawSignedProgram.nominal_core_installed_and_kernel
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε)
    (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (c:=c) (j:=j)
    L g group v K low core hlow sub u ξ hw hp gonto hx a t angular pulse smooth hf hd hsf hds solved
    labels basis metric positive coords
  exact ⟨h.1,h.2.1⟩

end Core

end OriginalNominalPacket
end ReachedTime

#print axioms nominalPacket_smooth
#print axioms nominalPacket_compact_jets
#print axioms nominalPacket_frozen_output_jets
#print axioms nominalPacketDerivative_original
#print axioms MaterialKernelPatch.RawSignedProgram.nominal_core_installed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
