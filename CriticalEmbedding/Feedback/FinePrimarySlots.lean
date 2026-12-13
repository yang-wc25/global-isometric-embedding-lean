import CriticalEmbedding.Feedback.FineWholeTable

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredFineAssemblyFields
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}


section RegisteredFinePrimarySlots
open Metric MeasureTheory Endpoint.PrimaryGaussianTransport
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical MeasureTheory
set_option maxHeartbeats 80000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The choice is indexed by the image of the angular rule. Each occurrence
keeps its own quadrature mass, including occurrences of a repeated point. -/
theorem registered_fine_primary_rule
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (receipt : Θ → (M → Y) → (M → Y) → Prop)
    (buy : ∀ θ ∈ range Q.point, ∃ U V : M → Y,
      ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧ receipt θ U V) :
    ∃ P : GlobalSamplingPrimary Θ n M,
      (∀ θ ∈ range Q.point, receipt θ (P.realPosition θ) (P.imagPosition θ)) ∧
      (∀ j k, Q.point j = Q.point k →
        P.realPosition (Q.point j) = P.realPosition (Q.point k) ∧
        P.imagPosition (Q.point j) = P.imagPosition (Q.point k)) := by
  classical
  choose U V su sv paid using fun θ : ↥(range Q.point) => buy θ.val θ.property
  let re := fun θ : Θ => if ht : θ ∈ range Q.point then U ⟨θ,ht⟩ else (0 : M → Y)
  let im := fun θ : Θ => if ht : θ ∈ range Q.point then V ⟨θ,ht⟩ else (0 : M → Y)
  let P : GlobalSamplingPrimary Θ n M := ⟨re,im,by
    intro θ
    by_cases ht : θ ∈ range Q.point
    · simp only [re,dif_pos ht]
      exact su ⟨θ,ht⟩
    · simp only [re,dif_neg ht]
      exact contMDiff_const,by
    intro θ
    by_cases ht : θ ∈ range Q.point
    · simp only [im,dif_pos ht]
      exact sv ⟨θ,ht⟩
    · simp only [im,dif_neg ht]
      exact contMDiff_const⟩
  refine ⟨P,?_,fun j k h => ⟨congrArg P.realPosition h,congrArg P.imagPosition h⟩⟩
  intro θ ht
  change receipt θ (re θ) (im θ)
  simp only [re,im,dif_pos ht]
  exact paid ⟨θ,ht⟩

#print axioms registered_fine_primary_rule

/-- A pair already specified on the slots descends to the common angles
as soon as its two unweighted fields agree on every fiber. -/
theorem registered_fine_primary_coherent
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (U V : Fin Q.count → M → Y)
    (su : ∀ j, ContMDiff IM 𝓘(ℝ,Y) ∞ (U j)) (sv : ∀ j, ContMDiff IM 𝓘(ℝ,Y) ∞ (V j))
    (same : ∀ j k, Q.point j = Q.point k → U j = U k ∧ V j = V k) :
    ∃ P : GlobalSamplingPrimary Θ n M, ∀ j,
      P.realPosition (Q.point j) = U j ∧ P.imagPosition (Q.point j) = V j ∧
      ∀ ρ : Θ → ℝ, let T := Q.positions (P.reweight ρ)
        T.realPosition j = Real.sqrt (Q.weight j * ρ (Q.point j)) • U j ∧
        T.imagPosition j = Real.sqrt (Q.weight j * ρ (Q.point j)) • V j := by
  let receipt := fun (θ : Θ) (F H : M → Y) => ∀ j, Q.point j = θ → F = U j ∧ H = V j
  obtain ⟨P,paid,_⟩ := registered_fine_primary_rule (n:=n) (M:=M) Q receipt (by
    rintro _ ⟨j,rfl⟩
    exact ⟨U j,V j,su j,sv j,fun k h => same j k h.symm⟩)
  refine ⟨P,?_⟩
  intro j
  obtain ⟨re,im⟩ := paid (Q.point j) ⟨j,rfl⟩ j rfl
  refine ⟨re,im,?_⟩
  intro ρ T
  constructor
  · change Real.sqrt (Q.weight j) • (Real.sqrt (ρ (Q.point j)) • P.realPosition (Q.point j)) = _
    rw [re,smul_smul,← Real.sqrt_mul (Q.positive j).le]
  · change Real.sqrt (Q.weight j) • (Real.sqrt (ρ (Q.point j)) • P.imagPosition (Q.point j)) = _
    rw [im,smul_smul,← Real.sqrt_mul (Q.positive j).le]

#print axioms registered_fine_primary_coherent

/-- The solved sheet gain is applied after the spatial and intensity
weights. The angular mass enters through the original positions map. -/
theorem registered_fine_primary_positions
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (P : GlobalSamplingPrimary Θ n M) (jac strength gain : ℝ) (jp : 0 ≤ jac)
    (j : Fin Q.count) :
    let base := P.reweight (fun _ => jac*strength)
    let fresh := base.reweight (fun _ => gain)
    let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength)
    (Q.positions base).realPosition j = amp • P.realPosition (Q.point j) ∧
    (Q.positions base).imagPosition j = amp • P.imagPosition (Q.point j) ∧
    (Q.positions fresh).realPosition j = (Real.sqrt gain*amp) • P.realPosition (Q.point j) ∧
    (Q.positions fresh).imagPosition j = (Real.sqrt gain*amp) • P.imagPosition (Q.point j) := by
  intro base fresh amp
  have mass (F : M → Y) : Real.sqrt (Q.weight j) • (Real.sqrt (jac*strength) • F) =
      amp • F := by
    dsimp only [amp]
    rw [smul_smul,← Real.sqrt_mul (Q.positive j).le,← Real.sqrt_mul jp,
      mul_left_comm (Q.weight j) jac]
  have total (F : M → Y) : Real.sqrt (Q.weight j) •
      (Real.sqrt gain • (Real.sqrt (jac*strength) • F)) = (Real.sqrt gain*amp) • F := by
    rw [smul_comm,mass,smul_smul]
  exact ⟨mass (P.realPosition (Q.point j)),mass (P.imagPosition (Q.point j)),
    total (P.realPosition (Q.point j)),total (P.imagPosition (Q.point j))⟩

#print axioms registered_fine_primary_positions

/-- Flattening new positions on the same atoms preserves the sampled
integer names, all physical wavelengths and every observer's clock.
At each slot the operator is exactly the single replacement reading. -/
theorem registered_fine_primary_clock
    {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
    {law : ∀ i, Measure (angle i)} {points : I → ℕ}
    (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
    (old fresh : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (v : Pos) :
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    R.weight.count = W.weight.count ∧ R.weight.mean = W.weight.mean ∧
    R.weight.wavelength = W.weight.wavelength ∧ R.label = W.label ∧
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let wave := chargedWaveRegister W.weight.count v later
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let T := fun o => WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
    let A := fun o => WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
    ∀ slot : Fin W.weight.count,
    let b := src slot
    let d₀ := registeredPrimaryWidth v
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun z => b.frequency (z-b.center)) (fun _ : Unit => (d₀:ℝ)^2)
    R.label slot = Finsupp.single (Sum.inl slot.val) 1 ∧ R.weight.wavelength slot = (v:ℝ)^2 ∧
    (∃ H : Set X, IsOpen H ∧ b.body ⊆ H ∧ EqOn ((A b.source).phase slot) carrier H) ∧
    ∀ o : L, R.weight.wavelength slot = actual.wavelength o (Sum.inl slot.val) ∧
      (A o).phase slot = (T o).phase slot ∧
      ∀ (e : OpenPartialHomeomorph M X) (z : X),
        fullIntegerVelocityOperators (A o) e z (some slot) =
          registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o) e
            (R.weight.realField slot) (R.weight.imagField slot) (R.weight.realSmooth slot) z := by
  intro W R
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro src other later wave actual T A slot b d₀ carrier
  obtain ⟨_,H,op,body,clock⟩ :=
    registered_fine_actual_clock src slot other later v b.source b.center b.frequency rfl rfl rfl
  refine ⟨rfl,rfl,⟨H,op,body,clock⟩,?_⟩
  intro o
  refine ⟨?_,rfl,?_⟩
  · change (v:ℝ)^2 = chargedWaveRegister W.weight.count v later (.inl slot.val)
    simp [chargedWaveRegister,slot.isLt]
  intro e z
  let S₁ := registeredFineSwap W slot (R.weight.realField slot) (R.weight.imagField slot)
    (R.weight.realSmooth slot)
  let tab := WeightCarrierTable.integer S₁.weight S₁.label (actual.phase o) (actual.wavelength o)
  obtain ⟨_,_,_,_,_,re,im,_⟩ := registered_fine_swap_same W slot (R.weight.realField slot)
    (R.weight.imagField slot) (R.weight.realSmooth slot) (actual.phase o) (actual.wavelength o)
  change S₁.weight.realField slot = R.weight.realField slot at re
  change S₁.weight.imagField slot = R.weight.imagField slot at im
  change fullIntegerVelocityOperators (A o) e z (some slot) =
    fullIntegerVelocityOperators tab e z (some slot)
  have phase : tab.phase slot z = (A o).phase slot z := rfl
  simp only [fullIntegerVelocityOperators,weightRealSlot,weightImagSlot,weightPhaseSlot,
    phase,re,im] <;> rfl

#print axioms registered_fine_primary_clock

/-- An exact scalar reading of the slot operators. Both components
carry the same factor because the phase register stays fixed. -/
theorem registered_fine_primary_scaled
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin W.weight.count)
    (φ : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ) (e : OpenPartialHomeomorph M X)
    (U V : M → Y) (su : ContMDiff IM 𝓘(ℝ,Y) ∞ U) (sv : ContMDiff IM 𝓘(ℝ,Y) ∞ V)
    (r : ℝ) (U₁ V₁ : M → Y) (su₁ : ContMDiff IM 𝓘(ℝ,Y) ∞ U₁)
    (re : U₁ = r • U) (im : V₁ = r • V) (z : X) :
    registeredFineSlotVelocity W i φ wave e U₁ V₁ su₁ z =
      r • registeredFineSlotVelocity W i φ wave e U V su z := by
  let read := registeredFineSlotVelocity W i φ wave e
  let b := ((WeightCarrierTable.integer W.weight W.label φ wave).phase i z)⁻¹
  have scaled (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (u : X) :
      weightChartVelocity e (r • F) z u = r • weightChartVelocity e F z u := by
    have vel : actualVelocity (I:=IM) (fun x => r • F x) (e.symm z) =
        r • actualVelocity (I:=IM) F (e.symm z) :=
      const_smul_mfderiv (smooth.mdifferentiable (by simp) (e.symm z)) r
    exact congrArg (fun d => d (inverseChartTangent e z u)) vel
  have atPoint (u : X) (F H : M → Y) (s : ContMDiff IM 𝓘(ℝ,Y) ∞ F) :
      (read F H s z).1 u = b.re • weightChartVelocity e F z u - b.im • weightChartVelocity e H z u ∧
      (read F H s z).2 u = (-b.im) • weightChartVelocity e F z u - b.re • weightChartVelocity e H z u := by
    let R := registeredFineSwap W i F H s
    have raw :
        (read F H s z).1 u = b.re • weightChartVelocity e (R.weight.realField i) z u -
          b.im • weightChartVelocity e (R.weight.imagField i) z u ∧
        (read F H s z).2 u = (-b.im) • weightChartVelocity e (R.weight.realField i) z u -
          b.re • weightChartVelocity e (R.weight.imagField i) z u := ⟨rfl,rfl⟩
    obtain ⟨_,_,_,_,_,real,imag,_⟩ := registered_fine_swap_same W i F H s φ wave
    change R.weight.realField i = F at real
    change R.weight.imagField i = H at imag
    rw [real,imag] at raw
    exact raw
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro u
    change (read U₁ V₁ su₁ z).1 u = r • (read U V su z).1 u
    rw [(atPoint u U₁ V₁ su₁).1,(atPoint u U V su).1,re,im,scaled U su,scaled V sv,
      smul_sub,smul_comm b.re r,smul_comm b.im r]
  · apply ContinuousLinearMap.ext
    intro u
    change (read U₁ V₁ su₁ z).2 u = r • (read U V su z).2 u
    rw [(atPoint u U₁ V₁ su₁).2,(atPoint u U V su).2,re,im,scaled U su,scaled V sv,
      smul_sub,smul_comm (-b.im) r,smul_comm b.re r]

#print axioms registered_fine_primary_scaled

/-- Choose the unweighted pair once per physical angle, before the sheet
gain is specified. The inverse ticket recovers the same room, lattice
center, angular node, mass and frequency as in the original table. -/
theorem registered_fine_primary_grid [DecidableEq L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L} {radius : ℝ}
    {Host : L → Type*} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=h) (Hh:=Host (owner p)) site (owner p)
      tensor metric (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) radius p)
    (part : ReachedGaussianPartition rooms) (order p : ℕ) (scalar : ℝ) (step v : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {degree slots : ℕ}
    (packets : ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    (receipt : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
      (rooms i.val).packet.commonBody → (M → Y) → (M → Y) → Prop) :
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets ⟨i,index i l⟩)
    let center := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let jac := ((step:ℝ)/(v:ℝ))^n
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order p scalar i (index i l).1 v (center i l))
    (∀ i l j, ∃ U V : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ V ∧
      receipt i l ((atoms i l).point j) U V) →
    ∃ raw : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      (∀ i l, ∀ θ ∈ range (atoms i l).point,
        receipt i l θ ((raw i l).realPosition θ) ((raw i l).imagPosition θ)) ∧
      (∀ i l j k, (atoms i l).point j = (atoms i l).point k →
        (raw i l).realPosition ((atoms i l).point j) = (raw i l).realPosition ((atoms i l).point k) ∧
        (raw i l).imagPosition ((atoms i l).point j) = (raw i l).imagPosition ((atoms i l).point k)) ∧
      ∀ (gain : part.registeredSheetIndex rooms step → ℝ)
        (old : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
          GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M),
      let base := fun i l => (raw i l).reweight (fun _ => jac*strength i l)
      let fresh := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
      let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms old (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let layout := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        Fin 1 × Fin (atoms a.1 a.2).count
      let enum : Fin W.weight.count ≃ layout := (Fintype.equivFin layout).symm
      let number := registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
      ∀ slot : Fin W.weight.count,
      let i := (enum slot).1.1
      let l := (enum slot).1.2
      let j := (enum slot).2.2
      let loc := index i l
      let Q := atoms i l
      let rule := (packets ⟨i,loc⟩).rule
      let P := (rooms i.val).packet
      let θ := Q.point j
      let c := center i l
      let field := P.original loc.1
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key loc.1 θ).val)
      let U := (raw i l).realPosition θ
      let V := (raw i l).imagPosition θ
      let amp := Real.sqrt jac*Real.sqrt (Q.weight j*strength i l)
      let magnitude := Real.sqrt (gain ⟨i,l⟩)*amp
      number.symm slot = ⟨i,loc,j⟩ ∧
      θ = radialMomentCommonRead P.sheet P.arity (arity i) (selected i) (rule.node j) ∧
      Q.weight j = (radialMomentHaar (arity i)).real univ * rule.weight j ∧
      part.chargedGridRoom rooms order step atoms slot = i ∧
      part.chargedGridPhaseData rooms order step v atoms slot = (owner i.val,c,ξ) ∧
      receipt i l θ U V ∧
      (Q.positions (base i l)).realPosition j = amp • U ∧
      (Q.positions (base i l)).imagPosition j = amp • V ∧
      R.weight.realField slot = (Q.positions (fresh i l)).realPosition j ∧
      R.weight.imagField slot = (Q.positions (fresh i l)).imagPosition j ∧
      R.weight.realField slot = magnitude • U ∧ R.weight.imagField slot = magnitude • V ∧
      R.weight.wavelength slot = (v:ℝ)^2 ∧ R.label slot = W.label slot ∧
      ∀ (src : Fin W.weight.count → FixedGaussianMaterial site)
        (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
      let wave := chargedWaveRegister W.weight.count v later
      let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
      let o := owner i.val
      let tab := WeightCarrierTable.integer R.weight R.label (actual.phase o) (actual.wavelength o)
      let prior := WeightCarrierTable.integer W.weight W.label (actual.phase o) (actual.wavelength o)
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun z => ξ (z-c)) (fun _ : Unit => (d₀:ℝ)^2)
      ∀ cover : MixedPrimaryCover actual W,
      ChargedPhaseLayout cover src (part.chargedGridPhaseData rooms order step v atoms) →
        cover.source slot = o ∧ R.weight.wavelength slot = actual.wavelength o (Sum.inl slot.val) ∧
        tab.phase slot = prior.phase slot ∧
        (∃ H : Set X, IsOpen H ∧ (src slot).body ⊆ H ∧ EqOn (tab.phase slot) carrier H) ∧
        ∀ (e : OpenPartialHomeomorph M X) (z : X),
          fullIntegerVelocityOperators tab e z (some slot) =
            registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o) e
              (R.weight.realField slot) (R.weight.imagField slot) (R.weight.realSmooth slot) z ∧
          fullIntegerVelocityOperators tab e z (some slot) =
            magnitude • registeredFineSlotVelocity W slot (actual.phase o) (actual.wavelength o) e
              U V ((raw i l).realSmooth θ) z := by
  classical
  intro index atoms center jac strength buy
  choose raw paid same using fun i l =>
    registered_fine_primary_rule (n:=n) (M:=M) (atoms i l) (receipt i l)
      (by rintro _ ⟨j,rfl⟩; exact buy i l j)
  refine ⟨raw,paid,same,?_⟩
  intro gain old base fresh W R layout enum number slot i l j loc Q rule P θ c field ξ U V amp magnitude
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le v.property.le) _
  obtain ⟨re,im,re₁,im₁⟩ :=
    registered_fine_primary_positions Q (raw i l) jac (strength i l) (gain ⟨i,l⟩) jp j
  have address : part.chargedGridPhaseData rooms order step v atoms slot = (owner i.val,c,ξ) :=
    (Endpoint.charged_grid_ordinary_address (site:=site) (owner:=owner)
      (tensor:=tensor) (met:=metric) (H:=Host) (r:=radius)
      (law:=fun j => nativeRadialLaws
        (fun (_ : Host j) k => (volume : Measure (NativeMarkSource 96 k))))
      (body:=fun j => nativeRadialBodies (fun (_ : Host j) k => nativeSamplingUnitBall k))
      rooms part order step v atoms slot).1
  refine ⟨rfl,rfl,rfl,rfl,address,paid i l θ ⟨j,rfl⟩,re,im,rfl,rfl,re₁,im₁,rfl,rfl,?_⟩
  intro src other later wave actual o tab prior d₀ carrier cover placed
  have own : cover.source slot = o := (placed slot).1.trans (congrArg Prod.fst address)
  have source : (src slot).source = o := (placed slot).2.1.trans own
  have ctr : (src slot).center = c :=
    (placed slot).2.2.1.trans (congrArg (fun a => a.2.1) address)
  have freq : (src slot).frequency = ξ :=
    (placed slot).2.2.2.1.trans (congrArg (fun a => a.2.2) address)
  obtain ⟨_,_,⟨H,op,body,clock⟩,read⟩ :=
    (registered_fine_primary_clock atoms old fresh site v).2.2.2.2 src other later slot
  change EqOn ((WeightCarrierTable.integer R.weight R.label (actual.phase (src slot).source)
    (actual.wavelength (src slot).source)).phase slot)
    (materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun z => (src slot).frequency (z-(src slot).center))
      (fun _ : Unit => (d₀:ℝ)^2)) H at clock
  rw [source,freq,ctr] at clock
  refine ⟨own,(read o).1,(read o).2.1,⟨H,op,body,clock⟩,?_⟩
  intro e z
  have sameSlot := (read o).2.2 e z
  exact ⟨sameSlot,sameSlot.trans (registered_fine_primary_scaled W slot (actual.phase o)
    (actual.wavelength o) e U V ((raw i l).realSmooth θ) ((raw i l).imagSmooth θ) magnitude
    (R.weight.realField slot) (R.weight.imagField slot) (R.weight.realSmooth slot) re₁ im₁ z)⟩

#print axioms registered_fine_primary_grid

end RegisteredFinePrimarySlots

end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
