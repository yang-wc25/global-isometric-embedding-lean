import CriticalEmbedding.Coefficients.NativeNominalRecoveredRows
import CriticalEmbedding.Coefficients.NativeClosedGaussianChartPrices
import CriticalEmbedding.Coefficients.NativePaidRowDemandJets

/-! # Original nominal rows from a covered rotation

Fix a covered parameter and use the actual closed lifts.  The row family
and full-rank radius precede the metric, derivative order and recovery
tolerance.  Recovery preserves the point, angle, physical pulse and frame.
-/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

variable (seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) f)
variable (weight : Fin 4 → M → ℝ)
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "Angles" => AngularPolynomial.Torus (n/20)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)

local notation:max "chartShell" g:arg core:arg => nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)
local notation:max "FullAt" center:arg gg:arg material:arg => FullNominalShell
  b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded center j gg material

open NativeStress.ElectedRows
open Endpoint CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
local notation "Par" => (Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
local notation "Hold" => originalIntegerHeld (I:=IM) «D» raw z m ρ θ d ds δ C code ε
local notation "time₀" t => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation:max "cols₀" t:arg x:arg => (fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)

private theorem covered_onto_of_same {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {row named : U →L[ℝ] V} (same : row = named)
    (full : Surjective named) : Surjective row := by
  subst row
  exact full

/-- The compression at a covered parameter gives every late named row. -/
theorem FiniteGaussianChartRooms.nominal_packet_onto_of_cover
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {old p : Par} {order : ℕ} {r κ jets total geometry sign : ℝ}
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old p sign order r κ jets total geometry)
    (nearby : parameter∈Metric.closedBall p r)
    (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    Surjective ((completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t))) := by
  let φ : Angles := fun i => (a i:Real.Angle)
  let mark := (x,φ,pulseMark x t)
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
  let named := packetStratumRows labels frame G R
  obtain ⟨held,compressed⟩ := FiniteGaussianChartRooms.held_and_compression_of_cover
    j chart cores inside menu nearby mark
  have agree : R.domRestrict G.ker =
      (materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
        materialRad baseField decode₀ mark).toLinearMap :=
    electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 materialRad baseField spray decode₀ (fun y => pulseMark y t) x φ
  have full : Surjective named := by
    refine packetStratumRows_onto labels frame G R held ?_
    rw [agree]
    exact compressed
  have same : (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) =
      chartNamedShape j hx named :=
    nominalPacketShape_named_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx a t hf solved labels frame
  exact covered_onto_of_same same (chartNamedShape_onto j hx named full)

/-- Use the same physical lift for compactness and full rank. -/
theorem FiniteGaussianChartRooms.full_nominal_shell_of_cover
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {old p : Par} {order : ℕ} {r κ jets total geometry sign : ℝ}
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old p sign order r κ jets total geometry)
    (nearby : parameter∈Metric.closedBall p r)
    (i : J) (compact : IsCompact (cores i))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    FullAt (chart i) g (cores i) := by
  have shell := FiniteGaussianChartRooms.compact_unit_marks_at_covered_parameter
    j chart cores inside menu parameter nearby
  refine ⟨nominalUnitChartCore_compact_of_fixed_shell (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded (chart i) j g shell smooth (cores i) compact (inside i),?_⟩
  intro w hw x h labels frame
  have hit := nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded (chart i) j g (inside i) w hw
  have full := FiniteGaussianChartRooms.nominal_packet_onto_of_cover
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded
    (chart i) j g imm chart cores inside menu nearby x ((extChartAt IM (chart i)).map_target hit)
    w.1.2.1 w.1.2.2 hf solved labels frame
  have back : extChartAt IM (chart i) x = w.1.1 := (extChartAt IM (chart i)).right_inv hit
  simpa only [back] using full

/-- The original menu covers the fixed parameter in this theorem. Choose the
closed radius first, then all fees and a smaller accuracy-dependent radius. -/
theorem FiniteGaussianChartRooms.finite_nominal_tube_before_tolerance_of_cover
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    {old p : Par} {order : ℕ} {r κ jets total geometry sign : ℝ}
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old p sign order r κ jets total geometry)
    (nearby : parameter∈Metric.closedBall p r)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (early : ℝ) (earlyPos : 0<early) :
    ∃ R : ℝ,0<R ∧ R≤early ∧
      (∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) →
      ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧
      (∀ A∈K,∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-A‖≤R → Surjective F) ∧
      (∀ i : J,
        let c := chart i
        let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
          weight Radii baseField parameter bounded c j g (cores i)
        let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code
          weight Radii baseField spray parameter bounded c j
        ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
          ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
          ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
            (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K) ∧
      (∀ metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre,(∀ Q : Fibre,Q≠0→0<metric Q Q) →
        ∀ jetOrder : ℕ,∃ price>0,∀ A∈K,∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-A‖≤R →
          FullMetricRowJetPrice metric jetOrder price F ∧ FullMeanReaderJetPrice metric jetOrder price F)) ∧
      (∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) →
        ∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h R) ∧
      ∀ tolerance : ℝ,0<tolerance → ∃ δ₁ : ℝ,0<δ₁ ∧ δ₁≤R ∧ δ₁≤tolerance ∧
        ∀ h : ℕ,(Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) → ∀ i : J,
        NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
          spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  have rows (i : J) := FiniteGaussianChartRooms.full_nominal_shell_of_cover
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm chart cores inside menu nearby i
    (compactCores i) smooth hf solved
  obtain ⟨R,hR,small,families,rank,recover⟩ :=
    FiniteGaussianChartRooms.finite_nominal_rows_from_shells
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores inside rows
    smooth hf hd hsf hds solved early earlyPos
  refine ⟨R,hR,small,?_,rank,recover⟩
  intro h labels
  obtain ⟨K,kc,full,contains⟩ := families h labels
  refine ⟨K,kc,full,contains,?_⟩
  intro metric positive
  exact compact_full_metric_and_mean_jets_on_paid_tube K kc R hR full metric positive

/-- Return from the compact representative to the original point and pulse. -/
theorem nominal_family_at_closed_member
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M)
    {h : ℕ} (K : Set (Fibre→L[ℝ] CriticalEmbedding.E h))
    (contains : ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
        (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)∈K)
    (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ) (v : Fibre)
    (member : ((chart₀ x,a,nominalPulseRepresentative t),v)∈chartShell g materialCore)
    (late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x) :
    (completeObservationMap late (Nrm x) frame).comp (C₀ (chart₀ x,a,t))∈K := by
  let pt := (chart₀ x,a,nominalPulseRepresentative t)
  have step := contains (pt,v) member
  change let x' := (chart₀).symm (chart₀ x)
         ∀ names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
         ∀ output : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x',
           (completeObservationMap names (Nrm x') output).comp (C₀ pt)∈K at step
  rw [(chart₀).left_inv hx] at step
  have same : C₀ pt=C₀ (chart₀ x,a,t) := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j (chart₀ x) a t)
  rw [←same]
  exact step late frame

/-- The perturbed row supplies an actual unit kernel vector. Any one of
its recovered original stresses also places the canonical row in K. -/
theorem nominal_centered_material_rows_at
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (K : Set (Fibre→L[ℝ] CriticalEmbedding.E h))
    (contains : ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
        (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)∈K)
    (δ₁ tolerance : ℝ)
    (recovery : NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded c j g materialCore h δ₁ tolerance) :
    ∀ x∈materialCore,∀ hx : x∈(chart₀).source,∀ s t : ℝ,
      let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) s x
      let pt := (chart₀ x,angle,nominalPulseRepresentative t)
      let canonical := (chart₀ x,angle,t)
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,
        ‖F-(completeObservationMap late (Nrm x) frame).comp (C₀ canonical)‖≤δ₁ →
        ∃ v∈F.ker,stressMetricForm g x ((originalChartTensorEquiv j hx).symm v)
          ((originalChartTensorEquiv j hx).symm v)=1 ∧
        (completeObservationMap late (Nrm x) frame).comp (C₀ canonical)∈K ∧
        ∀ v∈F.ker,
        let V := (originalChartTensorEquiv j hx).symm v
        stressMetricForm g x V V=1 →
          ∃ Q : Old x,stressMetricForm g x Q Q=1 ∧
            Q∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
              (materialRawDecode parameter) (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x,pulseMark x t) ∧
            (pt,originalChartTensorEquiv j hx Q)∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
              weight Radii baseField parameter bounded c j g materialCore ∧
            ‖v-originalChartTensorEquiv j hx Q‖<tolerance ∧
            ∀ {k l : ℕ} (order : Fin k ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
              (output : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x),
            (completeObservationMap order (Nrm x) output).comp (C₀ canonical)
              (originalChartTensorEquiv j hx Q)=0 := by
  intro x hc hx s t angle pt canonical late frame F close
  obtain ⟨v,null,unit⟩ := nominal_actual_kernel_has_unit b «D» c j g x hx late F
  have kernel := nominal_centered_material_kernel_at b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore inside hf solved
    δ₁ tolerance recovery x hc hx s t late frame F close
  obtain ⟨Q,_,_,member,_⟩ := kernel v null unit
  exact ⟨v,null,unit,nominal_family_at_closed_member b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField spray parameter bounded c j g materialCore K contains
    x hx angle t (originalChartTensorEquiv j hx Q) member late frame,kernel⟩

/-- The full nominal shapes on this material core, including all output
isometries and all admissible row names, lie in one compact family of
surjections chosen from the finite original reference rooms. -/
theorem FiniteGaussianChartRooms.compact_nominal_complete_row_family
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ K : Set (Fibre→L[ℝ] CriticalEmbedding.E h),IsCompact K ∧ (∀ C∈K,Surjective C) ∧
      ∀ w∈B,let x := (extChartAt IM c).symm w.1.1
        ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
        ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          (completeObservationMap late (Nrm x) frame).comp (A w.1)∈K := by
  exact FiniteGaussianChartRooms.compact_nominal_complete_row_family_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular chart cores compactCores inside
    i smooth hf hd hsf hds solved labels

theorem FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        Surjective F ∧ ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  exact FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href regular chart cores compactCores inside
    i smooth hf hd hsf hds solved labels tolerance htol

theorem FiniteGaussianChartRooms.nominal_unit_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    let c := chart i
    let B := nominalUnitChartCore (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∃ θ₀>0,∀ w∈B,
      let x := (extChartAt IM c).symm w.1.1
      ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
      ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let C₁ := (completeObservationMap late (Nrm x) frame).comp (A w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-C₁‖≤θ₀ →
        ∀ v∈F.ker,nominalChartEnergy b c j g (w.1.1,v)=1 →
          ∃ u∈C₁.ker,nominalChartEnergy b c j g (w.1.1,u)=1 ∧
            (w.1,u)∈B ∧ ‖v-u‖<tolerance := by
  obtain ⟨θ₀,pos₀,all⟩ := FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus i geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  refine ⟨θ₀,pos₀,?_⟩
  intro w hw x late frame C₁ F close
  exact (all w hw late frame F close).2

def NominalMetricRowJetsAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ →
        FullMetricRowJetPrice metric order price F

/-- Full weighted inverse and both full linear readers on the same closed neighborhood. -/
def NominalMeanReaderJetsAt
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (h : ℕ) (metric : Fibre≃L[ℝ] StrongDual ℝ Fibre)
    (order : ℕ) (δ₁ price : ℝ) : Prop :=
  ∀ w∈chartShell g materialCore,let x := (chart₀).symm w.1.1
    ∀ late : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)),
    ∀ frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      let nominal := (completeObservationMap late (Nrm x) frame).comp (C₀ w.1)
      ∀ F : Fibre→L[ℝ] CriticalEmbedding.E h,‖F-nominal‖≤δ₁ →
        FullMetricRowJetPrice metric order price F ∧ FullMeanReaderJetPrice metric order price F

/-- Fixed metric and order may be priced after the common physical tube. -/
theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all_of_cover
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    {old p : Par} {order : ℕ} {r κ jets total geometry sign : ℝ}
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old p sign order r κ jets total geometry)
    (nearby : parameter∈Metric.closedBall p r)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∀ jetOrder : ℕ,∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨R,hR,small,family,rank,shrink⟩ :=
    FiniteGaussianChartRooms.finite_nominal_tube_before_tolerance_of_cover
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores compactCores inside menu nearby
    smooth hf hd hsf hds solved early earlyPos
  obtain ⟨K,_,_,contains,all⟩ := family h labels
  refine ⟨R,hR,small,?_⟩
  intro jetOrder
  obtain ⟨fee,hf₁,paid⟩ := all metric positive jetOrder
  refine ⟨fee,hf₁,?_⟩
  intro i w hw x late frame nominal F close
  exact paid nominal (contains i w hw late frame) F close

/-- The finite chart family, both signs and every orthonormal output basis share
one radius. Each finite jet order has its own price on that same closed tube. -/
theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∀ jetOrder : ℕ,∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  exact FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all_of_cover
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores compactCores inside
    (menus 1 (Or.inl rfl)) (Metric.mem_closedBall_self hr) smooth hf hd hsf hds solved
    labels metric positive early earlyPos

theorem FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (jetOrder : ℕ) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ i : J,
      NominalMeanReaderJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨δ₁,hδ,cap,all⟩:=FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords early earlyPos
  exact ⟨δ₁,hδ,cap,all jetOrder⟩

theorem FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (jetOrder : ℕ) (early : ℝ) (earlyPos : 0<early) :
    ∃ δ₁>0,δ₁≤early ∧ ∃ price>0,∀ i : J,
      NominalMetricRowJetsAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
        spray parameter bounded (chart i) j g (cores i) h metric jetOrder δ₁ price := by
  obtain ⟨δ₁,hδ,cap,price,hp,pays⟩ := FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords jetOrder early earlyPos
  refine ⟨δ₁,hδ,cap,price,hp,?_⟩
  intro i w hw x late frame nominal F close
  exact (pays i w hw late frame F close).1

theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_cover
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    {old p : Par} {order : ℕ} {r κ jets total geometry sign : ℝ}
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old p sign order r κ jets total geometry)
    (nearby : parameter∈Metric.closedBall p r)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  obtain ⟨R,hR,small,family,rank,shrink⟩ :=
    FiniteGaussianChartRooms.finite_nominal_tube_before_tolerance_of_cover
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores compactCores inside menu nearby
    smooth hf hd hsf hds solved 1 zero_lt_one
  obtain ⟨δ₁,hδ,fits,_,recover⟩ := shrink tolerance htol
  refine ⟨δ₁,hδ,?_⟩
  intro i
  refine ⟨?_,recover h labels i⟩
  intro w hw x late frame nominal F close
  exact rank h labels i w hw late frame F (close.trans fits)

theorem FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalFullRowRankAt b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded (chart i) j g (cores i) h δ₁ ∧
      NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  exact FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_cover
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm href chart cores compactCores inside
    (menus 1 (Or.inl rfl)) (Metric.mem_closedBall_self hr) smooth hf hd hsf hds solved
    labels tolerance htol

theorem FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) (tolerance : ℝ) (htol : 0<tolerance) :
    ∃ δ₁>0,∀ i : J,NominalUnitKernelRecoveryAt b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField spray parameter bounded (chart i) j g (cores i) h δ₁ tolerance := by
  obtain ⟨δ₁,hδ,all⟩ := FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old href regular order
    r κ jets total geometry hr hk chart cores compactCores inside menus geom smooth hf hd hsf hds solved
    labels metric positive coords tolerance htol
  exact ⟨δ₁,hδ,fun i => (all i).2⟩

#print axioms FiniteGaussianChartRooms.nominal_packet_onto_of_cover
#print axioms FiniteGaussianChartRooms.full_nominal_shell_of_cover
#print axioms FiniteGaussianChartRooms.finite_nominal_tube_before_tolerance_of_cover
#print axioms nominal_family_at_closed_member
#print axioms nominal_centered_material_rows_at
#print axioms FiniteGaussianChartRooms.compact_nominal_complete_row_family
#print axioms FiniteGaussianChartRooms.nominal_full_rank_and_kernel_recovery
#print axioms FiniteGaussianChartRooms.nominal_unit_kernel_recovery
#print axioms NominalMetricRowJetsAt
#print axioms NominalMeanReaderJetsAt
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all_of_cover
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window_all
#print axioms FiniteGaussianChartRooms.finite_nominal_mean_reader_jet_window
#print axioms FiniteGaussianChartRooms.finite_nominal_metric_row_jet_window
#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery_of_cover
#print axioms FiniteGaussianChartRooms.finite_nominal_full_rank_and_recovery
#print axioms FiniteGaussianChartRooms.finite_nominal_unit_kernel_recovery

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
