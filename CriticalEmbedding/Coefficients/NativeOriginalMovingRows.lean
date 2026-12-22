import CriticalEmbedding.Coefficients.NativeOriginalMovingOrdinary
import CriticalEmbedding.Coefficients.NativeMovingRowsFiber

/-! Continue the precise two right columns and the precise two left
stress columns of a reference angular curve. Both transported frames
agree with the prior functions on the complete reference time germ. -/

noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option profiler true
set_option profiler.threshold 50
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
  CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle Manifold

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

section Helpers

private theorem exists4_and_reserve_reassoc
    {A B C I : Type*} [Fintype I] [DecidableEq I]
    {tab1 tab2 : A → B → C → (ℝ × ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix I (Fin 2) ℝ}
    {P₀a P₀b P₁ : A → ℝ × ℝ → Prop} {P₂ : A → B → C → ℝ × ℝ → Prop}
    (h : ∃ (ψ : A) (r : B) (l : C) (d₂ : Fin 2 → ℝ),
      (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      ∀ α : ℝ, 0 < α → OriginalOpeningReserve (tab1 ψ r l) (tab2 ψ r l) ![Pi.single 0 (1 : ℝ), d₂]
        (fun y => (P₀a ψ y ∧ P₀b ψ y) ∧ P₁ ψ y ∧ P₂ ψ r l y) α) :
    ∃ (ψ : A) (r : B) (l : C) (d₂ : Fin 2 → ℝ),
      (d₂ = Pi.single 1 1 ∨ d₂ = -Pi.single 1 1) ∧
      ∀ α : ℝ, 0 < α → OriginalOpeningReserve (tab1 ψ r l) (tab2 ψ r l) ![Pi.single 0 (1 : ℝ), d₂]
        (fun y => P₀a ψ y ∧ P₀b ψ y ∧ P₁ ψ y ∧ P₂ ψ r l y) α :=
  let ⟨ψ, r, l, d₂, hd₂, hres⟩ := h
  ⟨ψ, r, l, d₂, hd₂, fun α hα => (hres α hα).map fun _ hy => ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩⟩

attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite

set_option backward.isDefEq.respectTransparency false in
private theorem originalPolarRow_eq_packetPolarRow {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    (x : M) (ξ η : TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) x →L[ℝ] ℝ)
    (q : VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x) :
    originalPolarRow (n := n) (M := M) x ξ η q =
      packetPolarRow (n := n) (M := M) x ξ η q := rfl

end Helpers

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option warn.classDefReducibility false in
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section PacketRefBridge
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.openedReadTables originalOpeningRiesz
  cubicKernelCoordinatesEquiv OriginalOpeningReserve materialRawDecode
  MaterialKernelPatch.originalMovingOrdinaryAt MaterialKernelPatch.originalMovingRows
  Stress.referenceNormalSprayStressQuadratic originalPolarRow

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)
local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)
local notation:max "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "MarkForms" c:arg => Forms b P (MarkAt (c).1 (c).2)
local notation:max "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)

set_option backward.isDefEq.respectTransparency false in
private theorem MaterialKernelPatch.original_moving_rows_of_packet_ref
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (K : Submodule ℝ Cov) (u : Cov)
    (ψ : ℝ × ℝ → ↥K) (r : ℝ × ℝ → Fin 2 → Cov) (l : ℝ × ℝ → Fin 2 → LeftSpace c hc imm) (y : ℝ × ℝ)
    (regular : Surjective (intrinsicTerminalSchur (MarkForms c) K (MarkCmp c hc imm) (u + (ψ y : Cov))))
    (ref : ∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, (MarkCot c hc) (r t i) ∈ (rightAt (MarkForms c) (MarkCmp c hc imm) (u + (ψ t : Cov))).map (MarkCot c hc).toLinearMap) ∧
      ∀ i η, packetPolarRow (n := n) (M := M) (sprayMark ord (μ c.2)).1 ((MarkCot c hc) (u + (ψ t : Cov))) η
        ((P.intrinsicStressAtMark b c.1 c.2 hc imm) ((MarkRiesz c hc imm).symm (l t i))).val = 0) :
    P.originalMovingRows b c hc imm y (fun t => u + (ψ t : Cov)) r l := by
  refine P.original_moving_rows_of_reference_of_schur b width spray c hc imm hf hflag hsite K u y ψ r l regular ?_
  filter_upwards [ref] with t ht
  refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, fun i η => ?_⟩
  have hnat : (P.nativeStressAtMark b c.1 c.2 hc imm ((MarkRiesz c hc imm).symm (l t i))).val =
      (P.intrinsicStressAtMark b c.1 c.2 hc imm ((MarkRiesz c hc imm).symm (l t i))).val :=
    P.ordinary_native_stress_eq_intrinsic b c hc imm ((MarkRiesz c hc imm).symm (l t i))
  exact (congrArg (fun q => originalPolarRow (n := n) (M := M) (sprayMark ord (μ c.2)).1
      ((MarkCot c hc) (u + (ψ t : Cov))) η q) hnat).trans
    ((originalPolarRow_eq_packetPolarRow (n := n) (M := M) (sprayMark ord (μ c.2)).1
      ((MarkCot c hc) (u + (ψ t : Cov))) η
      ((P.intrinsicStressAtMark b c.1 c.2 hc imm) ((MarkRiesz c hc imm).symm (l t i))).val).trans
      (ht.2.2.2.2 i η))

end PacketRefBridge

section MaterialPatchProofs
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.openedReadTables originalOpeningRiesz
  cubicKernelCoordinatesEquiv OriginalOpeningReserve OriginalOrdinaryJetAt
  materialRawDecode originalSquare originalPolarRow
  Stress.referenceNormalSprayStressQuadratic
  materialCompression originalIntegerHeld retainedPlaneExponent
  materialSpray materialCubicForm physicalFastCovector
  MaterialKernelPatch.originalMovingOrdinaryAt MaterialKernelPatch.originalMovingRows
  MaterialKernelPatch.RawSignedProgram.ordinaryReserveWhere
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))
local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise
attribute [local irreducible] phaseRowGram physicalReadingForms columnsOfRealImag GoodGaussianPair

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)}
  {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n))
    (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)
    onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "AtCot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

/-- For every angular radius, keep the newly transported rows, the
full projective chart and the old spectral eigenvalues at the very same
positive opening and time. The right and left frames on the reference
slice agree as functions of both reference variables. -/
theorem MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : GoodGaussianPair (L.gaussianMatrices b P names normal basis w j)) :
    let u := L.u j w
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (W_at w) (C_at w hx) (u+(x:Cov)))=2}
    ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
      ∃ (ψ : ℝ×ℝ → ↥Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → LeftSpace w.1 hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let ξ (t : ℝ×ℝ) := u+(ψ t:Cov)
        let tab (y : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2)
          (basis w.1.2) (ξ y) (r y) (l y)
        let chart := (originalAngularChart pivot u gauge).trans (AtCot w hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
          ![Pi.single 0 (1:ℝ),d₂] (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x ∧
              P.originalMovingOrdinaryAt b w.1 hx imm pivot (ξ y)
                ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign ∧
              P.originalMovingRows b w.1 hx imm y ξ r l) α := by
  intro u ordinary
  have hres := L.moving_quadratic_reserve_of_winning_group w hw hx j width spray hflag hsite hf names normal basis schur good
  unfold MaterialKernelPatch.RawSignedProgram.movingOrdinaryQuadraticReserveAt at hres
  exact Exists.elim hres fun gauge hres1 =>
    Exists.elim hres1 fun U hres2 =>
      ⟨gauge, U, hres2.1, hres2.2.1,
        let chart := (originalAngularChart pivot u gauge).trans (AtCot w hx).toContinuousLinearEquiv
        let P₀a : ↥Tang → Prop := fun v => (⟨(v : Cov), v.property.2⟩ : pivot.read.ker) ∈ U ∩ ordinary
        let P₀b : ↥Tang → Prop := fun v =>
          OriginalOrdinaryJetAt 96 chart ordinary U ⟨(v : Cov), v.property.2⟩
        let P₁ : ↥Tang → Prop := fun v =>
          P.originalMovingOrdinaryAt b w.1 hx imm pivot (u + (v : Cov))
            ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign
        let P₂ : (ℝ × ℝ → ↥Tang) → (ℝ × ℝ → Fin 2 → Cov) → (ℝ × ℝ → Fin 2 → LeftSpace w.1 hx imm) → ℝ × ℝ → Prop :=
          fun ψ r l y => P.originalMovingRows b w.1 hx imm y (fun t => u + (ψ t : Cov)) r l
        let tab1 : (ℝ × ℝ → ↥Tang) → (ℝ × ℝ → Fin 2 → Cov) → (ℝ × ℝ → Fin 2 → LeftSpace w.1 hx imm) →
            (ℝ × ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ :=
          fun ψ r l y => (P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)
            (u + (ψ y : Cov)) (r y) (l y)).1
        let tab2 : (ℝ × ℝ → ↥Tang) → (ℝ × ℝ → Fin 2 → Cov) → (ℝ × ℝ → Fin 2 → LeftSpace w.1 hx imm) →
            (ℝ × ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin 2) ℝ :=
          fun ψ r l y => (P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2)
            (u + (ψ y : Cov)) (r y) (l y)).2
        exists4_and_reserve_reassoc
          (tab1 := tab1) (tab2 := tab2)
          (P₀a := fun ψ y => P₀a (ψ y))
          (P₀b := fun ψ y => P₀b (ψ y))
          (P₁ := fun ψ y => P₁ (ψ y))
          (P₂ := P₂)
          (L.ordinaryReserveWhere_extract_moving_rows w hx j names (normal w.1.2) (basis w.1.2)
            (P₀ := fun v => P₀a v ∧ P₀b v) (P₁ := P₁) (P₂ := P₂)
            hres2.2.2.2.2.2.2.2
            (P.original_moving_rows_of_packet_ref b width spray w.1 hx imm hf hflag hsite Tang u))⟩

end Program
end MaterialPatchProofs

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
