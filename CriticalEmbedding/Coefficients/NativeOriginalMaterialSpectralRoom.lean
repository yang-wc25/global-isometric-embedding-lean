import CriticalEmbedding.Coefficients.NativeOriginalMaterialSpectralCore
import CriticalEmbedding.Coefficients.NativeMaterialEnergyTransport

noncomputable section
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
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

section UnitMarkTime

open CriticalEmbedding.ThirdBatch06

variable {«D» raw z m ρ sf θ d ds ε δ C code}
attribute [local instance] SpectralRoomShared.formAddGroup
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite

local notation "sitePoint" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "siteForms" P:arg p:arg a:arg => materialCubicHeld ((P).cubicOperator b (sitePoint P p a))
local notation "siteCmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (sitePoint P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation "markedSpace" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B

/-- Read the closed spectral bracket at the elected physical stress. The program is
based at `q`; the time window is centered at the raw parameter of `y`. -/
theorem OriginalGaussianUnitAt.material_time
    {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {q : Parameter} {sign : ℝ}
    {y : markedSpace radius B}
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q sign y)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k)) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      let s := sitePoint P q a
      let cmp := siteCmp P q a ha imm
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (siteForms P q a) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot piv)
            (P.cubicBeta s) (P.cubicMask s) n)
          (prog : P.RawSignedProgram b q a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker),
          let c := w.1.val
          let t := (c,w.2)
          t∈prog.region ∧ P.movingStressMarkMap b q a ha imm w=y ∧ c.1=y.val.1 ∧ ∃ j : Fin (n/(17*96)),
            let pivot := originalMaterialPivot piv
            let u := prog.u j t
            let cmp' := siteCmp P c.1 c.2 w.1.property imm
            let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (siteForms P c.1 c.2) cmp' (u+(x:Cov)))=2}
            let σ := P.varyingStressEquiv b q a ha c.1 c.2 w.1.property imm
              ((cubicKernelCoordinatesEquiv cmp.ker).symm w.2)
            ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
              ∃ (ψ : ℝ×ℝ → ↥(plane⊓pivot.read.ker)) (r : ℝ×ℝ → Fin 2 → Cov)
                (l : ℝ×ℝ → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ cmp'.ker)) (d₂ : Fin 2 → ℝ),
                (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
                let cot := P.cotangentReindex (sitePoint P c.1 c.2) (P.within_support _ w.1.property)
                let chart := (originalAngularChart pivot u gauge).trans cot.toContinuousLinearEquiv
                ∀ α : ℝ,0<α → P.OriginalSignedMaterialTime b c w.1.property imm σ sign pivot
                  (originalGaussianTangent b (μ c.2).1.1) (completeOutputOrder «D».beforePulse (n-1))
                  (fun x => originalGaussianBasis (f := f) imm (μ x).1.1) (fun v => u+(ψ v:Cov)) r l
                  ![Pi.single 0 (1:ℝ),d₂] α (fun v =>
                    let x : pivot.read.ker := ⟨(ψ v:Cov),(ψ v).property.2⟩
                    x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) := by
  refine Exists.elim success fun μ h1 => Exists.elim h1 fun P h2 =>
    Exists.elim h2 fun a h3 => Exists.elim h3 fun ha h4 =>
    Exists.elim h4 fun onto h5 => Exists.elim h5 fun τ h6 =>
    Exists.elim h6 fun plane h7 => Exists.elim h7 fun piv h8 =>
    Exists.elim h8.2 fun F h9 => Exists.elim h9 fun prog h10 =>
    Exists.elim h10 fun w hw => Exists.elim hw.2.2 fun j hj => ?_
  have dim := h8.1
  have mem := hw.1
  have hit := hw.2.1
  have schur := hj.1
  have rank := hj.2.2.1
  have ind := hj.2.2.2.1
  have rawAt : w.1.val.1=y.val.1 := congrArg (fun v : markedSpace radius B => v.val.1) hit
  refine ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,prog,w,mem,hit,rawAt,j,?_⟩
  exact prog.winning_original_material_time (w.1.val,w.2) mem w.1.property j href width spray
    hf hflag hsite hinner hsol gonto (completeOutputOrder «D».beforePulse (n-1))
    (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
    (fun x => originalGaussianTangent b (μ x).1.1) schur ⟨rank,ind⟩

end UnitMarkTime



section BufferedCoreTime

open CriticalEmbedding.ThirdBatch06
local notation "S" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (S P p a)
  ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)
attribute [local instance] SpectralRoomShared.formAddGroup
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
  {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
  {q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {a : CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm).ker}
  {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2)))
    (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {b}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}


/-- Every point of the paid compact core has a spectral bracket for the original
rows. The vector nominating the three independent forms comes from that core. -/
theorem MaterialKernelPatch.RawSignedProgram.material_time_of_gaussian_core
    (L : P.RawSignedProgram b q a ha imm F) (j : Groups) {v : Fin 96 → ℝ} {K : Set Z} {κ : ℝ}
    (core : L.gaussianCoreReadings g j v K κ) (sub : K⊆L.region) (low : 0≤κ)
    (w : Z) (hw : w∈K) (hp : w.1∈P.rawSource)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k)) :
    L.originalTimeBracket w hp j := by
  have hcore := core w hw
  have ball := hcore.2.1
  have normal := hcore.2.2.1
  let pair := L.gaussianMatrices b P Names (NB imm μ) (TC μ) w j
  let X := columnsOfRealImag (pair.1 0) (pair.1 1)
  let V := columnsOfRealImag (pair.2 0) (pair.2 1)
  have target : (Target L) w j=physicalCubicTarget X V := by
    simp only [X,V,pair,MaterialKernelPatch.RawSignedProgram.gaussianMatrices,
      MaterialKernelPatch.continuedGaussianTarget,dif_pos hp,pairStructuredReading]
  have physical : physicalCubicTarget X V∈gaussianSuccessWindow v := by
    rw [←target]
    exact ball (Metric.mem_closedBall.mpr ((dist_self _).trans_le low))
  obtain ⟨rank,ind⟩ := (gaussianSuccessWindow_physical X V v).mp physical
  exact L.winning_original_material_time w (sub hw) hp j href width spray hf hflag hsite hinner
    hsol gonto Names (NB imm μ) (TC μ) normal ⟨rank,v,ind⟩

end BufferedCoreTime


section ReachedTime

open _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing SliceCoordinates NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.FiniteInstallationFamily
open Installation.TerminalMetricBudget hiding Scale
open CriticalEmbedding.ThirdBatch06
set_option warn.classDefReducibility false in
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype SpectralRoomShared.formAddGroup
attribute [local instance 2500] ordinaryPhysicalCotangentNorm
  ordinaryPhysicalCotangentSpace ordinaryPhysicalCotangentFinite
attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex MaterialKernelPatch.openedReadTables
  originalOpeningRiesz cubicKernelCoordinatesEquiv materialRawDecode
  originalPolarRow originalSquare Stress.referenceNormalSprayStressQuadratic
  MaterialKernelPatch.RawSignedProgram.originalTimeBracket
  MaterialKernelPatch.RawSignedProgram.gaussianCoreReadings
  MaterialKernelPatch.RawSignedProgram.gaussianJetBounds
  MaterialKernelPatch.movingStressMarkMap ElectedPricedJetReadAt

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


/-- A reached mark carries the two priced full jet readings and the ordinary
signed time bracket for those same physical rows, based at that stress. -/
theorem FiniteGaussianReaderRooms.reached_material_time
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par) (sign : ℝ) (order : ℕ)
    (r κ jets total : ℝ) (hr : 0≤r)
    (menu : FiniteGaussianReaderRooms b «D» raw z m ρ sf θ d ds ε δ C code g ord₄ materialRad baseField
      imm old parameter sign order r κ jets total)
    (positive : 0<κ) (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (c : M) (center : Model) (s : Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target) (price valPrice framePrice : ℝ)
    (hprice : 0≤price) (hval : 0≤valPrice) (hframe : 0≤framePrice)
    (full : fullAt j b c center s y hy price valPrice framePrice)
    (Y₀ : MovingMark) (unit : Y₀∈movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField)
    (rawEq : Y₀.val.1=parameter)
    (physical : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      (Y₀.val.2.1.proj,Y₀.val.2.2)=(x,angles₀ s x,pulse₁ x)) :
    ∃ (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄ materialRad baseField μ)
      (a₀ : ChartSpace) (ha₀ : (old,a₀)∈P.rawSource),
    let m₀ := (a₀,(P.rawRead (old,a₀)).2)
    let cmp := P.cubicCompression b old m₀ (P.within_support (materialRawDecode old,a₀) ha₀) imm
    ∃ (onto : Surjective cmp) (τ₀ : cmp.ker) (plane : Submodule ℝ Cov) (pivot : Fin (finrank ℝ Cov)),
      finrank ℝ plane=n/9 ∧
      ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b m₀)) cmp onto τ₀ sign plane
          (Submodule.span ℝ (range (P.cubicBeta m₀))) (originalMaterialPivot pivot) (P.cubicBeta m₀) (P.cubicMask m₀) n)
        (L : P.RawSignedProgram b old a₀ ha₀ imm F) (i : Fin (n/(17*96))) (v : Fin 96 → ℝ)
        (K : Set ((Par×ChartSpace)×CubicKernelCoordinates cmp.ker))
        (low high : ℝ) (w : P.rawSource × CubicKernelCoordinates cmp.ker),
        κ≤low ∧ high≤jets ∧ IsCompact K ∧ K⊆L.region ∧ L.gaussianCoreReadings g i v K low ∧
        L.gaussianJetBounds (completeOutputOrder «D».beforePulse (n-1))
          (fun a => originalGaussianBasis (f:=f) imm (μ a).1.1) (fun a => originalGaussianTangent b (μ a).1.1)
          order K high ∧ (w.1.val,w.2)∈K ∧ P.movingStressMarkMap b old a₀ ha₀ imm w=Y₀ ∧
        L.originalTimeBracket (w.1.val,w.2) w.1.property i ∧
        ∃ hp : (parameter,w.1.val.2)∈P.rawSource,∀ l : Fin 2,
          let z₁ := ((parameter,w.1.val.2),w.2)
          let e := P.gaussianNormalRead parameter w.1.val.2 hp names (basis (μ w.1.val.2).1.1)
            (L.u i z₁) (L.right i z₁ l)
          paidAt j b c center s y hy e (total*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valPrice)) := by
  have hpair :=
    FiniteGaussianReaderRooms.reached_pair («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (b:=b) (σ:=σ) (strength:=strength)
      (weight:=weight) (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi)
      (door:=door) (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes)
      (rp:=rp) (up:=up) (gap:=gap) (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      g imm old sign order r κ jets total hr menu j c center s y hy price valPrice framePrice
      hprice hval hframe full Y₀ unit rawEq physical
  refine Exists.elim hpair fun μ h1 => Exists.elim h1 fun P h2 =>
    Exists.elim h2 fun a₀ h3 => Exists.elim h3 fun ha₀ h4 =>
    Exists.elim h4 fun onto h5 => Exists.elim h5 fun τ₀ h6 =>
    Exists.elim h6 fun plane h7 => Exists.elim h7 fun pivot h8 =>
    Exists.elim h8.2 fun F h9 => Exists.elim h9 fun L h10 =>
    Exists.elim h10 fun i h11 => Exists.elim h11 fun v h12 =>
    Exists.elim h12 fun K h13 => Exists.elim h13 fun low h14 =>
    Exists.elim h14 fun high h15 => Exists.elim h15 fun w hw => ?_
  have dim := h8.1
  have lower := hw.1
  have upper := hw.2.1
  have compact := hw.2.2.1
  have sub := hw.2.2.2.1
  have core := hw.2.2.2.2.1
  have jetBounds := hw.2.2.2.2.2.1
  have within := hw.2.2.2.2.2.2.1
  have hit := hw.2.2.2.2.2.2.2.1
  have read := hw.2.2.2.2.2.2.2.2
  have allHeld (k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4)) :
      Surjective (Hold k) := ((geom.choose_spec.2.2.1 k).1).1.1
  have bracket := L.material_time_of_gaussian_core i core sub (positive.le.trans lower)
    (w.1.val,w.2) within w.1.property href (materialPulseInterval 4).2.1 spray
    hf hflag hsite hinner hsol allHeld
  exact ⟨μ,P,a₀,ha₀,onto,τ₀,plane,pivot,dim,F,L,i,v,K,low,high,w,lower,upper,
    compact,sub,core,jetBounds,within,hit,bracket,read⟩


end ReachedTime

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
