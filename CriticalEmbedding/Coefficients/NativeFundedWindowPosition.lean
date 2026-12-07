import CriticalEmbedding.Coefficients.NativeElectedCorrectionEntry

/-! The registered working window observes the global three-part
terminal map. Its center offset is evaluated from the difference
of the two actual maps, whether or not the center lies in the
observation window. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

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
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "IS" => IM.prod 𝓘(ℝ,ℝ)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

open MeasureTheory
open scoped MeasureTheory
private local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
private local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)


open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation "accel" B q y i => materialSpray (f := f) radius₁ B (materialRawDecode q) y i


open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)


open Installation.TerminalMetricBudget.InstalledPacket Convergence.Smoothing
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram (packetPosition)

local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Axis" => Fin (D.beforePulse+1)
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
local notation "HType" => SlowDebit.FourPartData (Fin D.beforePulse) (OldLabel n) Axis (PublicMode n) Site M
private local instance normalComplete (x : M) : CompleteSpace (Nrm x) := FiniteDimensional.complete ℝ _

variable {D raw z m ε}
variable (H : HType)
  (T : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M (fun x => Nrm x))
  (rawSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
  (L : ∀ x : M,WithLp 2 (CriticalEmbedding.E (D.beforePulse+1) × Nrm x) →ₗᵢ[ℝ] Target)
  (phase strength : Axis → M → ℝ) (pieces : Group → Fin 2 → M → ℝ) (F : M → Target)
  (e : OpenPartialHomeomorph M Model)
local notation "pay" => nativeFundedMaterials (N := criticalDim n) D H z m raw rawSmooth ε pieces T L phase strength
local notation "inv" => (e.symm : Model → M)
local notation "ChartPlan" => nativeInvoicePlan (N := criticalDim n) D z m raw inv ε pieces (terminalDebitChartData H inv)
local notation "Local" => Window (Register n) (physicalTerminalLabels H) (Fin D.beforePulse) (Fin 2)
  n (criticalDim n) (criticalDim n)
variable (baseWindow : Local) (payScale : (ChartPlan).Entry → ℝ) (payWidth : (ChartPlan).Entry → Scale)
local notation "start" => withRegisteredNativeInvoice (N := criticalDim n) D H z m raw ε pieces inv baseWindow payScale payWidth
local notation "working" => withNativeTangentLift (carriedTerminalWindow (terminalFourierChartData T inv)
  (terminalDebitChartData H inv) (fun y => L ((inv) y)) id id (fun i => phase i ∘ inv)
  (fun i => strength i ∘ inv) (F ∘ inv) start)
local notation "Qlast" => (fun x : M => terminalWeakReader (L x))
local notation "Alast" => (fun i x => terminalNamedAxis (L x) i)
local notation "endMap" s μ C => terminalInstalledMap T H Qlast Alast pay F s μ C

/-- The paid terminal program has the same main packet, copy partition,
donor columns, covectors and old map as its literal native window.
Smoothness of the new map is unnecessary for this pointwise transfer. -/
theorem funded_window_position
    (he : e∈IsManifold.maximalAtlas IM ∞ M) (U : Set Model) (opened : IsOpen U) (target : U⊆e.target)
    (hF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x))
    (slow : ContMDiff IM 𝓘(ℝ,Register n → ℝ) ∞ T.slow)
    (ph : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (phase i))
    (s : Scale) (μ C₀ : ℝ) (sr : baseWindow.scale=s) (mu : baseWindow.μ=μ) (co : baseWindow.C=C₀)
    (op : IsOpen baseWindow.domain) (domain : MapsTo baseWindow.point baseWindow.domain U) :
    let w := working
    let Fnew := endMap s μ C₀
    w.old=nativePosition (F ∘ inv) w.center w.scale ∧
      (∀ y∈w.domain,(Fnew-F) ((inv) (w.point y))=(w.scale:ℝ) • w.Z y) ∧
      EqOn (nativePosition (Fnew ∘ inv) w.center w.scale)
        (fun y => (w.old+w.Z) y-(w.scale:ℝ)⁻¹ • (Fnew-F) ((inv) w.center)) w.domain := by
  intro w Fnew
  have matRead : (pay).Reads w e U :=
    native_funded_materials_read (N := criticalDim n) D H z m raw rawSmooth ε pieces T L
      phase strength slow ph e he U target F baseWindow payScale payWidth
  have phaseOK (o) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((pay).phase o) := terminalEventAngle_smooth T H L id slow o
  have lift : ∀ y∈w.domain,∀ ξ : StrongDual ℝ Model,
      w.lift (w.point y) ((InnerProductSpace.toDual ℝ Model).symm ξ)=dualTangentLift (fderiv ℝ w.old y) ξ :=
    fun y _ ξ => withNativeTangentLift_actual _ y ξ
  have same : w.old=nativePosition (F ∘ inv) w.center w.scale := rfl
  obtain ⟨strong,tangent⟩ := terminalReceiverPositions_native_read (pay) F w e he U opened target op domain
    hF inj phaseOK (fun _ _ => rfl) lift matRead
  have hs : w.scale=s := sr
  have hm : w.μ=μ := mu
  have hc : w.C=C₀ := co
  let main := terminalMainPhysical T H Qlast Alast s μ
  let correction := main+terminalStrongPosition (pay) s μ C₀+terminalTangentPosition (pay) F s μ
  have sub : Fnew-F=correction := by
    change F+correction-F=correction
    abel
  have atPoint (y : Model) (hy : y∈w.domain) : correction ((inv) (w.point y))=(w.scale:ℝ) • w.Z y := by
    have mRead : main ((inv) (w.point y))=((w.scale:ℝ)*w.μ) • w.main.position w.center w.scale y := by
      dsimp only [main]
      rw [←hs,←hm]
      exact terminalMainPhysical_native_read T H Qlast Alast (inv) w.center w.scale w.μ y
        (fun i _ => terminalNamedAxis_norm _ _)
    change main ((inv) (w.point y)) + terminalStrongPosition (pay) s μ C₀ ((inv) (w.point y)) +
        terminalTangentPosition (pay) F s μ ((inv) (w.point y)) =
      (w.scale:ℝ) • (w.μ • w.main.position w.center w.scale y +
        (w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn y +
        w.μ^2 • w.tangent.position w.center w.scale y)
    rw [mRead,←hs,←hm,←hc,strong hy,tangent hy]
    simp only [smul_add,smul_smul,mul_div_assoc]
  refine ⟨same,?_,?_⟩
  · intro y hy
    rw [sub]
    exact atPoint y hy
  · intro y hy
    rw [sub]
    change (w.scale:ℝ)⁻¹ • ((F ((inv) (w.point y))+correction ((inv) (w.point y)))-
      (F ((inv) w.center)+correction ((inv) w.center))) =
      ((w.scale:ℝ)⁻¹ • (F ((inv) (w.point y))-F ((inv) w.center))+w.Z y)-
        (w.scale:ℝ)⁻¹ • correction ((inv) w.center)
    rw [atPoint y hy]
    simp only [smul_sub,smul_add,smul_smul,inv_mul_cancel₀ w.scale.property.ne',one_smul] <;> abel

#print axioms funded_window_position
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
