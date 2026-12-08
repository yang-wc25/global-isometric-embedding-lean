import CriticalEmbedding.Coefficients.NativeCenteredPacketObservation

/-! The derivative of the actual centered observation on the terminal
spatial scale is the frozen angular derivative plus a slow term. The
price is fixed before either the incoming or the terminal width. -/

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
open Installation.FiniteInstallationFamily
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

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (materialPulseInterval 4).2.1
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw

local notation "Free" => (M×ℝ)
local notation "IFree" => (IM.prod 𝓘(ℝ,ℝ))
local notation "Host" => HeldChartMark Model (n/20)
local notation "Y" => StressCoordinateModel n
local notation "Paid" => EuclideanSpace ℝ (Fin (D.beforePulse+1))


variable (w : Fin 4 → M → ℝ) (hw : ∀ i x,|w i x|≤1)
  (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
  (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) width.le radius B)
  (q : Fin (Module.finrank ℝ Raw) → ℝ) (c : M)

local notation "chart" => extChartAt IM c
local notation "decode" => materialRawDecode (n := n) q
local notation "packet" => freeMaterialPacket b D raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
local notation "H" => nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε
local notation "Res" => rotatedChartResidual D raw z m ρ sf θ d ds ε δ C code width.le radius B spray decode
local notation "Rows" => (Fin (D.beforePulse+1) → ℝ)
local notation "sol" => nativeWindowSolution D raw z m ρ θ ds ε
local notation "Vel" => (Fin (n/20) → ℝ)
local notation "Val" => ((Y →L[ℝ] Paid)×(Y →L[ℝ] Amb))


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
variable {N₀ : ℕ} (data : Recipe M D.beforePulse 4) (cols : InitialColumns M N₀ D.beforePulse 4)
  (F₀ : M → CriticalEmbedding.E N₀) (st : State M N₀) (valid : cols.Valid (n := n) data F₀)
  (carry : Carries (n := n) F₀ st) (rp : Scale)

local notation "O₀" => originalHistoryPacket b D raw z m ρ sf θ d ds ε δ C code radius B spray q c
  data cols F₀ st valid carry rp
local notation "pulse" => incomingPulseMark data cols F₀ st valid carry rp
local notation "time" => fun x => physicalPulseCoordinate width (pulse x)
local notation "Obs" => (Paid×Amb)
local notation "hp₀" => (fun x => (pulse x).val)
local notation "angles" s:arg y:arg => physicalTorusPhase Φ s y

variable (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
local notation "E₀" => chartMaterialStressFrame j b c
local notation "join₀" => joinPacketOperators (P₀ := Paid) (W₀ := Amb) E₀.symm.toContinuousLinearMap

local notation "observed" => centeredShapeObservation b D raw z m ρ sf θ d ds ε δ C code
  radius B spray q c data cols F₀ st valid carry rp j

/-- Both operator components are smooth before the fixed tensor change. -/
theorem pairedHistoryTrace_smooth (s : ℝ) (anchor : M)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    ContDiffOn ℝ ∞ (fun u : Model => O₀ u (centeredMaterialAngle Φ s anchor+s⁻¹ •
      ((Φ ∘ chart.symm) u-Φ anchor))) chart.target := by
  let ψ := data.pulsePhase ∘ chart.symm
  let φ := Φ ∘ chart.symm
  let a := centeredMaterialAngle Φ s anchor
  let angle (u : Model) := a+s⁻¹ • (φ u-Φ anchor)
  let t (u : Model) := (rp:ℝ)⁻¹*ψ u
  let free := freeMaterialPacket b D raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
    radius B spray q c
  have material : ContDiffOn ℝ ∞ φ chart.target :=
    ((masterSlowMap_smooth axis raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have phase : ContDiffOn ℝ ∞ ψ chart.target :=
    (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have arg : ContDiffOn ℝ ∞ (fun u : Model => (u,angle u,t u)) chart.target :=
    contDiffOn_id.prodMk ((contDiffOn_const.add (contDiffOn_const.smul
      (material.sub contDiffOn_const))).prodMk (contDiffOn_const.mul phase))
  have smooth := freeMaterialPacket_smooth b D raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
    radius B spray q c hw hf hd hflag hsite hs
  have good : ContDiffOn ℝ ∞ (fun u : Model => free (u,angle u,t u)) chart.target :=
    smooth.comp arg (fun _ h => ⟨h,mem_univ _⟩)
  refine good.congr ?_
  intro u hu
  have read := freeMaterialPacket_on_history b D raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
    radius B spray q c data cols F₀ st valid carry rp rfl u (angle u)
  exact read.symm


include hw in
/-- Estimate the difference only after differentiating the actual
scaled spatial observation. The join uses the constant tensor change
on the entire chart and includes both the paid and ambient outputs. -/
theorem normalizedObservation_ratio_price
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i)) (ψ : M → ℝ) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (hK : IsCompact K) (sub : K⊆chart.source) :
    ∃ price>0,∀ N (history : Recipe M D.beforePulse 4), history.weight=w → history.pulsePhase=ψ →
      ∀ (axes : InitialColumns M N D.beforePulse 4) (initial : M→CriticalEmbedding.E N) (prior : State M N)
        (ok : axes.Valid (n := n) history initial) (reached : Carries (n := n) initial prior)
        (incoming : Scale) (s : ℝ), 0<s → ∀ x∈K,∀ center y : Model,center+s • y=chart x →
        let O := originalHistoryPacket b D raw z m ρ sf θ d ds ε δ C code radius B spray q c
          history axes initial prior ok reached incoming
        let obs := centeredShapeObservation b D raw z m ρ sf θ d ds ε δ C code radius B spray q c
          history axes initial prior ok reached incoming j s x
        let φ := Φ ∘ chart.symm
        let a := centeredMaterialAngle Φ s x
        let u := chart x
        DifferentiableAt ℝ (fun y' : Model => obs (center+s • y')) y ∧
        ∀ v : Model,‖fderiv ℝ (fun y' : Model => obs (center+s • y')) y v -
            join₀ (fderiv ℝ (O u) a (fderiv ℝ φ u v))‖ ≤
          price*(s+s/(incoming:ℝ))*‖v‖ := by
  obtain ⟨P,hP,pay⟩ := originalHistoryPacket_ratio_price b D raw z m ρ sf θ d ds ε δ C code
    w hw radius B spray q c smooth ψ hψ hf hd hflag hsite hs K hK sub
  let L := join₀
  refine ⟨(1+‖L‖)*P,mul_pos (by positivity) hP,?_⟩
  intro N history hw' hψ' axes initial prior ok reached incoming s spos x hx center y centerEq O obs φ a u
  let trace (u' : Model) := O u' (a+s⁻¹ • (φ u'-Φ x))
  have weights : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (history.weight i) := by simpa only [hw'] using smooth
  have phase : ContMDiff IM 𝓘(ℝ,ℝ) ∞ history.pulsePhase := by simpa only [hψ'] using hψ
  have sm : ContDiffOn ℝ ∞ trace chart.target :=
    pairedHistoryTrace_smooth b D raw z m ρ sf θ d ds ε δ C code radius B spray q c
      history axes initial prior ok reached incoming s x weights phase hf hd hflag hsite hs
  have uIn : u∈chart.target := chart.map_source (sub hx)
  have dtr := (sm.contDiffAt ((isOpen_extChartAt_target (I := IM) c).mem_nhds uIn)).differentiableAt (by simp)
  have move : HasFDerivAt (fun y' : Model => center+s • y') (s • ContinuousLinearMap.id ℝ Model) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul s).const_add center
  have hdtr : HasFDerivAt trace (fderiv ℝ trace u) (center+s • y) := centerEq.symm ▸ dtr.hasFDerivAt
  have deriv := L.hasFDerivAt.comp y (hdtr.comp y move)
  refine ⟨deriv.differentiableAt,?_⟩
  intro v
  let fast := fderiv ℝ (O u) a (fderiv ℝ φ u v)
  have h := pay N history hw' hψ' axes initial prior ok reached incoming s spos x hx v
  have atX : φ u=Φ x := congrArg Φ (chart.left_inv (sub hx))
  have fee : ‖s • fderiv ℝ trace u v-fast‖≤P*(s+s/(incoming:ℝ))*‖v‖ := by
    change ‖s • fderiv ℝ (fun v => O v (a+s⁻¹ • (φ v-φ u))) u v-fast‖ ≤ _ at h
    simpa only [trace,atX] using h
  have read : fderiv ℝ (fun y' : Model => obs (center+s • y')) y v =
      L (s • fderiv ℝ trace u v) := by
    change fderiv ℝ ((L ∘ trace) ∘ (fun y' : Model => center+s • y')) y v=_
    have equal := DFunLike.congr_fun deriv.fderiv v
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,map_smul] using equal
  rw [read,←L.map_sub]
  calc
    _ ≤ ‖L‖ * ‖s • fderiv ℝ trace u v-fast‖ := L.le_opNorm _
    _ ≤ (1+‖L‖)*(P*(s+s/(incoming:ℝ))*‖v‖) :=
      mul_le_mul (by linarith only [norm_nonneg L]) fee (norm_nonneg _) (by positivity)
    _ = _ := by ring

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
