import CriticalEmbedding.Coefficients.NativeElectedTransposeRead
import CriticalEmbedding.Coefficients.KernelJetTransport
import CriticalEmbedding.Coefficients.NativePolarSeedElection
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Coefficients.NativeElectedFrameRank
import CriticalEmbedding.Coefficients.NativeElectedTerminalReceipt
import CriticalEmbedding.Coefficients.NativeCenteredPacketObservation
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates

/-! The derivative of the actual centered observation on the terminal
spatial scale is the frozen angular derivative plus a slow term. The
price is fixed before either the incoming or the terminal width. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

private theorem readContinuousPacket {m h r N : ℕ} {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (CriticalEmbedding.E N)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (e : Fin h → ℝ) (G : T →L[ℝ] (Fin (m+1) → ℝ)) (R : T →ₗ[ℝ] W) (v : T) :
    chartOutputCovector e (completeObservationMap names W b
      ((EuclideanSpace.equiv (Fin (m+1)) ℝ).symm (G v),(R v).val)) =
      ∑ i, e i * packetStratumRows names b G.toLinearMap R v i := by
  have value := completeObservationMap_on_packet names W b G.toLinearMap R v
  exact (congrArg (chartOutputCovector e) value).trans (chartOutputCovector_apply e _)

-- The chart trace has two independent scales. Give both constants before
-- taking the product with the identity chart.
private theorem packetTraceOn {X A V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set X) (φ : X → A) (ψ : X → ℝ) (a a₀ : A) (σ τ : ℝ)
    (F : X × A × ℝ → V) (O : X → A → V)
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set (A × ℝ))))
    (read : ∀ u v, F (u,v,τ * ψ u) = O u v) :
    ContDiffOn ℝ ∞ (fun u => O u (a + σ • (φ u - a₀))) U := by
  have angle : ContDiffOn ℝ ∞ (fun u => a + σ • (φ u - a₀)) U :=
    (contDiffOn_const (c := a)).add ((hφ.sub (contDiffOn_const (c := a₀))).const_smul σ)
  have phase : ContDiffOn ℝ ∞ (fun u => τ * ψ u) U :=
    (contDiffOn_const (c := τ)).mul hψ
  have arg : ContDiffOn ℝ ∞ (fun u : X => (u,a + σ • (φ u - a₀),τ * ψ u)) U :=
    contDiffOn_id.prodMk (angle.prodMk phase)
  exact (hF.comp arg (fun _ h => ⟨h,mem_univ _⟩)).congr
    (fun u _ => (read u (a + σ • (φ u - a₀))).symm)

private theorem scaledTracePrice {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (g fast : X → Y) (s P r : ℝ) {center y u : X}
    (eq : center + s • y = u) (dg : DifferentiableAt ℝ g u)
    (fee : ∀ v, ‖s • fderiv ℝ g u v - fast v‖ ≤ P*r*‖v‖) :
    DifferentiableAt ℝ (fun z => L (g (center+s • z))) y ∧
    ∀ v, ‖fderiv ℝ (fun z => L (g (center+s • z))) y v - L (fast v)‖ ≤
      ((1+‖L‖)*P)*r*‖v‖ := by
  have mv : HasFDerivAt (fun z : X => center+s • z) (s • ContinuousLinearMap.id ℝ X) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul s).const_add center
  have hd : HasFDerivAt g (fderiv ℝ g u) (center+s • y) := by
    rw [eq]
    exact dg.hasFDerivAt
  have d := L.hasFDerivAt.comp y (hd.comp y mv)
  refine ⟨d.differentiableAt,?_⟩
  intro v
  have read : fderiv ℝ (fun z => L (g (center+s • z))) y v = L (s • fderiv ℝ g u v) := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,map_smul] using DFunLike.congr_fun d.fderiv v
  rw [read,←L.map_sub]
  calc
    _ ≤ ‖L‖ * ‖s • fderiv ℝ g u v - fast v‖ := L.le_opNorm _
    _ ≤ (1+‖L‖)*(P*r*‖v‖) := mul_le_mul (by linarith only [norm_nonneg L])
      (fee v) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [mul_assoc]

private theorem readDirectionalDerivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : X → Y) (read : Y →L[ℝ] ℝ) (a «ω» : X) (dg : DifferentiableAt ℝ g a)
    {q : ℝ} (line : HasDerivAt (fun t : ℝ => read (g (a+t • «ω»))) q 0) :
    read (fderiv ℝ g a «ω») = q := by
  have speed : HasDerivAt (fun t : ℝ => a+t • «ω») «ω» 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const «ω»).const_add a
    rw [one_smul] at h
    exact h
  have hd : HasFDerivAt g (fderiv ℝ g a) (a+(0:ℝ) • «ω») := by
    rw [zero_smul,add_zero]
    exact dg.hasFDerivAt
  exact (read.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 speed)).unique line

/-- The derivative in material coordinates reads the full vector-valued
speed. This works in particular for the sup norm on an angular register. -/
private theorem materialRegisterSpeed
    {E V P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P] [ChartedSpace E P]
    [T2Space P] [IsManifold 𝓘(ℝ,E) ∞ P]
    {c x : P} (hx : x ∈ (extChartAt 𝓘(ℝ,E) c).source) (g : P → V)
    (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g) (v : E) :
    fderiv ℝ (g ∘ (extChartAt 𝓘(ℝ,E) c).symm) (extChartAt 𝓘(ℝ,E) c x) v =
      mvfderiv 𝓘(ℝ,E) g x ((chart_tangent_equiv hx).choose.symm v) := by
  let e := extChartAt 𝓘(ℝ,E) c
  let T := (chart_tangent_equiv hx).choose
  have diff : DifferentiableAt ℝ (g ∘ e.symm) (e x) :=
    (((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) c).mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e x :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hx)
  have repr : (g ∘ e.symm) ∘ e =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (extChartAt_source_mem_nhds' hx) fun y hy => congrArg g (e.left_inv hy)
  have chain : mvfderiv 𝓘(ℝ,E) g x =
      (fderiv ℝ (g ∘ e.symm) (e x)).comp (mvfderiv 𝓘(ℝ,E) e x) := by
    have same : mvfderiv 𝓘(ℝ,E) ((g ∘ e.symm) ∘ e) x = mvfderiv 𝓘(ℝ,E) g x := by
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun (repr.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,V))) w
    rw [←same,mvfderiv_comp x diff.mdifferentiableAt he,mvfderiv_eq_fderiv] <;> rfl
  have tangent : mvfderiv 𝓘(ℝ,E) e x (T.symm v) = v :=
    (DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec.symm (T.symm v)).trans (T.apply_symm_apply v)
  rw [chain,ContinuousLinearMap.comp_apply,tangent]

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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw

local notation "Free" => (M×ℝ)
local notation "Host" => HeldChartMark Model (n/20)
local notation "Y" => StressCoordinateModel n
local notation "Paid" => EuclideanSpace ℝ (Fin («D».beforePulse+1))


variable (w : Fin 4 → M → ℝ) (hw : ∀ i x,|w i x|≤1)
  (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ) (c : M)

local notation "chart" => extChartAt IM c
local notation "decode" => frameRawDecode (n := n) q
local notation "packet" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
local notation "H" => nativeIntegerHeldChart (I := IM) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      («D» := «D») (code := code) b c raw z m ρ θ d ds δ C ε
local notation "Res" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode
local notation "Rows" => (Fin («D».beforePulse+1) → ℝ)
local notation "sol" => nativeWindowSolution «D» raw z m ρ θ ds ε
local notation "Vel" => (Fin (n/20) → ℝ)
local notation "Val" => ((Y →L[ℝ] Paid)×(Y →L[ℝ] Amb))


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
variable {N₀ : ℕ} (data : Recipe M «D».beforePulse 4) (cols : InitialColumns M N₀ «D».beforePulse 4)
  (F₀ : M → CriticalEmbedding.E N₀) (st : State M N₀) (valid : cols.Valid (n := n) data F₀)
  (carry : Carries (n := n) F₀ st) (rp : Installation.FiniteInstallationFamily.Scale)

local notation "O₀" => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
  data cols F₀ st valid carry rp
local notation "pulse" => incomingPulseMark data cols F₀ st valid carry rp
local notation "time" => fun x => physicalPulseCoordinate width (pulse x)
local notation "Obs" => (Paid×Amb)
local notation "angles" s:arg y:arg => physicalTorusPhase Φ s y

variable (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "E₀" => chartMaterialStressFrame j b c

local notation "observed" => centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code
  radius B spray q c data cols F₀ st valid carry rp j

/-- Both operator components are smooth before the fixed tensor change. -/
theorem pairedHistoryTrace_smooth (s : ℝ) (anchor : M)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    ContDiffOn ℝ ∞ (fun u : Model => O₀ u (centeredMaterialAngle Φ s anchor+s⁻¹ •
      ((Φ ∘ (extChartAt IM c).symm) u-Φ anchor))) (extChartAt IM c).target := by
  let ψ := data.pulsePhase ∘ (extChartAt IM c).symm
  let φ := Φ ∘ (extChartAt IM c).symm
  let free : Host → Val := freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
    data.weight valid.weight_abs radius B spray q c
  have material : ContDiffOn ℝ ∞ φ (extChartAt IM c).target :=
    ((masterSlowMap_smooth axis raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have phase : ContDiffOn ℝ ∞ ψ (extChartAt IM c).target :=
    (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have smooth : ContDiffOn ℝ ∞ free ((extChartAt IM c).target ×ˢ (univ : Set (Vel × ℝ))) :=
    freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
      radius B spray q c hw hf hd hflag hsite hs
  have read (u : Model) (a : Vel) : free (u,a,(rp:ℝ)⁻¹ * ψ u) = O₀ u a :=
    freeMaterialPacket_on_history b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
      radius B spray q c data cols F₀ st valid carry rp rfl u a
  exact packetTraceOn (X := Model) (A := Vel) (V := Val) (extChartAt IM c).target
    φ ψ (centeredMaterialAngle Φ s anchor) (Φ anchor) s⁻¹ (rp:ℝ)⁻¹ free O₀ material phase smooth read


include hw in
/-- Estimate the difference only after differentiating the actual
scaled spatial observation. The join uses the constant tensor change
on the entire chart and includes both the paid and ambient outputs. -/
theorem normalizedObservation_ratio_price
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i)) (ψ : M → ℝ) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (hK : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    ∃ price : ℝ, 0 < price ∧ ∀ N (history : Recipe M «D».beforePulse 4), history.weight=w → history.pulsePhase=ψ →
      ∀ (axes : InitialColumns M N «D».beforePulse 4) (initial : M→CriticalEmbedding.E N) (prior : State M N)
        (ok : axes.Valid (n := n) history initial) (reached : Carries (n := n) initial prior)
        (incoming : Installation.FiniteInstallationFamily.Scale) (s : ℝ), 0<s → ∀ x∈K,∀ center y : Model,center+s • y=chart x →
        let O := originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
          history axes initial prior ok reached incoming
        let obs := centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
          history axes initial prior ok reached incoming j s x
        let φ := Φ ∘ (extChartAt IM c).symm
        let a := centeredMaterialAngle Φ s x
        let u := chart x
        DifferentiableAt ℝ (fun y' : Model => obs (center+s • y')) y ∧
        ∀ v : Model,‖fderiv ℝ (fun y' : Model => obs (center+s • y')) y v -
            (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap) (fderiv ℝ (O u) a (fderiv ℝ φ u v))‖ ≤
          price*(s+s/(incoming:ℝ))*‖v‖ := by
  obtain ⟨P,hP,pay⟩ := originalHistoryPacket_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
    w hw radius B spray q c smooth ψ hψ hf hd hflag hsite hs K hK sub
  let L := (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap)
  refine ⟨(1+‖L‖)*P,mul_pos (by positivity) hP,?_⟩
  intro N history hw' hψ' axes initial prior ok reached incoming s spos x hx center y centerEq O obs φ a u
  let trace (u' : Model) := O u' (a+s⁻¹ • (φ u'-Φ x))
  have weights : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (history.weight i) := by simpa only [hw'] using smooth
  have phase : ContMDiff IM 𝓘(ℝ,ℝ) ∞ history.pulsePhase := by simpa only [hψ'] using hψ
  have sm : ContDiffOn ℝ ∞ trace (extChartAt IM c).target :=
    pairedHistoryTrace_smooth b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
      history axes initial prior ok reached incoming s x weights phase hf hd hflag hsite hs
  have uIn : u∈(extChartAt IM c).target := (chart).map_source (sub hx)
  have dtr := (sm.contDiffAt ((isOpen_extChartAt_target (I := IM) c).mem_nhds uIn)).differentiableAt (by simp)
  let fast (v : Model) := fderiv ℝ (O u) a (fderiv ℝ φ u v)
  refine scaledTracePrice L trace fast s P (s+s/(incoming:ℝ))
    (center := center) (y := y) (u := u) centerEq dtr ?_
  intro v
  have h := pay N history hw' hψ' axes initial prior ok reached incoming s spos x hx v
  have atX : φ u=Φ x := congrArg Φ ((extChartAt IM c).left_inv (sub hx))
  change ‖s • fderiv ℝ (fun v => O v (a+s⁻¹ • (φ v-φ u))) u v-fast v‖ ≤ _ at h
  simpa only [trace,atX] using h

include hw in
/-- A compact price for the value of the actual observation. The incoming
phase can wind arbitrarily many times after the price has been fixed. -/
theorem normalizedObservation_value_price
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (compact : IsCompact K) (sub : K ⊆ (extChartAt IM c).source) :
    ∃ P : ℝ, 0 < P ∧ ∀ N (history : Recipe M «D».beforePulse 4),history.weight=w →
      ∀ (axes : InitialColumns M N «D».beforePulse 4) (initial : M→CriticalEmbedding.E N) (prior : State M N)
        (ok : axes.Valid (n:=n) history initial) (carry : Carries (n:=n) initial prior)
        (incoming : Installation.FiniteInstallationFamily.Scale) (s : ℝ) (x : M),x∈K →
        ‖centeredShapeObservation b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
          history axes initial prior ok carry incoming j s x (chart x)‖≤P := by
  let box : Set Host := (chart '' K) ×ˢ (Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have hc : IsCompact box := (compact.image_of_continuousOn
    ((continuousOn_extChartAt (I:=IM) c).mono sub)).prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have inside : box⊆(extChartAt IM c).target ×ˢ univ := by
    rintro p ⟨⟨x,hx,eq⟩,_⟩
    refine ⟨?_,mem_univ _⟩
    rw [←eq]
    exact (chart).map_source (sub hx)
  have sm := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
    smooth hf hd hflag hsite hs
  obtain ⟨P,hP⟩ := hc.bddAbove_image (sm.continuousOn.norm.mono inside)
  let L := (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap)
  refine ⟨(1+‖L‖)*max 1 P,mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _)),?_⟩
  intro N history weights axes initial prior ok carry incoming s x hx
  let u := chart x
  let a := centeredMaterialAngle Φ s x
  let t := (incoming:ℝ)⁻¹*history.pulsePhase ((extChartAt IM c).symm u)
  let t₀ := Real.Angle.toReal (t:Real.Angle)
  have same : (t:Real.Angle)=(t₀:Real.Angle) := (Real.Angle.coe_toReal _).symm
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp same
  have repr : t=t₀+(k:ℝ)*(2*Real.pi) := by rw [mul_comm (k:ℝ) (2*Real.pi)]; linarith only [hk]
  have member : (u,a,t₀)∈box := by
    refine ⟨⟨x,hx,rfl⟩,?_,(Real.Angle.neg_pi_lt_toReal (t:Real.Angle)).le,Real.Angle.toReal_le_pi (t:Real.Angle)⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using centeredMaterialAngle_bound Φ s x
  have bound : ‖packet (u,a,t)‖≤max 1 P := by
    have shifted : packet (u,a,t) = packet (u,a,t₀) :=
      (congrArg (fun v : ℝ => packet (u,a,v)) repr).trans
        ((freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
          u a).int_mul k t₀)
    rw [shifted]
    exact (hP ⟨_,member,rfl⟩).trans (le_max_right _ _)
  have original := freeMaterialPacket_on_history b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
    history axes initial prior ok carry incoming weights u a
  let O := originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
    history axes initial prior ok carry incoming
  change packet (u,a,t)=O u a at original
  change ‖L (O u (a+s⁻¹ • (Φ ((extChartAt IM c).symm u)-Φ x)))‖≤_
  have anchor : (extChartAt IM c).symm u=x := (extChartAt IM c).left_inv (sub hx)
  rw [anchor,sub_self,smul_zero,add_zero,←original]
  exact (L.le_opNorm _).trans (mul_le_mul (by linarith only [norm_nonneg L]) bound
    (norm_nonneg _) (by positivity))

/-- The final measuring component fixes the scalar pulse phase before any
choice of strength, cutoff, graph, prior state or terminal scale. -/
def fundedObservationPhase (x : M) : ℝ := sol x (Fin.last «D».beforePulse)

theorem fundedObservationPhase_smooth (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fundedObservationPhase «D» raw z m ρ θ ds ε) := by
  let read : Rows →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ)
    (φ:=fun _ : Fin («D».beforePulse+1) => ℝ) (Fin.last «D».beforePulse)
  exact read.contMDiff.comp hs

/-- The two prices contain only the original material packet on its
fixed chart cutoff and the previously selected four weights. -/
def fundedObservationPrices
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    ℝ×ℝ :=
  ((normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c j
     smooth (fundedObservationPhase «D» raw z m ρ θ ds ε)
     (fundedObservationPhase_smooth «D» raw z m ρ θ ds ε hs) hf hd hflag hsite hs K compact sub).choose,
   (normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c j
     smooth hf hd hflag hsite hs K compact sub).choose)

theorem fundedObservationPrices_positive
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    let rates := fundedObservationPrices b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c j
      smooth hf hd hflag hsite hs K compact sub
    0<rates.1 ∧ 0<rates.2 := by
  exact ⟨(normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c j
    smooth (fundedObservationPhase «D» raw z m ρ θ ds ε) (fundedObservationPhase_smooth «D» raw z m ρ θ ds ε hs)
    hf hd hflag hsite hs K compact sub).choose_spec.1,
    (normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c j
    smooth hf hd hflag hsite hs K compact sub).choose_spec.1⟩

/-- Chart speeds and intrinsic material speeds agree in the complete
original register. -/
private theorem observationSpeedInChart (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (c x : M) (hx : x∈(extChartAt IM c).source) (v : Model) :
    fderiv ℝ (Φ ∘ (extChartAt IM c).symm) (extChartAt IM c x) v=
      mvfderiv IM Φ x ((chart_tangent_equiv hx).choose.symm v) := by
  exact materialRegisterSpeed hx Φ (masterSlowMap_smooth axis raw hf) v

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo₄) (hi := hi₄) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "columns" x:arg => fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width)
  radius B spray decode time l x

/-- The exact two packet values at every angle on the real cover. -/
theorem frozenObservation_original (x : M) (hx : x∈(extChartAt IM c).source)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol)
    (a : Vel) (T : Fibre) :
    let z₀ := (originalChartTensorEquiv j hx).symm T
    let angle := fun i => (a i : Real.Angle)
    let G := Hold (x,angle,pulse x)
    let R := originalFourierResidual «D» raw z sf ds x (fun l => ((columns x) l).toLinearMap) angle
    (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap) (O₀ (chart x) a) T=((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G z₀),(R z₀).val) := by
  intro z₀ angle G R
  let Q := (E₀).symm T
  have changeTensor : z₀=originalStressFrame b c x hx Q := chartMaterialStressFrame_inverse j b hx T
  change (H (chart x,a,(pulse ((extChartAt IM c).symm (chart x))).val) Q,
    Res time b c (chart x,a,0) Q)=_
  rw [(extChartAt IM c).left_inv hx,changeTensor]
  apply Prod.ext
  · ext i
    exact nativeIntegerHeldChart_original (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b c «D» raw z m ρ θ d ds δ C ε hf hs x hx a (pulse x) Q i
  · exact rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code (le_of_lt width) radius B spray decode
      time b c hf x hx a 0 Q

/-- The angle can vary freely with the original point and pulse fixed. -/
theorem originalHistoryPacket_frozen_smooth (x : M) (hx : x∈(extChartAt IM c).source)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) : ContDiff ℝ ∞ (O₀ (chart x)) := by
  let free := freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
    radius B spray q c
  let t₀ := (rp:ℝ)⁻¹*data.pulsePhase x
  have smooth := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
    radius B spray q c hw hf hd hflag hsite hs
  have read (a : Vel) : free (chart x,a,t₀)=O₀ (chart x) a := by
    have h := freeMaterialPacket_on_history b «D» raw z m ρ sf θ d ds ε δ C code data.weight valid.weight_abs
      radius B spray q c data cols F₀ st valid carry rp rfl (chart x) a
    simpa only [(extChartAt IM c).left_inv hx,t₀,originalHistoryPacket] using h
  have arg : ContDiff ℝ ∞ (fun a : Vel => (chart x,a,t₀)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have comp : ContDiffOn ℝ ∞ (fun a : Vel => free (chart x,a,t₀)) univ :=
    smooth.comp arg.contDiffOn (fun _ _ => ⟨(chart).map_source hx,mem_univ _⟩)
  have same : (fun a : Vel => free (chart x,a,t₀))=O₀ (chart x) := funext read
  rw [←same]
  exact contDiffOn_univ.mp comp

/-- On every actual tensor and every material tangent, the frozen term
is precisely the fast covector of the original paid and weak rows. -/
theorem frozenObservation_fast_covector (x : M) (hx : x∈(extChartAt IM c).source)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I:=IM) f x)
    (e : Fin h→ℝ) (T : Fibre) (a : Vel) (v : Model) :
    let «ω» := fderiv ℝ (Φ ∘ (extChartAt IM c).symm) (chart x) v
    let tangent := (chart_tangent_equiv hx).choose.symm v
    let stress := (originalChartTensorEquiv j hx).symm T
    let angle := fun i => (a i : Real.Angle)
    let reader := (chartOutputCovector e).comp (completeObservationMap names (Nrm x) basis)
    reader ((joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap) (fderiv ℝ (O₀ (chart x)) a «ω») T)=
      physicalFastCovector «D» raw z sf d ds δ C code x stress angle (columns x) names basis e tangent := by
  intro «ω» tangent stress angle reader
  let Qeval := ContinuousLinearMap.apply ℝ Obs T
  let read : Val →L[ℝ] ℝ := reader.comp (Qeval.comp (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap))
  let curve (t : ℝ) := a+t • «ω»
  have smooth := originalHistoryPacket_frozen_smooth b «D» raw z m ρ sf θ d ds ε δ C code
    radius B spray q c data cols F₀ st valid carry rp x hx hw hf hd hflag hsite hs
  have original := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf (le_of_lt width)
    x (pulse x) tangent angle stress (columns x) names basis e
  change read (fderiv ℝ (O₀ (chart x)) a «ω») = _
  refine readDirectionalDerivative (O₀ (chart x)) read a «ω» (smooth.differentiable (by simp) a) ?_
  have rate : «ω»=mvfderiv IM Φ x tangent := observationSpeedInChart «D» raw hf c x hx v
  change HasDerivAt (fun t : ℝ => read (O₀ (chart x) (curve t))) _ 0
  apply original.congr_of_eventuallyEq
  filter_upwards with t
  let ζ := torusLine (n := n) angle (mvfderiv IM Φ x tangent) t
  have ang : (fun i => (((curve t) i : ℝ) : Real.Angle)) = ζ := by
    calc
      _ = torusLine (n := n) angle «ω» t := funext fun i => Real.Angle.coe_add _ _
      _ = ζ := congrArg (fun u : Vel => torusLine (n := n) angle u t) rate
  let G (α : Angles) := Hold (x,α,pulse x)
  let R (α : Angles) := originalFourierResidual «D» raw z sf ds x
    (fun l => ((columns x) l).toLinearMap) α
  let value (α : Angles) : Obs :=
    ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G α stress),(R α stress).val)
  have val : (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (E₀).symm.toContinuousLinearMap)
      (O₀ (chart x) (curve t)) T = value (fun i => ((curve t) i : Real.Angle)) :=
    frozenObservation_original b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c
      data cols F₀ st valid carry rp j x hx hf hs (curve t) T
  exact (congrArg reader (val.trans (congrArg value ang))).trans
    (readContinuousPacket names (Nrm x) basis e (G ζ) (R ζ) stress)

#print axioms readContinuousPacket
#print axioms packetTraceOn
#print axioms materialRegisterSpeed
#print axioms observationSpeedInChart
#print axioms scaledTracePrice
#print axioms readDirectionalDerivative
#print axioms pairedHistoryTrace_smooth
#print axioms normalizedObservation_ratio_price
#print axioms normalizedObservation_value_price
#print axioms fundedObservationPhase_smooth
#print axioms fundedObservationPrices_positive
#print axioms frozenObservation_original
#print axioms originalHistoryPacket_frozen_smooth
#print axioms frozenObservation_fast_covector

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end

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

private theorem reachedReaderBound
    {S V W : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (read : W →L[ℝ] ℝ) (carrier : V →L[ℝ] W) (G A : S →L[ℝ] V) (Q : S)
    {realized : W} {fast price : ℝ}
    (idn : realized = carrier (G Q)) (frozen : read (carrier (A Q)) = fast)
    (fee : ‖G-A‖ ≤ price) :
    ‖read realized - fast‖ ≤ ‖read.comp carrier‖*price*‖Q‖ := by
  let reader := read.comp carrier
  let err := G-A
  have val : read realized - fast = reader (err Q) := by
    rw [idn, ← frozen]
    simp only [reader,err,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,map_sub]
  rw [val]
  calc
    _ ≤ ‖reader‖*‖err Q‖ := reader.le_opNorm _
    _ ≤ ‖reader‖*(‖err‖*‖Q‖) :=
      mul_le_mul_of_nonneg_left (err.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖reader‖*(price*‖Q‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee (norm_nonneg _)) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

private theorem reachedFrameError {read speed frame value s L P A v q : ℝ}
    (hr : 0 ≤ read) (hs : 0 ≤ s) (hL : 0 ≤ L) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hvalue : 0 ≤ value) (paid : speed ≤ P * v) (turn : frame ≤ L * v) (base : value ≤ A) :
    read * (speed * q + s * frame * (value * q)) ≤ read * (P + s * L * A) * v * q := by
  calc
    _ ≤ read * ((P * v) * q + s * (L * v) * (A * q)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply add_le_add (mul_le_mul_of_nonneg_right paid hq)
      exact mul_le_mul (mul_le_mul_of_nonneg_left turn hs)
        (mul_le_mul_of_nonneg_right base hq) (mul_nonneg hvalue hq) (mul_nonneg hs (mul_nonneg hL hv))
    _ = _ := by ring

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
private local instance reachtestoldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance reachtestoldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance reachtestoldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))


open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x


open Endpoint SignedPencils.P04 CriticalEmbedding.Coefficients.NativeStress.ElectedRows.PacketColumns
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

include same horizontal in
/-- The named terminal model and the smooth observation have identical
kernels on a whole neighborhood. The factor at the base point is the
actual named frame on the original reference-normal subspace. -/
theorem elected_model_observation_germ_with_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
      (∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker) ∧
      ∀ᶠ v in 𝓝 y,model v=(completeObservationMap names (Nrm (inv (point v)))
        (basis (inv (point v)))).comp (observed v) := by
  classical
  intro inv point x T H L packet F model observed carrier
  let chart := extChartAt IM c
  let mark (v : Model) : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) :=
    (inv (point v),angles₀ s (inv (point v)),pulse₁ (inv (point v)))
  let G (v : Model) := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε (mark v)
  let R (v : Model) := originalFourierResidual «D» raw z sf ds (inv (point v))
    (fun l => (electedField l (inv (point v))).toLinearMap) (mark v).2.1
  let V (v : Model) := packetStratumRows names (basis (inv (point v))) (G v) (R v)
  have eqShape (v : Model) (hv : point v∈chart.target) :
      model v=chartNamedShape j (chart.map_target hv) (V v) := by
    apply ContinuousLinearMap.ext
    intro Q
    ext i
    exact elected_packet_tensor_original («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (rotation:=decode₀)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b c center s v hv Q i
  have compare (v : Model) (hv : point v∈chart.target) :
      model v=(completeObservationMap names (Nrm (inv (point v))) (basis (inv (point v)))).comp (observed v) ∧
        (model v).ker=(observed v).ker := by
    rw [eqShape v hv]
    have window := centeredShapeObservation_named b «D» raw z m ρ sf θ d ds ε δ C code
      materialRad baseField spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j
      (s:ℝ) x (inv (point v)) (chart.map_target hv) hf hsolved names (basis (inv (point v)))
    have back : extChartAt IM c (inv (point v)) = point v := chart.right_inv hv
    simpa only [back] using! window
  have onto : Surjective (V y) := by
    apply packetStratumRows_onto names (basis x) (G y) (R y) ((geom.choose_spec.2.2.1 (mark y)).1).1.1
    have eq := electedSlice_compression «D» raw z m ρ sf θ d ds ε δ C code
      (materialPulseInterval 4).2.1 materialRad baseField spray decode₀ pulse₁ x (angles₀ s x)
    change (R y).domRestrict (G y).ker =
      (frameCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) materialRad baseField decode₀ (mark y)).toLinearMap at eq
    rw [eq]
    exact (rot.2.1 (mark y)).2
  have op : IsOpen (point ⁻¹' chart.target) :=
    (isOpen_extChartAt_target (I:=IM) c).preimage
      (show ContDiff ℝ ∞ point from contDiff_const.add (contDiff_id.const_smul (s:ℝ))).continuous
  have active : ∀ᶠ v in 𝓝 y, point v ∈ chart.target := op.mem_nhds hy
  exact ⟨(eqShape y hy).symm ▸ chartNamedShape_onto j (chart.map_target hy) (V y) onto,
    (compare y hy).1,active.mono (fun v hv => (compare v hv).2),
    active.mono (fun v hv => (compare v hv).1)⟩

include same horizontal in
/-- The named terminal model and the smooth observation have identical
kernels on a whole neighborhood. The factor at the base point is the
actual named frame on the original reference-normal subspace. -/
theorem elected_model_observation_germ (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
      ∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker := by
  have all := elected_model_observation_germ_with_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  exact ⟨all.1,all.2.1,all.2.2.1⟩

local notation "Y" => StressCoordinateModel n
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw
local notation "O₀" b:arg c:arg => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code
  materialRad baseField spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp

/-- Exact angular read and error estimate on the kernel of the physical
terminal model at one material observation. -/
def ElectedKernelJetReadAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (price : ℝ) : Prop :=
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    (∀ v : Model, (fderiv ℝ model y v).comp (model y).ker.subtypeL =
      carrier.comp ((fderiv ℝ observed y v).comp (model y).ker.subtypeL)) ∧
    ∀ (Q : (model y).ker) (v : Model) (e : Fin q → ℝ),
      let read := chartOutputCovector e
      let here := (extChartAt IM c).map_target hy
      let tangent := (chart_tangent_equiv here).choose.symm v
      let stress := (originalChartTensorEquiv j here).symm (Q:Fibre)
      let torus := fun i => (a i : Real.Angle)
      let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
        (fun l => electedField l x) names (basis x) e tangent
      read (carrier (angular v (Q:Fibre))) = fast ∧
        ‖read (fderiv ℝ model y v (Q:Fibre))-fast‖ ≤
          ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖)*‖(Q:Fibre)‖

include same horizontal in
/-- The terminal model jet is read first on its true kernel. The
constant is bought from the normalized observation estimate on the
original compact chart; the paid reader is held at the marked point. -/
theorem elected_model_kernel_jet_price_of_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    ∃ price>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    x∈K → (DifferentiableAt ℝ model y ∨ DifferentiableAt ℝ (fun v : Model =>
      (Nrm (inv (point v))).subtypeL.comp (basis (inv (point v))).toContinuousLinearEquiv.toContinuousLinearMap) y) →
      (∀ v : Model, (fderiv ℝ model y v).comp (model y).ker.subtypeL =
        carrier.comp ((fderiv ℝ observed y v).comp (model y).ker.subtypeL)) ∧
      ∀ (Q : (model y).ker) (v : Model) (e : Fin q → ℝ),
        let read := chartOutputCovector e
        let here := (extChartAt IM c).map_target hy
        let tangent := (chart_tangent_equiv here).choose.symm v
        let stress := (originalChartTensorEquiv j here).symm (Q:Fibre)
        let torus := fun i => (a i : Real.Angle)
        let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
          (fun l => electedField l x) names (basis x) e tangent
        read (carrier (angular v (Q:Fibre))) = fast ∧
          ‖read (fderiv ℝ model y v (Q:Fibre))-fast‖ ≤
            ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖)*‖(Q:Fibre)‖ := by
  classical
  obtain ⟨B₀,positive,purchased⟩ := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
    (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
    wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
  refine ⟨B₀,positive,?_⟩
  intro center s y hy inv point x T H L packet F model observed carrier u₀ a φ angular hx hregular
  have old := elected_model_observation_germ_with_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  change Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
    (∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker) ∧ ∀ᶠ v in 𝓝 y,
      model v=(completeObservationMap names (Nrm (inv (point v))) (basis (inv (point v)))).comp
        (observed v) at old
  have centerEq : center+(s:ℝ) • y=u₀ := ((extChartAt IM c).right_inv hy).symm
  have pay := purchased _ data₁ rfl rfl graphCols graph₀ prior graphValid preCarry rp
    (s:ℝ) s.property x hx center y centerEq
  change DifferentiableAt ℝ observed y ∧ ∀ v : Model,
    ‖fderiv ℝ observed y v-angular v‖≤B₀*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖ at pay
  have smooth : DifferentiableAt ℝ model y := by
    rcases hregular with h | h
    · exact h
    · have hc := completeObservationMap_differentiableAt names
        (fun v : Model => Nrm (inv (point v))) (fun v : Model => basis (inv (point v))) y h
      exact (hc.clm_comp pay.1).congr_of_eventuallyEq old.2.2.2
  have operator (v : Model) := kernel_fderiv_operator_transport model observed y
    smooth pay.1 old.1 (old.2.2.1.mono fun _ sameKernel => sameKernel.le) carrier old.2.1 v
  refine ⟨operator,?_⟩
  intro Q v e read here tangent stress torus fast
  have idn : fderiv ℝ model y v (Q:Fibre) = carrier (fderiv ℝ observed y v (Q:Fibre)) :=
    DFunLike.congr_fun (operator v) Q
  have fixedRead : read (carrier (angular v (Q:Fibre))) = fast :=
    frozenObservation_fast_covector b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j x here
      wSmooth hf hd hflag hsite hsolved names (basis x) e (Q:Fibre) a v
  exact ⟨fixedRead, reachedReaderBound read carrier (fderiv ℝ observed y v)
    (angular v) (Q:Fibre) idn fixedRead (pay.2 v)⟩

include same horizontal in
/-- The terminal model jet is read first on its true kernel. The
constant is bought from the normalized observation estimate on the
original compact chart; the paid reader is held at the marked point. -/
theorem elected_model_kernel_jet_price (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source) :
    ∃ price>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    x∈K → DifferentiableAt ℝ model y →
      (∀ v : Model, (fderiv ℝ model y v).comp (model y).ker.subtypeL =
        carrier.comp ((fderiv ℝ observed y v).comp (model y).ker.subtypeL)) ∧
      ∀ (Q : (model y).ker) (v : Model) (e : Fin q → ℝ),
        let read := chartOutputCovector e
        let here := (extChartAt IM c).map_target hy
        let tangent := (chart_tangent_equiv here).choose.symm v
        let stress := (originalChartTensorEquiv j here).symm (Q:Fibre)
        let torus := fun i => (a i : Real.Angle)
        let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
          (fun l => electedField l x) names (basis x) e tangent
        read (carrier (angular v (Q:Fibre))) = fast ∧
          ‖read (fderiv ℝ model y v (Q:Fibre))-fast‖ ≤
            ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖v‖)*‖(Q:Fibre)‖ := by
  obtain ⟨P,hP,h⟩ := elected_model_kernel_jet_price_of_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
  refine ⟨P,hP,?_⟩
  intro center s y hy inv point x T H L packet F model observed carrier u₀ a φ angular hx smooth
  exact h center s y hy hx (Or.inl smooth)


/-- Exact frozen read and the full derivative estimate for every stress at the
actual marked physical recipe. -/
def ElectedFullJetReadAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (price valuePrice framePrice : ℝ) : Prop :=
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    ∀ (Q : Fibre) (v : Model) (e : Fin q → ℝ),
      let read := chartOutputCovector e
      let here := (extChartAt IM c).map_target hy
      let tangent := (chart_tangent_equiv here).choose.symm v
      let stress := (originalChartTensorEquiv j here).symm Q
      let torus := fun i => (a i : Real.Angle)
      let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
        (fun l => electedField l x) names (basis x) e tangent
      read (carrier (angular v Q)) = fast ∧
        ‖read (fderiv ℝ model y v Q)-fast‖ ≤
          ‖read.comp carrier‖*(price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valuePrice)*‖v‖*‖Q‖

include same horizontal in
/-- The slow and value constants depend on the original compact material data.
The frame constant uses the elected frame on its own compact coordinate set.
All stress arguments can be evaluated at the same physical observation. -/
theorem elected_full_jet_at_purchased_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source)
    (Z : Set Model) (compactZ : IsCompact Z)
    (regular : ∀ y∈Z,ContDiffAt ℝ ∞ (fun v : Model =>
      let x := (extChartAt IM c).symm v
      (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) y) :
    let slowPurchase := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
    let valuePurchase := normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth hf hd hflag hsite hsolved K compact sub
    let B := fun z : Model =>
      let x := (extChartAt IM c).symm z
      (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap
    let L := (compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose
    0<L ∧ ∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy slowPurchase.choose valuePurchase.choose L := by
  classical
  intro slowPurchase valuePurchase B L
  let inv := (extChartAt IM c).symm
  have hL : 0<L := (compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose_spec.1
  have late := (compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose_spec.2
  refine ⟨hL,?_⟩
  intro center s y hy hx hz
  unfold ElectedFullJetReadAt
  intro inv' point x T H split packet F model observed carrier u₀ a φ angular Q v e read here tangent stress torus fast
  have old := elected_model_observation_germ_with_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot c center s y hy
  change Surjective (model y) ∧ model y=carrier.comp (observed y) ∧
    (∀ᶠ v in 𝓝 y,(model v).ker=(observed v).ker) ∧ ∀ᶠ v in 𝓝 y,
      model v=(completeObservationMap names (Nrm (inv (point v))) (basis (inv (point v)))).comp
        (observed v) at old
  have centerEq : center+(s:ℝ) • y=u₀ := ((extChartAt IM c).right_inv hy).symm
  have paid := slowPurchase.choose_spec.2 _ data₁ rfl rfl graphCols graph₀ prior graphValid preCarry rp
    (s:ℝ) s.property x hx center y centerEq
  change DifferentiableAt ℝ observed y ∧ ∀ w : Model,‖fderiv ℝ observed y w-angular w‖≤
    slowPurchase.choose*((s:ℝ)+(s:ℝ)/(rp:ℝ))*‖w‖ at paid
  have obsBound := valuePurchase.choose_spec.2 _ data₁ rfl graphCols graph₀ prior graphValid preCarry
    rp (s:ℝ) x hx
  have zeroOrder : ‖observed y‖≤valuePurchase.choose := by
    change ‖(obs b c j (s:ℝ) x) (center+(s:ℝ) • y)‖≤_
    rw [centerEq]
    exact obsBound
  let Hc := fun z : Model => observationReframe (m:=«D».beforePulse) (B (point y)) (B z)
  have fixedCarrier : carrier.comp (Hc (point y))=carrier :=
    (completeObservationMap_reframe names (Nrm x) (Nrm x) (basis x) (basis x)).symm
  have sameFrame : ∀ᶠ z in 𝓝 y,model z=carrier.comp ((Hc (point z)).comp (observed z)) := by
    filter_upwards [old.2.2.2] with z equal
    calc
      model z = (completeObservationMap names (Nrm (inv (point z))) (basis (inv (point z)))).comp (observed z) := equal
      _ = (carrier.comp (Hc (point z))).comp (observed z) :=
        congrArg (fun V : (Paid×Amb) →L[ℝ] CriticalEmbedding.E q => V.comp (observed z))
          (completeObservationMap_reframe names (Nrm x) (Nrm (inv (point z))) (basis x) (basis (inv (point z))))
      _ = _ := rfl
  have turn := late (point y) hz
  have allRead := scaled_reframe_reading carrier Hc model observed center y (s:ℝ) s.property.le
    fixedCarrier sameFrame turn.1 paid.1 v Q read (angular v)
  have frozen : read (carrier (angular v Q))=fast :=
    frozenObservation_fast_covector b «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      spray parameter c data₁ graphCols graph₀ prior graphValid preCarry rp j x here
      wSmooth hf hd hflag hsite hsolved names (basis x) e Q a v
  refine ⟨frozen,?_⟩
  rw [←frozen]
  exact allRead.trans (reachedFrameError (norm_nonneg _) s.property.le hL.le
    (norm_nonneg v) (norm_nonneg Q) (norm_nonneg (observed y)) (paid.2 v) (turn.2 v) zeroOrder)

include same horizontal in
/-- The slow and value constants depend on the original compact material data.
The frame constant uses the elected frame on its own compact coordinate set.
All stress arguments can be evaluated at the same physical observation. -/
theorem elected_full_jet_on_frame (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsolved : ContMDiff IM 𝓘(ℝ,Rows → ℝ) ∞ (solvedScalarFamily layout₀ ds base₀ ε))
    (hs : 1≤strength) (rangeσ : ∀ h,range (σ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | σ h x=1})
    (b : Basis (Fin n) ℝ Model)
    (metric : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b metric weight rad)
    (rot : TransposeFourRotation b «D» raw z m ρ sf θ d ds δ C code ε ord₄ materialRad baseField imm parameter)
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (wSmooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((data₁).weight i))
    (pSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data₁).pulsePhase)
    (c : M) (K : Set M) (compact : IsCompact K) (sub : K⊆(extChartAt IM c).source)
    (Z : Set Model) (compactZ : IsCompact Z)
    (regular : ∀ y∈Z,ContDiffAt ℝ ∞ (fun v : Model =>
      let x := (extChartAt IM c).symm v
      (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap) y) :
    let slowPurchase := normalizedObservation_ratio_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth (data₁).pulsePhase pSmooth hf hd hflag hsite hsolved K compact sub
    let valuePurchase := normalizedObservation_value_price b «D» raw z m ρ sf θ d ds ε δ C code
      (data₁).weight (graphValid).weight_abs materialRad baseField spray parameter c j
      wSmooth hf hd hflag hsite hsolved K compact sub
    ∃ L>0,∀ (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
      (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target),
      (extChartAt IM c).symm (center+(s:ℝ) • y)∈K → center+(s:ℝ) • y∈Z →
      ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy slowPurchase.choose valuePurchase.choose L := by
  let B := fun z : Model =>
    let x := (extChartAt IM c).symm z
    (Nrm x).subtypeL.comp (basis x).toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨(compact_observationReframe_first (m:=«D».beforePulse) B Z compactZ regular).choose,
    elected_full_jet_at_purchased_frame («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis) (same:=same) (horizontal:=horizontal)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio)
      j hf hsolved hs rangeσ marked b metric imm rad geom rot hd hflag hsite wSmooth pSmooth c K compact sub
      Z compactZ regular⟩

/-- The full vector jet, with the same central paid-plus-normal observation
on every stress and every spatial direction. -/
def ElectedFullOperatorAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (price valuePrice framePrice : ℝ) : Prop :=
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := ((joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap)).comp ((fderiv ℝ ((O₀ b c) u₀) a).comp (fderiv ℝ φ u₀))
    let fast := (ContinuousLinearMap.compL ℝ Fibre (Paid×Amb) (CriticalEmbedding.E q) carrier).comp angular
    ‖fderiv ℝ model y-fast‖≤completePacketOutputBound «D».beforePulse ((2*n-1)-n) *
      (price*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*framePrice*valuePrice)

/-- Control the entire operator by the dimension-only norm of the central
carrier. All output covectors and all stress inputs take part in this
estimate, independently of the normal basis selected later. -/
theorem ElectedFullJetReadAt.complete_operator (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y∈(extChartAt IM c).target)
    (P A L : ℝ) (hP : 0≤P) (hA : 0≤A) (hL : 0≤L)
    (all : ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy P A L) :
    ElectedFullOperatorAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy P A L := by
  unfold ElectedFullOperatorAt
  intro inv point x T H split packet F model observed carrier u₀ a φ angular fast
  let fee := P*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L*A
  let budget := completePacketOutputBound «D».beforePulse ((2*n-1)-n)
  have hn : 0≤fee := add_nonneg (mul_nonneg hP
    (add_nonneg s.property.le (div_nonneg s.property.le rp.property.le))) (mul_nonneg (mul_nonneg s.property.le hL) hA)
  have hb : 0≤budget := (completePacketOutputBound_pos _ _).le
  apply (fderiv ℝ model y-fast).opNorm_le_bound (mul_nonneg hb hn)
  intro v
  apply ((fderiv ℝ model y-fast) v).opNorm_le_bound (mul_nonneg (mul_nonneg hb hn) (norm_nonneg _))
  intro Q
  have ss (h : Fin q→ℝ) : ‖(chartOutputCovector h) (fderiv ℝ model y v Q)-
      (chartOutputCovector h) (carrier (angular v Q))‖≤
      ‖(chartOutputCovector h).comp carrier‖*(fee*‖v‖*‖Q‖) := by
    have hh := all Q v h
    calc
      _ = ‖(chartOutputCovector h) (fderiv ℝ model y v Q)-
          physicalFastCovector «D» raw z sf d ds δ C code x
            ((originalChartTensorEquiv j ((extChartAt IM c).map_target hy)).symm Q)
            (fun i => (a i:Real.Angle)) (fun l => electedField l x) names (basis x) h
            ((chart_tangent_equiv ((extChartAt IM c).map_target hy)).choose.symm v)‖ := by
        rw [show (chartOutputCovector h) (carrier (angular v Q))=_ from hh.1]
      _ ≤ ‖(chartOutputCovector h).comp carrier‖*fee*‖v‖*‖Q‖ := hh.2
      _ = _ := by ring
  have measured := completeObservation_vector_bound names (Nrm x) (basis x)
    (fderiv ℝ model y v Q) (carrier (angular v Q)) (fee*‖v‖*‖Q‖)
    (mul_nonneg (mul_nonneg hn (norm_nonneg _)) (norm_nonneg _)) ss
  change ‖fderiv ℝ model y v Q-carrier (angular v Q)‖≤budget*fee*‖v‖*‖Q‖
  calc
    _ ≤ budget*(fee*‖v‖*‖Q‖) := by simpa only [budget,completeObservationBound_eq_output names] using measured
    _ = _ := by ring

/-- The original late row, with the early Gaussian covector norm already
absorbed into its price. -/
def ElectedPricedJetReadAt (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) (e : Fin q → ℝ) (cap : ℝ) : Prop :=
    let inv := (extChartAt IM c).symm
    let point := fun v : Model => center+(s:ℝ) • v
    let x := inv (point y)
    let T := chartFourier inv
    let H := materialChartDebit debit inv
    let L := fun v : Model => splitAt (inv v)
    let packet := carriedMainPacket T H L id
    let F := fullFrame inv point
    let model := fun v : Model => terminalTensorStressRead j
      (F.model strength point v+readTensor (F.reader strength v) (packetAcceleration packet center s v))
    let observed := fun v : Model => (obs b c j (s:ℝ) x) (point v)
    let carrier := completeObservationMap names (Nrm x) (basis x)
    let u₀ := (extChartAt IM c) x
    let a := centeredMaterialAngle Φ (s:ℝ) x
    let φ := Φ ∘ inv
    let angular := fun v : Model => (joinPacketOperators (P₀ := Paid) (W₀ := Amb) (chartMaterialStressFrame j b c).symm.toContinuousLinearMap) (fderiv ℝ ((O₀ b c) u₀) a (fderiv ℝ φ u₀ v))
    ∀ (Q : Fibre) (v : Model),
      let read := chartOutputCovector e
      let here := (extChartAt IM c).map_target hy
      let tangent := (chart_tangent_equiv here).choose.symm v
      let stress := (originalChartTensorEquiv j here).symm Q
      let torus := fun i => (a i : Real.Angle)
      let fast := physicalFastCovector «D» raw z sf d ds δ C code x stress torus
        (fun l => electedField l x) names (basis x) e tangent
      read (carrier (angular v Q)) = fast ∧
        ‖read (fderiv ℝ model y v Q)-fast‖ ≤
          cap*‖v‖*‖Q‖

/-- Choose the ratio before the frame price is known. Once the very
same frame is fixed, only the last absolute scale is reduced. -/
theorem original_packet_widths (M P A η : ℝ) (hM : 0≤M) (hP : 0≤P) (hA : 0≤A) (hη : 0<η) :
    ∃ ratio>0,∀ L : ℝ,0≤L → ∃ last>0,∀ (e rp : Installation.FiniteInstallationFamily.Scale),
      (e:ℝ)/(rp:ℝ)<ratio → (e:ℝ)<last →
      M*(P*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L*A)<η := by
  have early : 0<1+M*P := by positivity
  refine ⟨(η/2)/(1+M*P),div_pos (half_pos hη) early,?_⟩
  intro L hL
  have late : 0<1+M*P+M*L*A := by positivity
  refine ⟨(η/2)/(1+M*P+M*L*A),div_pos (half_pos hη) late,?_⟩
  intro e rp hratio hlast
  have r := (lt_div_iff₀ early).mp hratio
  have s := (lt_div_iff₀ late).mp hlast
  have en : 0≤(e:ℝ) := e.property.le
  have ratioNonneg : 0≤(e:ℝ)/(rp:ℝ) := div_nonneg en rp.property.le
  linarith only [show M*(P*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L*A)=
    (e:ℝ)/(rp:ℝ)*(1+M*P)+(e:ℝ)*(1+M*P+M*L*A)-(e:ℝ)/(rp:ℝ)-(e:ℝ) by ring,r,s,en,ratioNonneg]

/-- One early ratio serves all selected material charts and both Gaussian
signs. After the actual seed is fixed, the finite chart costs determine
the single absolute terminal width. -/
theorem finite_original_packet_widths {«ι» : Type*} [Fintype «ι»]
    (M η : ℝ) (P A : «ι»→ℝ) (hM : 0≤M) (hη : 0<η) (hP : ∀ i,0≤P i) (hA : ∀ i,0≤A i) :
    ∃ ratio>0,∀ L : «ι»→ℝ,(∀ i,0≤L i) → ∃ last>0,∀ (e rp : Installation.FiniteInstallationFamily.Scale),
      (e:ℝ)/(rp:ℝ)<ratio → (e:ℝ)<last → ∀ i,
      M*(P i*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L i*A i)<η := by
  classical
  let sumP := ∑ i,P i
  let sumA := ∑ i,A i
  have sp : 0≤sumP := Finset.sum_nonneg fun i _ => hP i
  have sa : 0≤sumA := Finset.sum_nonneg fun i _ => hA i
  have ps (i : «ι») : P i≤sumP := Finset.single_le_sum (f:=P) (fun j _ => hP j) (Finset.mem_univ i)
  have av (i : «ι») : A i≤sumA := Finset.single_le_sum (f:=A) (fun j _ => hA j) (Finset.mem_univ i)
  obtain ⟨r,hr,pay⟩ := original_packet_widths M sumP sumA η hM sp sa hη
  refine ⟨r,hr,?_⟩
  intro L hL
  let sumL := ∑ i,L i
  have sl : 0≤sumL := Finset.sum_nonneg fun i _ => hL i
  have ls (i : «ι») : L i≤sumL := Finset.single_le_sum (f:=L) (fun j _ => hL j) (Finset.mem_univ i)
  obtain ⟨last,hlast,cut⟩ := pay sumL sl
  refine ⟨last,hlast,?_⟩
  intro e rp he ht i
  apply lt_of_le_of_lt _ (cut e rp he ht)
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (ps i) (add_nonneg e.property.le (div_nonneg e.property.le rp.property.le))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (ls i) e.property.le)
      (av i) (hA i) (mul_nonneg e.property.le sl)

/-- The fixed material chart list buys the ratio once, before the
finite set of polar refinements or their frame prices is known. -/
theorem finite_original_packet_widths_on_menu {«ι» B : Type*} [Fintype «ι»]
    (M η : ℝ) (P A : «ι»→ℝ) (hM : 0≤M) (hη : 0<η) (hP : ∀ i,0≤P i) (hA : ∀ i,0≤A i) :
    ∃ ratio>0,∀ (rooms : Finset B) (chart : B→«ι») (L : B→ℝ),
      (∀ a∈rooms,0≤L a) → ∃ last>0,∀ (e rp : Installation.FiniteInstallationFamily.Scale),
      (e:ℝ)/(rp:ℝ)<ratio → (e:ℝ)<last → ∀ a∈rooms,
        M*(P (chart a)*((e:ℝ)+(e:ℝ)/(rp:ℝ))+(e:ℝ)*L a*A (chart a))<η := by
  classical
  let SP := ∑ i,P i
  let SA := ∑ i,A i
  have hp : 0≤SP := Finset.sum_nonneg fun i _ => hP i
  have ha : 0≤SA := Finset.sum_nonneg fun i _ => hA i
  have pp (i : «ι») : P i≤SP := Finset.single_le_sum (f:=P) (fun j _ => hP j) (Finset.mem_univ i)
  have aa (i : «ι») : A i≤SA := Finset.single_le_sum (f:=A) (fun j _ => hA j) (Finset.mem_univ i)
  obtain ⟨r,hr,pay⟩ := original_packet_widths M SP SA η hM hp ha hη
  refine ⟨r,hr,?_⟩
  intro rooms chart L hL
  let SL := ∑ a∈rooms,L a
  have hl : 0≤SL := Finset.sum_nonneg fun a ha => hL a ha
  obtain ⟨last,hlast,paid⟩ := pay SL hl
  refine ⟨last,hlast,?_⟩
  intro e rp ratio terminal a member
  apply lt_of_le_of_lt _ (paid e rp ratio terminal)
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pp (chart a)) (add_nonneg e.property.le (div_nonneg e.property.le rp.property.le))
  · have less : L a≤SL := Finset.single_le_sum (f:=L) (fun a ha => hL a ha) member
    exact mul_le_mul (mul_le_mul_of_nonneg_left less e.property.le) (aa (chart a)) (hA _) (mul_nonneg e.property.le hl)

/-- Insert a bound on the actual central covector after measuring it on both
the paid and original ambient outputs. -/
theorem ElectedFullJetReadAt.priced (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (b : Basis (Fin n) ℝ Model) (c : M) (center : Model) (s : Installation.FiniteInstallationFamily.Scale) (y : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target)
    (P A L M : ℝ) (hP : 0≤P) (hA : 0≤A) (hL : 0≤L)
    (readAll : ElectedFullJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy P A L)
    (e : Fin q → ℝ)
    (early : let x := (extChartAt IM c).symm (center+(s:ℝ) • y)
      ‖(chartOutputCovector e).comp (completeObservationMap names (Nrm x) (basis x))‖≤M) :
    ElectedPricedJetReadAt («D»:=«D») (raw:=raw) (z:=z) (seed:=seed) (m:=m)
      (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=σ) (strength:=strength) (weight:=weight) (u:=u) (height:=height) (h₀:=h₀)
      (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (fields:=fields)
      (radii:=radii) (slopes:=slopes) (rp:=rp) (up:=up) (gap:=gap)
      (names:=names) (S:=S) (basis:=basis)
      (Radii:=Radii) (baseField:=baseField) (spray:=spray) (parameter:=parameter)
      (ord:=ord) (pulseRatio:=pulseRatio) (terminalRatio:=terminalRatio) j b c center s y hy e
      (M*(P*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L*A)) := by
  unfold ElectedPricedJetReadAt
  intro inv point x T H split packet F model observed carrier u₀ a φ angular Q v read here tangent stress torus fast
  have all := readAll Q v e
  change read (carrier (angular v Q))=fast ∧
    ‖read (fderiv ℝ model y v Q)-fast‖≤
      ‖read.comp carrier‖*(P*((s:ℝ)+(s:ℝ)/(rp:ℝ))+(s:ℝ)*L*A)*‖v‖*‖Q‖ at all
  refine ⟨all.1,all.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right early
  exact add_nonneg (mul_nonneg hP (add_nonneg s.property.le (div_nonneg s.property.le rp.property.le)))
    (mul_nonneg (mul_nonneg s.property.le hL) hA)


end Complete
#print axioms elected_model_observation_germ_with_frame
#print axioms elected_model_observation_germ
#print axioms elected_model_kernel_jet_price_of_frame
#print axioms elected_model_kernel_jet_price
#print axioms elected_full_jet_at_purchased_frame
#print axioms elected_full_jet_on_frame
#print axioms ElectedFullJetReadAt.complete_operator
#print axioms original_packet_widths
#print axioms finite_original_packet_widths
#print axioms finite_original_packet_widths_on_menu
#print axioms ElectedFullJetReadAt.priced
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
