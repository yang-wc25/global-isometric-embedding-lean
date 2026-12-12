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
