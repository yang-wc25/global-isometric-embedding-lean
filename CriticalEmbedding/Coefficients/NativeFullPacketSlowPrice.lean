import CriticalEmbedding.Coefficients.NativeFreePulsePacket

/-! A compact chart price for the full physical packet. The free
incoming angle is periodic. The price is fixed before the history,
the incoming scale and the terminal scale. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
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

section Derivative

variable {X A Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem pulse_derivative_period (F : X×A×ℝ → Y)
    (period : ∀ u a, Periodic (fun t => F (u,a,t)) (2*Real.pi)) (u : X) (a : A) :
    Periodic (fun t => fderiv ℝ F (u,a,t)) (2*Real.pi) := by
  let shift : X×A×ℝ := (0,0,2*Real.pi)
  have eq : (fun y => F (y+shift))=F := by
    funext y
    rcases y with ⟨u,a,t⟩
    change F (u+0,a+0,t+2*Real.pi)=F (u,a,t)
    rw [add_zero,add_zero]
    exact period u a t
  intro t
  have move := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := (u,a,t)) shift
  rw [eq] at move
  change fderiv ℝ F (u,a,t)=fderiv ℝ F (u+0,a+0,t+2*Real.pi) at move
  simpa only [add_zero] using move.symm

private theorem fixed_angle_derivative (F : X×A×ℝ → Y) (u : X) (a : A) (t : ℝ)
    (hd : DifferentiableAt ℝ F (u,a,t)) (v : A) :
    fderiv ℝ (fun b => F (u,b,t)) a v=fderiv ℝ F (u,a,t) (0,v,0) := by
  have ins := (hasFDerivAt_const (𝕜 := ℝ) u a).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) t a))
  exact DFunLike.congr_fun (hd.hasFDerivAt.comp a ins).fderiv v

/-- A single material estimate for a periodic fast packet, with its
second radius appearing explicitly in the price of the slow part. -/
private theorem ratio_bound (F : X×A×ℝ → Y) (φ : X → A) (ψ : X → ℝ)
    (U K : Set X) (openU : IsOpen U) (compact : IsCompact K) (sub : K⊆U)
    (smooth : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (sφ : ContDiffOn ℝ ∞ φ U)
    (sψ : ContDiffOn ℝ ∞ ψ U) (per : ∀ u a,Periodic (fun t => F (u,a,t)) (2*Real.pi)) :
    ∃ B : ℝ,0<B ∧ ∀ rp : Installation.FiniteInstallationFamily.Scale,∀ s : ℝ,0<s → ∀ u∈K,∀ a : A,‖a‖≤Real.pi → ∀ v : X,
      let p := fun y => (rp:ℝ)⁻¹*ψ y
      ‖s • fderiv ℝ (scaledMaterialTrace F φ p s u a) u v -
        fderiv ℝ (fun b => F (u,b,p u)) a (fderiv ℝ φ u v)‖ ≤ B*(s+s/(rp:ℝ))*‖v‖ := by
  let box : Set (X×A×ℝ) := K ×ˢ (Metric.closedBall 0 Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have hc : IsCompact box := compact.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have ho : IsOpen (U ×ˢ (univ : Set (A×ℝ))) := openU.prod isOpen_univ
  have inside : box⊆U ×ˢ univ := fun z hz => ⟨sub hz.1,mem_univ _⟩
  have dF : ContDiffOn ℝ ∞ (fderiv ℝ F) (U ×ˢ univ) := smooth.fderiv_of_isOpen ho (by simp)
  have dψ : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := sψ.fderiv_of_isOpen openU (by simp)
  obtain ⟨L,hL⟩ := hc.bddAbove_image (dF.continuousOn.norm.mono inside)
  obtain ⟨P,hP⟩ := compact.bddAbove_image (dψ.continuousOn.norm.mono sub)
  let P' := max 1 P
  let L' := max 1 L
  have lpos : 0<L' := zero_lt_one.trans_le (le_max_left _ _)
  have ppos : 0<P' := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨L'*P',mul_pos lpos ppos,?_⟩
  intro rp s spos u hu a ha v p
  let d := (rp:ℝ)⁻¹
  let t := p u
  let t₀ := Real.Angle.toReal (t:Real.Angle)
  have same : (t:Real.Angle)=(t₀:Real.Angle) := (Real.Angle.coe_toReal _).symm
  obtain ⟨j,hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp same
  have repr : t=t₀+(j:ℝ)*(2*Real.pi) := by rw [mul_comm (j:ℝ) (2*Real.pi)]; linarith only [hj]
  have centered : (u,a,t₀)∈box := by
    refine ⟨hu,?_,(Real.Angle.neg_pi_lt_toReal (t:Real.Angle)).le,Real.Angle.toReal_le_pi (t:Real.Angle)⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using ha
  have hDf : ‖fderiv ℝ F (u,a,t)‖≤L' := by
    have shifted : fderiv ℝ F (u,a,t) = fderiv ℝ F (u,a,t₀) :=
      (congrArg (fun v : ℝ => fderiv ℝ F (u,a,v)) repr).trans ((pulse_derivative_period F per u a).int_mul j t₀)
    rw [shifted]
    exact (hL ⟨_,centered,rfl⟩).trans (le_max_right _ _)
  have dn : 0≤d := inv_nonneg.mpr rp.property.le
  have pd := ((sψ.contDiffAt (openU.mem_nhds (sub hu))).differentiableAt (by simp)).hasFDerivAt.const_smul d
  have pBound : ‖fderiv ℝ p u‖≤d*P' := by
    change ‖fderiv ℝ (fun y => d • ψ y) u‖≤_
    rw [pd.fderiv,norm_smul,Real.norm_eq_abs,abs_of_nonneg dn]
    exact mul_le_mul_of_nonneg_left ((hP ⟨u,hu,rfl⟩).trans (le_max_right _ _)) dn
  have cap : max 1 ‖fderiv ℝ p u‖ ≤ (1+d)*P' := by
    rw [add_mul,one_mul,max_le_iff]
    exact ⟨(le_max_left _ _).trans (le_add_of_nonneg_right (mul_nonneg dn ppos.le)),
      pBound.trans (le_add_of_nonneg_left ppos.le)⟩
  have Fd := (smooth.contDiffAt (ho.mem_nhds (show (u,a,t)∈U ×ˢ univ from ⟨sub hu,mem_univ _⟩))).differentiableAt (by simp)
  have φd := (sφ.contDiffAt (openU.mem_nhds (sub hu))).differentiableAt (by simp)
  rw [fixed_angle_derivative F u a (p u) Fd]
  refine (scaledMaterialTrace_bound F φ p u a s spos Fd φd pd.differentiableAt v).trans ?_
  calc
    _ ≤ s*(L'*((1+d)*P'))*‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      exact mul_le_mul_of_nonneg_left (mul_le_mul hDf cap
        (zero_le_one.trans (le_max_left _ _)) lpos.le) spos.le
    _ = _ := by dsimp only [d]; rw [div_eq_mul_inv]; ring

end Derivative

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

/-- The original held and reference-normal operators in this material
chart, for the previously chosen pulse and the free terminal angle. -/
def originalHistoryPacket {N : ℕ} (data : Recipe M «D».beforePulse 4) (cols : InitialColumns M N «D».beforePulse 4)
    (F : M → CriticalEmbedding.E N) (st : State M N) (valid : cols.Valid (n := n) data F)
    (carry : Carries (n := n) F st) (rp : Installation.FiniteInstallationFamily.Scale) (u : Model) (a : Vel) : Val :=
  let p := incomingPulseMark data cols F st valid carry rp
  let time (x : M) := physicalPulseCoordinate width (p x)
  (H (u,a,(p ((extChartAt IM c).symm u)).val),Res time b c (u,a,0))

local notation "actual" => originalHistoryPacket b «D» raw z m ρ sf θ d ds ε δ C code radius B spray q c

include hw in
/-- A uniform slow error for both original operators and every later
carrying history. Material and angular derivatives use the same pulse
and the complete elected rotation. -/
theorem originalHistoryPacket_ratio_price (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (w i))
    (ψ : M → ℝ) (hψ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) (K : Set M) (hK : IsCompact K) (sub : K ⊆ (extChartAt IM c).source) :
    ∃ P : ℝ,0<P ∧ ∀ N (data : Recipe M «D».beforePulse 4),data.weight=w → data.pulsePhase=ψ →
      ∀ (cols : InitialColumns M N «D».beforePulse 4) (F : M → CriticalEmbedding.E N) (st : State M N)
        (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : Installation.FiniteInstallationFamily.Scale)
        (s : ℝ),0<s → ∀ x∈K,∀ v : Model,
      let O := actual data cols F st valid carry rp
      let u := extChartAt IM c x
      let a := centeredMaterialAngle Φ s x
      let φ := Φ ∘ (extChartAt IM c).symm
      ‖s • fderiv ℝ (fun y => O y (a+s⁻¹ • (φ y-φ u))) u v -
        fderiv ℝ (O u) a (fderiv ℝ φ u v)‖ ≤ P*(s+s/(rp:ℝ))*‖v‖ := by
  let φ := Φ ∘ (extChartAt IM c).symm
  let phase := ψ ∘ (extChartAt IM c).symm
  have hφ : ContDiffOn ℝ ∞ φ (extChartAt IM c).target :=
    ((masterSlowMap_smooth axis raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have hphase : ContDiffOn ℝ ∞ phase (extChartAt IM c).target :=
    (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have setCompact := hK.image_of_continuousOn ((continuousOn_extChartAt (I := IM) c).mono sub)
  have inside : (extChartAt IM c) '' K ⊆ (extChartAt IM c).target := by rintro _ ⟨x,hx,rfl⟩; exact (extChartAt IM c).map_source (sub hx)
  have sm := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
    smooth hf hd hflag hsite hs
  have per := freeMaterialPacket_periodic b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
  obtain ⟨P,positive,bound⟩ := ratio_bound packet φ phase (extChartAt IM c).target ((extChartAt IM c) '' K)
    (isOpen_extChartAt_target (I := IM) c) setCompact inside sm hφ hphase per
  refine ⟨P,positive,?_⟩
  intro N data weightEq phaseEq cols F st valid carry rp s spos x hx v O u a ψ₁
  let p := fun y => (rp:ℝ)⁻¹ * phase y
  have eq (y : Model) (angle : Vel) : packet (y,angle,p y)=O y angle := by
    have old := freeMaterialPacket_on_history b «D» raw z m ρ sf θ d ds ε δ C code w hw radius B spray q c
      data cols F st valid carry rp weightEq y angle
    change packet (y,angle,(rp:ℝ)⁻¹*data.pulsePhase ((extChartAt IM c).symm y))=O y angle at old
    simpa only [p,phase,Function.comp_apply,phaseEq] using old
  have moving : scaledMaterialTrace packet φ p s u a =
      fun y => O y (a+s⁻¹ • (φ y-φ u)) := funext fun y => eq y _
  have frozen : (fun θ => packet (u,θ,p u))=O u := funext (eq u)
  have paid := bound rp s spos u ⟨x,hx,rfl⟩ a (centeredMaterialAngle_bound Φ s x) v
  change ‖s • fderiv ℝ (scaledMaterialTrace packet φ p s u a) u v -
    fderiv ℝ (fun θ => packet (u,θ,p u)) a (fderiv ℝ φ u v)‖ ≤ _ at paid
  rw [moving,frozen] at paid
  exact paid

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
