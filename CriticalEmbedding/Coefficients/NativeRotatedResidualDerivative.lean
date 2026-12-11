import CriticalEmbedding.Coefficients.NativeMaterialSlowDerivative
import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity

/-! The weak residual of the globally elected four-column rotation in
material coordinates, with the actual incoming pulse substituted. -/

noncomputable section
set_option quotPrecheck false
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
open SliceCoordinates Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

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

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C ord radius B)

local notation "Host" => HeldChartMark Model (n/20)
local notation "Y" => StressCoordinateModel n
local notation "axis" => fundedTorusAxis n
local notation "Φ" => masterSlowMap axis raw
local notation "Col" => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray

/-- Move the same raw column family through its normalized pulse time.
The normal vectors are included in the fixed reference ambient space
before taking any material derivative. -/
def rotatedColumnAlong (q : Raw) (time : M → Pulse) (l : OldLine n) (x : M) : FourEnergy →L[ℝ] Amb :=
  (Nrm x).subtypeL.comp (Col q time l x)

theorem rotatedColumnAlong_smooth (q : Raw) (time : M → Pulse)
    (ht : ContMDiff IM (𝓡∂ 1) ∞ time) (l : OldLine n) :
    ContMDiff IM 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞
      (rotatedColumnAlong «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q time l) := by
  have arg : ContMDiff IM (𝓘(ℝ,Raw).prod (ModelWithCorners.prod IM (𝓡∂ 1))) ∞ (fun x : M => (q,(x,time x))) :=
    contMDiff_const.prodMk (contMDiff_id.prodMk ht)
  exact contMDiff_pi_module_iff.mp (spray.choose_spec.1.comp arg) ((ℓ).symm l)

theorem normalizedIncoming_smooth {N k : ℕ} (data : Recipe M «D».beforePulse k)
    (cols : InitialColumns M N «D».beforePulse k) (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : Installation.FiniteInstallationFamily.Scale)
    (hw : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i)) (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) :
    ContMDiff IM (𝓡∂ 1) ∞ (fun x => physicalPulseCoordinate (materialPulseInterval k).2.1
      (incomingPulseMark data cols F st valid carry rp x)) := by
  exact normalized_incoming_smooth data cols F st valid carry rp hw hp

variable (q : Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n) (time : M → Icc (0:ℝ) 1)
  (b₀ : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (c : M)
local notation "Acol" => rotatedColumnAlong «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q time
local notation "e₀" => extChartAt IM c

/-- The completely rotated residual in a chart. Its complete angle lift
is free and its material dependence includes that of the pulse history. -/
def rotatedChartResidual (y : Host) : Y →L[ℝ] Amb :=
  ∑ l : OldLine n,(chartOptionalRow «D» raw z sf ds b₀ c l y).smulRight
    (Acol l ((extChartAt IM c).symm y.1) (integerEnergyValue z.oldRows (fun i => (y.2.1 i : Real.Angle)) l))

local notation "Res" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q time b₀ c

theorem rotatedChartResidual_smooth (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (ht : ContMDiff IM (𝓡∂ 1) ∞ time) :
    ContDiffOn ℝ ∞ Res ((extChartAt IM c).target ×ˢ univ) := by
  unfold rotatedChartResidual
  apply ContDiffOn.sum (s := Finset.univ)
  intro i _
  have col := ((rotatedColumnAlong_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
    q time ht i).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have mask := ((installedOptionalMask_smooth «D» sf ds hflag hsite i).comp_contMDiffOn
    (contMDiffOn_extChartAt_symm c)).contDiffOn
  have row := heldChartSquare_smooth (I:=IM) b₀ c _ (installedOptionalScalar_smooth «D» raw z hf i)
  have ph := (integerEnergyValue_lift_smooth z.oldRows i).comp (contDiff_fst.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Host → _)))
  have incl : MapsTo (Prod.fst : Host → Model) ((extChartAt IM c).target ×ˢ univ) (extChartAt IM c).target := fun _ h => h.1
  have rsm := (mask.comp contDiff_fst.contDiffOn incl).smul (row.comp contDiff_fst.contDiffOn incl)
  exact ((ContinuousLinearMap.smulRightL ℝ Y Amb).contDiff.comp_contDiffOn rsm).clm_apply
    ((col.comp contDiff_fst.contDiffOn incl).clm_apply ph.contDiffOn)

theorem rotatedChartResidual_original (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (x : M) (hx : x∈(extChartAt IM c).source) (a : Fin (n/20) → ℝ) (u : ℝ) (Q : Y) :
    Res (e₀ x,a,u) Q = (Nrm x).subtypeL (originalFourierResidual «D» raw z sf ds x
      (fun l => (Col q time l x).toLinearMap) (fun i => (a i : Real.Angle))
      (originalStressFrame (I := IM) b₀ c x hx Q)) := by
  let y : Host := (e₀ x,a,u)
  have row (l : OldLine n) : chartOptionalRow «D» raw z sf ds b₀ c l y Q =
      originalMaskedOptional «D» raw z sf ds x l (originalStressFrame (I := IM) b₀ c x hx Q) := by
    simp only [chartOptionalRow,originalMaskedOptional,ContinuousLinearMap.smul_apply,y,(extChartAt IM c).left_inv hx]
    rw [heldChartSquare_original (I:=IM) b₀ c _ (installedOptionalScalar_smooth «D» raw z hf l)]
  change (∑ l : OldLine n,(chartOptionalRow «D» raw z sf ds b₀ c l y).smulRight
    (Acol l ((extChartAt IM c).symm (e₀ x)) (integerEnergyValue z.oldRows (fun i => (a i:Real.Angle)) l))) Q = _
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,(extChartAt IM c).left_inv hx,
    originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,map_smul,row] <;> rfl

private theorem rotated_norm_continuous {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : P → W} {s : Set P}
    (h : ContDiffOn ℝ ∞ (fderiv ℝ f) s) :
    ContinuousOn (fun x => ‖fderiv ℝ f x‖) s :=
  h.continuousOn.norm

/-- On one closed material buffer, the actual raw rotation, the own
width of the incoming pulse, and all the old masks are fixed before
the width of the terminal corrugation. The slow error is linear in that
last width and uniform in the complete chart stress operator norm. -/
theorem rotatedResidual_slow_bound (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (ht : ContMDiff IM (𝓡∂ 1) ∞ time)
    (K : Set M) (hK : IsCompact K) (subK : K⊆(extChartAt IM c).source) :
    let φ := Φ ∘ (extChartAt IM c).symm
    ∃ L : ℝ,0<L ∧ ∀ x∈K,∀ s:ℝ,0<s → ∀ v : Model,
      let u := e₀ x
      let a := centeredMaterialAngle Φ s x
      ‖s • fderiv ℝ (scaledMaterialTrace Res φ (fun _ => 0) s u a) u v -
        fderiv ℝ Res (u,a,0) (0,fderiv ℝ φ u v,0)‖ ≤ s*L*‖v‖ := by
  intro φ
  let Ω : Set Host := (extChartAt IM c).target ×ˢ univ
  let S := nativeMarkBox (I := IM) (n := n) c K Real.pi 0 0
  have hΩ : IsOpen Ω := (isOpen_extChartAt_target (I := IM) c).prod isOpen_univ
  have incl : S⊆Ω := fun y hy => ⟨(nativeMarkBox_inside (I := IM) (n:=n) c K subK Real.pi 0 0 y hy).1,mem_univ _⟩
  have smooth := rotatedChartResidual_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray q time b₀ c
    hf hflag hsite ht
  have der : ContDiffOn ℝ ∞ (fderiv ℝ Res) Ω := smooth.fderiv_of_isOpen hΩ (by simp)
  obtain ⟨L,hL⟩ := (nativeMarkBox_compact (I := IM) (n:=n) c K hK subK Real.pi 0 0).bddAbove_image ((rotated_norm_continuous (f := Res) der).mono incl)
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx s pos' v u a
  have mem : (u,a,(0:ℝ))∈S := by
    refine ⟨⟨x,hx,rfl⟩,?_,le_rfl,le_rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact centeredMaterialAngle_bound Φ s x
  have sm := (smooth.contDiffAt (hΩ.mem_nhds (incl mem))).differentiableAt (by simp)
  have phase : ContDiffOn ℝ ∞ φ (extChartAt IM c).target :=
    ((masterSlowMap_smooth axis raw hf).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  have diff := (phase.contDiffAt ((isOpen_extChartAt_target (I := IM) c).mem_nhds ((extChartAt IM c).map_source (subK hx)))).differentiableAt (by simp)
  have est := scaledMaterialTrace_bound Res φ (fun _ => 0) u a s pos' sm diff (differentiableAt_const 0) v
  have zeroPulse : HasFDerivAt (fun _ : Model => (0 : ℝ)) (0 : Model →L[ℝ] ℝ) u :=
    hasFDerivAt_const (𝕜 := ℝ) _ _
  rw [zeroPulse.fderiv, norm_zero, max_eq_left zero_le_one, mul_one] at est
  exact est.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((hL ⟨_,mem,rfl⟩).trans (le_max_right _ _)) pos'.le) (norm_nonneg v))

/-- At the material angular speed, this Fréchet derivative in the
fixed reference ambient space is the true masked cubic vector. It may
be paired with any covector of the original normal space at this point. -/
theorem rotatedResidual_angular_read (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (ht : ContMDiff IM (𝓡∂ 1) ∞ time)
    (x : M) (hx : x∈(extChartAt IM c).source) (a : Fin (n/20) → ℝ) (v : TangentSpace IM x) (Q : Y) :
    let speed := mvfderiv IM Φ x v
    let angle := fun i => (a i : Real.Angle)
    let T := originalStressFrame (I := IM) b₀ c x hx Q
    let A := fun l => Col q time l x
    (fderiv ℝ Res (e₀ x,a,0) (0,speed,0)) Q =
      (Nrm x).subtypeL (∑ l,(installedOptionalMask «D» sf ds l x *
        originalSquare (I := IM) x (terminalCovector «D» raw z x l) T * terminalCovector «D» raw z x l v) •
          fastFourierColumn z A angle l) := by
  intro speed angle T A
  let path (t : ℝ) : Host := (e₀ x,a+t • speed,0)
  have d0 : HasDerivAt (fun t : ℝ => a+t • speed) speed 0 := by
    have lineDeriv := ((hasDerivAt_id (0:ℝ)).smul_const speed).const_add a
    rw [one_smul] at lineDeriv
    exact lineDeriv
  have dp : HasDerivAt path (0,speed,0) 0 :=
    (hasDerivAt_const (0:ℝ) (e₀ x)).prodMk (d0.prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have hp : path 0=(e₀ x,a,0) := by simp [path]
  have smooth := rotatedChartResidual_smooth «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
    q time b₀ c hf hflag hsite ht
  have der : HasFDerivAt Res (fderiv ℝ Res (e₀ x,a,0)) (path 0) := by
    rw [hp]
    exact ((smooth.contDiffAt (((isOpen_extChartAt_target (I := IM) c).prod isOpen_univ).mem_nhds
      ⟨(extChartAt IM c).map_source hx,mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  let read := ContinuousLinearMap.apply ℝ Amb Q
  have lhs := read.hasFDerivAt.comp_hasDerivAt 0 (der.comp_hasDerivAt 0 dp)
  have rhs := (Nrm x).subtypeL.hasFDerivAt.comp_hasDerivAt 0
    (fastFourierResidual_hasDerivAt «D» raw z sf ds hf x v angle T A)
  apply lhs.unique
  apply rhs.congr_of_eventuallyEq
  filter_upwards with t
  have tor : (fun i => (((a+t • speed) i:ℝ):Real.Angle))=torusLine angle speed t :=
    funext fun i => Real.Angle.coe_add _ _
  have value := rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
    q time b₀ c hf x hx (a+t • speed) 0 Q
  rw [tor] at value
  exact value

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
