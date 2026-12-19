import CriticalEmbedding.Coefficients.NativeFrozenMaterialRows
import CriticalEmbedding.Coefficients.NativePreterminalGramElection
import CriticalEmbedding.Coefficients.NativePositionOrderTransfer
import CriticalEmbedding.Installation.FiniteStageMetricBudget
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import GlobalEmbedding.Offline.LocalKernelGain
import GlobalEmbedding.Offline.LocalSmoothingEstimates
import GlobalEmbedding.Offline.FixedSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Pure terminal radius cancellation, divided terminal packet prices, prefix
profile prices, and original terminal curvature extracted along a clean
dependency boundary from `NativeOriginalMaterialSpectralRoom`.
All inventory/spray/atlas parameters are stripped out of this module. -/

noncomputable section
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup ContinuousLinearMap.toNormedSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise Manifold

open Stress NativeStress KernelTransport FrozenNormal Installation Continuation
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence NewBatch09 Correction.Phase1 Correction.IntegerCarriers Reference
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.NativeCircleJets
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open Installation.FiniteInstallationFamily Installation.FiniteStageMetricBudget CriticalEmbedding.ThirdBatch06

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

section TerminalRadiusCancellation

open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
  CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing

/-- A paid displacement with slope `L * r` at radius `r` is read at the final
radius `s` with slope `L * s`. The second derivative has factor one.
Every further derivative contributes one factor `s / r`. The array is
the full ambient derivative of the maps on their common physical chart. -/
theorem normalized_native_increment_at_terminal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (before after:X→Y) (c y:X)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ)
    (Z:ContinuousMultilinearMap ℝ (fun _:Fin (k+2)=>X) Y)
    (old:ContDiffAt ℝ (k+2:ℕ) before (c+(s:ℝ) • y))
    (next:ContDiffAt ℝ (k+2:ℕ) after (c+(s:ℝ) • y))
    (increment : let x:=c+(s:ℝ) • y
      iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
        iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=(L*(r:ℝ)) • Z) :
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition after c s) y-
        iteratedFDeriv ℝ (k+2) (nativePosition before c s) y)=((s:ℝ)/(r:ℝ))^k • Z := by
  let x:=c+(s:ℝ) • y
  let gap:=iteratedFDeriv ℝ (k+2) after x-iteratedFDeriv ℝ (k+2) before x
  have atRadius (f:X→Y) (reg:ContDiffAt ℝ (k+2:ℕ) f x) :
      iteratedFDeriv ℝ (k+2) (nativePosition f x r) 0=
        (r:ℝ)^(k+1) • iteratedFDeriv ℝ (k+2) f x := by
    have reg₀:ContDiffAt ℝ (k+2:ℕ) f (x+(r:ℝ) • (0:X)):=by simpa only [smul_zero,add_zero] using reg
    simpa only [smul_zero,add_zero] using iteratedFDeriv_nativePosition_succ f x r (k+1) 0 reg₀
  have fromStage : (r:ℝ)^(k+1) • gap=(L*(r:ℝ)) • Z := by
    change iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
      iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=_ at increment
    simpa only [atRadius after next,atRadius before old,←smul_sub,gap] using increment
  rw [iteratedFDeriv_nativePosition_succ after c s (k+1) y next,
    iteratedFDeriv_nativePosition_succ before c s (k+1) y old,←smul_sub,smul_smul]
  change (μ⁻¹*(s:ℝ)^(k+1)) • gap=_
  have factor: μ⁻¹*(s:ℝ)^(k+1)=(((s:ℝ)/(r:ℝ))^k*(L*(r:ℝ))⁻¹)*(r:ℝ)^(k+1):=by
    rw [slope,div_pow,pow_succ,pow_succ]
    field_simp [pos.ne',s.property.ne',r.property.ne']
    <;> ring
  rw [factor,mul_smul,fromStage,smul_smul]
  simp only [mul_assoc,inv_mul_cancel₀ (mul_pos pos r.property).ne',mul_one]

private theorem added_profile_positive_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F G Z:X→Y) (v:Y) (a:ℝ) (k:ℕ) {atX:X}
    (f:ContDiffAt ℝ (k+2:ℕ) F atX) (z:ContDiffAt ℝ (k+2:ℕ) Z atX)
    (eqn:G =ᶠ[𝓝 atX] fun t=>F t+a • Z t-v) :
    iteratedFDeriv ℝ (k+2) G atX-iteratedFDeriv ℝ (k+2) F atX=
      a • iteratedFDeriv ℝ (k+2) Z atX := by
  have sm : ContDiffAt ℝ (k+2:ℕ) (F+a • Z) atX := f.add (z.const_smul a)
  have «near» : G=ᶠ[𝓝 atX] (F+a • Z)-fun _=>v :=eqn
  rw [(«near».iteratedFDeriv ℝ (k+2)).eq_of_nhds,iteratedFDeriv_sub_apply sm contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero (k+1)),Pi.zero_apply,sub_zero]
  change iteratedFDeriv ℝ (k+2) (F + fun y => a • Z y) atX - iteratedFDeriv ℝ (k+2) F atX = _
  rw [iteratedFDeriv_add_apply f (z.const_smul a),iteratedFDeriv_const_smul_apply' z]
  abel

/-- The entire ordinary update, including tangential components in the
original target, has this normalization at any later terminal radius. -/
theorem original_ordinary_increment_normalized {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N) (i:Fin m)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁)) (c y:CriticalEmbedding.E n₁)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let Z:=chartCircle data cols h i e x r
    ContDiffAt ℝ (k+2:ℕ) prior x → ContDiffAt ℝ (k+2:ℕ) next x →
    ContDiffAt ℝ (k+2:ℕ) Z 0 →
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=
        ((s:ℝ)/(r:ℝ))^k • iteratedFDeriv ℝ (k+2) Z 0 := by
  intro x prior next Z hold hnext hz
  apply normalized_native_increment_at_terminal prior next c y s r L μ pos slope k _ hold hnext
  have aff : ContDiffAt ℝ (k+2:ℕ) (fun t:CriticalEmbedding.E n₁=>x+(r:ℝ) • t) 0 :=
    contDiffAt_const.add (contDiffAt_id.const_smul (r:ℝ))
  have scaled:ContDiffAt ℝ (k+2:ℕ) (nativePosition prior x r) 0 := by
    change ContDiffAt ℝ (k+2:ℕ) (fun t => (r:ℝ)⁻¹ • (prior (x+(r:ℝ) • t)-prior x)) 0
    have oldAt:ContDiffAt ℝ (k+2:ℕ) prior (x+(r:ℝ) • (0:CriticalEmbedding.E n₁)) := by
      simpa only [smul_zero,add_zero] using hold
    exact ((oldAt.comp 0 aff).sub contDiffAt_const).const_smul (r:ℝ)⁻¹
  apply added_profile_positive_jet (nativePosition prior x r) (nativePosition next x r) Z
    ((L*(r:ℝ)) • Z 0) (L*(r:ℝ)) k scaled hz
  exact Filter.Eventually.of_forall (fun t=>ordinaryStep_native data cols h i r (L*(r:ℝ)) e x t)


/-- Both terms of the original spare pulse are retained. The companion
carries a further copy of the slope at its own width. -/
theorem original_pulse_increment_normalized {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:e∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ h.F)
    (imm:∀ p,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) h.F p))
    (smPhase:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (c y:CriticalEmbedding.E n₁) (s r:{u:ℝ // 0<u}) (L μ:ℝ)
    (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let point:=fun t:CriticalEmbedding.E n₁ => x+(r:ℝ) • t
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(pulseStep (n:=n₁) data cols h r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let old:=nativePosition prior x r
    let wave:=fun z:CriticalEmbedding.E n₁×ℝ=>pulseK data cols h (e.symm (point z.1),z.2)
    let amp:=fun t=>data.pulseAmplitude (e.symm (point t))
    let phase:=nativePhase (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r
    let normal:=PulseStage.normalPosition (2*Real.pi) wave amp phase
    let tangent:=PulseMetric.tangentPosition old (2*Real.pi) wave amp phase
    x∈e.target → ContDiffAt ℝ (k+2:ℕ) next x →
    ContDiffAt ℝ (k+2:ℕ) normal 0 → ContDiffAt ℝ (k+2:ℕ) tangent 0 →
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=((s:ℝ)/(r:ℝ))^k •
      (iteratedFDeriv ℝ (k+2) normal 0+(L*(r:ℝ)) • iteratedFDeriv ℝ (k+2) tangent 0) := by
  intro x point prior next old wave amp phase normal tangent hx hnext hn ht
  let a:=L*(r:ℝ)
  let profile:=normal+a • tangent
  have sumEq:iteratedFDeriv ℝ (k+2) profile 0=
      iteratedFDeriv ℝ (k+2) normal 0+a • iteratedFDeriv ℝ (k+2) tangent 0 := by
    change iteratedFDeriv ℝ (k+2) (normal + fun y => a • tangent y) 0 = _
    rw [iteratedFDeriv_add_apply hn (ht.const_smul a),iteratedFDeriv_const_smul_apply' ht]
  rw [←sumEq]
  have reg:ContDiffAt ℝ (k+2:ℕ) prior x :=
    (((hF (e.symm x)).comp x (contMDiffAt_symm_of_mem_maximalAtlas he hx)).contDiffAt).of_le (by simp)
  apply normalized_native_increment_at_terminal prior next c y s r L μ pos slope k _ reg hnext
  have p0:point 0=x := by simp [point]
  have pSmooth:ContDiffAt ℝ (k+2:ℕ) point 0 :=
    contDiffAt_const.add (contDiffAt_id.const_smul (r:ℝ))
  have hold:ContDiffAt ℝ (k+2:ℕ) old 0 := by
    change ContDiffAt ℝ _ (fun z => (r:ℝ)⁻¹ • (prior (point z)-prior x)) 0
    exact (((p0.symm ▸ reg).comp 0 pSmooth).sub contDiffAt_const).const_smul (r:ℝ)⁻¹
  let loc:=PulsePhysicalStage.localMap prior (2*Real.pi) (fun z=>pulseK data cols h (e.symm z.1,z.2))
    (data.pulseAmplitude ∘ (e.symm:CriticalEmbedding.E n₁→X)) (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r a
  apply added_profile_positive_jet old (nativePosition next x r) profile (loc 0) a k hold
    (hn.add (ht.const_smul a))
  have dom:∀ᶠ t in 𝓝 (0:CriticalEmbedding.E n₁),point t∈e.target :=
    pSmooth.continuousAt.tendsto (e.open_target.mem_nhds (p0.symm ▸ hx))
  filter_upwards [dom] with t hit
  change nativePosition next x r t=old t+a • (normal t+a • tangent t)-loc 0
  calc
    _=loc t-loc 0 := pulseStep_native data cols h r a e he hF imm smPhase x t hx hit
    _=_ := by
      change (old t+a • normal t+a^2 • tangent t)-loc 0=_
      rw [smul_add,smul_smul,pow_two]
      abel


/-- A smooth initial graph, after it has been chosen, imposes one upper
bound on the base width for all its charts and all orders through the
specified grade. It can be intersected with the bounds for the same
purchase. The normalized Hessian and all these derivatives cost one. -/
theorem initial_graph_normalized_jets {n₁ N:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X] [Fintype I]
    (F:X→CriticalEmbedding.E N) (reg:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ F)
    (e:I→OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:∀ i,e i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (K:I→Set (CriticalEmbedding.E n₁)) (compact:∀ i,IsCompact (K i)) (inside:∀ i,K i⊆(e i).target)
    (A:ℝ) (amp:0<A) (J:ℕ) :
    ∃ baseCap>0,∀ (base s:{u:ℝ // 0<u}) (μ:ℝ), (base:ℝ)≤baseCap → (s:ℝ)≤1 →
      0<μ → (s:ℝ)*A=(base:ℝ)*μ → ∀ i k,k≤J → ∀ c y,c+(s:ℝ) • y∈K i →
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((e i).symm : CriticalEmbedding.E n₁→X)) c s) y‖≤1 := by
  classical
  choose C nn price using fun i=>exists_native_chart_jet_bounds F reg (e i) (he i) (K i) (compact i) (inside i)
  let H:=∑ i:I,∑ j∈Finset.range (J+1),C i (j+2)
  have hH:0≤H:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>nn i _))
  have one (i:I) (k:ℕ) (hk:k≤J):C i (k+2)≤H:=by
    have first:=Finset.single_le_sum (f:=fun j=>C i (j+2)) (fun j _=>nn i _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have second:=Finset.single_le_sum (f:=fun i:I=>∑ j∈Finset.range (J+1),C i (j+2))
      (fun i _=>Finset.sum_nonneg (fun j _=>nn i _)) (Finset.mem_univ i)
    exact first.trans second
  refine ⟨A/(1+H),div_pos amp (by linarith),?_⟩
  intro base s μ bound small pos balance i k hk c y hy
  have atOrder:=price i c s (k+1) y hy
  have hbase:(base:ℝ)*H≤A:=by
    have h: (base:ℝ)*(1+H)≤A:=(le_div_iff₀ (by linarith : 0<1+H)).mp bound
    nlinarith [base.property]
  have ratio:μ⁻¹*(s:ℝ)=(base:ℝ)/A:=by
    apply (eq_div_iff amp.ne').mpr
    rw [mul_assoc,balance,mul_comm (base:ℝ),←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  calc
    _≤μ⁻¹*((s:ℝ)^(k+1)*C i (k+2)) :=mul_le_mul_of_nonneg_left atOrder (inv_nonneg.mpr pos.le)
    _=(μ⁻¹*(s:ℝ))*((s:ℝ)^k*C i (k+2)) :=by rw [pow_succ];ring
    _≤((base:ℝ)/A)*H :=by
      rw [ratio]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (nn i _) (pow_le_one₀ s.property.le small)).trans
        (one i k hk)) (div_nonneg base.property.le amp.le)
    _≤1 :=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ amp).mpr
      simpa only [one_mul] using hbase


/-- Differentiating the actual comparison after removing its scalar
multiplier leaves the smoothed displacement in the original native chart.
The equality holds for the entire ambient multilinear maps. -/
theorem normalized_comparison_displacement_jet {n₁ : ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u})
    (m:ℕ) (b μ:ℝ) (hb:0<b) (pos:0<μ) (F W:X→CriticalEmbedding.E (criticalDim n₁))
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F)
    (hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W)
    (demand:SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X))
    (i:I) (y:CriticalEmbedding.E n₁) (seen:y∈A.observationSet c s i) (k:ℕ) :
    let U:=A.smoothMap c s m b W
    let e:=A.chart i
    let E₁:=A.nativeCharts c s i
    let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
    let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
    let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)=
      iteratedFDeriv ℝ (k+2) (U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)) y := by
  intro U e E₁ pair Fbar base now
  have hu:pair.1=U:=(A.smoothMap_eq_physical c s m hb W).symm
  let w:=U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)
  let offset:=μ • U (e.symm (c i))
  have whole:now=fun z=>base z+μ • w z-offset :=by
    funext z
    change (s:ℝ)⁻¹ • ((F (e.symm (c i+(s:ℝ) • z))+((s:ℝ)*μ) • pair.1 (e.symm (c i+(s:ℝ) • z)))-
      (F (e.symm (c i))+((s:ℝ)*μ) • pair.1 (e.symm (c i))))=
      (s:ℝ)⁻¹ • (F (e.symm (c i+(s:ℝ) • z))-F (e.symm (c i)))+
        μ • U (e.symm (c i+(s:ℝ) • z))-μ • U (e.symm (c i))
    rw [hu]
    simp only [smul_add,smul_sub,smul_smul,←mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]
    abel
  have target:y∈E₁.target:=nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s seen
  have sw:ContDiffAt ℝ (k+2:ℕ) w y:=
    (((A.smoothMap_contMDiff c s m b hW).contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
        target)).contDiffAt).of_le (by simp)
  have sr:ContDiffAt ℝ (k+2:ℕ) (nativeReferenceMap A c s F i) y:=
    (nativeReferenceMap_smooth A c s F hF i y seen).of_le (by simp)
  have center:base=fun z=>nativeReferenceMap A c s F i z-(s:ℝ)⁻¹ • F (e.symm (c i)):=by
    funext z
    exact smul_sub _ _ _
  have sb:ContDiffAt ℝ (k+2:ℕ) base y:=by
    rw [center]
    exact sr.sub contDiffAt_const
  have heq:=added_profile_positive_jet base now w offset μ k sb sw whole.eventuallyEq
  rw [heq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]

/-- A single atlas price for the normalized curvature change of the
actual smoothed pair. All its quantities are fixed before choosing a
radius, a multiplier, a reached position, a demand or a chart center. -/
theorem exists_normalized_comparison_displacement_price {n₁:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (m J:ℕ) :
    ∃ C>0,∀ (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u}), (s:ℝ)≤1 →
      ∀ b:ℝ,0<b → b≤1 → 2*b≤A.radius → ∀ μ:ℝ,0<μ →
      ∀ (F W:X→CriticalEmbedding.E (criticalDim n₁)),
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F →
      ∀ hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W,
      ∀ demand:SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X),
      ∀ i y,y∈A.observationSet c s i → ∀ k≤J,
      let e:=A.chart i
      let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
      let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
      let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      b^(k-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)‖ ≤
        C*‖A.lowPosition c s W hW‖ := by
  obtain ⟨C,hC,hi⟩:=exists_smoothed_displacement_first_array_gain A m (J+1)
  obtain ⟨C₀,hC₀,lo⟩:=A.exists_lowPosition_smoothing_bound (F:=CriticalEmbedding.E (criticalDim n₁))
  refine ⟨max C₀ C,lt_of_lt_of_le hC₀ (le_max_left _ _),?_⟩
  intro c s small b hb unit room μ pos F W hF hW demand i y seen k hk e pair Fbar base now
  rw [normalized_comparison_displacement_jet A c s m b μ hb pos F W hF hW demand i y seen k]
  by_cases zero:k=0
  · subst k
    simp only [Nat.zero_sub,pow_zero,one_mul]
    have bound:=lo c s small m b hb room W hW
    exact ((A.lowPosition_norm_le_iff c s _ _ (mul_nonneg hC₀.le (norm_nonneg _))).mp bound i 2
      (by decide) y seen).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have bound:=hi c s small b hb unit room W hW (k+1) (by omega) (by omega) i y seen
    have sub:k+1-2=k-1:=by omega
    rw [sub] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

section TerminalPacketPrices

open Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.NativeCircleJets Installation.DonorGramJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09

private def terminalMaterialFee (V τ P : ℝ) := min P (max V (τ*P))

private theorem terminal_material_fee_at_scale {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {s r : TerminalMetricBudget.Scale} {Ω S : Set X} {f : X → Y} {P V τ : ℝ}
    (old : JetBudget J r Ω S f P) (vals : ∀ x∈S, ‖f x‖≤V)
    (vpos : 0≤V) (unit : τ≤1) (ratio : (s:ℝ)/(r:ℝ)≤τ) :
    JetBudget J s Ω S f (terminalMaterialFee V τ P) := by
  let a:ℝ:=(s:ℝ)/(r:ℝ)
  have ha:0<a:=div_pos s.property r.property
  have a1:a≤1:=ratio.trans unit
  refine ⟨old.1,le_min old.2.1 (vpos.trans (le_max_left _ _)),?_⟩
  intro k hk x hx
  have byScale : (s:ℝ)^k*‖iteratedFDeriv ℝ k f x‖≤a^k*P:=by
    have factor:(s:ℝ)^k=a^k*(r:ℝ)^k:=by
      rw [←mul_pow]
      simp [a,r.property.ne']
    rw [factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (old.2.2 k hk x hx) (pow_nonneg ha.le _)
  refine le_min (byScale.trans (mul_le_of_le_one_left old.2.1 (pow_le_one₀ ha.le a1))) ?_
  cases k with
  | zero =>
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (vals x hx).trans (le_max_left V (τ*P))
  | succ k =>
    have small : a^(k+1)≤τ:=by
      rw [pow_succ]
      exact (mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le a1)).trans ratio
    exact byScale.trans ((mul_le_mul_of_nonneg_right small old.2.1).trans (le_max_right _ _))

private theorem terminal_three_fees {V τ a b c : ℝ} (v : 0≤V) (t : 0≤τ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    terminalMaterialFee V τ a * terminalMaterialFee V τ b * terminalMaterialFee V τ c
      ≤ V^3+τ*(a*b*c) := by
  let f:=terminalMaterialFee V τ
  have nn {x:ℝ} (hx:0≤x) : 0≤f x:=le_min hx (v.trans (le_max_left _ _))
  have old (x:ℝ) : f x≤x:=min_le_left _ _
  have cheap {x:ℝ} (h : τ*x≤V) : f x≤V:=by
    simpa only [f,terminalMaterialFee,max_eq_left h] using (min_le_right x (max V (τ*x)))
  have slow {x:ℝ} (h : V≤τ*x) : f x≤τ*x:=by
    simpa only [f,terminalMaterialFee,max_eq_right h] using (min_le_right x (max V (τ*x)))
  have paid:τ*(a*b*c)≤V^3+τ*(a*b*c):=le_add_of_nonneg_left (pow_nonneg v _)
  change f a*f b*f c≤_
  by_cases sa : τ*a≤V
  · by_cases sb : τ*b≤V
    · by_cases sc : τ*c≤V
      · have h:=mul_le_mul (mul_le_mul (cheap sa) (cheap sb) (nn hb) v) (cheap sc)
          (nn hc) (mul_nonneg v v)
        exact h.trans (by simpa [pow_succ] using (le_add_of_nonneg_right (mul_nonneg t (mul_nonneg (mul_nonneg ha hb) hc)) : V^3≤V^3+τ*(a*b*c)))
      · have h:=mul_le_mul (mul_le_mul (old a) (old b) (nn hb) ha)
          (slow (le_of_not_ge sc)) (nn hc) (mul_nonneg ha hb)
        exact h.trans (by convert paid using 1 <;> ring)
    · have h:=mul_le_mul (mul_le_mul (old a) (slow (le_of_not_ge sb)) (nn hb) ha)
        (old c) (nn hc) (mul_nonneg ha (mul_nonneg t hb))
      exact h.trans (by convert paid using 1 <;> ring)
  · have h:=mul_le_mul (mul_le_mul (slow (le_of_not_ge sa)) (old b) (nn hb) (mul_nonneg t ha))
      (old c) (nn hc) (mul_nonneg (mul_nonneg t ha) hb)
    exact h.trans (by convert paid using 1 <;> ring)

private def terminalMainPrices {Lab₁ : Type*} (pr : PacketPrices Lab₁) (s : TerminalMetricBudget.Scale) (V τ : ℝ) :
    PacketPrices Lab₁ where
  mask i := terminalMaterialFee V τ (pr.mask i)
  transport i := terminalMaterialFee V τ (pr.transport i)
  accel i := terminalMaterialFee V τ (pr.accel i)
  rMask _ := s
  rTransport _ := s
  rAccel _ := s

/-- At the actual terminal width each row either uses its three value
bounds or saves a factor of the already chosen ratio against the old
three-factor price of that same label. -/
theorem original_terminal_main_repriced {Reg Lab₁ : Type*} [Fintype Lab₁] {n₁ d N J : ℕ}
    (p : MainPacket Reg Lab₁ n₁ d N) (pr : PacketPrices Lab₁)
    (c : E n₁) (s : TerminalMetricBudget.Scale) (Ω S : Set (E n₁)) (τ V : ℝ)
    (vpos : 0≤V) (nonneg : 0≤τ) (unit : τ≤1) (old : pr.Valid p J Ω S c s τ)
    (vals : ∀ i y, y∈S → let x:=c+(s:ℝ) • y
      ‖p.mask i x‖≤V ∧ ‖p.transport i x‖≤V ∧ ‖p.accel i x‖≤V) :
    let fresh:=terminalMainPrices pr s V τ
    fresh.Valid p J Ω S c s 1 ∧ fresh.total≤(Fintype.card Lab₁:ℝ)*V^3+τ*pr.total := by
  intro fresh
  have self : (s:ℝ)/(s:ℝ)≤1 := by simp [s.property.ne']
  constructor
  · refine ⟨fun _=>⟨self,self,self⟩,?_,?_,?_⟩
    · intro i
      exact terminal_material_fee_at_scale (old.masks i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).1) vpos unit (old.widths i).1
    · intro i
      exact terminal_material_fee_at_scale (old.transports i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).2.1) vpos unit (old.widths i).2.1
    · intro i
      exact terminal_material_fee_at_scale (old.accelerations i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).2.2) vpos unit (old.widths i).2.2
  · change (∑ i,terminalMaterialFee V τ (pr.mask i)*terminalMaterialFee V τ (pr.transport i)*
        terminalMaterialFee V τ (pr.accel i))≤_
    calc
      _≤∑ i:Lab₁,(V^3+τ*(pr.mask i*pr.transport i*pr.accel i)):=Finset.sum_le_sum
        (fun i _=>terminal_three_fees vpos nonneg (old.masks i).2.1 (old.transports i).2.1
          (old.accelerations i).2.1)
      _=_:=by simp [PacketPrices.total,Finset.sum_add_distrib,Finset.mul_sum]

/-- The old stopping history enters only the allowable terminal ratio and
amplitude. The price of the divided *whole* displacement is chosen before
the history. It uses the original finite phase functions and the bounds
on the material values of the installed packet. -/
theorem exists_original_divided_terminal_price {Reg Lab₁ Donor Copy : Type*}
    [Fintype Lab₁] [Fintype Donor] [Fintype Copy] {n₁ d : ℕ} (J : ℕ)
    (φ : Lab₁→E n₁→ℝ) (ψ : MainPacket.Event Lab₁ d→E n₁→ℝ)
    (val₀ : MainPacket.Event Lab₁ d→ℝ) (K Ω : Set (E n₁))
    (compact : IsCompact K) (opened : IsOpen Ω) (inside : K⊆Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (φ i) Ω) (events : ∀ i,ContDiffOn ℝ ∞ (ψ i) Ω)
    (nonnegValue : ∀ i,0≤val₀ i) (V : ℝ) (hV : 0≤V) :
    ∃ B>0,∀ hist : HistoryPrices, ∃ ratioCap>0,∃ amplitudeCap>0,
      ∀ w : Window Reg Lab₁ Donor Copy n₁ d (criticalDim n₁),
      w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K Ω val₀ → hist.Covers w →
      w.t≤ratioCap → w.μ≤amplitudeCap →
      (∀ i y,y∈w.observations → let x:=w.point y
        ‖w.main.mask i x‖≤V ∧ ‖w.main.transport i x‖≤V ∧ ‖w.main.accel i x‖≤V) →
      JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B := by
  classical
  let C:ℝ:=(Fintype.card Lab₁:ℝ)*V^3+1
  have cpos:0≤C:=by dsimp [C];positivity
  let fixed:HistoryPrices:=⟨⟨C,cpos⟩,1,0,1,0,0⟩
  obtain ⟨B,hB,paid⟩:=Convergence.exists_terminal_divided_position_price (Reg:=Reg)
    (Donor:=Donor) (Copy:=Copy) J φ ψ val₀ K Ω compact opened inside smooth events nonnegValue fixed
  refine ⟨B,hB,?_⟩
  intro hist
  let oldM:ℝ:=hist.main
  let oldT:ℝ:=hist.tangent
  let oldD:ℝ:=hist.columnPositive
  have hm:0≤oldM:=hist.main.property
  have ht:0≤oldT:=hist.tangent.property
  have hd:0≤oldD:=hist.columnPositive.property
  refine ⟨(1+oldM+oldD)⁻¹,inv_pos.mpr (by linarith),
    (1+oldT)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro w ph pe valid costs ratio amp vals
  have bounded {x p H:ℝ} (hx:0≤x) (hp:0≤p) (hpH:p≤H) (hH:0<H) (cap:x≤H⁻¹) :
      x*p≤1:=by
    apply (mul_le_mul_of_nonneg_left hpH hx).trans
    simpa only [inv_mul_cancel₀ hH.ne'] using mul_le_mul_of_nonneg_right cap hH.le
  have mainCap:w.t*w.mainPrices.total≤1:=by
    apply (mul_le_mul_of_nonneg_left costs.1 valid.t_nonneg).trans
    exact bounded valid.t_nonneg hm (by linarith) (by linarith) ratio
  have donorCap (j:Donor):w.t*w.columnPrice j≤1:=by
    apply (mul_le_mul_of_nonneg_left (costs.2.2.2.1 j) valid.t_nonneg).trans
    exact bounded valid.t_nonneg hd (by linarith) (by linarith) ratio
  have tanCap:w.μ*w.tangentPrices.total≤1:=by
    apply (mul_le_mul_of_nonneg_left costs.2.1 valid.μ_pos.le).trans
    exact bounded valid.μ_pos.le ht (by linarith) (by linarith) amp
  obtain ⟨mainBudget,mainSum⟩:=original_terminal_main_repriced w.main w.mainPrices w.center
    w.scale Ω w.observations w.t V hV valid.t_nonneg valid.t_le valid.regularMain vals
  let tang:PacketPrices (MainPacket.Event Lab₁ d):={w.tangentPrices with
    transport:=fun i=>w.μ*w.tangentPrices.transport i}
  let aux:Window Reg Lab₁ Donor Copy n₁ d (criticalDim n₁):={w with
    mainPrices:=terminalMainPrices w.mainPrices w.scale V w.t
    tangentPrices:=tang
    lift:=fun x=>w.μ • w.lift x
    μ:=1
    t:=1
    columnPrice:=fun _=>1
    oldPrice:=0
    coeffPrice:=fun _=>0
    donorError:=fun _=>0}
  have sign:|w.μ|=w.μ:=abs_of_pos valid.μ_pos
  have materialSubset:w.point '' w.observations⊆Ω:=by
    rintro _ ⟨z,hz,rfl⟩
    exact valid.material (valid.observed hz)
  have tangBudget:tang.Valid aux.tangent J Ω w.observations w.center w.scale 1:=by
    refine ⟨fun i=>⟨((valid.regularTangent.widths i).1.trans valid.t_le),
      ((valid.regularTangent.widths i).2.1.trans valid.t_le),
      ((valid.regularTangent.widths i).2.2.trans valid.t_le)⟩,
      valid.regularTangent.masks,?_,valid.regularTangent.accelerations⟩
    intro i
    have h := JetBudget.const_smul opened materialSubset w.μ (valid.regularTangent.transports i)
    rw [sign] at h
    exact h
  have tangentSum:tang.total=w.μ*w.tangentPrices.total:=by
    dsimp only [tang,PacketPrices.total]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have cover : fixed.Covers aux:=by
    refine ⟨mainSum.trans (add_le_add le_rfl mainCap),?_,le_rfl,
      fun _=>le_rfl,?_,fun _=>le_rfl⟩
    · change tang.total≤1
      rwa [tangentSum]
    · change (∑ i:Lab₁×Fin d,(0:ℝ)*w.mainError i)≤0
      simp
  have inputs : Convergence.TerminalPositionInputs aux J K Ω val₀:=by
    refine ⟨valid.openDomain,valid.observed,valid.material,valid.compactMaterial,valid.scale_le,
      zero_lt_one,le_rfl,valid.C_ge,le_rfl,mainBudget,tangBudget,valid.regularDonor,
      valid.donorUnit,fun _=>zero_le_one,?_,valid.regularAmplitude,valid.boundedAmplitude,
      valid.positiveAmplitudePrice,valid.slowAmplitude,valid.amplitudeRatio⟩
    intro j
    change positiveJets J w.observations (w.donorColumn j) (1*1)
    rw [one_mul]
    exact ⟨zero_le_one,fun k hk y hy=>((valid.slowColumn j).2 k hk y hy).trans (donorCap j)⟩
  have tangentEq:aux.tangent.position aux.center aux.scale=w.μ • w.tangent.position w.center w.scale:=by
    funext y
    change (∑ i:MainPacket.Event Lab₁ d,(1:ℝ) • ((w.μ • w.lift (w.point y))
      (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        ((w.tangent.accel i (w.point y)).1) ((w.tangent.accel i (w.point y)).2)
        (nativePhase (w.tangent.phase i) w.center w.scale y)))) =
      w.μ • ∑ i:MainPacket.Event Lab₁ d,(1:ℝ) • w.lift (w.point y)
        (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
          ((w.tangent.accel i (w.point y)).1) ((w.tangent.accel i (w.point y)).2)
          (nativePhase (w.tangent.phase i) w.center w.scale y))
    simp only [one_smul,ContinuousLinearMap.smul_apply,Finset.smul_sum]
  have split : aux.μ⁻¹ • aux.Z=w.μ⁻¹ • w.Z:=by
    change (1:ℝ)⁻¹ • ((1:ℝ) • w.main.position w.center w.scale+
      (1/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn+
      (1:ℝ)^2 • aux.tangent.position aux.center aux.scale)=
      w.μ⁻¹ • (w.μ • w.main.position w.center w.scale+
        (w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn+
        w.μ^2 • w.tangent.position w.center w.scale)
    rw [tangentEq]
    have strong : w.μ⁻¹*(w.μ/(2*w.C))=(2*w.C)⁻¹ := by
      rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ valid.μ_pos.ne',one_mul]
    have tangentSlope : w.μ⁻¹*w.μ^2=w.μ := by field_simp [valid.μ_pos.ne']
    simp only [inv_one,one_pow,one_smul,one_div,one_mul,smul_add,smul_smul,
      inv_mul_cancel₀ valid.μ_pos.ne',strong,tangentSlope]
  have done:=paid aux ph pe inputs cover
  rwa [split] at done

theorem finite_material_scalar_bound {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype I] (f:I→X→ℝ) (smooth:∀i,Continuous (f i)) :
    ∃ H≥0,∀ i x,‖f i x‖≤H := by
  classical
  choose price paid using fun i=>isCompact_univ.exists_bound_of_continuousOn (smooth i).continuousOn
  let H:=∑ i:I,max 0 (price i)
  have nn (i:I):0≤max 0 (price i):=le_max_left _ _
  refine ⟨H,Finset.sum_nonneg (fun i _=>nn i),?_⟩
  intro i x
  exact ((paid i x (mem_univ x)).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun k _=>nn k) (Finset.mem_univ i))

theorem unit_energy_fourier_values {Y : Type*} [NormedAddCommGroup Y]
    (U W:Fin 2→Y)
    (energy : (1/2:ℝ)*∑ k:Fin 2,(‖U k‖^2+‖W k‖^2)/(TerminalFourierData.harmonicOrder k:ℝ)^2=1) :
    ∀ k,‖U k‖≤3 ∧ ‖W k‖≤3 := by
  have amounts:=energy
  norm_num [Fin.sum_univ_two,TerminalFourierData.harmonicOrder] at amounts
  intro k
  fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;>
    nlinarith [sq_nonneg ‖U 0‖,sq_nonneg ‖U 1‖,sq_nonneg ‖W 0‖,sq_nonneg ‖W 1‖,
      norm_nonneg (U 0),norm_nonneg (U 1),norm_nonneg (W 0),norm_nonneg (W 1)]


end TerminalPacketPrices


section PrefixProfilePrices

open Installation.NativeAccelerationJets Installation.NativeCircleJets
  Installation.PulseStageMetricBudget Installation.DonorGramJets
  Installation.PulseCompanion Installation.PulsePrimitive Installation.PulseStage Installation.PulseMetric

private theorem restrict_prefix_weighted {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j g:ℕ} {r s:TerminalMetricBudget.Scale}
    {U S:Set X} {a b:ℝ} {F:X→Y} (grade:j≤g) (width:(s:ℝ)≤r) (inside:S⊆U)
    (fee:a≤b) (old:WeightedJetBound g r U F a) : WeightedJetBound j s S F b :=
  ⟨old.1.trans fee,fun k hk x hx=>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width k) (norm_nonneg _)).trans
      ((old.2 k (hk.trans grade) x (inside hx)).trans fee)⟩

private theorem ratio_power_fee {s r:TerminalMetricBudget.Scale} {τ B:ℝ}
    (ratio:(s:ℝ)/(r:ℝ)≤τ) (small:τ≤1) (b:0≤B) (k:ℕ) (hk:0<k) :
    ((s:ℝ)/(r:ℝ))^k*B≤τ*B:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (div_nonneg s.property.le r.property.le)
    (pow_le_one₀ (div_nonneg s.property.le r.property.le) (ratio.trans small))).trans ratio) b

/-- At a fixed pulse phase and finite old class, buy one native profile
price for every location, width, height and slope. Both the normal and
the tangential components of the actual physical pulse are measured.
At the final window every order above the Hessian earns a factor s/r. -/
theorem exists_preterminal_pulse_increment_price {n₁ N k:ℕ} (J:ℕ) (ψ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ ψ Ω) (upper lower R:ℝ) (low:0<lower) (money:0≤R) :
    ∃ H>0,∀ (F:E n₁→E N) (p:E n₁→E N) (weights:Fin k→E n₁→ℝ)
      (vec:Fin k→E n₁→E N) (amp:E n₁→ℝ) (P:Set (E n₁)),
      let raw:=fun z:E n₁=>((p z,(fun i=>weights i z),(fun i=>weights i z • vec i z),amp z):
        PulseProfileBudget.Raw (E N) k)
      IsOpen P → P⊆K → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x∈Ω,fderiv ℝ F x∈FirstJetClass.firstJets upper lower) →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → L*(r:ℝ)≤1 → μ=L*(s:ℝ) →
      (s:ℝ)/(r:ℝ)≤τ → τ≤1 → WeightedJetBound (J+3) r₀ P (fderiv ℝ F) R →
      WeightedJetBound (J+3) r₀ P raw R →
      let κ:=pulseAcceleration p weights vec
      let next:=PulsePhysicalStage.physicalMap F (2*Real.pi) κ amp ψ r (L*(r:ℝ))
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨M₀,hM,buyMat⟩:=exists_material_lift_price (N:=N) (J+2) k ψ K Ω hK hΩ sub reg
    upper lower R low money
  obtain ⟨H,hH,buyJoint⟩:=exists_joint_prices (jD:=N) (J+2) k ψ K Ω hK hΩ sub reg M₀ hM.le
  refine ⟨2*H,by positivity,?_⟩
  intro F p weights vec amp P raw hP PK fReg rawReg class₀ r₀ r s L μ τ hr₀ hr hL la slope
    hτ τ₁ fBudget rawBudget κ next c y x hx nextReg j hj
  let pulseSlope₀:=L*(r:ℝ)
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have smoothA:ContDiff ℝ ∞ a:=contDiff_const.add (contDiff_id.const_smul _)
  have op:IsOpen O:=hP.preimage smoothA.continuous
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  have toK:MapsTo a O K:=fun _ hu=>PK hu
  let mat:=fun z=>(raw z,TangentPrimitive.coefficient F (fderiv ℝ ψ) z)
  obtain ⟨matReg,matFee⟩:=buyMat F raw x r r₀ O toK hr₀ fReg rawReg class₀
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl fBudget)
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl rawBudget)
  let θ₀:=nativePhase ψ x r
  let pair:=fun u=>jointPosition («V»:=E N) (m:=k) (mat (a u),θ₀ u)
  have pairs:JetBudget (J+2) nativeScale O O pair H:=
    (buyJoint x r r₀ O O mat op Subset.rfl (toK.mono_right sub) toK hr hr₀ matReg matFee).1
  let read:(E N×E N)→L[ℝ] E N:=ContinuousLinearMap.fst ℝ _ _+pulseSlope₀ • ContinuousLinearMap.snd ℝ _ _
  have readCost:‖read‖≤2:=by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (mul_pos hL r.property).le]
    linarith [ContinuousLinearMap.norm_fst_le ℝ (E N) (E N),
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ (E N) (E N))
        (mul_pos hL r.property).le]
  have atPair:=pairs.1.contDiffAt (op.mem_nhds zero)
  have order:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  let profile:=read ∘ pair
  have profReg:ContDiffAt ℝ (j+2:ℕ) profile 0:=read.contDiff.contDiffAt.comp 0 (atPair.of_le order)
  have profBound:‖iteratedFDeriv ℝ (j+2) profile 0‖≤2*H:=by
    have h:=read.norm_iteratedFDeriv_comp_left atPair order
    have hp:‖iteratedFDeriv ℝ (j+2) pair 0‖≤H:=by
      simpa only [nativeScale,one_pow,one_mul] using pairs.2.2 (j+2) (by omega) 0 zero
    exact h.trans (mul_le_mul readCost hp (norm_nonneg _) (by norm_num))
  have oldReg:ContDiffAt ℝ (j+2:ℕ) F x:=(fReg.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have scaled:ContDiffAt ℝ (j+2:ℕ) (nativePosition F x r) 0:=by
    change ContDiffAt ℝ _ (fun u=>(r:ℝ)⁻¹ • (F (a u)-F x)) 0
    have atZero:ContDiffAt ℝ (j+2:ℕ) F (a 0):=by simpa only [a,smul_zero,add_zero] using oldReg
    exact ((atZero.comp 0 (smoothA.contDiffAt.of_le (by simp))).sub contDiffAt_const).const_smul (r:ℝ)⁻¹
  let npos:=fun u=>amp (a u) • twicePrimitive (2*Real.pi) (fun t=>κ (a u,t)) (θ₀ u)
  let tpos:=fun u=>tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (a u)
  have exactPair (u:E n₁):pair u=(npos u,tpos u):=by
    dsimp only [pair,mat,raw,jointPosition]
    rw [PulseProfileBudget.fields_actual] <;> rfl
  have actual:PulsePhysicalStage.localMap F (2*Real.pi) κ amp ψ x r pulseSlope₀=
      nativePosition F x r+pulseSlope₀ • profile:=by
    funext u
    change nativePosition F x r u+pulseSlope₀ • npos u+
      pulseSlope₀^2 • (tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
        TangentPrimitive.coefficient (nativePosition F x r) (fderiv ℝ (nativePhase ψ x r)) u)=
      nativePosition F x r u+pulseSlope₀ • read (pair u)
    rw [PulsePhysicalStage.dual_coefficient_matches,exactPair]
    change nativePosition F x r u+pulseSlope₀ • npos u+pulseSlope₀^2 • tpos u=
      nativePosition F x r u+pulseSlope₀ • (npos u+pulseSlope₀ • tpos u)
    rw [smul_add,pow_two,add_assoc,mul_smul pulseSlope₀ pulseSlope₀]
  have atOwn:iteratedFDeriv ℝ (j+2) (nativePosition next x r) 0-
      iteratedFDeriv ℝ (j+2) (nativePosition F x r) 0=
      pulseSlope₀ • iteratedFDeriv ℝ (j+2) profile 0:=by
    rw [PulsePhysicalStage.native_positive_jets F (2*Real.pi) κ amp ψ x r pulseSlope₀ (j+1) 0, actual]
    change iteratedFDeriv ℝ (j+2) (nativePosition F x r + fun y => pulseSlope₀ • profile y) 0 - _ = _
    rw [iteratedFDeriv_add_apply scaled (profReg.const_smul pulseSlope₀),iteratedFDeriv_const_smul_apply' profReg]
    abel
  have same:=normalized_native_increment_at_terminal F next c y s r L μ hL slope j _
    oldReg (nextReg.of_le order) atOwn
  rw [same,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases first:j=0
  · simp only [first,↓reduceIte,pow_zero,one_mul] at profBound ⊢
    exact profBound
  · rw [if_neg first]
    exact (mul_le_mul_of_nonneg_left profBound (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee hτ τ₁ (by positivity) j (Nat.pos_of_ne_zero first))

/-- The actual circle at its own width is priced once from the old scalar
and two transported columns. On the same observation its jth further
derivative costs (s/r)^j at the final width. -/
theorem exists_preterminal_circle_increment_price {n₁ N m k:ℕ} (J:ℕ) (φ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ φ Ω) (R:ℝ) (money:0≤R) :
    ∃ H>0,∀ (data:Recipe (E n₁) m k) (cols:InitialColumns (E n₁) N m k)
      (h:FiniteInstallationFamily.State (E n₁) N) (i:Fin m) (P:Set (E n₁)),
      data.phase i=φ → IsOpen P → P⊆K → ContDiffOn ℝ ∞ h.F Ω →
      ContDiffOn ℝ ∞ (data.amplitude i) Ω → ContDiffOn ℝ ∞ (h.read (cols.measured i)) Ω →
      ContDiffOn ℝ ∞ (h.read cols.spare) Ω →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → μ=L*(s:ℝ) → (s:ℝ)/(r:ℝ)≤τ → τ≤1 →
      WeightedJetBound (J+2) r₀ P (data.amplitude i) R →
      WeightedJetBound (J+2) r₀ P (h.read (cols.measured i)) R →
      WeightedJetBound (J+2) r₀ P (h.read cols.spare) R →
      let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition h.F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨H,hH,buy⟩:=NativeCircleProfilePrice.exists_unit_circle_jets (n:=n₁) (N:=N)
    (J+2) φ hK hΩ sub reg R money
  refine ⟨H,hH,?_⟩
  intro data cols h i P phase hP PK old regAmp regFirst regSpare r₀ r s L μ τ hr₀
    hr hL slope ratio τ₁ ampFee firstFee spareFee next c y x hx hnext j hj
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have ha : Continuous a := by dsimp only [a]; exact continuous_const.add (continuous_id.const_smul (r:ℝ))
  have op:IsOpen O:=hP.preimage ha
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  let e:=OpenPartialHomeomorph.refl (E n₁)
  let Z:=chartCircle data cols h i e x r
  have cost:ContDiffOn ℝ ∞ Z O ∧ WeightedJetBound (J+2) nativeScale O Z H:=by
    rw [←phase] at buy
    exact buy x r r₀ (hr.trans hr₀) hr O op (data.amplitude i) (h.read (cols.measured i))
      (h.read cols.spare) (fun _ hu=>PK hu) regAmp regFirst regSpare
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl ampFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl firstFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl spareFee)
  have zAt:ContDiffAt ℝ (j+2:ℕ) Z 0:=(cost.1.contDiffAt (op.mem_nhds zero)).of_le (by simp)
  have oldAt:ContDiffAt ℝ (j+2:ℕ) h.F x:=(old.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have ord:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  have eqn:=original_ordinary_increment_normalized data cols h i e c y s r L μ hL slope j
    oldAt (hnext.of_le ord) zAt
  have pure:‖iteratedFDeriv ℝ (j+2) Z 0‖≤H:=by
    simpa only [nativeScale,one_pow,one_mul] using cost.2.2 (j+2) (by omega) 0 zero
  change μ⁻¹ • (_-_) = ((s:ℝ)/(r:ℝ))^j • iteratedFDeriv ℝ (j+2) Z 0 at eqn
  change ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition (next ∘ (e.symm:E n₁→E n₁)) c s) y-
    iteratedFDeriv ℝ (j+2) (nativePosition (h.F ∘ (e.symm:E n₁→E n₁)) c s) y)‖≤_
  rw [eqn,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases zeroOrder:j=0
  · simpa only [zeroOrder,↓reduceIte,pow_zero,one_mul] using pure
  · rw [if_neg zeroOrder]
    exact (mul_le_mul_of_nonneg_left pure (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee ratio τ₁ hH.le j (Nat.pos_of_ne_zero zeroOrder))


private theorem prior_width_mono {m₀:ℕ} (base:TerminalMetricBudget.Scale)
    (r:Fin m₀→TerminalMetricBudget.Scale) (down:∀ i,(r i:ℝ)≤previousWidth base r i.val)
    {a k:ℕ} (ak:a≤k) (km:k≤m₀) : (previousWidth base r k:ℝ)≤previousWidth base r a := by
  induction k with
  | zero =>
    have h:a=0:=by omega
    subst a
    exact le_rfl
  | succ k ih =>
    by_cases h:a=k+1
    · subst a; exact le_rfl
    · let i:Fin m₀:=⟨k,by omega⟩
      change (previousWidth base r (i.val+1):ℝ)≤_
      rw [previousWidth_succ]
      exact (down i).trans (ih (by omega) (by omega))

private theorem native_position_jet_congr_on_chart {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g:X→Y} (c y:X) (s:TerminalMetricBudget.Scale) (j:ℕ)
    (same:f =ᶠ[𝓝 (c+(s:ℝ) • y)] g) (reg:ContDiffAt ℝ (j+2:ℕ) g (c+(s:ℝ) • y)) :
    iteratedFDeriv ℝ (j+2) (nativePosition f c s) y =
      iteratedFDeriv ℝ (j+2) (nativePosition g c s) y := by
  rw [iteratedFDeriv_nativePosition_succ f c s (j+1) y (reg.congr_of_eventuallyEq same),
    iteratedFDeriv_nativePosition_succ g c s (j+1) y reg,(same.iteratedFDeriv ℝ (j+2)).eq_of_nhds]

/-- On the originally chosen compact collars, the whole physical circle and pulse
history has a single terminal increment estimate. The price precedes every ratio,
every envelope width, and the responding horizontal map. Only the Hessian
requires the undiminished profile price. -/
theorem exists_original_preterminal_history_price_at_payment_grade {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  classical
  let S:=max R P
  have rs:R≤S:=le_max_left _ _
  have ps:P≤S:=le_max_right _ _
  have money:=initialMoney.trans rs
  have nested (l:I₀) {a j:ℕ} (aj:a≤j) (jm:j≤m₀) : U.domain l j⊆U.domain l a := by
    induction j with
    | zero =>
      have h:a=0:=by omega
      subst a
      exact Subset.rfl
    | succ j ih =>
      by_cases h:a=j+1
      · subst a; exact Subset.rfl
      · let i:Fin m₀:=⟨j,by omega⟩
        exact ((U.next_inside l i).trans (U.stage_inside l i)).trans (ih (by omega) (by omega))
  have inverse (l:I₀):=contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart l)
  have circ (l:I₀) (i:Fin m₀):=exists_preterminal_circle_increment_price (N:=criticalDim n)
    (m:=m₀) (k:=k) J ((data.inChart (atlas.chart l)).phase i) (U.compactStage l i)
    (U.domain l i.val) (U.stage_compact l i) (U.domain_open l _) (U.stage_inside l i)
    (((phase i).comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l i.val)) S money
  choose H hH circle using circ
  have floorPos (j:ℕ):0<(ordinaryReserves upper lower j).2:=by
    induction j with
    | zero=>exact lowerPos
    | succ j ih=>exact div_pos ih (by norm_num)
  have pul (l:I₀):=exists_preterminal_pulse_increment_price (N:=criticalDim n) (k:=k) J
    (data.inChart (atlas.chart l)).pulsePhase (U.pulse l) (U.domain l m₀)
    (U.pulse_compact l) (U.domain_open l _) (U.pulse_domain l)
    ((pulsePhase.comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l m₀))
    (ordinaryReserves upper lower m₀).1 (ordinaryReserves upper lower m₀).2 S (floorPos _) money
  choose Hp hHp pulse using pul
  let group:=fun l:I₀=>Hp l+∑ i,H l i
  let fee:=1+∑ l,group l
  have nn (l:I₀):0≤group l:=add_nonneg (hHp l).le (Finset.sum_nonneg (fun i _=>(hH l i).le))
  have big (l:I₀):group l≤fee:=by
    have h:=Finset.single_le_sum (fun u _=>nn u) (Finset.mem_univ l)
    dsimp only [fee];linarith
  have feePos:0<fee:=by dsimp only [fee]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun l _=>nn l)]
  refine ⟨((m₀+1:ℕ):ℝ)*fee,mul_pos (by positivity) feePos,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed payGrade win actual l c y inPatch j jJ
  let e₀:=atlas.chart l
  let d₀:=data.inChart e₀
  let bank₀:=bank.inChart e₀
  let init:=F ∘ (e₀.symm:E n→M)
  let L:=A/(base:ℝ)
  let μ:=A*totalRatio τ t
  let old:=ordinaryPrefix (n:=n) d₀ bank₀ init r (fun i=>L*(r i:ℝ))
  let last:=(pulseStep (n:=n) d₀ bank₀ (old m₀) p (L*(p:ℝ))).F
  let qjet:=(fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (j+2) (nativePosition g c s) y)
  let factor:=if j=0 then (1:ℝ) else τ
  let x:=c+(s:ℝ) • y
  have factorNN:0≤factor:=by dsimp only [factor];split <;> linarith [tau.1]
  have lPos:0<L:=div_pos aSmall.1 base.property
  have cancel (a:ℝ):L*((base:ℝ)*a)=A*a:=by
    dsimp only [L];rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  have rates:(fun i:Fin m₀=>L*(r i:ℝ))=(fun i=>A*prefixRatio t i.castSucc):=by
    funext i;rw [win.ordinary_width i,cancel]
  have pr:L*(p:ℝ)=A*prefixRatio t (Fin.last m₀):=by rw [win.pulse_width,cancel]
  have sr:μ=L*(s:ℝ):=by rw [win.terminal_width,cancel]
  have rho:(s:ℝ)/(p:ℝ)=τ:=by rw [win.terminal_to_pulse];field_simp [p.property.ne']
  have leBase (i:ℕ) (hi:i≤m₀):(previousWidth base r i:ℝ)≤base:=
    prior_width_mono base r win.ordinary_nesting (a:=0) (by omega) hi
  have inDomain (i:ℕ) (hi:i≤m₀):U.patch l⊆U.domain l i:=U.patch_subset_domain l hi
  obtain ⟨start,weights,ampReg,ampFee,_⟩:=initial l
  obtain ⟨history,cap,charts⟩:=fixed
  have chart:=(charts l).2
  rw [←rates,←pr] at chart
  have localReg:ContDiffAt ℝ (J+2:ℕ) last x :=
    (chart.post_smooth.contDiffAt ((U.patch_open l).mem_nhds inPatch)).of_le (by simp)
  have boundOrder:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right jJ 2
  have circleStep (i:Fin m₀):‖qjet (old (i.val+1)).F-qjet (old i.val).F‖≤factor*fee := by
    have prior:=history l i.val i.isLt.le
    have next:=history l (i.val+1) (Nat.succ_le_of_lt i.isLt)
    have nextEq:(old (i.val+1)).F=(ordinaryStep (n:=n) d₀ bank₀ (old i.val) i (r i) (L*(r i:ℝ))).F:=by
      change (ordinaryPrefix (n:=n) d₀ bank₀ init r (fun t=>L*(r t:ℝ)) (i.val+1)).F=_
      rw [ordinaryPrefix,dif_pos i.isLt]
    have nextReg:ContDiffAt ℝ (J+2:ℕ) (old (i.val+1)).F x:=
      (next.smooth.contDiffAt ((U.domain_open l _).mem_nhds
        (inDomain _ (Nat.succ_le_of_lt i.isLt) inPatch))).of_le (by simp)
    rw [nextEq] at nextReg
    have branchPrev:(p:ℝ)≤r i:=by
      have b:=prior_width_mono base r win.ordinary_nesting (k:=m₀) (a:=i.val+1) (by omega) le_rfl
      rw [previousWidth_succ] at b
      exact win.pulse_nesting.trans b
    have ratio:(s:ℝ)/(r i:ℝ)≤τ:=(div_le_iff₀ (r i).property).mpr (by
      rw [win.terminal_to_pulse,mul_comm τ]
      exact mul_le_mul_of_nonneg_right branchPrev tau.1.le)
    have earlier:=nested l (a:=0) (j:=i.val) (by omega) i.isLt.le
    have g₁:J+2≤ordinaryGrade G m₀ 0:=by unfold ordinaryGrade;omega
    have g₂:J+2≤ordinaryGrade G m₀ i.val:=by unfold ordinaryGrade; omega
    have measured:=prior.materials (.inl i)
    have spare:=prior.materials (.inr (.inl ()))
    have p₁:=leBase i.val i.isLt.le
    have b:=circle l i d₀ bank₀ (old i.val) i (U.patch l) rfl (U.patch_open l)
      ((inDomain _ (Nat.succ_le_of_lt i.isLt)).trans (U.next_inside l i)) prior.smooth
      ((start.amplitude i).1.mono earlier) measured.1 spare.1
      (previousWidth base r i.val) (r i) s L μ τ (p₁.trans baseSmall) (win.ordinary_nesting i) lPos sr ratio tau.2
      (restrict_prefix_weighted g₁ p₁ (inDomain 0 (by omega)) rs (start.amplitude i).2)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps measured.2.1)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps spare.2.1)
      c y inPatch nextReg j jJ
    have hsum:H l i≤∑ k,H l k:=Finset.single_le_sum (fun k _=>(hH l k).le) (Finset.mem_univ i)
    have limit:H l i≤fee:=(show H l i≤group l by dsimp only [group];linarith [hHp l]).trans (big l)
    rw [nextEq]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b.trans (mul_le_mul_of_nonneg_left limit factorNN)
  have pulseStepBound:‖qjet last-qjet (old m₀).F‖≤factor*fee := by
    have prior:=history l m₀ le_rfl
    have enter:=nested l (a:=0) (j:=m₀) (by omega) le_rfl
    have sub:=inDomain m₀ le_rfl
    let r₀:=previousWidth base r m₀
    have prev:(r₀:ℝ)≤base:=leBase m₀ le_rfl
    have oldGrade:J+3≤ordinaryGrade G m₀ m₀:=by unfold ordinaryGrade;omega
    have rawBudget:=pulse_raw_of_transported_columns (J+3) k r₀ (U.domain l m₀) (U.patch l)
      (U.domain_open l _) sub S money (old m₀).G bank₀.spare d₀.weight bank₀.weak d₀.pulseAmplitude
      (prior.materials (.inr (.inl ()))).1 (fun i=>(weights i).1.mono enter)
      (fun i=>(prior.materials (.inr (.inr i))).1) (ampReg.mono enter)
      (restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inl ()))).2.1)
      (fun i=>restrict_prefix_weighted (by omega) prev (sub.trans enter) rs (weights i).2)
      (fun i=>restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inr i))).2.1)
      (restrict_prefix_weighted (by omega) prev (sub.trans enter) rs ampFee)
    have eqn:last=PulsePhysicalStage.physicalMap (old m₀).F (2*Real.pi) (pulseK d₀ bank₀ (old m₀))
        d₀.pulseAmplitude d₀.pulsePhase p (L*(p:ℝ)):=pulseStep_euclidean n (criticalDim n) m₀ k _ _ _ _ _
    have lp:L*(p:ℝ)≤1:=by
      calc L*(p:ℝ)≤L*(base:ℝ):=mul_le_mul_of_nonneg_left (win.pulse_nesting.trans prev) lPos.le
           _=A:=div_mul_cancel₀ _ base.property.ne'
           _≤1:=aSmall.2
    have nextReg:=localReg
    rw [eqn] at nextReg
    have b:=pulse l (old m₀).F ((old m₀).read bank₀.spare) d₀.weight
      (fun i=>(old m₀).read (bank₀.weak i)) d₀.pulseAmplitude (U.patch l)
      (U.patch_open l) (U.patch_pulse l) prior.smooth rawBudget.2.2.1 prior.first
      r₀ p s L μ τ (prev.trans baseSmall) win.pulse_nesting lPos lp sr rho.le tau.2
      (restrict_prefix_weighted oldGrade le_rfl sub ps prior.raw) rawBudget.2.2.2 c y inPatch nextReg j jJ
    have limit:Hp l≤fee:=(show Hp l≤group l by
      dsimp only [group];linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hH l i).le)]).trans (big l)
    rw [eqn]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b.trans (mul_le_mul_of_nonneg_left limit factorNN)
  have accu (d:ℕ) (dm:d≤m₀):‖qjet (old d).F-qjet init‖≤(d:ℝ)*(factor*fee):=by
    induction d with
    | zero=>simp [old,ordinaryPrefix,init,FiniteInstallationFamily.start]
    | succ d ih=>
      let i:Fin m₀:=⟨d,by omega⟩
      calc ‖qjet (old (d+1)).F-qjet init‖≤‖qjet (old (d+1)).F-qjet (old d).F‖+
                ‖qjet (old d).F-qjet init‖:= norm_sub_le_norm_sub_add_norm_sub _ _ _
           _≤factor*fee+(d:ℝ)*(factor*fee):=add_le_add (circleStep i) (ih (by omega))
           _=_:=by push_cast;ring
  have «near»:actual ∘ (e₀.symm:E n→M) =ᶠ[𝓝 x] last:=by
    have reading:=chart.after.map_eq.eventuallyEq_of_mem ((U.patch_open l).mem_nhds inPatch)
    simpa only [actual,←rates,←pr] using reading
  change ‖μ⁻¹ • (_-_)‖≤factor*_
  rw [smul_sub,native_position_jet_congr_on_chart c y s j «near» (localReg.of_le boundOrder)]
  calc ‖qjet last-qjet init‖≤‖qjet last-qjet (old m₀).F‖+‖qjet (old m₀).F-qjet init‖:=by
         simpa only [dist_eq_norm] using dist_triangle (qjet last) (qjet (old m₀).F) (qjet init)
       _≤factor*fee+(m₀:ℝ)*(factor*fee):=add_le_add pulseStepBound (accu _ le_rfl)
       _=_:=by push_cast;ring

theorem exists_original_preterminal_history_price {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      NativePrefixPayment U data bank F G t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  obtain ⟨H,hH,priced⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase
    J upper lower R P lowerPos initialMoney stageMoney
  refine ⟨H,hH,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win
  exact priced G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win

end PrefixProfilePrices

section OriginalTerminalCurvature

open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.NativeCircleJets Installation.DonorGramJets Convergence.Smoothing
  Installation.PolarGap Installation.FirstJetClass GlobalEmbedding.NormalPolar

private theorem divided_window_curvature {Reg Lab Donor Copy:Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n₁ d N grade J:ℕ}
    (w:Window Reg Lab Donor Copy n₁ d N) {K Ω:Set (CriticalEmbedding.E n₁)}
    {invoice:MainPacket.Event Lab d→ℝ} (valid:w.Valid grade K Ω invoice)
    (F:CriticalEmbedding.E n₁→CriticalEmbedding.E N) (offset:CriticalEmbedding.E N)
    (same:EqOn F (fun x=>(w.old+w.Z) x-offset) w.domain)
    (bill:ℝ) (paid:JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill)
    (k:ℕ) (order:k+1≤J) (x:CriticalEmbedding.E n₁) (seen:x∈w.observations)
    (before:ContDiffAt ℝ (k+2:ℕ) w.old x) :
    ‖w.μ⁻¹ • (iteratedFDeriv ℝ (k+2) F x-iteratedFDeriv ℝ (k+2) w.old x)‖≤bill := by
  let delta:=w.μ⁻¹ • w.Z
  have here:=valid.openDomain.mem_nhds (valid.observed seen)
  have horder:k+2≤J+1:=by omega
  have sm:ContDiffAt ℝ (k+2:ℕ) delta x:=
    (paid.1.contDiffAt here).of_le (by exact_mod_cast horder)
  have «near»:F =ᶠ[𝓝 x] fun z=>w.old z+w.μ • delta z-offset:=by
    filter_upwards [same.eventuallyEq_of_mem here] with z eq
    simpa only [delta,Pi.add_apply,Pi.smul_apply,smul_smul,mul_inv_cancel₀ valid.μ_pos.ne',
      one_smul] using eq
  rw [added_profile_positive_jet w.old F delta offset w.μ k before sm «near»,
    smul_smul,inv_mul_cancel₀ valid.μ_pos.ne',one_smul]
  simpa only [nativeScale,one_pow,one_mul] using paid.2.2 (k+2) horder x seen

/-- The original graph, its entire prefix, and the terminal packet on the
same chart and scale. The graph is allowed to fix its base ceiling after
its amplitude is known. A single ratio ceiling pays every positive
derivative of the prefix, before the responding graph is chosen. -/
theorem original_prefix_window_before_chart_grade {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN:0 ≤ initPrice) (stageNN:0 ≤ stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ (A τ:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (G:ℕ),J+1≤G → ∀ (target err column:ℝ),∀ (base:FiniteInstallationFamily.Scale) (width:Fin m₀→FiniteInstallationFamily.Scale) (p s:FiniteInstallationFamily.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,history⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,(1+H)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro A τ t aSmall tSmall ratio rates bank F hF
  obtain ⟨cap,hcap,graph⟩:=initial_graph_normalized_jets F hF atlas.chart atlas.smoothChart
    U.initial U.initial_compact U.initial_target A aSmall.1 J
  refine ⟨cap,hcap,?_⟩
  intro G gJ target err column base width p s limited small ini fixed payGrade win μ pre i center Reg Lab Donor Copy _ _ _
    w K Ω invoice valid which old out offset same B bill z hz material k hk
  let coords:=((atlas.chart i).symm:E n→M)
  let native:=fun g:M→E (criticalDim n)=>nativePosition (g ∘ coords) center s
  let jet:=fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (k+2) g z
  have μpos:0<μ:=which ▸ valid.μ_pos
  have balance:(s:ℝ)*A=(base:ℝ)*μ:=by dsimp only [μ];rw [win.terminal_width];ring
  have buffered: center+(s:ℝ) • z∈U.initial i:=
    U.starts_inside i (U.patch_subset_domain i (Nat.zero_le _) material)
  have start:‖jet (native F)‖≤1:=graph base s μ limited (win.terminal_below_base.trans small)
    μpos balance i k hk center z buffered
  have move:=history G (by omega) A τ target err column t aSmall tSmall bank F base width p s
    small ini fixed win i center z material k hk
  have ratioPrice:τ*H≤1:=by
    have h:τ*(1+H)≤1:=by
      apply (le_div_iff₀ (by linarith : 0<1+H)).mp
      simpa only [one_div] using ratio
    nlinarith only [h,tSmall.1]
  have hprefix:‖jet (native pre)-jet (native F)‖≤(if k=0 then H else 1):=by
    change ‖μ⁻¹ • _-μ⁻¹ • _‖≤_
    rw [←smul_sub]
    by_cases h:k=0
    · simpa only [h,↓reduceIte,one_mul] using move
    · rw [if_neg h]
      exact move.trans (by simpa only [if_neg h] using ratioPrice)
  have actual:ContDiffAt ℝ (k+2:ℕ) w.old z:=by
    rw [old]
    let x:=center+(s:ℝ) • z
    have targetHit:x∈(atlas.chart i).target:=U.patch_target i material
    have chart:ContDiffAt ℝ (k+2:ℕ) (pre ∘ coords) x:=
      ((((win.smooth_immersed (m₀+1)).1 (coords x)).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas (atlas.smoothChart i) targetHit)).contDiffAt).of_le (by simp)
    have affine:ContDiffAt ℝ (k+2:ℕ) (fun y:E n=>center+(s:ℝ) • y) z:=
      contDiffAt_const.add (contDiffAt_id.const_smul (s:ℝ))
    exact ((chart.comp z affine).sub contDiffAt_const).const_smul (s:ℝ)⁻¹
  have terminal:=divided_window_curvature (J:=J+1) w valid out offset same B bill k (by omega) z hz actual
  rw [which,old,smul_sub] at terminal
  have triangle:‖jet out‖≤‖jet out-jet (native pre)‖+
      ‖jet (native pre)-jet (native F)‖+‖jet (native F)‖:=by
    calc ‖jet out‖=‖((jet out-jet (native pre))+(jet (native pre)-jet (native F)))+jet (native F)‖:=by
           apply congrArg norm;abel
         _≤_ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have final:‖jet out-jet (native pre)‖≤B:=terminal
  exact triangle.trans (by linarith only [final,hprefix,start])


theorem original_prefix_window_curvature {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN:0 ≤ initPrice) (stageNN:0 ≤ stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ G:ℕ,J+1≤G →
      ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (base:FiniteInstallationFamily.Scale) (width:Fin m₀→FiniteInstallationFamily.Scale) (p s:FiniteInstallationFamily.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,ratio,hRatio,use⟩:=original_prefix_window_before_chart_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,ratio,hRatio,?_⟩
  intro G enough A τ target err column t aSmall tau ratioSmall rates bank F hF
  obtain ⟨cap,hcap,atBase⟩:=use A τ t aSmall tau ratioSmall rates bank F hF
  exact ⟨cap,hcap,atBase G enough target err column⟩

/-- The early terminal bill and the low-position allowance fix one price for
the positive jets of the actual projected material row. The unrestricted
prefix Hessian enters only the later amplitude ceiling. Order one is
paid even at unit spatial scale. -/
theorem elected_original_frozen_positive_jet_prices {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∃ maxAmplitude>0,
      ∀ (centers:Idx→E n) (s:FiniteInstallationFamily.Scale) (small:(s:ℝ)≤1) (β μ:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius → 0<μ → μ≤maxAmplitude →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (Ω K:Set (E n)) (v:FiniteInstallationFamily.Scale),IsOpen Ω → K⊆Ω → K⊆atlas.observationSet centers s i →
        (v:ℝ)≤1 → (J≤1 ∨ (v:ℝ)≤β) →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        ContDiffOn ℝ ∞ fn Ω → (∀ x∈Ω,Injective (fderiv ℝ fn x)) →
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,∀ k≤J,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+1+(if k=0 then H else 1)) →
        ∀ U:E q₀→L[ℝ] E (criticalDim n),‖U‖≤columns →
          let ref:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
          let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ fn ref
            (fun _=>ContinuousLinearMap.id ℝ (E q₀))
          ∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤price := by
  classical
  obtain ⟨C,hC,comparison⟩:=exists_normalized_comparison_displacement_price atlas m₀ J
  obtain ⟨P,hP,projection⟩:=exists_scaled_normal_projection_jets n (criticalDim n) J a L positive
  let high:=bill+2+C*low
  have hiNN:0≤high:=by dsimp only [high];positivity
  letI : NormedAddCommGroup (Model →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Model →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Model →L[ℝ] Model →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Model →L[ℝ] Model →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup ((Model →L[ℝ] Model →L[ℝ] ℝ) →L[ℝ] S →L[ℝ] E q₀) := ContinuousLinearMap.toNormedAddCommGroup
  let money:=∑ i:Fin q₀,‖materialRowInsertion tensor i‖*((2:ℝ)^J*(columns*P)*max high 1)
  have moneyNN:0≤money:=Finset.sum_nonneg (fun i _=>by positivity)
  refine ⟨1+money,by linarith,?_⟩
  intro H hH
  let hess:=bill+1+H+C*low
  have hzNN:0≤hess:=by dsimp only [hess];positivity
  let B:=max hess high*(1+hess)^J
  have hB:0≤B:=mul_nonneg (hzNN.trans (le_max_left _ _)) (pow_nonneg (by linarith) _)
  refine ⟨(1+B)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro centers s small β μ bp bu buffer pos cap F W hF hW reached demand i Ω K v op inside observed
    unit fit native pair Fbar e prior fn smooth immersion classAt source U bound ref row k hk kJ z hz
  have nativeEq:=smoothedCorrectionPair_eq_physical atlas centers s m₀ bp W demand
  have pay (l:ℕ) (ord:l≤J) (x:E n) (inK:x∈K) :
      β^(l-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low := by
    dsimp only [fn,Fbar,pair,native,TransferAtlas.ofBufferedScalarAtlas]
    rw [nativeEq]
    exact (comparison centers s small β bp bu buffer μ pos F W hF hW demand i x (observed inK) l ord).trans
      (mul_le_mul_of_nonneg_left reached hC.le)
  have sums (l:ℕ) (x:E n):
      ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) fn x‖≤
        ‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖+
        ‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖ := by
    rw [smul_sub]
    calc _ = ‖(μ⁻¹ • iteratedFDeriv ℝ (l+2) fn x-μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x)+
                 μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
  have zero (x:E n) (inK:x∈K) : μ⁻¹*‖iteratedFDeriv ℝ 2 fn x‖≤hess := by
    have x₁:=pay 0 (Nat.zero_le _) x inK
    have x₂:=source x inK 0 (Nat.zero_le _)
    have x₃:=sums 0 x
    simp only [Nat.zero_sub,pow_zero,one_mul,↓reduceIte] at x₁ x₂ x₃
    rw [←Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←norm_smul]
    dsimp only [hess]
    linarith only [x₁,x₂,x₃]
  have above (l:ℕ) (lp:0<l) (ord:l≤J) (x:E n) (inK:x∈K) :
      (v:ℝ)^l*(μ⁻¹*‖iteratedFDeriv ℝ (l+2) fn x‖)≤high := by
    let w:ℝ:=(v:ℝ)^l
    have nonneg:0≤w:=pow_nonneg v.property.le _
    have leOne:w≤1:=pow_le_one₀ v.property.le unit
    have gain:w≤β^(l-1):=by
      rcases fit with lowOrder | byWidth
      · have single:l=1:=by omega
        simp only [w,single,Nat.sub_self,pow_zero,pow_one]
        exact unit
      · exact (pow_le_pow_left₀ v.property.le byWidth l).trans
          (pow_le_pow_of_le_one bp.le bu (Nat.sub_le _ _))
    have x₁: w*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low :=
      (mul_le_mul_of_nonneg_right gain (norm_nonneg _)).trans (pay l ord x inK)
    have x₂:w*‖μ⁻¹ • iteratedFDeriv ℝ (l+2) prior x‖≤bill+2 :=
      (mul_le_of_le_one_left (norm_nonneg _) leOne).trans (by
        have h:=source x inK l ord
        rw [if_neg lp.ne'] at h
        linarith only [h])
    have x₃:=mul_le_mul_of_nonneg_left (sums l x) nonneg
    rw [mul_add] at x₃
    rw [←Real.norm_of_nonneg (inv_nonneg.mpr pos.le),←norm_smul]
    dsimp only [high]
    change w*_≤_
    linarith only [x₁,x₂,x₃]
  have smallAmplitude:μ*(1+B)≤1:=(le_div_iff₀ (by linarith : 0<1+B)).mp (by simpa only [one_div] using cap)
  have scaled:(v:ℝ)*μ*max hess high*(1+hess)^J≤1:=by
    calc _ = (v:ℝ)*(μ*B):=by dsimp only [B];ring
         _ ≤ μ*B:=mul_le_of_le_one_left (mul_nonneg pos.le hB) unit
         _ ≤ 1:=by nlinarith only [smallAmplitude,pos]
  have covered:=projection v Ω K op inside fn smooth immersion classAt μ hess high pos hzNN hiNN scaled zero above
  have paid:=frozen_material_positive_jets tensor v op inside fn smooth μ hess high P pos hzNN hiNN
    covered zero above U columns bound k hk kJ z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤1+money
  exact paid.trans (by change money≤1+money; linarith)

end OriginalTerminalCurvature

end TerminalRadiusCancellation

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
