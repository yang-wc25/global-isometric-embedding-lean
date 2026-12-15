import CriticalEmbedding.Coefficients.NativeRadiusCancellation
import CriticalEmbedding.Coefficients.NativeTerminalComparisonJets
import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! Recover regularity and the normalized curvature increments from the
original stage profiles. Neither the ordinary nor the pulse update needs
a prior regularity certificate for the map after that step. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped Classical ContDiff Topology

/-- Before passing to the final width, undo the actual stage dilation at
the point where the cost was measured. No differentiability of the
new position is needed to do this. -/
theorem normalized_native_profile_at_terminal {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (prior next : X → Y) (c y : X) (s r : {a : ℝ // 0 < a})
    (L μ : ℝ) (pos : 0 < L) (slope : μ = L*(s:ℝ)) (k : ℕ) (Z : X → Y) (offset : Y) :
    let x := c + (s:ℝ) • y
    ContDiffAt ℝ (k+2 : ℕ) prior x → ContDiffAt ℝ (k+2 : ℕ) Z 0 →
    (nativePosition next x r =ᶠ[𝓝 0] fun t =>
      nativePosition prior x r t + (L*(r:ℝ)) • Z t - offset) →
    ContDiffAt ℝ (k+2 : ℕ) next x ∧
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y -
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y) =
        ((s:ℝ)/(r:ℝ))^k • iteratedFDeriv ℝ (k+2) Z 0 := by
  intro x before profile same
  have old : ContDiffAt ℝ (k+2 : ℕ) (nativePosition prior x r) 0 :=
    (contDiffAt_nativePosition_iff prior x r 0).mpr (by simpa only [smul_zero,add_zero] using before)
  have scaled : ContDiffAt ℝ (k+2 : ℕ) (nativePosition next x r) 0 := by
    have formula : ContDiffAt ℝ (k+2 : ℕ)
        (fun t => nativePosition prior x r t + (L*(r:ℝ)) • Z t - offset) 0 :=
      (old.add (profile.const_smul (L*(r:ℝ)))).sub contDiffAt_const
    exact formula.congr_of_eventuallyEq same
  have updated : ContDiffAt ℝ (k+2 : ℕ) next x := by
    simpa only [smul_zero,add_zero] using (contDiffAt_nativePosition_iff next x r 0).mp scaled
  refine ⟨updated,normalized_native_increment_at_terminal prior next c y s r L μ pos slope k
    (iteratedFDeriv ℝ (k+2) Z 0) before updated ?_⟩
  exact added_profile_positive_jet (nativePosition prior x r) (nativePosition next x r) Z
    offset (L*(r:ℝ)) k old profile same

/-- The same measured circle supplies both the updated regularity and
the normalized jet of the full ambient displacement. -/
theorem ordinary_increment_of_bought_profile {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N) (i:Fin m)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁)) (c y:CriticalEmbedding.E n₁)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let Z:=chartCircle data cols h i e x r
    ContDiffAt ℝ (k+2:ℕ) prior x →
    ContDiffAt ℝ (k+2:ℕ) Z 0 →
    ContDiffAt ℝ (k+2:ℕ) next x ∧
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=
        ((s:ℝ)/(r:ℝ))^k • iteratedFDeriv ℝ (k+2) Z 0 := by
  intro x prior next Z hold hz
  apply normalized_native_profile_at_terminal prior next c y s r L μ pos slope k Z
    ((L*(r:ℝ)) • Z 0) hold hz
  exact Filter.Eventually.of_forall (fun t => ordinaryStep_native data cols h i r (L*(r:ℝ)) e x t)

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
  intro x prior next Z hold _ hz
  exact (ordinary_increment_of_bought_profile data cols h i e c y s r L μ pos slope k hold hz).2

/-- The normal and tangential profiles are taken at the same pulse point.
Only the companion is multiplied by a second copy of the slope. -/
theorem pulse_increment_of_bought_profiles {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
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
    x∈e.target →
    ContDiffAt ℝ (k+2:ℕ) normal 0 → ContDiffAt ℝ (k+2:ℕ) tangent 0 →
    ContDiffAt ℝ (k+2:ℕ) next x ∧
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=((s:ℝ)/(r:ℝ))^k •
      (iteratedFDeriv ℝ (k+2) normal 0+(L*(r:ℝ)) • iteratedFDeriv ℝ (k+2) tangent 0) := by
  intro x point prior next old wave amp phase normal tangent hx hn ht
  let a := L*(r:ℝ)
  let profile := normal+a • tangent
  have scaled : ContDiffAt ℝ (k+2:ℕ) (a • tangent) 0 := ht.const_smul a
  have sumEq : iteratedFDeriv ℝ (k+2) profile 0 =
      iteratedFDeriv ℝ (k+2) normal 0+a • iteratedFDeriv ℝ (k+2) tangent 0 := by
    dsimp only [profile]
    rw [iteratedFDeriv_add_apply (f := normal) (g := a • tangent) hn scaled,
      iteratedFDeriv_const_smul_apply (a := a) (f := tangent) ht]
  have reg : ContDiffAt ℝ (k+2:ℕ) prior x :=
    (((hF (e.symm x)).comp x (contMDiffAt_symm_of_mem_maximalAtlas he hx)).contDiffAt).of_le (by simp)
  have p0 : point 0 = x := by simp only [point,smul_zero,add_zero]
  have pSmooth : ContDiffAt ℝ (k+2:ℕ) point 0 := by
    have base : ContDiffAt ℝ (k+2:ℕ) (fun _ : CriticalEmbedding.E n₁ => x) 0 := contDiffAt_const
    have lin : ContDiffAt ℝ (k+2:ℕ) (id : CriticalEmbedding.E n₁ → CriticalEmbedding.E n₁) 0 :=
      contDiffAt_id
    exact base.add (lin.const_smul (r:ℝ))
  let loc := PulsePhysicalStage.localMap prior (2*Real.pi) (fun z=>pulseK data cols h (e.symm z.1,z.2))
    (data.pulseAmplitude ∘ (e.symm:CriticalEmbedding.E n₁→X))
    (data.pulsePhase ∘ (e.symm:CriticalEmbedding.E n₁→X)) x r a
  have same : nativePosition next x r =ᶠ[𝓝 0] fun t => old t + a • profile t - loc 0 := by
    have inside : point 0 ∈ e.target := p0.symm ▸ hx
    have dom : ∀ᶠ t in 𝓝 (0:CriticalEmbedding.E n₁),point t∈e.target :=
      pSmooth.continuousAt.tendsto (e.open_target.mem_nhds inside)
    filter_upwards [dom] with t hit
    calc
      _ = loc t - loc 0 := pulseStep_native data cols h r a e he hF imm smPhase x t hx hit
      _ = _ := by
        change (old t+a • normal t+a^2 • tangent t)-loc 0 =
          old t+a • (normal t+a • tangent t)-loc 0
        rw [smul_add,smul_smul,pow_two,add_assoc]
  obtain ⟨updated,increment⟩ := normalized_native_profile_at_terminal prior next c y s r L μ pos
    slope k profile (loc 0) reg (hn.add scaled) same
  rw [sumEq] at increment
  exact ⟨updated,increment⟩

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
  intro x point prior next old wave amp phase normal tangent hx _ hn ht
  exact (pulse_increment_of_bought_profiles data cols h e he hF imm smPhase c y s r L μ
    pos slope k hx hn ht).2

#print axioms normalized_native_profile_at_terminal
#print axioms ordinary_increment_of_bought_profile
#print axioms original_ordinary_increment_normalized
#print axioms pulse_increment_of_bought_profiles
#print axioms original_pulse_increment_normalized

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
