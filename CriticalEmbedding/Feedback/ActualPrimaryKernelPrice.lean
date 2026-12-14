import CriticalEmbedding.Feedback.ActualKeptPalette
import CriticalEmbedding.Feedback.ActualPrimaryKernelSource
import CriticalEmbedding.Feedback.ActualPrimaryProjectionPrice
import CriticalEmbedding.Feedback.ActualPrimaryOffset

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- Polynomial moments of the projected seed and its readings on any
two kernel tests, through the derivative order actually purchased. -/
abbrev RegisteredActualKernelMoments {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (seed : SchwartzMap X (V →L[ℝ] ℂ)) (m : ℕ) (R rawFee projectionFee : ℝ) : Prop :=
    let C := (2:ℝ)^m*rawFee*projectionFee/2
    (∀ k l : ℕ, l ≤ m → SchwartzMap.seminorm ℝ k l seed ≤ R^k*C) ∧
    ∀ rect : Finset (ℕ × ℕ), rect.sup Prod.snd ≤ m → ∀ tests : Fin 2 → V,
      RegisteredFineReading rect tests seed (R^(rect.sup Prod.fst)*C)

/-- Apply the moving projection to the unprojected complex row and
restrict to the fixed kernel. The factor one half enters at this step.
The support and all readings belong to the same Schwartz function. -/
theorem registered_actual_kernel_reading {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (K : Submodule ℝ S) (c : X) (d : Pos) (z : X) (radius : ℝ)
    (raw : X → S →L[ℝ] ℂ) (proj : X → S →L[ℝ] S)
    (seed : SchwartzMap X (K →L[ℝ] ℂ)) {m : ℕ} {rawFee projectionFee : ℝ} :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' ball z radius
    ForcingJet m ⟨1,one_pos⟩ O O (raw ∘ x) rawFee →
    ForcingJet m d (ball z radius) (ball z radius) proj projectionFee →
    tsupport (seed : X → K →L[ℝ] ℂ) ⊆ O →
    (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) →
    RegisteredActualKernelMoments seed m (max 1 ((radius+dist z c)/(d:ℝ))) rawFee projectionFee := by
  intro x O source moving support read
  let R := max 1 ((radius+dist z c)/(d:ℝ))
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have op : IsOpen O := isOpen_ball.preimage sx
  let compose := ContinuousLinearMap.compL ℝ S S ℂ
  have one : ‖compose‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact fun b => a.opNorm_comp_le b
  let half : (S →L[ℝ] ℂ) →L[ℝ] (K →L[ℝ] ℂ) :=
    (1/2:ℝ) • ((ContinuousLinearMap.compL ℝ K S ℂ).flip K.subtypeL)
  have small : ‖half‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    change ‖(1/2:ℝ) • a q.val‖ ≤ 1/2*‖a‖*‖q‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.le_opNorm q.val) (by norm_num)
  have jet := ForcingJet.bilinear op Subset.rfl compose one source (registeredKernelUnit c moving)
  let C := (2:ℝ)^m*rawFee*projectionFee/2
  have invoice : ‖half‖*((2:ℝ)^m*rawFee*projectionFee) ≤ C := by
    apply (mul_le_mul_of_nonneg_right small jet.budget.2.1).trans
    unfold C
    exact le_of_eq (by ring)
  have paid : ForcingJet m ⟨1,one_pos⟩ O O (seed : X → K →L[ℝ] ℂ) C := by
    apply ForcingJet.congr op Subset.rfl ((ForcingJet.linear op Subset.rfl half jet).increase invoice)
    intro y _
    apply ContinuousLinearMap.ext
    intro q
    change seed y q = (1/2:ℝ) • raw (x y) (proj (x y) q.val)
    rw [read,Complex.real_smul]
    push_cast
    ring
  have hr : 1 ≤ R := le_max_left _ _
  have nonneg (k : ℕ) : 0 ≤ R^k*C :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hr) k) paid.budget.2.1
  have moment (k l : ℕ) (hl : l ≤ m) : SchwartzMap.seminorm ℝ k l seed ≤ R^k*C := by
    apply SchwartzMap.seminorm_le_bound ℝ k l seed (nonneg k)
    intro y
    change ‖y‖^k * ‖iteratedFDeriv ℝ l (seed : X → K →L[ℝ] ℂ) y‖ ≤ _
    by_cases hy : y ∈ O
    · have bound := paid.budget.2.2 l hl y hy
      change (1:ℝ)^l * _ ≤ _ at bound
      rw [one_pow,one_mul] at bound
      have hit : c+(d:ℝ) • y ∈ ball z radius := hy
      exact mul_le_mul (registeredAffineWeight (d:=d) (c:=c) (y:=y) hit le_rfl) bound
        (norm_nonneg _) (pow_nonneg (zero_le_one.trans hr) _)
    · have off : (seed : X → K →L[ℝ] ℂ) =ᶠ[𝓝 y] (fun _ => (0 : K →L[ℝ] ℂ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (support h))
      rw [(off.iteratedFDeriv ℝ l).eq_of_nhds]
      cases l with
      | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using nonneg k
      | succ l =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : K →L[ℝ] ℂ),Pi.zero_apply,
          norm_zero,mul_zero]
        exact nonneg k
  refine ⟨moment,?_⟩
  intro rect order tests
  have bounded (k l : ℕ) (h : (k,l) ∈ rect) :
      SchwartzMap.seminorm ℝ k l seed ≤ R^(rect.sup Prod.fst)*C := by
    have hl : l ≤ m := (Finset.le_sup (f:=Prod.snd) h).trans order
    have hk : k ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) h
    exact (moment k l hl).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hk) paid.budget.2.1)
  unfold RegisteredFineReading
  intro evaluate re im
  refine ⟨nonneg _,?_,registered_postcomp_rectangle re seed rect (nonneg _) bounded,
    registered_postcomp_rectangle im seed rect (nonneg _) bounded⟩
  intro i
  have same : (rect.sup (schwartzSeminormFamily ℝ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) seed) =
      (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) seed) := by
    rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
    rfl
  rw [← same]
  exact registered_postcomp_rectangle (evaluate i) seed rect (nonneg _) bounded

#print axioms registered_actual_kernel_reading

variable {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
  {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "Letter" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Letter n M
local notation "Site" => MixedPhysicalSite Letter L n M

/-- Keep the two real fields and the complex seed of the actual kernel
source together with their common support, plateau and moment bounds. -/
abbrev RegisteredActualPricedKernelSource (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ) : Prop :=
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    let ka := W.carriers (actual.phase o) (actual.wavelength o)
    let label := Finsupp.single (Sum.inl slot.val : Letter) (2:ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka ka ka chart chart label 0 source
    let K := (N₁.row c).ker
    let re := (ContinuousLinearMap.compL ℝ K ℝ ℂ) Complex.ofRealCLM
    let im := (ContinuousLinearMap.compL ℝ K ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    let x := fun y : X => c+(d:ℝ) • y
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let z := chart anchor
    let R := max 1 ((2*r+dist z c)/(d:ℝ))
    let C := registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
    let rawRe := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) Complex.ofRealCLM
    let rawIm := (ContinuousLinearMap.compL ℝ (StressCoordinateModel n) ℝ ℂ) (Complex.I • Complex.ofRealCLM)
    ∃ u v : SchwartzMap X (StrongDual ℝ K),
      (∀ y (q : K),
        let p := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
        u y q = rows.1 (x y) p/2 ∧ v y q = rows.2 (x y) p/2) ∧
      let seed := SchwartzMap.postcompCLM re u + SchwartzMap.postcompCLM im v
      (∀ y (q : K),
        let p := metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
        seed y q = ((rows.1 (x y) p : ℂ)+Complex.I*(rows.2 (x y) p : ℂ))/2) ∧
      tsupport seed ⊆ x ⁻¹' tsupport source ∧
      (∀ θ : X → ℝ, (∀ w ∈ tsupport source, θ w = 1) → ∀ y, θ (x y) • seed y = seed y) ∧
      ∀ m : ℕ, m ≤ N → m ≤ J → m ≤ J₀ →
        let fee := (registeredOwnerVelocityPrice site.atlas ⟨site.window,site.closed,site.inside⟩ m:ℝ) *
          rate.value site.amplitude site.δ (par.β+par.η) 0
        let rowFee := (2:ℝ)^m*C*(‖integerFeedbackStressRead N₁.stress‖*((2:ℝ)^m*fee*fee))
        let rawFee := ‖rawRe‖*(A^m*rowFee)+‖rawIm‖*(A^m*rowFee)
        RegisteredActualKernelMoments seed m R rawFee (registeredActualProjectionPrice n m B I)

/-- The original witnesses give the seed at every available order.
The only restriction on the requested rectangle is its derivative grade. -/
theorem registered_actual_priced_kernel_source (site : Site) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (o : L)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n-n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc) (W : Weight)
    (src : Fin W.weight.count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (wave : Letter → ℝ)
    (slot : Fin W.weight.count) (mask : M → ℝ) (anchor : M)
    (rate : ForcingSeedRate) (J N J₀ : ℕ) (B I : ℝ) (c : X) (d : Pos) (A : ℝ)
    (sourceReceipt : RegisteredActualDoubleKernelSource site o P W src other wave slot mask c d)
    (unitPaid : RegisteredActualDoubleUnitOffsetPrices site (chargedPhaseRegister src other)
      wave W par J N slot o mask anchor rate c d A)
    (projectionPrices : RegisteredActualProjectionPrices site par (o:=o) P J₀ B I anchor) :
    let mesh : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let cmp := original_charged_chart_displacement_near site.atlas ⟨site.window,site.closed,site.inside⟩
    let r := cmp.choose_spec.2.choose*((2*((n:ℝ)+1))*(mesh:ℝ))
    let chart := site.chart o
    let source := chart.target.indicator (mask ∘ (chart.symm : X → M))
    (d:ℝ) ≤ 2*(mesh:ℝ) → tsupport source ⊆ ball (chart anchor) (2*r) →
    RegisteredActualPricedKernelSource site par o P W src other wave slot mask anchor rate
      J N J₀ B I c d A := by
  intro mesh₀ cmp₀ r₀ chart₀ source₀ fits held
  unfold RegisteredActualPricedKernelSource
  intro actual chart source ka label rows K re im x mesh cmp r z R C rawRe rawIm
  obtain ⟨u,v,readRows,read,support,plateau⟩ := sourceReceipt
  refine ⟨u,v,readRows,?_⟩
  intro seed
  refine ⟨read,support,plateau,?_⟩
  intro m mN mJ mJ₀ fee rowFee rawFee
  let raw := fun w => Complex.ofRealCLM.comp (rows.1 w) + Complex.I • (Complex.ofRealCLM.comp (rows.2 w))
  let proj := fun w => metricKernelProjection (N₁.metric w) (N₁.row w)
  exact registered_actual_kernel_reading K c d z (2*r) raw proj seed
    (unitPaid m mN mJ N₁.stress m le_rfl) (projectionPrices m mJ₀ d fits)
    (fun _ hy => held (support hy)) read

#print axioms registered_actual_priced_kernel_source

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
