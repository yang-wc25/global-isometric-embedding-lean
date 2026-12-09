import CriticalEmbedding.Endpoint.TerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalCorrectionSource

/-!
# The full correction source on the installed endpoint sequence

The finite packet uses the next output grade plus three derivatives of
the demand and the first array, hence plus four of the comparison position.
The atlas pays these orders before the first block and the installation.
The same block also supplies the actual unsmoothed transfer estimate.

After installation the source and reference allowances are intersected
only at positive block indices. At index zero the endpoint retains its
original allowance; the actual amplitude of a reachable state is at most
the already installed amplitude. This pays the source's smaller zeroth
cap without changing the installation or its first physical state.
-/

noncomputable section

open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint

open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {«ι» : Type v} [Fintype «ι»]

local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IV" => 𝓘(ℝ, V)
local notation "MetricData" => Reference.Draft.Metric n M

@[reducible] private local instance (priority := 2500) correctionSourceRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local instance (priority := 2100) sourceEndpointFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

/-- The native Hessian and higher position derivatives retain the terminal slope.
The stage ratios and the common price of the divided waveforms determine the
coefficient before the amplitude, the atlas centers and the installed maps. -/
theorem installed_reference_jets_at_terminal_slope (A : BufferedScalarAtlas «ι» n M)
    (m J : ℕ) (ratio : ℕ → ℝ) (rFinal h B : ℝ) (hr : 0 < rFinal)
    (hh : 0 ≤ h) (hB : 0 ≤ B) :
    let price := h/2 + (∑ i ∈ Finset.range m, |ratio i| * B)/rFinal
    0 ≤ price ∧ ∀ a : ℝ, 0 < a →
      ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (F P : ℕ → M → V) (slope : ℕ → ℝ),
      (∀ i < m, slope i = a*ratio i) →
      (∀ i < m, F (i+1) = F i + ((s : ℝ)*slope i) • P i) →
      ContMDiff IM IV ∞ (F 0) → (∀ i < m, ContMDiff IM IV ∞ (P i)) →
      NativeSourcePositiveJets A (F 0) (a*rFinal) h (J+1) s →
      (∀ i < m, ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k ≤ J,
        ‖iteratedFDeriv ℝ (k+1) (P i ∘ ((A.nativeCharts c s j).symm : X → M)) z‖ ≤ B) →
      ∀ j, ∀ z ∈ A.observationSet c s j, ∀ k, 1 ≤ k → k ≤ J →
        ‖iteratedFDeriv ℝ (k+1) (nativeReferenceMap A c s (F m) j) z‖ ≤ (a*rFinal)*price := by
  classical
  intro price
  have sum_nonneg : 0 ≤ ∑ i ∈ Finset.range m, |ratio i| * B :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) hB
  refine ⟨add_nonneg (div_nonneg hh (by norm_num)) (div_nonneg sum_nonneg hr.le),?_⟩
  intro a ha c s F P slope strengths step raw smooth graph stages j z hz k hk order
  have base := raw_firstArray_jet_share A c s (F 0) raw (a*rFinal) h (mul_pos ha hr)
    (J+1) graph j z hz k hk (Nat.add_le_add_right order 1) 1 zero_le_one le_rfl
  have total := installed_firstArray_jet_budget A c s F P slope m step raw smooth j z hz k
    1 ((h/2)*(a*rFinal)) zero_le_one (fun _ ↦ B)
    (by simpa only [one_pow] using base)
    (fun i hi ↦ by simpa only [one_mul] using stages i hi j z hz k order)
  have sum_eq : (∑ i ∈ Finset.range m, |slope i| * B) =
      a*(∑ i ∈ Finset.range m, |ratio i| * B) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [strengths i (Finset.mem_range.mp hi),abs_mul,abs_of_pos ha,mul_assoc]
  calc
    _ ≤ (h/2)*(a*rFinal) + ∑ i ∈ Finset.range m, |slope i| * B := by
      simpa only [one_mul,norm_iteratedFDeriv_fderiv] using total
    _ = (a*rFinal)*price := by
      have scale (q : ℝ) :
          (h/2)*(a*rFinal) + a*q = (a*rFinal)*(h/2 + q/rFinal) := by
        field_simp [hr.ne'] <;> ring
      rw [sum_eq]
      exact scale (∑ i ∈ Finset.range m, |ratio i| * B)

#print axioms installed_reference_jets_at_terminal_slope

/-- Reuse the source block itself for the actual transfer. No second
block election changes its partition prices, moments or first amplitude. -/
def PhysicalTransferBlocks.of_correction_source (A : BufferedScalarAtlas «ι» n M)
    (b : ℕ → TransferBlock) (grade : ∀ r, (b r).grade ≤ (b (r+1)).grade)
    (observations : ∀ r, CorrectionSourceObservation A (b r) ((b (r+1)).grade+3)) :
    PhysicalTransferBlocks A where
  block := b
  estimate := by
    intro r c s hs g Fstar W U smoothF smoothW smoothU μ h u w nonzero positive entry
      hu hu1 hw ratio source i z hz correction k hk
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    have hb : 0 < u*h^(b r).ε := mul_pos hu (Real.rpow_pos_of_pos positive _)
    have observed : TransferObservation G (b r) (G.chart i) z :=
      ExitObservation.current G (b r) (observations r c s hs i z hz)
        ((grade r).trans (Nat.le_add_right _ 3))
    have corrected := (transferCorrectionAt_iff_physicalPair A c s hs (b r)
      g Fstar W U μ h u w hb (G.chart i) z).mpr correction
    exact unsmoothedTransfer_full_jet G (b r) g Fstar W U smoothF smoothW smoothU nonzero
      positive entry hu hu1 hw ratio source (G.chart i) (G.maximal i) z
      ((G.regular i).2.2 hz) observed corrected k hk

/-- The source first block can be retained literally when all later
correction fees become available. Its transfer proof reads its own prices. -/
theorem exists_source_physical_blocks_with_first (A : BufferedScalarAtlas «ι» n M)
    (first : TransferBlock) (comparison velocity : ℕ → ℝ≥0)
    (firstGrade : first.grade = Convergence.Checks.outputGrade (blockExponent 0))
    (firstExponent : first.ε = blockExponent 0/2048)
    (firstComparison : first.comparisonPrice = comparison 0)
    (firstVelocity : first.velocityPrice = velocity 0)
    (firstObservation : CorrectionSourceObservation A first
      (Convergence.Checks.outputGrade (blockExponent 1)+3)) :
    ∃ B : PhysicalTransferBlocks A, B.block 0 = first ∧
      (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r) ∧
        (B.block r).ε = blockExponent r/2048 ∧ (B.block r).comparisonPrice = comparison r ∧
        (B.block r).velocityPrice = velocity r) ∧
      ∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3) := by
  obtain ⟨b,firstSame,numerical,observed⟩ := exists_correctionSource_blockFamily_with_first A first
    comparison velocity firstGrade firstExponent firstComparison firstVelocity firstObservation
  have increasing (r : ℕ) : (b r).grade ≤ (b (r+1)).grade := by
    rw [(numerical r).1,(numerical (r+1)).1]
    exact physicalOutputGrade_mono r
  exact ⟨PhysicalTransferBlocks.of_correction_source A b increasing observed,firstSame,numerical,observed⟩

/-- Elect the whole family before chart centres, the material width or
the physical input maps. Both the correction source and transfer share it. -/
theorem exists_source_physical_blocks (A : BufferedScalarAtlas «ι» n M)
    (comparison velocity : ℕ → ℝ≥0) :
    ∃ B : PhysicalTransferBlocks A,
      (∀ r, (B.block r).grade = Convergence.Checks.outputGrade (blockExponent r) ∧
        (B.block r).ε = blockExponent r/2048 ∧ (B.block r).comparisonPrice = comparison r ∧
        (B.block r).velocityPrice = velocity r) ∧
      ∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3) := by
  obtain ⟨first,grade,exponent,comp,vel,observe⟩ :=
    exists_correctionSource_first_block A (comparison 0) (velocity 0)
  obtain ⟨B,_,numerical,observed⟩ := exists_source_physical_blocks_with_first A first comparison velocity
    grade exponent comp vel observe
  exact ⟨B,numerical,observed⟩

/-- The four actual weight fees can be put on the stronger source family
without changing the original quartic block pricing convention. -/
theorem exists_source_quartic_blocks (A : BufferedScalarAtlas «ι» n M)
    (K L : ℕ → Fin 4 → ℝ≥0) :
    ∃ B : PhysicalTransferBlocks A,
      QuarticBlockPrices B
        (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (L r))
        (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      ∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3) := by
  exact exists_source_physical_blocks A
    (fun r ↦ quarticBlockComparisonPrice (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (L r))
    (fun r ↦ quarticBlockVelocityPrice (K r))

/-- The source is needed at a real incoming state of the endpoint system.
The seed amplitude is separately retained from the analytical allowance. -/
def EndpointCorrectionSourceReader (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (g : MetricData)
    (Fstar : M → V) (μ L α h : ℝ) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p →
    p.amplitude ≤ h → p.amplitude ≤ finiteExitCap A B analytic ρ hρ r → ‖p.low A c s‖ ≤ ρ →
    PhysicalCorrectionSourceAt A c s B.block g Fstar μ L α ρ r p

section Tail

variable [CompactSpace M] [T2Space M]

/-- Intersect two paid future schedules and retain the initial allowance.
The index-zero source condition follows from the actual seed bound, not
from an incorrect equality of the endpoint and coefficient allowances. -/
theorem exists_joint_endpoint_source_tail (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (g : MetricData)
    (Fstar : M → V) (smooth : ContMDiff IM IV ∞ Fstar) (μ L α : ℝ)
    (initial sourceCap : ℕ → ℝ) (initialPos : ∀ r, 0 < initial r) (sourcePos : ∀ r, 0 < sourceCap r)
    (ρ : ℝ) (hρ : 0 < ρ)
    (atZero : physicalUniformThreshold A B.block sourceCap ρ hρ 0 =
      installedQuarticAmplitude A B initial ρ hρ)
    (source : PhysicalCorrectionSourceClass A c s hs B.block g Fstar μ L α sourceCap ρ hρ) :
    ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
      analytic 0 = initial 0 ∧
      installedQuarticAmplitude A B analytic ρ hρ = installedQuarticAmplitude A B initial ρ hρ ∧
      EndpointReferenceTable A B c s Fstar analytic ρ hρ ∧
      EndpointCorrectionSourceReader A B c s hs g Fstar μ L α
        (installedQuarticAmplitude A B initial ρ hρ) analytic ρ hρ := by
  obtain ⟨refCap,refPos,refZero,refSmall,_,refTable⟩ :=
    exists_refined_endpoint_reference_tail A B c s Fstar smooth initial initialPos ρ hρ
  let analytic := fun r : ℕ ↦ if r = 0 then refCap r else min (refCap r) (sourceCap r)
  have same : analytic 0 = initial 0 := by simpa only [analytic,if_pos rfl] using refZero
  have toRef (r : ℕ) : analytic r ≤ refCap r := by
    by_cases hr : r = 0 <;> simp [analytic,hr]
  refine ⟨analytic,?_,same,installedQuarticAmplitude_initial_congr A B analytic initial ρ hρ same,?_,?_⟩
  · intro r
    refine ⟨?_,(toRef r).trans (refSmall r)⟩
    by_cases hr : r = 0
    · simpa only [analytic,hr,if_pos rfl] using refPos 0
    · simpa only [analytic,if_neg hr] using lt_min (refPos r) (sourcePos r)
  · intro r h u hh paid hu hu1 i j hj grade z hz
    exact refTable r h u hh (paid.trans (finiteExitCap_mono A B analytic refCap ρ hρ toRef (r+1)))
      hu hu1 i j hj grade z hz
  · intro r p standard initialBound entry low
    apply source r p standard _ low
    by_cases hr : r = 0
    · subst r
      rw [atZero]
      exact initialBound
    · have toSource : analytic r ≤ sourceCap r := by
        simpa only [analytic,if_neg hr] using min_le_right (refCap r) (sourceCap r)
      exact entry.trans ((finiteExitCap_le_uniform A B analytic ρ hρ r).trans
        (min_le_min toSource le_rfl))

/-- The stronger source class is paid before the installation. Its raw
rows and finite quarters concern the original graph and the complete
increments of that same path. Neither the terminal map nor h₀ is reset. -/
theorem exists_prepaid_endpoint_correction_source (g : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (hA : ∀ i z, |A.cutoff i z| ≤ 1) (R : ℝ) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ radius → ∀ B : PhysicalTransferBlocks A,
      ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (request : ℕ → ℝ) (requestPos : ∀ r, 0 < request r),
      let initial := weightInitialAllowance request firstCap
      let h := installedQuarticAmplitude A B initial ρ hρ
      (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
      (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) →
      ∀ (raw : M → V) (hraw : ContMDiff IM IV ∞ raw) (allowance : ℝ)
        (T : QuarticInstallationPath A g raw (B.block 0).grade h allowance),
      NativeReferenceSecondThird A T.c T.s R (T.F T.m) →
      NativeSourcePositiveJets A raw T.μ h ((B.block 1).grade+4) T.s →
      (∀ i < T.m, ∀ a, ∀ z ∈ A.observationSet T.c T.s a, ∀ j, 2 ≤ j → j ≤ (B.block 1).grade+3 →
        (h^(B.block 0).ε)^(j-1) * ‖iteratedFDeriv ℝ (j+1)
          (T.terminalIncrement i ∘ ((A.nativeCharts T.c T.s a).symm : X → M)) z‖ ≤
          referenceJetStageQuarter T.m 1) →
      ∃ analytic : ℕ → ℝ, (∀ r, 0 < analytic r ∧ analytic r ≤ initial r) ∧
        analytic 0 = initial 0 ∧ installedQuarticAmplitude A B analytic ρ hρ = h ∧
        EndpointReferenceTable A B T.c T.s (T.F T.m) analytic ρ hρ ∧
        EndpointCorrectionSourceReader A B T.c T.s T.scale_le_one g (T.F T.m) T.μ L α h analytic ρ hρ := by
  obtain ⟨L,α,radius,hL,hα,hrad,h1,quote⟩ := exists_prepaid_physicalCorrectionSource A hA g R
  refine ⟨L,α,radius,hL,hα,hrad,h1,?_⟩
  intro ρ hρ within B
  obtain ⟨firstCap,hf,makeSource⟩ := quote ρ hρ within (B.block 0) (B.block 1).grade
  refine ⟨firstCap,hf,?_⟩
  intro request requestPos initial h increasing observations raw hraw allowance T lowRows rawRows stageRows
  have positive : ∀ r, 0 < initial r := weightInitialAllowance_pos requestPos hf
  let original := finiteExitCap A B initial ρ hρ
  have originalPos (r : ℕ) : 0 < original r :=
    (finiteExitCap_spec A B T.c T.s T.scale_le_one initial positive ρ hρ r).1
  have originalSmall : original 0 ≤ firstCap :=
    ((finiteExitCap_le_uniform A B initial ρ hρ 0).trans (min_le_left _ _)).trans (min_le_right _ _)
  have firstSmooth : ContMDiff IM IV ∞ (T.F 0) := by rw [T.first]; exact hraw
  have start := T.standard_entrance_of_jets positive hraw
  have policy := physicalInitialAmplitude_spec A B.block original ρ hρ originalPos
  have paidRaw : NativeSourcePositiveJets A (T.F 0) T.μ h ((B.block 1).grade+4) T.s := by
    rw [T.first]
    exact rawRows
  have chosen := makeSource original originalPos originalSmall B.block rfl rfl increasing observations
    T.c T.s T.scale_le_one T.F T.terminalIncrement (fun _ ↦ 1) T.m
    (fun i _ ↦ T.terminalIncrement_step i) firstSmooth (T.terminalIncrement_smooth hraw)
    lowRows T.μ T.μ_pos T.μ_le_one
  obtain ⟨sourceCap,sourcePaid,_,sourceZero,_,_,sourceClass⟩ := chosen paidRaw stageRows
    ⟨start.1,start.2.1,start.2.2.1,policy.2.2,start.2.2.2.2⟩
  exact exists_joint_endpoint_source_tail A B T.c T.s T.scale_le_one g (T.F T.m)
    (T.smooth_terminal hraw) T.μ L α initial sourceCap positive (fun r ↦ (sourcePaid r).1)
    ρ hρ sourceZero sourceClass

end Tail

section Reached

/-- A finite recorded history already fixes the amplitude, before the
next correction is selected. Staying in the same block also decays it. -/
theorem reached_weight_amplitude_le_initial {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ}
    {record : ℕ → State → State → Prop} {r : ℕ} {p : State}
    (chain : (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ).Reached record (PhysicalIterationState.first h hp hsmall) r p) :
    p.amplitude ≤ h := by
  let «D» := finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β (finiteExitCap A B analytic ρ hρ) ρ
  obtain ⟨j,_,power⟩ := LocalCorrectionSystem.Reached.amplitude_power
    (start := PhysicalIterationState.first h hp hsmall) hp.le
    (fun r p q op ↦ (show PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ r p q from op).amplitude) chain
  change p.amplitude = h^((65/32 : ℝ)^j) at power
  rw [power]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65/32) : 1 ≤ (65/32 : ℝ)^j)

theorem EndpointCorrectionSourceReader.on_reached {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {L α : ℝ}
    (reader : EndpointCorrectionSourceReader A B c s hs g Fstar μ L α h analytic ρ hρ)
    {record : ℕ → State → State → Prop} {r : ℕ} {p : State}
    (chain : (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ).Reached record (PhysicalIterationState.first h hp hsmall) r p)
    (standard : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) (low : ‖p.low A c s‖ ≤ ρ) :
    PhysicalCorrectionSourceAt A c s B.block g Fstar μ L α ρ r p :=
  reader r p standard (reached_weight_amplitude_le_initial chain) entry low

/-- Every executed edge uses the same source as its recorded physical
position and amplitude. No hypothetical successor is used in this read. -/
theorem EndpointCorrectionSourceReader.on_run {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {L α : ℝ}
    (reader : EndpointCorrectionSourceReader A B c s hs g Fstar μ L α h analytic ρ hρ)
    (H : AttainedLocalRun (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ) (finiteExitCap A B analytic ρ hρ) ρ
      (PhysicalIterationState.first h hp hsmall)) (j : ℕ) :
    PhysicalCorrectionSourceAt A c s B.block g Fstar μ L α ρ (stageIndex H.entry j) (H.state j) := by
  have edge : PhysicalFiniteStep A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ (stageIndex H.entry j) (H.state j) (H.state (j+1)) := H.edge j
  have amplitude := amplitude_closed_form (fun k ↦ (H.state k).amplitude)
    (H.state 0).positive H.next j
  rw [H.initial] at amplitude
  change (H.state j).amplitude = h ^ ((65/32 : ℝ)^j) at amplitude
  have small : (H.state j).amplitude ≤ h := by
    rw [amplitude]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp hsmall.le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 65/32) : 1 ≤ (65/32 : ℝ)^j)
  exact reader _ _ edge.input small edge.entry edge.low.le

/-- The source tables refer to the very pair used for the finite weight
solve: m+3 derivatives of the original demand and first array, m+4 of
the comparison position, together with the actual immersion and low jets. -/
theorem EndpointCorrectionSourceReader.native_on_reached {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {L α : ℝ}
    (reader : EndpointCorrectionSourceReader A B c s hs g Fstar μ L α h analytic ρ hρ)
    {record : ℕ → State → State → Prop} {r : ℕ} {p : State}
    (chain : (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ).Reached record (PhysicalIterationState.first h hp hsmall) r p)
    (standard : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) (low : ‖p.low A c s‖ ≤ ρ) :
    let N := (B.block (r+1)).grade+3
    let w := p.width*p.amplitude^(B.block r).ε
    let σ := (s : ℝ)*μ
    let demand := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let pair := smoothedCorrectionPair (B.block r).grade w G.part G.chart G.cutoff p.position demand
    let Fbar := installedPosition Fstar pair.1 σ
    ContMDiff IM IV ∞ Fbar ∧ (∀ x, Function.Injective (mfderiv IM IV Fbar x)) ∧
      ∀ i z, z ∈ A.observationSet c s i →
        let f := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
        let J := fderiv ℝ f
        J z ∈ Installation.FirstJetClass.firstJets L α ∧
        (∀ j ≤ 2, ‖iteratedFDeriv ℝ j J z‖ ≤ L) ∧
        (∀ j : ℕ, 2 ≤ j → j ≤ N → w^(j-1)*‖iteratedFDeriv ℝ j J z‖ ≤ 1) ∧
        (∀ k : ℕ, 3 ≤ k → k ≤ N+1 → w^(k-2)*‖iteratedFDeriv ℝ k f z‖ ≤ 1) ∧
        ∀ k ≤ N, w^k*‖iteratedFDeriv ℝ k
          (fun y ↦ chartComparisonDemand p.amplitude (G.chart i) pair.2 y) z‖ ≤
          p.amplitude*exitGainPrice (n := n) (B.block r) N ρ :=
  (reader.on_reached chain standard entry low).native_source hs

/-- The actual positive jets of the global map s⁻¹Fbar, which the packet
constructor sees, equal those of the centred native comparison. Thus
recentering does not silently introduce a second reference map. -/
theorem EndpointCorrectionSourceReader.global_on_reached {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {L α : ℝ}
    (reader : EndpointCorrectionSourceReader A B c s hs g Fstar μ L α h analytic ρ hρ)
    {record : ℕ → State → State → Prop} {r : ℕ} {p : State}
    (chain : (finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β
      (finiteExitCap A B analytic ρ hρ) ρ).Reached record (PhysicalIterationState.first h hp hsmall) r p)
    (standard : PhysicalIterationStandard A c s hs B.block g Fstar ((s : ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap A B analytic ρ hρ r) (low : ‖p.low A c s‖ ≤ ρ) :
    let N := (B.block (r+1)).grade+3
    let w := p.width*p.amplitude^(B.block r).ε
    let σ := (s : ℝ)*μ
    let demand := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let pair := smoothedCorrectionPair (B.block r).grade w G.part G.chart G.cutoff p.position demand
    let Fbar := installedPosition Fstar pair.1 σ
    let Ghat := (s : ℝ)⁻¹ • Fbar
    ∀ i z, z ∈ A.observationSet c s i →
      let localG := Ghat ∘ ((G.chart i).symm : X → M)
      let centered := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      (∀ k : ℕ, 0 < k → iteratedFDeriv ℝ k localG z = iteratedFDeriv ℝ k centered z) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k localG z‖ ≤ L) ∧
      ∀ k : ℕ, 3 ≤ k → k ≤ N+1 → w^(k-2)*‖iteratedFDeriv ℝ k localG z‖ ≤ 1 :=
  (reader.on_reached chain standard entry low).global_comparison_jets hs

/-- Give the stronger source to each real finite solve, then use the
existing recorded continuation without changing its four chosen weights. -/
theorem reachable_weight_supply_of_correction_source {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
    {g : MetricData} {Fstar : M → V} {μ ρ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {hρ : 0 < ρ} {analytic β : ℕ → ℝ} {L α : ℝ}
    (reader : EndpointCorrectionSourceReader A B c s hs g Fstar μ L α h analytic ρ hρ)
    (K Vfee : ℕ → Fin 4 → ℝ≥0)
    (produce : let cap := finiteExitCap A B analytic ρ hρ
      let «D» := finiteExitSystem A c s hs B.block g Fstar ((s : ℝ)*μ) β cap ρ
      let record := ExecutedQuarticWeights A c s hs B.block g Fstar ((s : ℝ)*μ) K Vfee β
      ∀ r p, «D».Reached record (PhysicalIterationState.first h hp hsmall) r p → «D».standard r p →
        p.amplitude ≤ cap r → ‖p.low A c s‖ < ρ →
        PhysicalCorrectionSourceAt A c s B.block g Fstar μ L α ρ r p →
        ∃ selected, PhysicalQuarticComponentSolves A c s hs B.block g Fstar ((s : ℝ)*μ)
          r (β r) p (K r) (Vfee r) selected) :
    ReachableQuarticComponentSupply A c s hs B.block g Fstar ((s : ℝ)*μ) K Vfee β
      (finiteExitCap A B analytic ρ hρ) ρ (PhysicalIterationState.first h hp hsmall) := by
  intro r p chain standard entry low
  exact produce r p chain standard entry low (reader.on_reached chain standard entry low.le)

end Reached

/-- The fixed-scale series endpoint with its stronger source observations
retained in the result of the block election. The installer and all four
finite solvers therefore see the exact same chosen blocks. -/
def SourceFixedScaleQuarticEndpoint (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M)
    (price : ℝ) : Prop :=
  ∀ {a : ℕ} (P : V →L[ℝ] E a) {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖P‖*price)*reserve < cb ∧ 2*((‖P‖*price)*reserve) < db ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : PhysicalTransferBlocks A,
        QuarticBlockPrices B comparison velocity ∧
        (∀ r, CorrectionSourceObservation A (B.block r) ((B.block (r+1)).grade+3)) ∧
        ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ reserve →
        ∀ (analytic β : ℕ → ℝ), (∀ r, 0 < analytic r) → (∀ r, 0 ≤ β r) →
          (∀ r, 2*β r ≤ blockExponent r/4096) →
        ∀ (Fstar : M → V), ContMDiff IM IV ∞ Fstar →
        ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (μ : ℝ), 0 < μ → μ ≤ 1 →
        ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
          let σ := (s : ℝ)*μ
          let cap := finiteExitCap A B analytic ρ hρ
          let start := PhysicalIterationState.first (n := n) (M := M) h hp hsmall
          PhysicalIterationStandard A c s hs B.block g Fstar σ 0 start → h ≤ cap 0 →
          QuarticReturnAvailable A c s hs B.block g Fstar σ β cap ρ →
          letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
          Reference.Draft.heightMargins (P ∘ Fstar) (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
          FixedScaleQuarticResult A B.block g Fstar c s hs μ β cap ρ h hp hsmall

/-- Apply the existing physical series assembly to this stronger block
family. The final map is the original installed map plus its actual series
of increments; all four clauses concern that one critical-dimensional map. -/
theorem exists_source_fixed_scale_quartic_endpoint [CompactSpace M] [T2Space M]
    (g auxiliary : MetricData) (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i z, |A.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧ SourceFixedScaleQuarticEndpoint g auxiliary A price := by
  obtain ⟨price,hprice,uniform⟩ := exists_uniform_local_physical_pair_series.{u,v} g auxiliary A
  refine ⟨price,hprice,?_⟩
  intro a P cb db hcb hdb
  obtain ⟨reserve,hr,hc,hv,use⟩ := uniform P hcb hdb
  refine ⟨reserve,hr,hc,hv,?_⟩
  intro comparison velocity
  obtain ⟨B,chosen,observed⟩ := exists_source_physical_blocks A comparison velocity
  have grades := fun r ↦ (chosen r).1
  have increasing (r : ℕ) : (B.block r).grade ≤ (B.block (r+1)).grade := by
    rw [grades r,grades (r+1)]
    exact physicalOutputGrade_mono r
  refine ⟨B,chosen,observed,?_⟩
  intro ρ hρ within analytic β positive hβ₀ hβ Fstar hF c s hs μ hμ hμ1 h hp hsmall
    σ cap start standard entry produce
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height
  let «D» := finiteExitSystem A c s hs B.block g Fstar σ β cap ρ
  let allowance := physicalUniformThreshold A B.block analytic ρ hρ
  have continuation := finiteExitContinuation_of_quartic A hA B grades (fun r ↦ (chosen r).2.1)
    c s hs (fun r i z hz ↦ (observed r c s hs i z hz).lower_grade (by omega))
    g Fstar hF σ (mul_pos s.property hμ).ne' analytic β positive hβ₀ hβ ρ hρ produce
  have edges (r : ℕ) (p q : State) (op : «D».raw r p q) :
      Nonempty (LocalPhysicalPairEdge A (B.block r) g Fstar ((s : ℝ) • p.position)
        ((s : ℝ) • q.position) ((s : ℝ) • p.move q) r c s hs μ p.amplitude (B.block r).velocityPrice (β r)) := by
    have paid := physicalPairBounds_of_finite_step A g c s hs B.block Fstar hF μ hμ β cap ρ r p q
      (increasing r) op
    exact ⟨physicalPairEdge_of_finite_return op grades (chosen r).2.1 (hβ₀ r) (hβ r) paid.1 paid.2⟩
  have reference : «D».position start = «D».reference := PhysicalIterationState.first_low A c s h hp hsmall
  have smoothStart : ContMDiff IM IV ∞ ((s : ℝ) • start.position) := by
    change ContMDiff IM IV ∞ ((s : ℝ) • (0 : M → V))
    rw [smul_zero]
    exact contMDiff_const
  have initialHeight : Reference.Draft.heightMargins
      (fun x ↦ P (installedPosition Fstar ((s : ℝ) • start.position) μ x))
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db := by
    have same : (fun x ↦ P (installedPosition Fstar ((s : ℝ) • start.position) μ x)) =
        P ∘ Fstar := by
      funext x
      simp [start, PhysicalIterationState.first, installedPosition]
    rw [same]
    exact height
  obtain ⟨H,witness⟩ := use B State (A.JetSpace c s 0 3 V) ρ hρ within «D» allowance β
    (fun r ↦ (physicalUniformThreshold_spec A B.block analytic ρ hρ positive r).1) hβ₀ hβ c s hs μ hμ hμ1
    start standard hp hsmall entry reference continuation Fstar (fun p ↦ (s : ℝ) • p.position)
    (fun _ p q ↦ (s : ℝ) • p.move q) hF smoothStart edges initialHeight
  refine ⟨H,?_⟩
  rwa [physicalSeries_first_eq_installedQuarticSeries H Fstar s μ] at witness

end CriticalEmbedding.Endpoint
