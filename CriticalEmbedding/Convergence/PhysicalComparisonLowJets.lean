import CriticalEmbedding.Convergence.PhysicalComparisonFirstArray
import CriticalEmbedding.Convergence.PhysicalStressComparison

/-!
# Low first-array prices before the reference is installed

The prescribed metric and buffered atlas fix an upper first-derivative
price, a positive immersion floor and a low radius that works for every
kernel order. The terminal reference supplies its absolute native second
and third derivative bounds at the material scale of the installation.
Together these data pay all three unweighted rows of the first array of
the actual smoothed comparison at every incoming state.

The reference bound is an absolute number elected before the installation.
The statements keep its attained scale, slope and first amplitude. The
argument uses the original half-relative quadratic estimate for the first
derivative and the existing immersion guard for the smoothed displacement.
-/

noncomputable section
open Function Set Metric Manifold IsManifold Bundle GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Correction.Phase1 Smoothing

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

/-- The two absolute native rows of the given terminal reference. Both
are measured at its already attained material scale. -/
def NativeReferenceSecondThird (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (R : ℝ) (F : M → Y) : Prop :=
  ∀ a, ∀ z ∈ A.observationSet c s a,
    let f := nativePosition (F ∘ ((A.chart a).symm : X → M)) (c a) s
    ‖iteratedFDeriv ℝ 2 f z‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f z‖ ≤ R

/-- At one observed point the guard already prices the three positive
derivatives of the change. For the value of the first array it also
gives a direct operator norm bound. -/
theorem PhysicalImmersionGuardAt.firstArray_low_rows
    {d : OpenPartialHomeomorph M X} {c : X} {s : {r : ℝ // 0 < r}}
    {μ B a R : ℝ} (ha : 0 < a) (hμ1 : μ ≤ 1) {F U : M → Y} {z : X}
    (guard : PhysicalImmersionGuardAt d c s μ B a F U z)
    (source : let f := nativePosition (F ∘ (d.symm : X → M)) c s
      ‖iteratedFDeriv ℝ 2 f z‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 f z‖ ≤ R) :
    let fbar := nativePosition (installedPosition F U ((s : ℝ)*μ) ∘ (d.symm : X → M)) c s
    ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fderiv ℝ fbar) z‖ ≤ max B R + a/12 := by
  intro fbar j hj
  let f := nativePosition (F ∘ (d.symm : X → M)) c s
  by_cases zero : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero]
    exact guard.2.1.1.trans (add_le_add (le_max_left B R) le_rfl)
  have order : j+1 = 2 ∨ j+1 = 3 := by omega
  have old : ‖iteratedFDeriv ℝ (j+1) f z‖ ≤ R := by
    rcases order with h | h
    · rw [h]
      exact source.1
    · rw [h]
      exact source.2
  have changeBound := guard.1 (j+1) (by omega) (by omega)
  have scaled : μ*(a/12) ≤ a/12 := mul_le_of_le_one_left (by positivity) hμ1
  let S := iteratedFDeriv ℝ (j+1) fbar z
  let T := iteratedFDeriv ℝ (j+1) f z
  rw [norm_iteratedFDeriv_fderiv]
  calc
    ‖S‖ = ‖(S-T)+T‖ := by rw [sub_add_cancel]
    _ ≤ ‖S-T‖ + ‖T‖ := norm_add_le _ _
    _ ≤ a/12 + R := add_le_add (changeBound.trans scaled) old
    _ ≤ max B R + a/12 := by linarith only [le_max_right B R]

/-- Both first arrays, their two genuine manifold immersions, and the
three low rows of the physical comparison. The demand in its coupled
pair is the very same demand used in the displayed first array. -/
structure PhysicalComparisonLowJets (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (m : ℕ) (b μ L α : ℝ) (F W : M → Y) (D : Demand) : Prop where
  referenceImmersion : ∀ x : M, Function.Injective (mfderiv IM IY F x)
  referenceFirst : ∀ i, ∀ z ∈ A.observationSet c s i,
    fderiv ℝ (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) z ∈ firstJets L α
  comparisonSmooth :
    let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
    ContMDiff IM IY ∞ (installedPosition F pair.1 ((s : ℝ)*μ))
  comparisonImmersion :
    let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
    ∀ x : M, Function.Injective (mfderiv IM IY (installedPosition F pair.1 ((s : ℝ)*μ)) x)
  comparisonFirst : ∀ i, ∀ z ∈ A.observationSet c s i,
    physicalComparisonFirstArray A c s m b μ F W D i z ∈ firstJets L α
  array : ∀ i, ∀ z ∈ A.observationSet c s i, ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (physicalComparisonFirstArray A c s m b μ F W D i) z‖ ≤ L

/-- The reference, centers, scale and actual incoming pair are chosen
after the low-class constants. -/
def UniformPhysicalComparisonLowJets (g : Reference.Draft.Metric n M) (A : BufferedScalarAtlas ι n M)
    (R L α ρ : ℝ) : Prop :=
  ∀ (F : M → Y), ContMDiff IM IY ∞ F →
    (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
    ∀ (c : ι → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 → NativeReferenceSecondThird A c s R F →
    ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ (W : M → Y) (hW : ContMDiff IM IY ∞ W),
      ‖A.lowPosition c s W hW‖ ≤ ρ → ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius →
      ∀ D : Demand, PhysicalComparisonLowJets A c s m b μ L α F W D

/-- The metric-priced immersion guard gives an explicit low coefficient
price in its own constants. Applying its raw part at the zero displacement
recovers the first array and manifold immersion of the identical reference. -/
theorem UniformPhysicalImmersionGuard.comparisonLowJets (g : Reference.Draft.Metric n M)
    (A : BufferedScalarAtlas ι n M) {B a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ)
    (guard : UniformPhysicalImmersionGuard g A B a ρ) (R : ℝ) :
    UniformPhysicalComparisonLowJets g A R (max B R + a/12) (a-a/12) ρ := by
  intro F hF relative c s hs source μ hμ hμ1 W hW low m b hb hbuf D
  let Q := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W D
  have smoothed : PhysicalImmersionGuard A c s μ B a F Q.1 :=
    (guard F hF relative c s hs μ hμ hμ1 W hW low m b hb hbuf D).2
  have smoothZero : ContMDiff IM IY ∞ (0 : M → Y) := contMDiff_const
  have zeroLow : ‖A.lowPosition c s 0 smoothZero‖ ≤ ρ := by
    calc
      ‖A.lowPosition c s 0 smoothZero‖ = ‖(0 : A.JetSpace c s 0 3 Y)‖ :=
        congrArg (fun z : A.JetSpace c s 0 3 Y => ‖z‖) (A.lowPosition_zero c s smoothZero)
      _ = 0 := (dist_zero_left (0 : A.JetSpace c s 0 3 Y)).symm.trans (dist_self _)
      _ ≤ ρ := hρ
  have unperturbed := (guard F hF relative c s hs μ hμ hμ1 0 smoothZero zeroLow m b hb hbuf D).1
  have same : installedPosition F (0 : M → Y) ((s : ℝ)*μ) = F := by
    simp only [installedPosition,smul_zero,add_zero]
  have upper : B+a/12 ≤ max B R + a/12 := add_le_add (le_max_left B R) le_rfl
  refine ⟨?_,?_,physicalComparison_contMDiff A s μ m b F W hF hW D,smoothed.2,?_,?_⟩
  · let immersive (f : M → Y) : Prop :=
      ∀ x : M, Function.Injective (mfderiv IM IY f x)
    exact (congrArg immersive same).mp unperturbed.2
  · intro i z hz
    have raw : fderiv ℝ (nativePosition
        (installedPosition F (0 : M → Y) ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s) z ∈
        firstJets (B+a/12) (a-a/12) := (unperturbed.1 i z hz).2.1
    rw [same] at raw
    exact ⟨raw.1.trans upper,raw.2⟩
  · intro i z hz
    have first := (smoothed.1 i z hz).2.1
    exact ⟨first.1.trans upper,first.2⟩
  · intro i z hz
    exact PhysicalImmersionGuardAt.firstArray_low_rows ha hμ1 (smoothed.1 i z hz) (source i z hz)

/-- Elect the entire unweighted comparison class from the prescribed metric,
atlas and absolute reference budget before any kernel order, block family,
material scale, slope, or actual reference is chosen. -/
theorem exists_prepaid_physicalComparison_low_jets (g : Reference.Draft.Metric n M)
    (A : BufferedScalarAtlas ι n M) (R : ℝ) :
    ∃ L α ρ : ℝ, 0 < L ∧ 0 < α ∧ 0 < ρ ∧ ρ ≤ 1 ∧ UniformPhysicalComparisonLowJets g A R L α ρ := by
  obtain ⟨B,a,ρ,hB,ha,hρ,hρ1,guard⟩ := exists_uniformPhysicalImmersionGuard g A
  have positive : 0 < max B R := hB.trans_le (le_max_left _ _)
  exact ⟨max B R+a/12,a-a/12,ρ,by positivity,by linarith,hρ,hρ1,
    UniformPhysicalImmersionGuard.comparisonLowJets g A ha hρ.le guard R⟩

/-- At a scheduled state the original demand is normalized at the physical
multiplier sμ. Its paired displacement uses the current width and the
actual current kernel. The entrance threshold itself pays the buffer. -/
theorem UniformPhysicalComparisonLowJets.at_state
    {g : Reference.Draft.Metric n M} {A : BufferedScalarAtlas ι n M} {R L α ρ : ℝ}
    (guard : UniformPhysicalComparisonLowJets g A R L α ρ)
    (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (relative : ∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v)
    (c : ι → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (source : NativeReferenceSecondThird A c s R F)
    (B : ℕ → TransferBlock) (analytic : ℕ → ℝ) (radius : ℝ) (hr : 0 < radius) (hcap : radius ≤ ρ)
    (r : ℕ) (p : PhysicalIterationState (n := n) (M := M)) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (entry : p.amplitude ≤ physicalUniformThreshold A B analytic radius hr r) (low : ‖p.low A c s‖ ≤ radius) :
    let b := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let D := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
    PhysicalComparisonLowJets A c s (B r).grade b μ L α F p.position D := by
  intro b σ D
  have width := physicalUniformThreshold_buffer A B analytic radius hr r p.positive entry p.width_pos p.width_le_one
  exact guard F hF relative c s hs source μ hμ hμ1 p.position p.smooth (low.trans hcap)
    (B r).grade b width.1 width.2.2 D

end CriticalEmbedding.Convergence
end
