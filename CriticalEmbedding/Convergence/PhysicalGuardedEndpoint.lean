import CriticalEmbedding.Convergence.PhysicalConstructedEndpoint
import CriticalEmbedding.Convergence.PhysicalHeightReserve
import CriticalEmbedding.Convergence.PhysicalImmersionGuard
import CriticalEmbedding.Convergence.PhysicalQuarticContinuation
import CriticalEmbedding.Endpoint.ReferenceInstallationBridge

/-!
# A reference height and a quartic packet solve on the actual comparison

Choose the two height margins from the raw projected embedding, and price
the differential of the physical increments on the actual finite atlas.
The common low radius protects both installed placements, their normal
spaces and the final physical series. It is selected before the initial
amplitude. The packet producer sees the same protected comparison used
by the finite operation, with its original threshold and spatial scale.
-/

noncomputable section
open Function Set Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal ENNReal

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n a : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- Using the entire booked threshold as the finite solver's analytic cap
changes neither the threshold nor the initial amplitude. -/
theorem physicalUniformThreshold_idem (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    physicalUniformThreshold A B (physicalUniformThreshold A B analytic ρ hρ) ρ hρ =
      physicalUniformThreshold A B analytic ρ hρ := by
  funext r
  unfold physicalUniformThreshold
  exact min_eq_left (min_le_right _ _)

theorem physicalInitialAmplitude_at_uniform_cap (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock)
    (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    physicalInitialAmplitude A B (physicalUniformThreshold A B analytic ρ hρ) ρ hρ =
      physicalInitialAmplitude A B analytic ρ hρ := by
  unfold physicalInitialAmplitude
  rw [physicalUniformThreshold_idem]

/-- Clear the finite displacement existential with the one global quartic
family obtained from solving its four equations at the actual state. -/
theorem onePhysicalCorrection_of_quarticPacketSolve
    (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (β analytic : ℕ → ℝ) (ρ : ℝ)
    (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
    (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (solve : ∀ r (p : State), PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) r p →
      p.amplitude ≤ analytic r → ‖p.low A c s‖ < ρ →
      PhysicalQuarticPacketSolve A c s hs B g Fstar ((s : ℝ)*μ) r (β r) p) :
    OnePhysicalCorrection A B g Fstar c s hs μ β analytic ρ := by
  intro r p standard entry near
  have hm : (B r).grade ≤ (B (r+1)).grade := by
    rw [grades r,grades (r+1)]
    exact physicalOutputGrade_mono r
  exact physicalCorrection_of_quarticPackets A c s hs B g Fstar ((s : ℝ)*μ)
    hstar (mul_pos s.property hμ).ne' r (β r) (hβ r) hm p (solve r p standard entry near)

/-- At the point of solving the four equations, the row and height guards
are for the same actual raw map and the smoothed placement of the same pair.
Both use the dimensionless position with its physical multiplier `s*μ`. -/
def GuardedPhysicalQuarticPackets (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (μ : ℝ) (β threshold : ℕ → ℝ)
    (ρ upper floor : ℝ) (project : Y →L[ℝ] E a) (d : M → M → ℝ) (cb db : ℝ) : Prop :=
  ∀ r (p : State), PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) r p →
    p.amplitude ≤ threshold r → ‖p.low A c s‖ < ρ →
    let σ := (s : ℝ)*μ
    let D := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade (p.width*p.amplitude^(B r).ε) G.part G.chart G.cutoff p.position D
    PhysicalImmersionGuard A c s μ upper floor Fstar p.position →
    PhysicalImmersionGuard A c s μ upper floor Fstar Q.1 →
    Reference.Draft.heightMargins (project ∘ installedPosition Fstar p.position σ) d cb db →
    Reference.Draft.heightMargins (project ∘ installedPosition Fstar Q.1 σ) d cb db →
    PhysicalQuarticPacketSolve A c s hs B g Fstar σ r (β r) p

/-- For an arbitrary compact smooth source, choose raw reference margins,
finite-atlas jet floors, and one positive admissible radius before any block,
scale, terminal reference or amplitude. The actual finite installation can
spend half of each raw margin. Its endpoint is used simultaneously in the
initial error, the projected height and the protected packet solve. -/
theorem exists_guarded_quartic_physical_endpoint [CompactSpace M] [T2Space M]
    (A : BufferedScalarAtlas ι n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ cb db upper floor cap : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      0 < cap ∧ cap ≤ 1 ∧
      ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ cap →
      ∀ (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
        (heps : ∀ r, (B r).ε = blockExponent r/2048)
        (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
        (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
        (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
          (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z)
        (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (Fstar : M → Y)
        (smooth : ContMDiff IM IY ∞ Fstar)
        (installed : Endpoint.FiniteInstallationTo auxiliary H project Fstar (cb/2) (db/4))
        (relative : ∀ x v, |originalResidual g Fstar x v v| ≤ (1/2 : ℝ)*g.inner x v v),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
          BlockEntrance (PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ))
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0
            (PhysicalIterationState.first h hp hsmall) →
          GuardedPhysicalQuarticPackets A c s hs B g Fstar μ β threshold ρ upper floor project d
            ((cb/2)/2) ((db/2)/2) →
          ConstructedPhysicalEndpoint A B g Fstar c s hs μ β threshold ρ
            (PhysicalIterationState.first h hp hsmall) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let d := fun x y : M => (riemannianEDist IM x y).toReal
  obtain ⟨cb,db,raw,stay⟩ := Endpoint.exists_heightMargins_before_finite_installation auxiliary H hH injective immersion
  obtain ⟨price,hprice,assembly⟩ := exists_fixedBlock_constructed_endpoint A hA g auxiliary
  have hcb : 0 < cb/2 := half_pos raw.1
  have hdb : 0 < db/2 := half_pos raw.2.1
  obtain ⟨x,hx,hch,hsep⟩ := Endpoint.exists_projected_height_allowance
    (mul_nonneg (norm_nonneg project) hprice.le) hcb hdb
  obtain ⟨upper,floor,y,hu,hf,hy,hy1,normal⟩ := exists_uniformPhysicalImmersionGuard g A
  obtain ⟨z,hz,_,localHeight⟩ := A.exists_raw_smoothed_height_reserve auxiliary project hcb hdb
  let cap := min x (min y z)
  refine ⟨cb,db,upper,floor,cap,raw,hu,hf,lt_min hx (lt_min hy hz),
    (min_le_right _ _).trans ((min_le_left _ _).trans hy1),?_⟩
  intro ρ hρ allowed B grades heps β analytic ha hβ0 hβ c s hs observe μ hμ hμ1 Fstar smooth installed
    relative threshold h hp hsmall entrance solve
  have height : Reference.Draft.heightMargins (project ∘ Fstar) d (cb/2) (db/2) := by
    have table := stay (criticalDim n) installed.K project installed.F installed.U installed.lip installed.value
      (cb/2) (db/4) installed.rawHeight installed.step installed.regular installed.derivativeBound
      installed.valueBound installed.derivativeBudget installed.valueBudget
      (show cb/2 < cb from half_lt_self raw.1) (show 2*(db/4) < db by linarith [raw.2.1])
    simp only [installed.installed,show cb-cb/2 = cb/2 by ring,show db-2*(db/4) = db/2 by ring] at table
    dsimp only [d,Function.comp_def]
    with_unfolding_all exact table
  have budget : ‖project‖*(price*(ρ/4)) ≤ (‖project‖*price)*x := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((show ρ/4 ≤ ρ by linarith).trans (allowed.trans (min_le_left ..)))
      (mul_nonneg (norm_nonneg project) hprice.le)
  have book : physicalUniformThreshold A B threshold ρ hρ = threshold :=
    physicalUniformThreshold_idem A B analytic ρ hρ
  have hthreshold (r : ℕ) : 0 < threshold r := (physicalUniformThreshold_spec A B analytic ρ hρ ha r).1
  have operation : OnePhysicalCorrection A B g Fstar c s hs μ β threshold ρ := by
    apply onePhysicalCorrection_of_quarticPacketSolve A c s hs B g Fstar smooth μ hμ β threshold ρ grades hβ
    intro r p standard entry near
    let w := p.width*p.amplitude^(B r).ε
    let σ := (s : ℝ)*μ
    let D := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
    let Q := smoothedCorrectionPair (B r).grade w G.part G.chart G.cutoff p.position D
    have buffer := physicalUniformThreshold_buffer A B analytic ρ hρ r p.positive entry p.width_pos p.width_le_one
    have low := near.le.trans allowed
    have rows := normal Fstar smooth relative c s hs μ hμ hμ1 p.position p.smooth
      (low.trans ((min_le_right _ _).trans (min_le_left _ _))) (B r).grade w buffer.1 buffer.2.2 D
    have pair := smoothedCorrectionPair_eq_physical A c s (B r).grade buffer.1 p.position D
    have smrows : PhysicalImmersionGuard A c s μ upper floor Fstar Q.1 := by
      change PhysicalImmersionGuard A c s μ upper floor Fstar
        (smoothedCorrectionPair (B r).grade w A.part (A.nativeCharts c s) (A.nativeCutoffs c s) p.position D).1
      rw [pair]
      exact rows.2
    have pairHeight := localHeight c s hs μ hμ.le hμ1 (B r).grade w buffer.1 buffer.2.2 Fstar p.position p.smooth
      height (low.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact solve r p standard entry near rows.1 smrows pairHeight.1 pairHeight.2
  have firstPaid := assembly.of_firstEntrance B grades heps β threshold hthreshold hβ0 hβ ρ hρ c s hs
    observe μ hμ hμ1 Fstar smooth h hp hsmall (by simpa only [book] using entrance) operation project
    (budget.trans_lt hch) ((mul_le_mul_of_nonneg_left budget (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hsep) height
  rwa [book] at firstPaid

end CriticalEmbedding.Convergence
end

