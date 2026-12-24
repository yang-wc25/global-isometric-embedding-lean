import CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierSource

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric Matrix Module
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

open CriticalEmbedding.Phase1
open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Stress CriticalEmbedding.Coefficients.NativeStress
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SprayComparison
open CriticalEmbedding.Coefficients.FlagStarRows.SmallEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.GlobalPolynomialEndpoint.UniformEndpoint
open CriticalEmbedding.Coefficients.AngularPolynomial
open CriticalEmbedding.Coefficients.FlagStarRows.HeldHomotopy
open CriticalEmbedding.Coefficients.FlagStarRows.KernelTransport
open CriticalEmbedding.Coefficients.FlagStarRows.FrozenNormal
open CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
open CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint
open CriticalEmbedding.Coefficients.FlagStarRows.PolynomialEndpoint
open CriticalEmbedding.Incidence CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.PhysicalRegister
open CriticalEmbedding.Incidence.FundedInventory CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.BaselineBlocks
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Incidence.ActualCopies
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.FundedInertia CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open CriticalEmbedding.Installation.TerminalMetricBudget CriticalEmbedding.Installation.FiniteInstallationFamily
open CriticalEmbedding.Installation.PulseStageMetricBudget CriticalEmbedding.Installation.TerminalShapeBudget
open scoped AtlasParameterInstances

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

universe u v

/-! ## Section 1: Wide-Body Phase Extension & Two-Register Maps -/

/-! ## Section 4: End-to-End Two-Partition Four-Stage Carrier Oracle -/

section FourStageCarrierOracle

theorem materialGridCenterMatrix_smul_det
    {n q : ℕ} {S : Type} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Basis Idx ℝ (StrongDual ℝ (E n))) (basis : Basis Idx ℝ F)
    (B : S →L[ℝ] CriticalEmbedding.E q) (frame : B.ker ≃ₗᵢ[ℝ] F)
    (c : ℝ) (ξ : StrongDual ℝ (E n)) :
    (materialGridCenterMatrix j₀ dual basis B frame (c • ξ)).det =
      c ^ Fintype.card Idx * (materialGridCenterMatrix j₀ dual basis B frame ξ).det := by
  rw [materialGridCenterMatrix_registered, materialGridCenterMatrix_registered]
  have hMat : nativeRegisteredPencilMatrix j₀ dual (fun i => (frame.symm (basis i) : S)) (c • ξ) =
      c • nativeRegisteredPencilMatrix j₀ dual (fun i => (frame.symm (basis i) : S)) ξ := by
    ext i l
    simp only [nativeRegisteredPencilMatrix, Matrix.smul_apply, smul_eq_mul,
      coordinatePencilOperator_apply, mixedStressCovector, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
  rw [hMat, Matrix.det_smul]

/-- `MaterialGridKernelCosts.rates basis` is idempotent (since `joint` depends only on `rightInverse`). -/
theorem materialGridKernelCosts_rates_idempotent
    {F Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (basis : Module.Basis Idx ℝ F) (R : MixedInverseRates) :
    MaterialGridKernelCosts.rates basis (MaterialGridKernelCosts.rates basis R) =
      MaterialGridKernelCosts.rates basis R := rfl

/-- Upgrading `rates` to `MaterialGridKernelCosts.rates basis rates` preserves `MaterialGridCarrierSource`
(none of its fields read `rates.kernel`, and `spectralFraction` reads only `rates.rightInverse`). -/
def materialGridCarrierSource_kernelRates
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual : Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J : ℕ}
    {o : L} {m : (ℕ ⊕ ℕ) →₀ ℤ} {center : E n} {rad exp Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J o m center rad exp Δ) :
    MaterialGridCarrierSource (q := q) installed j₀ dual basis
      (MaterialGridKernelCosts.rates basis rates) budget J o m center rad exp Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := src.centerCost
  spectrum := src.spectrum
  fastest := src.fastest
  phaseSmooth := src.phaseSmooth
  phaseFirst := src.phaseFirst
  hessian := src.hessian
  phaseJets := src.phaseJets
  rowSlope := src.rowSlope
  material := src.material

/-- Order monotonicity for `MaterialGridCarrierSource`: a single carrier source built at `J₂`
immediately yields a carrier source at any lower order `J₁ ≤ J₂`. -/
def materialGridCarrierSource_lower_order
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {installed : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual : Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J₁ J₂ : ℕ}
    (hJ : J₁ ≤ J₂)
    {o : L} {m : (ℕ ⊕ ℕ) →₀ ℤ} {center : E n} {rad exp Δ : ℝ}
    (src : MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J₂ o m center rad exp Δ) :
    MaterialGridCarrierSource (q := q) installed j₀ dual basis rates budget J₁ o m center rad exp Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := src.centerCost
  spectrum := src.spectrum
  fastest := src.fastest
  phaseSmooth := src.phaseSmooth
  phaseFirst := src.phaseFirst
  hessian := src.hessian
  phaseJets := fun k hk1 hk2 => src.phaseJets k hk1 (hk2.trans hJ)
  rowSlope := src.rowSlope
  material := {
    src.material with
    position := fun i hi => src.material.position i (hi.trans hJ)
    rows := fun d hd1 hd2 => src.material.rows d hd1 (hd2.trans hJ)
    frameJets := fun d hd => src.material.frameJets d (hd.trans hJ) }

/-- Support-congruence transport for `MaterialGridCarrierSource`: if `(φ₁, w₁)` and `(φ₂, w₂)` agree
on every letter in `m.support`, then a carrier source on `site.withMaterialPhases φ₁ w₁` transports
directly to `site.withMaterialPhases φ₂ w₂` (e.g. `live_both → live_L` for Band-0 words!). -/
def materialGridCarrierSource_congr_support
    {n q : ℕ} {L M : Type*} {S : Type} {BIdx F₁ : Type*}
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
    {φ₁ φ₂ : (ℕ ⊕ ℕ) → M → ℝ} {w₁ w₂ : (ℕ ⊕ ℕ) → ℝ}
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {dual : Basis BIdx ℝ (StrongDual ℝ (E n))} {basis : Basis BIdx ℝ F₁}
    {rates : MixedInverseRates} {budget : MaterialGridKernelCosts} {J : ℕ}
    {o : L} {m : (ℕ ⊕ ℕ) →₀ ℤ} {center : E n} {rad exp Δ : ℝ}
    (hEq : ∀ l ∈ m.support, φ₁ l = φ₂ l ∧ w₁ l = w₂ l)
    (src : MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₁ w₁)
      j₀ dual basis rates budget J o m center rad exp Δ) :
    MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ₂ w₂)
      j₀ dual basis rates budget J o m center rad exp Δ where
  domain := src.domain
  openDomain := src.openDomain
  readingDomain := src.readingDomain
  frame := src.frame
  strength := src.strength
  referenceBasis := src.referenceBasis
  nominal := src.nominal
  angleBound := src.angleBound
  centerCost := by
    have hCar : materialGridCenterCarrier (site.withMaterialPhases φ₂ w₂) o m exp center =
        materialGridCenterCarrier (site.withMaterialPhases φ₁ w₁) o m exp center := by
      unfold materialGridCenterCarrier
      have hFun : (fun y : E n => Complex.exp (Complex.I *
          ((∑ v ∈ m.support, (m v : ℝ) * (site.withMaterialPhases φ₂ w₂).phase o v y /
              (site.withMaterialPhases φ₂ w₂).wavelength o v : ℝ) : ℂ))) =
        (fun y : E n => Complex.exp (Complex.I *
          ((∑ v ∈ m.support, (m v : ℝ) * (site.withMaterialPhases φ₁ w₁).phase o v y /
              (site.withMaterialPhases φ₁ w₁).wavelength o v : ℝ) : ℂ))) := by
        funext y
        refine congrArg (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ))) ?_
        refine Finset.sum_congr rfl fun v hv => ?_
        have ⟨hφ, hw⟩ := hEq v hv
        simp only [MixedPhysicalSite.withMaterialPhases, hφ, hw]
      have atCenter := congrFun hFun center
      simp only [hFun, atCenter]
      rfl
    rw [hCar]
    exact src.centerCost
  spectrum := src.spectrum
  fastest := fun l hl => by
    have ⟨_, hw⟩ := hEq l hl
    simpa only [MixedPhysicalSite.withMaterialPhases, hw] using src.fastest l hl
  phaseSmooth := fun l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.phaseSmooth l hl
  phaseFirst := fun z hz l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.phaseFirst z hz l hl
  hessian := fun z hz l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.hessian z hz l hl
  phaseJets := fun k hk1 hk2 z hz l hl => by
    have ⟨hφ, _⟩ := hEq l hl
    have hP : (site.withMaterialPhases φ₂ w₂).phase o l = (site.withMaterialPhases φ₁ w₁).phase o l := by
      funext y; simp only [MixedPhysicalSite.withMaterialPhases, hφ]
    rw [hP]
    exact src.phaseJets k hk1 hk2 z hz l hl
  rowSlope := src.rowSlope
  material := src.material

end FourStageCarrierOracle
end CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
