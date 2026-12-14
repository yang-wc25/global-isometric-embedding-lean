import CriticalEmbedding.Feedback.SpatialBookPrefix
import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars
import CriticalEmbedding.Convergence.PhysicalCommonMaterialPurchase

/-! Reserve all three spectral radii, the two physical bands and the
normalized fourth coefficient before installing the map. The mesh and
stencil are selected on the same standard state, for its own original
metric, map, scale, width and amplitude. -/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

variable {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)

/-- Price the fourth Gram tensor at its actual receiving order.
Only this stage's inverse rates and seed enter the original atlas book. -/
def installedSpatialGramRate
    (ag : BufferedScalarAtlas «ι» n M) (geometry : MixedPriceGeometry ag)
    (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts) : ForcingSeedRate :=
  let d := nativeGridFeedbackDepth n r
  let Q := cost.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  let R := fun i : Fin 3 ↦ (MaterialGridKernelCosts.rates basis (inverse i)).buffered
  let book := prepaidGridBook (κ:=ℕ ⊕ ℕ) («ι»:=«ι») (q:=q) (M:=M)
    j dual basis m d R Q (nativeGridCountRate «ι» n)
  quarticGramSeedRate (quarticFeedbackSourceOrder m d 2) (book.2 0) (book.2 1) (book.2 2) 2

/-- Elect both the requested price and the unit price before the failure. -/
def installedSpatialGramLimit (r : ℕ) (rate : ForcingSeedRate) (target : ℝ)
    (positive : 0 < target) : {x : ℝ // 0 < x} :=
  ⟨fixedSourceThreshold (rate.coefficient:ℝ) (blockExponent r/64) (min target 1),
    (fixedSourceThreshold_spec rate.coefficient.property
      (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 64)) (lt_min positive zero_lt_one)).1⟩

theorem installedSpatialGramLimit_spec (r : ℕ) (rate : ForcingSeedRate) (target : ℝ)
    (positive : 0 < target) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (installedSpatialGramLimit r rate target positive:ℝ)) :
    (rate.coefficient:ℝ)*h^(blockExponent r/64) ≤ min target 1 := by
  have gain : 0 < blockExponent r/64 := div_pos (blockExponent_pos r) (by norm_num)
  have buy := fixedSourceThreshold_spec rate.coefficient.property gain (lt_min positive zero_lt_one)
  simpa only [one_mul,pow_one,mul_comm] using
    buy.2.2 h 1 hp small zero_lt_one le_rfl 1 le_rfl
      (rate.coefficient:ℝ) rate.coefficient.property le_rfl

/-- The common determinant price may be smaller than one. Pay its
exact value before installing the map, so that the unchanged mesh fits
the phase collar even in that case. -/
def installedSpatialCollarLimit {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (cost : NativeGridSeedCosts) : {t : ℝ // 0 < t} :=
  let C := commonMaterialDeterminantPrice cost.determinant
  ⟨(C:ℝ)^(1/P.detLoss),Real.rpow_pos_of_pos C.2 _⟩

theorem installedSpatialCollarLimit_spec {r : ℕ} (P : PhysicalFeedbackParameters n r)
    (cost : NativeGridSeedCosts) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (installedSpatialCollarLimit P cost:ℝ)) :
    h^P.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant:ℝ)*1 := by
  let C := commonMaterialDeterminantPrice cost.determinant
  have hd : 0 < P.detLoss :=
    add_pos_of_pos_of_nonneg P.eta_pos (mul_nonneg (by positivity) P.beta_pos.le)
  have paid : h^P.detLoss ≤ ((C:ℝ)^(1/P.detLoss))^P.detLoss :=
    Real.rpow_le_rpow hp.le small hd.le
  rw [← Real.rpow_mul C.2.le,div_mul_cancel₀ _ hd.ne',Real.rpow_one] at paid
  exact paid.trans_eq (mul_one _).symm

/-- The same threshold pays either band against any of the three
determinant prices. It is independent of the map, origins and budget. -/
def fundedBandLimit (r : ℕ) (cost : NativeGridSeedCosts) (tol : {v : ℝ // 0 < v}) :
    {v : ℝ // 0 < v} :=
  let D₀ := commonMaterialDeterminantPrice cost.determinant
  ⟨fixedSourceThreshold (D₀:ℝ) (physicalFeedbackGain r) (tol:ℝ),
    (fixedSourceThreshold_spec D₀.2.le (physicalFeedbackGain_pos r) tol.2).1⟩

theorem fundedBandLimit_spec (r : ℕ) (cost : NativeGridSeedCosts)
    (tol : {v : ℝ // 0 < v}) {h : ℝ} (hp : 0 < h)
    (small : h ≤ (fundedBandLimit r cost tol:ℝ)) :
    (commonMaterialDeterminantPrice cost.determinant:ℝ)*h^physicalFeedbackGain r ≤ (tol:ℝ) := by
  let C := commonMaterialDeterminantPrice cost.determinant
  have fee := (fixedSourceThreshold_spec C.2.le (physicalFeedbackGain_pos r) tol.2).2.2
    h 1 hp small zero_lt_one le_rfl 1 le_rfl (C:ℝ) C.2.le le_rfl
  rw [one_mul,pow_one,mul_comm] at fee
  exact fee

#print axioms installedSpatialGramRate
#print axioms installedSpatialGramLimit
#print axioms installedSpatialGramLimit_spec
#print axioms installedSpatialCollarLimit
#print axioms installedSpatialCollarLimit_spec
#print axioms fundedBandLimit
#print axioms fundedBandLimit_spec

end CriticalEmbedding.Convergence

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Convergence Convergence.Smoothing Installation
open Correction.Phase1
universe u

/-- A unit determinant and zero centre error give an upper bound on
the chosen kernel radius, even for a noncanonical choice. -/
private theorem funded_spectral_le
    {n : ℕ} {S F J : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F)
    (C : MaterialGridKernelCosts) (R : MixedInverseRates)
    {t : ℝ} (ht : 0 < t) (paid : t⁻¹ ≤ (C.hessian:ℝ)) :
    (C.spectralFraction j dual basis R : ℝ) ≤ t := by
  let w := C.spectralFraction j dual basis R
  have h := C.spectralFraction_spec j dual basis R (Δ:=1) (r:=(w:ℝ)) (err:=0)
    zero_lt_one le_rfl w.2.le (by rw [mul_one]) (by rw [mul_one]; exact w.2.le)
  have unit : 0 + 4*((C.hessian:ℝ)+1)*(w:ℝ) ≤ 1 := h.2.1
  have upper : t⁻¹ ≤ 4*((C.hessian:ℝ)+1) := by
    linarith only [paid, C.hessian.property]
  have hmul := (mul_le_mul_of_nonneg_right upper w.2.le).trans
    (show 4*((C.hessian:ℝ)+1)*(w:ℝ) ≤ 1 by simpa only [zero_add] using unit)
  exact ((inv_mul_le_iff₀ ht).mp hmul).trans_eq (mul_one _)

def SpatialGridPriceBook.fundedFraction
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (plan : SpatialGridPriceBook) (r : ℕ) :
    {v : ℝ // 0 < v} :=
  let common := commonMaterialSpectralFraction
    (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i))
  let spectral := (⟨min 1 (common:ℝ),lt_min zero_lt_one common.2⟩ : {v : ℝ // 0 < v})
  let collared := (⟨min (spectral:ℝ) ((collar.radius:ℝ)/2),
    lt_min spectral.2 (half_pos collar.radius.2)⟩ : {v : ℝ // 0 < v})
  materialGridFraction n ⟨ag.radius,ag.radius_pos⟩ collared
    (commonMaterialDeterminantPrice (plan.seed r).determinant)

def SpatialGridPriceBook.fundedCap
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (plan : SpatialGridPriceBook) (r : ℕ) : ℝ :=
  pricedGridAmplitudeCap (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r
    (Convergence.Checks.outputGrade (blockExponent (r+1)))
    (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
    (SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r)

theorem SpatialGridPriceBook.fundedCap_pos
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (plan : SpatialGridPriceBook) (r : ℕ) :
    0 < SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan r :=
  (pricedGridAmplitudeCap_spec (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r
    (Convergence.Checks.outputGrade (blockExponent (r+1)))
    (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
    (SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r)).1

private theorem funded_entry_le (r : ℕ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (w : {v : ℝ // 0 < v}) (small : (w:ℝ) ≤ t ^ physicalFeedbackGain r)
    (entry : a ≤ physicalFeedbackEntryCap r (w:ℝ)⁻¹ 1) : a ≤ t := by
  have pay := ((physicalFeedbackEntryCap_spec (r:=r) (inv_pos.mpr w.property)
    (le_refl (1:ℝ))).2.2 a ha entry).2
  have pow : a ^ physicalFeedbackGain r ≤ (w:ℝ) :=
    ((inv_mul_le_iff₀ w.property).mp pay).trans_eq (mul_one _)
  by_contra! lt
  exact (not_lt_of_ge (pow.trans small)) (Real.rpow_lt_rpow ht.le lt (physicalFeedbackGain_pos r))

/-- Reserve any positive stage thresholds before installation. Only the
Hessian allowance changes. The block prices, sampling parameters,
executed weights and history types stay definitionally unchanged.
The chosen spectral radii need not be monotone. -/
theorem SpatialGridPriceBook.exists_funded_kernel
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (plan : SpatialGridPriceBook)
    (limit : ℕ → ℝ) (pos : ∀ r, 0 < limit r) :
    ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
      (∀ r i, (kernel r i).angles = (plan.kernel r i).angles ∧
        (kernel r i).rowSlope = (plan.kernel r i).rowSlope ∧
        (plan.kernel r i).hessian ≤ (kernel r i).hessian) ∧
      ∀ r, SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar {plan with kernel := kernel} r ≤ min (SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan r) (limit r) := by
  let target := fun r ↦ min (SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan r) (limit r)
  have hp (r : ℕ) : 0 < target r := lt_min
    (SpatialGridPriceBook.fundedCap_pos (q:=q) j dual basis ag geometry collar plan r) (pos r)
  let den := fun r ↦ (Real.sqrt (n:ℝ)+1) *
    (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)
  have hd (r : ℕ) : 0 < den r :=
    mul_pos (by positivity) (commonMaterialDeterminantPrice (plan.seed r).determinant).property
  let bound := fun r ↦ target r ^ physicalFeedbackGain r * den r
  have hb (r : ℕ) : 0 < bound r := mul_pos (Real.rpow_pos_of_pos (hp r) _) (hd r)
  let kernel := fun r i ↦ { plan.kernel r i with
    hessian := max (plan.kernel r i).hessian ((bound r)⁻¹).toNNReal }
  refine ⟨kernel,fun _ _ ↦ ⟨rfl,rfl,le_max_left _ _⟩,?_⟩
  intro r
  let nextPlan := {plan with kernel := kernel}
  let frac := SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar nextPlan r
  let spec := fun i ↦ (kernel r i).spectralFraction j dual basis (plan.inverse r i)
  let common := commonMaterialSpectralFraction spec
  have increased : ((bound r)⁻¹).toNNReal ≤ (kernel r 0).hessian := le_max_right _ _
  have paid : (bound r)⁻¹ ≤ ((kernel r 0).hessian:ℝ) :=
    (Real.le_coe_toNNReal _).trans increased
  have price : (spec 0:ℝ) ≤ bound r :=
    funded_spectral_le j dual basis (kernel r 0) (plan.inverse r 0) (hb r) paid
  have small : (frac:ℝ) ≤ target r ^ physicalFeedbackGain r := by
    have grid : (frac:ℝ) ≤ min (min 1 (common:ℝ)) ((collar.radius:ℝ)/2) / den r :=
      (min_le_right _ _).trans (min_le_right _ _)
    apply grid.trans
    apply (div_le_iff₀ (hd r)).mpr
    exact (min_le_left _ _).trans ((min_le_right _ _).trans
      ((commonMaterialSpectralFraction_le spec 0).trans price))
  exact funded_entry_le r
    (SpatialGridPriceBook.fundedCap_pos (q:=q) j dual basis ag geometry collar nextPlan r)
    (hp r) frac small (min_le_left _ _)

namespace SpatialGridPriceBook

/-- The parameters used by the executed weights at this grade. -/
def samplingAt
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (plan : SpatialGridPriceBook) (r : ℕ) : PhysicalFeedbackParameters n r :=
  pricedGridParameters (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r
    (Convergence.Checks.outputGrade (blockExponent (r+1)))
    (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)

def fourthAt
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (plan : SpatialGridPriceBook) (r : ℕ) : ForcingSeedRate :=
  installedSpatialGramRate (q:=q) j dual basis ag geometry r
    (Convergence.Checks.outputGrade (blockExponent (r+1))) (plan.inverse r) (plan.seed r)

/-- The external allowance may already incorporate estimates from earlier
stages. A smaller kernel radius does not alter the elected losses or the
velocity tables. -/
def stageLimit
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (plan : SpatialGridPriceBook) (r : ℕ) (target allowance : {v : ℝ // 0 < v}) : {v : ℝ // 0 < v} :=
  let gram := installedSpatialGramLimit r (fourthAt (q:=q) j dual basis ag geometry plan r) target target.2
  let fit := installedSpatialCollarLimit (samplingAt (q:=q) j dual basis ag geometry plan r) (plan.seed r)
  let band := fundedBandLimit r (plan.seed r).buffered target
  ⟨min (allowance:ℝ) (min (gram:ℝ) (min (fit:ℝ) (band:ℝ))),
    lt_min allowance.2 (lt_min gram.2 (lt_min fit.2 band.2))⟩

theorem exists_funded_stage_limits
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (plan : SpatialGridPriceBook)
    (target allowance : ℕ → {v : ℝ // 0 < v}) :
    ∃ kernel : ℕ → Fin 3 → MaterialGridKernelCosts,
      (∀ r i, (kernel r i).angles = (plan.kernel r i).angles ∧
        (kernel r i).rowSlope = (plan.kernel r i).rowSlope ∧
        (plan.kernel r i).hessian ≤ (kernel r i).hessian) ∧
      ∀ r,
        let nextPlan := {plan with kernel := kernel}
        SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar nextPlan r ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan r ∧
        SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar nextPlan r ≤ (stageLimit (q:=q) j dual basis ag geometry nextPlan r (target r) (allowance r):ℝ) := by
  obtain ⟨kernel,fees,paid⟩ := exists_funded_kernel (q:=q) j dual basis ag geometry collar plan
    (fun r ↦ (stageLimit (q:=q) j dual basis ag geometry plan r (target r) (allowance r):ℝ))
    (fun r ↦ (stageLimit (q:=q) j dual basis ag geometry plan r (target r) (allowance r)).2)
  exact ⟨kernel,fees,fun r ↦ le_min_iff.mp (paid r)⟩

theorem stageLimit_spec
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag)
    (plan : SpatialGridPriceBook) (r : ℕ) (target allowance : {v : ℝ // 0 < v})
    {h : ℝ} (hp : 0 < h) (small : h ≤ (stageLimit (q:=q) j dual basis ag geometry plan r target allowance:ℝ)) :
    h ≤ allowance ∧ ((fourthAt (q:=q) j dual basis ag geometry plan r).coefficient:ℝ)*h^(blockExponent r/64) ≤ min (target:ℝ) 1 ∧
    h ≤ (installedSpatialCollarLimit (samplingAt (q:=q) j dual basis ag geometry plan r) (plan.seed r):ℝ) ∧
    h ≤ (fundedBandLimit r (plan.seed r).buffered target:ℝ) ∧
    (commonMaterialDeterminantPrice (plan.seed r).buffered.determinant:ℝ)*
      h^physicalFeedbackGain r ≤ (target:ℝ) := by
  have paid := le_min_iff.mp small
  have gram := le_min_iff.mp paid.2
  have fit := le_min_iff.mp gram.2
  exact ⟨paid.1,installedSpatialGramLimit_spec r (fourthAt (q:=q) j dual basis ag geometry plan r) target target.2 hp gram.1,
    fit.1,fit.2,fundedBandLimit_spec r (plan.seed r).buffered target hp fit.2⟩

/-- The center family can depend on the selected map and scale. The
lattice origin can even depend on the mesh. The proof uses no failed
source or special value of the prescribed metric. -/
theorem exists_funded_mesh
    {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
    (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)
    (plan : SpatialGridPriceBook) {blocks : ℕ → TransferBlock}
    {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {Fstar : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard ag c s hs blocks g Fstar σ r p)
    (exp : (blocks r).ε = blockExponent r/2048)
    (eligible : p.amplitude ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan r)
    (small : p.amplitude ≤ (installedSpatialCollarLimit (samplingAt (q:=q) j dual basis ag geometry plan r) (plan.seed r):ℝ)) :
    let P := samplingAt (q:=q) j dual basis ag geometry plan r
    let fraction := fundedFraction j dual basis ag geometry collar plan r
    ∃ b : {t : ℝ // 0 < t},
      (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks r).ε P.detLoss fraction ∧
      (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ ag.radius ∧ 2*materialGridRadius n b ≤ collar.radius ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (p.amplitude^y) ≤ b) ∧
      (∀ Δ : ℝ, p.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)*Δ →
        materialGridRadius n b ≤ (commonMaterialSpectralFraction
          (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)):ℝ)*Δ) ∧
      (∀ (i : Fin 3) (Δ : ℝ), p.amplitude^P.detLoss ≤ ((plan.seed r).determinant i:ℝ)*Δ →
        (b:ℝ) ≤ Δ ∧ materialGridRadius n b ≤
          ((plan.kernel r i).spectralFraction j dual basis (plan.inverse r i):ℝ)*Δ) ∧
      ∀ o : idx → CriticalEmbedding.E n, ∃ box : Finset (Fin n → ℤ),
        ∃ stencil : ∀ a z, z ∈ tsupport (ag.part a) →
          gridCardinalStencil (nativeChart (ag.nativeCharts c s a) (o a) b z) ⊆ box,
        (∀ z, ((physicalGridPartition ag c s o b box stencil).fintsupport z).card ≤
          Fintype.card idx*2^n) := by
  intro P fraction
  let m := Convergence.Checks.outputGrade (blockExponent (r+1))
  let raw := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let factors := fun i : Fin 3 ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)
  let common := commonMaterialSpectralFraction factors
  let spectral : {t : ℝ // 0 < t} :=
    ⟨min (min 1 (common:ℝ)) ((collar.radius:ℝ)/2),
      lt_min (lt_min zero_lt_one common.2) (half_pos collar.radius.2)⟩
  let C := commonMaterialDeterminantPrice (plan.seed r).determinant
  have price := pricedGridAmplitudeCap_spec (κ:=ℕ ⊕ ℕ) (q:=q) j dual basis ag geometry r m raw (plan.seed r) fraction
  obtain ⟨hb,one,atlas,bands,span⟩ := std.material_grid_spacing exp P spectral C
    (eligible.trans price.2.2.1)
  let b : {t : ℝ // 0 < t} :=
    ⟨physicalGridSpacing p.amplitude p.width (blocks r).ε P.detLoss fraction,hb⟩
  have phase : materialGridRadius n b ≤ (collar.radius:ℝ)/2 :=
    ((span 1 (installedSpatialCollarLimit_spec P (plan.seed r) p.positive small)).trans_eq
      (mul_one _)).trans (min_le_right _ _)
  refine ⟨b,rfl,one,atlas,by linarith only [phase],bands,?_,?_,?_⟩
  · intro Δ floor
    have pos := pos_of_mul_pos_right ((Real.rpow_pos_of_pos p.positive _).trans_le floor) C.2.le
    exact (span Δ floor).trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) pos.le)
  · intro i Δ floor
    have pos := pos_of_mul_pos_right ((Real.rpow_pos_of_pos p.positive _).trans_le floor)
      ((plan.seed r).determinant i).2.le
    have paid := span Δ (floor.trans (mul_le_mul_of_nonneg_right
      (le_commonMaterialDeterminantPrice (plan.seed r).determinant i) pos.le))
    have base : (b:ℝ) ≤ materialGridRadius n b := by
      apply le_mul_of_one_le_left b.2.le
      linarith only [Real.sqrt_nonneg (n:ℝ)]
    have slim : (spectral:ℝ) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have share : (spectral:ℝ) ≤ factors i := (min_le_left _ _).trans
      ((min_le_right _ _).trans (commonMaterialSpectralFraction_le factors i))
    exact ⟨base.trans (paid.trans (mul_le_of_le_one_left pos.le slim)),
      paid.trans (mul_le_mul_of_nonneg_right share pos.le)⟩
  intro o
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation ag c s o b
  exact ⟨box,stencil,(physicalGridPartition_spec ag c s o b box stencil).2.2.1⟩

#print axioms fundedFraction
#print axioms fundedCap
#print axioms fundedCap_pos
#print axioms exists_funded_kernel
#print axioms samplingAt
#print axioms fourthAt
#print axioms stageLimit
#print axioms exists_funded_stage_limits
#print axioms stageLimit_spec
#print axioms exists_funded_mesh

end SpatialGridPriceBook
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
