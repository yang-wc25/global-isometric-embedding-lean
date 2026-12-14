import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget
import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-!
# Correction orders without a later reduction of the first two entries

The unweighted rows of the original installation buy the two early
comparison arrays. Only higher stages use compactness of the selected
smooth reference on an attained chart. All orders between the actual
next grade and the booked degree are available on the same state.
The demand is priced anew at each such order because its price depends
on that order.
-/

noncomputable section
open Function Set Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal
namespace CriticalEmbedding.Endpoint
open Convergence Installation Installation.FirstJetClass Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private abbrev measuredOrderFormSeminorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

attribute [local instance 2400] measuredOrderFormSeminorm

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx]
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {r : ℝ // 0 < r}

/-- The installed positive rows need no extra power of the slope to pay
the weighted higher derivatives of the unscaled comparison. -/
private theorem unscaled_installed_array (A : BufferedScalarAtlas idx n M)
    (c : idx → Model) (s : Pos) (F : M → Target) (smooth : ContMDiff IM IY ∞ F)
    (G : ℕ)
    (rows : ∀ i : idx, ∀ z ∈ A.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (F ∘ ((A.chart i).symm : Model → M)) (c i) s) z‖ ≤ 1/2)
    {w : ℝ} (positive : 0 ≤ w) (small : w ≤ 1) (i : idx) (z : Model)
    (hz : z ∈ A.observationSet c s i) (j : ℕ) (hj : 2 ≤ j) (enough : j ≤ G) :
    w^(j-1)*‖iteratedFDeriv ℝ j (fderiv ℝ (nativeReferenceMap A c s F i)) z‖ ≤ 1/2 := by
  rw [norm_iteratedFDeriv_fderiv,nativeReferenceMap_eq_centered_jet A c s F smooth i z hz
    (j+1) (by omega)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ positive small)).trans
    (rows i z hz j (by omega) enough)

/-- The common low guard depends only on the metric and atlas. The
entry of either early stage uses its own grade and requested order.
The same later prices work simultaneously for all finite exit grids,
all the indicated derivative orders, and every repeated visit. -/
theorem exists_measured_correction_purchase (A : BufferedScalarAtlas idx n M)
    (unitCutoff : ∀ i w, |A.cutoff i w| ≤ 1) (g : Reference.Draft.Metric n M) :
    ∃ L α radius : ℝ, 0 < L ∧ 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧
    ∀ (guard : ℝ) (positive : 0 < guard), guard ≤ radius →
    ∀ (B : PhysicalTransferBlocks A) (orders : ℕ → ℕ),
      (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
      (∀ r, (B.block (r+1)).grade ≤ orders r) →
      (∀ r, CorrectionSourceObservation A (B.block r) (orders r)) →
    ∃ early : ℕ → ℝ, (∀ i, 0 < early i) ∧
    ∀ (c : idx → Model) (s : Pos) (hs : (s:ℝ) ≤ 1) (F : M → Target),
    ContMDiff IM IY ∞ F → CurrentPhysicalEllipticity g F →
    ∀ G : ℕ, max 2 (max (orders 0) (orders 1)) ≤ G →
    (∀ i : idx, ∀ z ∈ A.observationSet c s i, ∀ j, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition
        (F ∘ ((A.chart i).symm : Model → M)) (c i) s) z‖ ≤ 1/2) →
    ∃ bound : ℕ → ℝ, (∀ i, 0 < bound i) ∧ (∀ i, i ≤ 1 → bound i = early i) ∧
    ∀ (grid : ℕ → ℝ) (μ : ℝ), 0 < μ → μ ≤ 1 →
    ∀ (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M)),
    PhysicalIterationStandard A c s hs B.block g F ((s:ℝ)*μ) r p →
    p.amplitude ≤ finiteExitCap A B grid guard positive r →
    p.amplitude ≤ bound r → ‖p.low A c s‖ ≤ guard →
    ∀ J : ℕ, (B.block (r+1)).grade ≤ J → J ≤ orders r →
      PhysicalCorrectionOrderAt A c s B.block g F μ L α guard r J p := by
  obtain ⟨L,α,radius,hL,hα,hr,unit,lowJets⟩ :=
    exists_prepaid_physicalComparison_low_jets g A (1/2)
  obtain ⟨_,metric,_,hm,_,elliptic⟩ := exists_standard_physical_ellipticity A g
  refine ⟨L,α,radius,hL,hα,hr,unit,?_⟩
  intro guard positive within B orders increasing enough observe
  choose C move nonnegC movePos moveOne perturb using fun r : ℕ ↦
    exists_physicalComparisonFirstArray_perturbation_cap A (B.block r).grade (orders r)
      (B.block r).ε_pos positive.le
  let early := fun r ↦ min metric (move r)
  refine ⟨early,fun r ↦ lt_min hm (movePos r),?_⟩
  intro c s hs F smooth reference G high rows
  have lowRows : NativeReferenceSecondThird A c s (1/2) F := by
    intro i z hz
    exact ⟨rows i z hz 1 le_rfl (by omega),rows i z hz 2 (by omega) (by omega)⟩
  choose late latePos lateOne estimate using fun r : ℕ ↦
    exists_physicalComparisonFirstArray_cap A c s hs F smooth (B.block r).grade (orders r)
      (B.block r).ε_pos positive.le
  let bound := fun r ↦ if r ≤ 1 then early r else min metric (late r)
  have live (r : ℕ) : 0 < bound r := by
    by_cases first : r ≤ 1
    · rw [show bound r = early r from if_pos first]
      exact lt_min hm (movePos r)
    · rw [show bound r = min metric (late r) from if_neg first]
      exact lt_min hm (latePos r)
  refine ⟨bound,live,fun _ hi ↦ if_pos hi,?_⟩
  intro grid μ hμ hμ₁ r p standard cap paid low
  have metricAt : p.amplitude ≤ metric := by
    by_cases first : r ≤ 1
    · exact paid.trans ((show bound r = early r from if_pos first).le.trans (min_le_left _ _))
    · exact paid.trans ((show bound r = min metric (late r) from if_neg first).le.trans
        (min_le_left _ _))
  have actual := (elliptic c s hs (B.block r) F p.position μ p.amplitude p.width
    hμ p.positive standard.1).2 hμ₁ metricAt
  have entered := cap.trans (finiteExitCap_le_uniform A B grid guard positive r)
  have native := entered.trans (physicalUniformThreshold_native A B.block grid guard positive c s hs r).2
  have comparison := lowJets.at_state F smooth reference.relative c s hs lowRows B.block
    grid guard positive within r p μ hμ hμ₁ entered low
  let b := p.width*p.amplitude^(B.block r).ε
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have derivatives (i : idx) (z : Model) (hz : z ∈ A.observationSet c s i)
      (j : ℕ) (hj : 2 ≤ j) (hJ : j ≤ orders r) :
      b^(j-1)*‖iteratedFDeriv ℝ j
        (physicalComparisonFirstArray A c s (B.block r).grade b μ F p.position demand i) z‖ ≤ 1 := by
    by_cases first : r ≤ 1
    · have valid : p.amplitude ≤ move r := paid.trans
        ((show bound r = early r from if_pos first).le.trans (min_le_right _ _))
      obtain ⟨bp,bs,_,read⟩ :=
        perturb r p.amplitude p.width p.positive valid p.width_pos p.width_le_one
      have grade : j ≤ G := by
        rcases (show r = 0 ∨ r = 1 by omega) with eq|eq
        · rw [eq] at hJ
          exact hJ.trans ((le_max_left _ _).trans ((le_max_right _ _).trans high))
        · rw [eq] at hJ
          exact hJ.trans ((le_max_right _ _).trans ((le_max_right _ _).trans high))
      have raw := unscaled_installed_array A c s F smooth G rows bp.le bs i z hz j hj grade
      exact (read c s hs μ hμ.le hμ₁ p.position p.smooth low).2 F smooth demand i j hj hJ z hz raw
    · have valid : p.amplitude ≤ late r := paid.trans
        ((show bound r = min metric (late r) from if_neg first).le.trans (min_le_right _ _))
      exact estimate r p.amplitude p.width p.positive valid p.width_pos p.width_le_one μ hμ.le
        hμ₁ p.position p.smooth low demand j hj hJ i z hz
  intro J above below
  refine ⟨⟨actual,comparison,?_⟩,?_⟩
  · intro i z hz
    refine ⟨?_,fun j hj hj' ↦ derivatives i z hz j hj (hj'.trans (enough r))⟩
    exact nativeComparisonDemand_high_jets A unitCutoff c s hs (B.block r)
      (B.block (r+1)).grade (increasing r) g F p.position smooth p.smooth μ p.amplitude
      p.width guard p.positive p.width_pos p.width_le_one positive.le native standard.1 low i z hz
      ((observe r c s hs i z hz).lower_grade (enough r))
  · intro i z hz
    refine ⟨fun j hj hj' ↦ derivatives i z hz j hj (hj'.trans below),?_⟩
    exact nativeComparisonDemand_high_jets A unitCutoff c s hs (B.block r) J
      ((increasing r).trans above) g F p.position smooth p.smooth μ p.amplitude
      p.width guard p.positive p.width_pos p.width_le_one positive.le native standard.1 low i z hz
      ((observe r c s hs i z hz).lower_grade below)

#print axioms exists_measured_correction_purchase
end CriticalEmbedding.Endpoint
end
