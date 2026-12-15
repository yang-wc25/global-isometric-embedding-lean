import CriticalEmbedding.Feedback.FreshAggregateMotion
import CriticalEmbedding.Feedback.FreshAggregateSection

/-! Place any finite number of scaled signed grades on one partition.
The half reserve may be assigned to the old triangle or a new correction. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

set_option quotPrecheck false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

local notation "V" => CriticalEmbedding.E h
local notation "Y" => CriticalEmbedding.E (criticalDim n)


/-- The threshold is fixed before the physical field, width, grade count,
label set, number of locations and packet choices.  One derivative of the
zeroth-order sampler, at width sqrt(δ), consumes the entire δ⁻¹ᐟ² loss. -/
theorem exists_fresh_signed_motion
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (N cap : ℕ) (room : ℝ≥0) (B K Q₀ : ℝ) (hq : 0 ≤ Q₀) :
    ∃ threshold > (0:ℝ), ∀ (site : Site), site.amplitude ≤ threshold →
      site.δ ≤ 1 → normalMeanChartPrice site (N+2) ≤ room →
    ∀ {I : Type*} [Fintype I] (owner : I → L)
      (chart : ∀ i, NormalMeanChart S h site.G (site.chart (owner i)) site.slope)
      (region : I → Set M),
      (∀ i, (site.chart (owner i)).symm '' (chart i).support ⊆ site.window (owner i)) →
      (∀ i, region i ⊆ (site.chart (owner i)).symm '' (chart i).support) →
      (∀ x, (Finset.univ.filter (fun i => x ∈ region i)).card ≤ cap) →
    ∀ (p : ℕ) (P : Fin (p+1) → I → QuarticMeanField n M)
      (force : Fin (p+1) → I → X → StrongDual ℝ S) (Q : Fin (p+1) → ℝ),
      let d : Pos := ⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (∀ j i, tsupport (P j i).field ⊆ region i) →
      (∀ i, (chart i).metric = fun _ => met) →
      (∀ i, WeightedJetBound (N+2+1) d (chart i).domain (chart i).row B) →
      (∀ i, WeightedJetBound (N+2+1) d (chart i).domain (chart i).frame 2) →
      (∀ i x, x ∈ (chart i).domain → ∃ R : V →L[ℝ] S,
        ((chart i).row x).comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ K) →
      (∀ j, 0 ≤ Q j) → (∑ j, Q j) ≤ site.δ^(-4:ℝ)*Q₀ →
      (∀ j i, ForcingJet (N+2+1) d (chart i).domain (chart i).domain
        (fun z => (d:ℝ)^j.val • force j i z) (Q j)) →
      (∀ j i z, z ∈ (chart i).domain →
        (P j i).field ∘ ((site.chart (owner i)).symm : X → M) =ᶠ[𝓝 z] fun y =>
          (chart i).frame y ((InnerProductSpace.toDual ℝ V).symm
            ((-1/2:ℝ) • metricRowCoefficient ((chart i).metric y) ((chart i).row y)
              (force j i y)))) →
      let cols := fun j => finiteNormalMean Finset.univ (P j)
      let normal := finiteNormalMean Finset.univ (fun j : Fin (p+1) =>
        (⟨(d:ℝ)^j.val • (cols j).field,
          (show ContDiff ℝ ∞ (fun u : Y => (d:ℝ)^j.val • u) from
            contDiff_id.const_smul _).contMDiff.comp (cols j).smooth⟩ : QuarticMeanField n M))
      ∀ o z, z ∈ site.obs o →
        meanObservationPrice (normal.field ∘ ((site.chart o).symm : X → M)) z N site.δ ≤
          (1/2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
  obtain ⟨C,hC,native⟩ :=
    fresh_germ_native_price (n:=n) (M:=M) (L:=L) (h:=h) met positive B K (N+2)
  let a₀ := 6*C*Q₀
  have na : 0 ≤ a₀ := mul_nonneg (mul_nonneg (by norm_num) hC) hq
  obtain ⟨θ,hθ,gate⟩ := exists_fresh_aggregate_motion_payment N ⟨(cap:ℝ),Nat.cast_nonneg _⟩ room a₀ a₀
  refine ⟨θ,hθ,?_⟩
  intro site tiny small transfer I inst owner chart region window placed overlap p P force Q d
    supp same row frame ri qn sum paid germ cols normal o z hz
  have pos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have one : (d:ℝ) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt small
  have wide : site.δ ≤ d := calc
    _ = (d:ℝ)*(d:ℝ) := (Real.mul_self_sqrt pos.le).symm
    _ ≤ _ := mul_le_of_le_one_right d.property.le one
  let cost := fun j => C*Q j
  have nn (j) : 0 ≤ cost j := mul_nonneg hC (qn j)
  have direct := fresh_aggregate_motion_at_overlap site owner chart region window placed cap
    overlap p N d one wide P supp cost cost nn nn
    (fun j i => native site (owner i) (chart i) (P j i) j.val d (force j i) (Q j)
      (same i) (row i) (frame i) (ri i) (paid j i) (germ j i)) o z hz
  let r := ∑ j, cost j
  have funded : 6*r ≤ site.δ^(-4:ℝ)*a₀ := by
    have m : r = C*∑ j, Q j := (Finset.mul_sum _ _ _).symm
    rw [m]
    calc
      _ ≤ 6*(C*(site.δ^(-4:ℝ)*Q₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum hC) (by norm_num)
      _ = _ := by unfold a₀; ring
  have weaker := funded.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge pos small (by norm_num : (-9/2:ℝ) ≤ -4)) na)
  have billed := gate site.amplitude site.positive tiny site.δ pos _ transfer (6*r) (6*r)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => nn j))) weaker funded
  apply direct.trans
  apply max_le
  · have bound := (max_le_iff.mp billed).1
    change (cap:ℝ)*r ≤ _
    change (cap:ℝ)*(6*r) ≤ _ at bound
    linarith only [bound]
  · have bound := (max_le_iff.mp billed).2
    change ((N+3:ℕ):ℝ)*(((cap:ℝ)*(normalMeanChartPrice site (N+2):ℝ)/Real.sqrt site.δ)*r) ≤ _
    change ((N+3:ℕ):ℝ)*(((cap:ℝ)*(normalMeanChartPrice site (N+2):ℝ)/Real.sqrt site.δ)*(6*r)) ≤ _ at bound
    linarith only [bound]

#print axioms exists_fresh_signed_motion

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
