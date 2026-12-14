import CriticalEmbedding.Installation.NativeJets
import CriticalEmbedding.Endpoint.NativeReachedWidth

/-!
# Higher normalized jets on the same installed map

Each finite order has a positive width allowance after the map and its
slope have been fixed. The same allowance works for all chart centers
and native scales. A reached state's paid amplitude gives the actual
smoothing width without changing the installation or its first two bills.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline
open scoped ContDiff BigOperators

namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

universe u v
variable {n : ℕ} {M : Type u} {idx : Type v}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

/-- Full derivatives of the original installed position, divided by its
own slope. The Hessian without a width factor belongs to the early bill. -/
def NativeLateNormalizedJets (A : BufferedScalarAtlas idx n M)
    (F : M → CriticalEmbedding.E (criticalDim n)) (μ : ℝ)
    (c : idx → CriticalEmbedding.E n) (s : {t : ℝ // 0 < t})
    (width : ℝ) (J : ℕ) : Prop :=
  ∀ i k, 0 < k → k ≤ J → ∀ y ∈ A.observationSet c s i,
    width^k * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
      (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) y‖ ≤ 1

/-- A finite sum of actual compact-chart bounds fixes the later width.
No positive infimum over all orders is taken. -/
theorem native_late_normalized_jets (A : BufferedScalarAtlas idx n M)
    (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
      𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ : ℝ) (positive : 0 < μ) (J : ℕ) :
    ∃ limit : ℝ, 0 < limit ∧ limit ≤ 1 ∧
      ∀ (c : idx → CriticalEmbedding.E n) (s : {t : ℝ // 0 < t}), (s:ℝ) ≤ 1 →
      ∀ width : ℝ, 0 ≤ width → width ≤ limit →
        NativeLateNormalizedJets A F μ c s width J := by
  classical
  choose C nonneg price using fun i => exists_native_chart_jet_bounds F smooth
    (A.chart i) (A.smoothChart i) (tsupport (A.cutoff i))
    (A.compactCutoff i) (A.supportCutoff i)
  let H : ℝ := ∑ i : idx, ∑ k ∈ Finset.range (J+1), C i (k+2)
  have hH : 0 ≤ H :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => nonneg i (k+2)
  have covers (i : idx) (k : ℕ) (hk : k ≤ J) : C i (k+2) ≤ H := by
    have first := Finset.single_le_sum (f := fun k => C i (k+2))
      (fun k _ => nonneg i (k+2)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have second := Finset.single_le_sum
      (f := fun i : idx => ∑ k ∈ Finset.range (J+1), C i (k+2))
      (fun i _ => Finset.sum_nonneg fun k _ => nonneg i (k+2)) (Finset.mem_univ i)
    exact first.trans second
  have denominator : 0 < 1+H := by linarith
  refine ⟨min 1 (μ/(1+H)), lt_min zero_lt_one (div_pos positive denominator),
    min_le_left _ _, ?_⟩
  intro c s small width widthNN narrow i k hk high y seen
  have unit : width ≤ 1 := narrow.trans (min_le_left _ _)
  have quoted : width ≤ μ/(1+H) := narrow.trans (min_le_right _ _)
  have total : width*H ≤ μ := by
    have paid := (le_div_iff₀ denominator).mp quoted
    nlinarith
  have power : width^k ≤ width := by
    cases k with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ k =>
      rw [pow_succ]
      exact mul_le_of_le_one_left widthNN (pow_le_one₀ widthNN unit)
  have physical : c i+(s:ℝ) • y ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at seen
    rw [nativeOuterCutoff_tsupport] at seen
    exact seen
  have measured :
      ‖iteratedFDeriv ℝ (k+2)
        (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) y‖ ≤
        (s:ℝ)^(k+1)*C i (k+2) := by
    simpa only [Nat.add_assoc] using price i (c i) s (k+1) y physical
  have derivative :
      ‖iteratedFDeriv ℝ (k+2)
        (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M)) (c i) s) y‖ ≤ H :=
    measured.trans ((mul_le_of_le_one_left (nonneg i (k+2))
      (pow_le_one₀ s.property.le small)).trans (covers i k high))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr positive)]
  calc
    _ ≤ width*(μ⁻¹*H) := mul_le_mul power
      (mul_le_mul_of_nonneg_left derivative (inv_nonneg.mpr positive.le))
      (mul_nonneg (inv_nonneg.mpr positive.le) (norm_nonneg _)) widthNN
    _ = μ⁻¹*(width*H) := by ring
    _ ≤ μ⁻¹*μ := mul_le_mul_of_nonneg_left total (inv_nonneg.mpr positive.le)
    _ = 1 := inv_mul_cancel₀ positive.ne'

/-- Buy every finite-order allowance before a failed state. Its last
physical edge and actual amplitude budget pay both the incoming width
and the smoothing radius on the unchanged installed map. -/
theorem native_late_reached_normalized_jets (A : BufferedScalarAtlas idx n M)
    (F : M → CriticalEmbedding.E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n)
      𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ : ℝ) (positive : 0 < μ) :
    ∃ limit : ℕ → ℝ, (∀ J, 0 < limit J ∧ limit J ≤ 1) ∧
      ∀ (J : ℕ) (g : Reference.Draft.Metric n M)
        (c : idx → CriticalEmbedding.E n) (s : {t : ℝ // 0 < t}) (hs : (s:ℝ) ≤ 1)
        (B : ℕ → TransferBlock) (β cap : ℕ → ℝ) (guard : ℝ)
        (record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
          PhysicalIterationState (n:=n) (M:=M) → Prop)
        (start : PhysicalIterationState (n:=n) (M:=M)) (r : ℕ)
        (p : PhysicalIterationState (n:=n) (M:=M)),
      (finiteExitSystem A c s hs B g F ((s:ℝ)*μ) β cap guard).Reached record start r p →
      (∀ k, 0 ≤ β k) → 0 < r →
      p.amplitude ≤ (limit J)^((blockExponent r/(65/32:ℝ))⁻¹) →
      p.width ≤ limit J ∧ NativeLateNormalizedJets A F μ c s p.width J ∧
        NativeLateNormalizedJets A F μ c s (p.width*p.amplitude^(B r).ε) J := by
  classical
  choose limit pos unit paid using fun J => native_late_normalized_jets A F smooth μ positive J
  refine ⟨limit, fun J => ⟨pos J, unit J⟩, ?_⟩
  intro J g c s hs B β cap guard record start r p path nonneg later small
  have widths := path.width_le_of_budget nonneg later (pos J) small
  exact ⟨widths.1, paid J c s hs p.width p.width_pos.le widths.1,
    paid J c s hs (p.width*p.amplitude^(B r).ε)
      (mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)) widths.2⟩

#print axioms native_late_normalized_jets
#print axioms native_late_reached_normalized_jets

end CriticalEmbedding.Endpoint
end

