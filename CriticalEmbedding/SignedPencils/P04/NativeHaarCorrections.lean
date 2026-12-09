import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Gaussian correction at the actually sampled native angles

The original bounded-density source law makes the rational values null.
At each sampled angular node the same physical kernel readings and the
same positive Hessian therefore solve the Gaussian curl almost everywhere.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N A P K ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Shape" => S →L[ℝ] N
local notation "Jet" => V →L[ℝ] S →L[ℝ] N
local notation "Raw" => A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))

theorem NativeMarkedCell.haar_samples_have_gaussian_correction {r : ℕ}
    (c : NativeMarkedCell r A P V S N ι)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V)
    {C₀ : Shape} {D₀ : Jet} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    (m : Measure (NativeMarkSource r c.d)) (L : Set (NativeMarkSource r c.d)) (v : Raw)
    (hc : c.works j metric e s m L v) (a : ℝ) (ha : 0 < a) (hcap : a ≤ c.scale) :
    let take := fun t : NativeMarkSource r c.d => (v,c.sectionPoint v + a • t)
    let u := fun t => s.chart (1,c.angle (take t))
    let rate := fun t => nativePhysicalRatio j metric e v.2.1 v.2.2 (u t) (c.right (take t)) (c.left (take t)) (c.hessian (take t))
    let T := fun t => nativePhysicalPair j metric e v.2.1 v.2.2 (u t) (c.right (take t)) (c.left (take t))
    (∀ t ∈ L, finrank ℝ (mixedStressPencil j v.2.1 (u t)).ker = 2 ∧ c.inverse (c.angle (take t)) = (take t).2 ∧
      NativePhysicalSampleAt j metric e v.2.1 v.2.2 (u t) (c.right (take t)) (c.left (take t)) (c.hessian (take t))) ∧
    ∀ B : Set (NativeMarkSource r c.d), MeasurableSet B → B ⊆ L → ∀ (w : NativeMarkSource r c.d → ℝ≥0∞) (D : NNReal),
      (w ≤ᵐ[m.restrict B] fun _ => (D : ℝ≥0∞)) →
      let ν := (m.restrict B).withDensity w
      AEMeasurable rate ν ∧ ν.map rate ≤ ((D : ℝ≥0∞) * ENNReal.ofReal (c.constant/a)) • volume ∧
        (∀ᵐ t ∂ν, Irrational (rate t) ∧ OpenedScalarCorrection e (u t) (c.hessian (take t)) (T t).1 (T t).2) ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
          ν {t | ∃ j : ℕ, 0 < j ∧ ∃ k : ℤ, |(j:ℝ)*rate t-(k:ℝ)| < ε/(j:ℝ)^2} ≤
            (D : ℝ≥0∞) * ENNReal.ofReal (c.constant/a) * ENNReal.ofReal (4*(2*(c.cutoff:ℝ)+3)*ε) := by
  intro take u rate T
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hphys,hinv,hlaw⟩ := hc
  obtain ⟨hmap,hs⟩ := hlaw a ha hcap
  have hall (t) (ht : t ∈ L) := (hphys (take t) (hmap ht)).1
  constructor
  · intro t ht
    have h := hinv (take t) (hmap ht)
    exact ⟨((h.2.2 _ h.1).mpr rfl).1,h.2.1,hall t ht⟩
  · intro B hB hBL w D hw ν
    obtain ⟨hR,hdom,hbad⟩ := hs B hB hBL w D hw
    have hν : ν ≤ (D : ℝ≥0∞) • m.restrict B := by
      simpa only [withDensity_const] using withDensity_mono hw
    have hsupport : ∀ᵐ t ∂ν, t ∈ B := (Measure.absolutelyContinuous_of_le_smul hν).ae_le (ae_restrict_mem hB)
    have hnull : ∀ᵐ x ∂(volume : Measure ℝ), Irrational x :=
      (countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
    have hi : ∀ᵐ t ∂ν, Irrational (rate t) :=
      ae_of_ae_map hR ((Measure.absolutelyContinuous_of_le_smul hdom).ae_le hnull)
    refine ⟨hR,hdom,?_,hbad⟩
    filter_upwards [hi,hsupport] with t hit ht
    obtain ⟨_,_,_,_,_,_,_,hcor⟩ := hall t (hBL ht)
    exact ⟨hit,hcor hit⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.NativeMarkedCell.haar_samples_have_gaussian_correction
