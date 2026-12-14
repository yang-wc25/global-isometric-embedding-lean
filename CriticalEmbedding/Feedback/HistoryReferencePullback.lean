import CriticalEmbedding.Feedback.HistoryCovectorMaps
import CriticalEmbedding.Endpoint.FixedMomentSampling

/-! # Frozen frequencies at the first surviving physical centre

All letters are seen from one chart origin. On the actual support the
transport is the cotangent action of the chart derivative, with the
prepaid inverse bound. The first letter is read unchanged. -/

noncomputable section
open Set Function Filter Manifold IsManifold MeasureTheory
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence.Smoothing
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Cov" => StrongDual ℝ X
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_reference_pullback {L : Type*} [Fintype L]
    (chart : L → OpenPartialHomeomorph M X) (smooth : ∀ i, chart i ∈ maximalAtlas IM ∞ M)
    (window : L → Set M) (compact : ∀ i, IsCompact (window i))
    (inside : ∀ i, window i ⊆ (chart i).source) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∀ (center : L → X) (scale : Pos), (scale:ℝ) ≤ 1 →
    let e := fun i => nativeChart (chart i) (center i) scale
    ∀ {Key : Type*} (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
      (owner : Key → L) (pos : Key → X) (room : Key → Set X)
      (freq : ∀ a, X → Θ a → Cov),
    (∀ a, pos a ∈ room a) →
    (∀ a, room a ⊆ (e (owner a)).target ∩ (e (owner a)).symm ⁻¹' window (owner a)) →
    (∀ a, ∀ x ∈ room a, Measurable (freq a x)) →
    ∀ a : Key,
      let ob := e (owner a)
      let ref := ob.symm (pos a)
      ∃ frozen : ∀ b, Θ b → Cov, (∀ b, Measurable (frozen b)) ∧
        frozen a = freq a (pos a) ∧
        ∀ b : Key, ref ∈ (e (owner b)).source → e (owner b) ref ∈ room b →
          let changeOfChart := (e (owner b) : M → X) ∘ (ob.symm : X → M)
          ∃ T : Cov ≃L[ℝ] Cov, ‖T.symm.toContinuousLinearMap‖ ≤ bound ∧
            (∀ ξ, T ξ = ξ.comp (fderiv ℝ changeOfChart (pos a))) ∧
            ∀ θ, frozen b θ = T (freq b (e (owner b) ref) θ) := by
  obtain ⟨bound,one,transition⟩ := history_covector_purchase chart smooth window compact inside
  refine ⟨bound,one,?_⟩
  intro center scale small e Key Θ measurable owner pos room freq centers placed readable a ob ref
  have base := placed a (centers a)
  let moved := fun b => e (owner b) ref
  let J := fun b => fderiv ℝ ((e (owner b) : M → X) ∘ (ob.symm : X → M)) (pos a)
  let availableAt := fun b => ref ∈ (e (owner b)).source ∧ moved b ∈ room b
  let frozen : ∀ b, Θ b → Cov := fun b θ =>
    if availableAt b then (freq b (moved b) θ).comp (J b) else 0
  have cost (b) (hb : availableAt b) :
      ∃ T : Cov ≃L[ℝ] Cov, ‖T.symm.toContinuousLinearMap‖ ≤ bound ∧
        (∀ ξ, T ξ = ξ.comp (J b)) ∧ ∀ θ, frozen b θ = T (freq b (moved b) θ) := by
    have far : (e (owner b)).symm (moved b) ∈ window (owner b) := (placed b hb.2).2
    rw [show (e (owner b)).symm (moved b) = ref from (e (owner b)).left_inv hb.1] at far
    obtain ⟨T,same,_,paid⟩ := transition center scale small (owner a) (owner b)
      (pos a) base.1 base.2 far
    refine ⟨T,paid,same,?_⟩
    intro θ
    simp only [frozen,if_pos hb]; exact (same _).symm
  refine ⟨frozen,?_,?_,fun b src active => cost b ⟨src,active⟩⟩
  · intro b
    by_cases hb : availableAt b
    · obtain ⟨T,_,_,same⟩ := cost b hb
      have eq : frozen b = T ∘ freq b (moved b) := funext same
      rw [eq]
      exact T.continuous.measurable.comp (readable b _ hb.2)
    · have eq : frozen b = fun _ => 0 := funext fun _ => if_neg hb
      rw [eq]
      exact measurable_const
  · have origin : moved a = pos a := ob.right_inv base.1
    have useA : availableAt a := ⟨ob.map_target base.1,by rw [origin]; exact centers a⟩
    have fixed : (ob : M → X) ∘ (ob.symm : X → M) =ᶠ[𝓝 (pos a)] id := by
      filter_upwards [ob.open_target.mem_nhds base.1] with y hy
      exact ob.right_inv hy
    have ident : J a = ContinuousLinearMap.id ℝ X :=
      fixed.fderiv_eq.trans (by simp only [fderiv_id])
    funext θ
    simp only [frozen,if_pos useA,origin,ident] <;> rfl

#print axioms history_reference_pullback

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
