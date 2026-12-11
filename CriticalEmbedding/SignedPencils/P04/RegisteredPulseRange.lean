import CriticalEmbedding.SignedPencils.P04.RegisteredCarriedNativeWindow
import CriticalEmbedding.Installation.PulseWindowReserve
import Mathlib.Topology.Order.Compact

/-! # A common pulse interval before choosing the numerical D election

The original pulse reserve bounds every fitted acceleration under the
common rigid transport of its active weak axes. A fixed positive
amplitude on the compact material manifold then gives one interval for
all measuring couplings, terminal scales and angles.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P04

open Set Manifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
open scoped Classical InnerProductSpace ContDiff

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {M : Type*} {n k : ℕ} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

/-- Isometric transport preserves the two inner products in the native
uniform reserve, including when a weak coordinate vanishes. -/
theorem registered_pulse_norm_bounds (k : ℕ) :
    ∃ c B : ℝ, 0<c ∧ 0<B ∧ ∀ (m N : ℕ) (data : Recipe M m k) (cols : InitialColumns M N m k)
      (F : M → Eu N) (state : State M N), cols.Valid (n:=n) data F → Carries (n:=n) F state →
      ∀ x θ, c ≤ ‖pulseK data cols state (x,θ)‖ ∧ ‖pulseK data cols state (x,θ)‖ ≤ B := by
  obtain ⟨c,hc,B,hB,_,_,reserve⟩ := PulseWindowReserve.exists_uniform_reserves k
  refine ⟨c,B,hc,hB,?_⟩
  intro m N data cols F state valid carries x θ
  let p := state.read cols.spare x
  let v := fun i => state.read (cols.weak i) x
  have hp : inner ℝ p p = 1 :=
    (carries.inner_eq x _ _ (valid.spare_mem x) (valid.spare_mem x)).trans (valid.spare_inner x)
  have hv (i : Fin k) (h : data.weight i x ≠ 0) : inner ℝ p (v i)=0 ∧ inner ℝ (v i) (v i)=1 :=
    ⟨(carries.inner_eq x _ _ (valid.spare_mem x) (valid.weak_mem i x h)).trans (valid.spare_weak i x h),
      (carries.inner_eq x _ _ (valid.weak_mem i x h) (valid.weak_mem i x h)).trans (valid.weak_inner i x h)⟩
  obtain ⟨floor,cap,_⟩ := reserve (Eu N) p (fun i => data.weight i x) v hp (fun i => valid.weight_abs i x) hv θ
  have hf : c ≤ ‖PulseWindowAcceleration.acceleration p (fun i => data.weight i x) v θ‖ := by
    simpa only [zero_smul,sub_zero] using floor 0 le_rfl
  exact ⟨hf,cap⟩

/-- Select the pulse interval from the fixed amplitude and weak count,
before the D election. Every later solved recipe with this amplitude
uses the same interval at every stage, angle and material point. -/
theorem exists_registered_physical_pulse_interval (A : M → ℝ) (hA : Continuous A) (hpos : ∀ x, 0<A x) :
    ∃ lo hi : ℝ, 0<lo ∧ lo≤hi ∧ ∀ (m N : ℕ) (base : Recipe M m k) (fields : M → Fin (m+1) → ℝ)
      (cols : InitialColumns M N m k) (F : M → Eu N) (state : State M N),
      let data := registeredSolvedRecipe base fields
      base.pulseAmplitude=A → cols.Valid (n:=n) data F → Carries (n:=n) F state →
      ∀ x θ, data.pulseAmplitude x * ‖pulseK data cols state (x,θ)‖ ∈ Icc lo hi := by
  classical
  by_cases hM : Nonempty M
  · letI : Nonempty M := hM
    obtain ⟨xmin,_,low⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set M).Nonempty) hA.continuousOn
    obtain ⟨xmax,_,high⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set M).Nonempty) hA.continuousOn
    obtain ⟨c,B,hc,hB,bounds⟩ := registered_pulse_norm_bounds (M:=M) (n:=n) k
    refine ⟨A xmin*c,max (A xmin*c) (A xmax*B),mul_pos (hpos _) hc,le_max_left _ _,?_⟩
    intro m N base fields cols F state data same valid carries x θ
    obtain ⟨floor,cap⟩ := bounds m N data cols F state valid carries x θ
    change base.pulseAmplitude x * ‖pulseK data cols state (x,θ)‖ ∈ _
    rw [same]
    exact ⟨mul_le_mul ((isMinOn_iff.mp low) x (mem_univ x)) floor hc.le (hpos x).le,
      (mul_le_mul ((isMaxOn_iff.mp high) x (mem_univ x)) cap (norm_nonneg _) (hpos xmax).le).trans (le_max_right _ _)⟩
  · refine ⟨1,1,by norm_num,le_rfl,?_⟩
    intro m N base fields cols F state data same valid carries x
    exact (hM ⟨x⟩).elim

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_registered_physical_pulse_interval
