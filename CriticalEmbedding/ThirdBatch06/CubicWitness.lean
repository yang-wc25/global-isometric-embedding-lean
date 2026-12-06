import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Independent scores with a different weight at each label

On the frozen row-variation space in the signed pencil calculation, each
label reads the same score on every row, then applies its own linear
functional to those scalar readings.  These lemmas work over any field.
-/

namespace CriticalEmbedding.ThirdBatch06

variable {K V ι ρ J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Read score `q i` on all rows, then combine them with the weight at `i`. -/
def weightedReadings (q : ι → Module.Dual K V)
    (w : ι → Module.Dual K (ρ → K)) : (ρ → V) →ₗ[K] (ι → K) :=
  LinearMap.pi fun i =>
    (w i).comp (LinearMap.pi fun a => (q i).comp (LinearMap.proj a))

/-- Independent scores allow arbitrary simultaneous weighted readings as
long as each selected label has a nonzero weight. -/
theorem weightedReadings_surjective [Fintype ι]
    (q : ι → Module.Dual K V) (w : ι → Module.Dual K (ρ → K))
    (hq : LinearIndependent K q) (hw : ∀ i, w i ≠ 0) :
    Function.Surjective (weightedReadings q w) := by
  classical
  let E := LinearMap.pi q
  have hfun : LinearIndependent K (fun i x => q i x) :=
    hq.map' (LinearMap.ltoFun K V K K) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have hspan := span_flip_eq_top_iff_linearIndependent.mpr hfun
  change Submodule.span K (E.range : Set (ι → K)) = ⊤ at hspan
  have hE : Function.Surjective E :=
    LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using hspan)
  have hunit (i : ι) : ∃ t : ρ → K, w i t = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, w i u ≠ 0 := by
      by_contra! h
      exact hw i (LinearMap.ext h)
    exact ⟨(w i u)⁻¹ • u, by simp [hu]⟩
  choose t ht using hunit
  intro y
  choose x hx using fun a : ρ => hE (fun i => y i * t i a)
  refine ⟨x, funext fun i => ?_⟩
  have hrow : (fun a => q i (x a)) = y i • t i :=
    funext fun a => congrFun (hx a) i
  change w i (fun a => q i (x a)) = y i
  rw [hrow, map_smul, ht]
  simp

/-- Selected labels pay their full rank in the original operator. Every
nonempty affine fiber has exactly the indicated translated kernel. -/
theorem weightedReadings_rank_fibers [Fintype ι] [Fintype ρ] [Fintype J]
    [FiniteDimensional K V]
    (q : J → Module.Dual K V) (w : J → Module.Dual K (ρ → K))
    (e : ι ↪ J) (hq : LinearIndependent K (fun i => q (e i)))
    (hw : ∀ i, w (e i) ≠ 0) :
    let T := weightedReadings q w
    Fintype.card ι ≤ Module.finrank K T.range ∧
      Module.finrank K T.ker + Fintype.card ι ≤ Module.finrank K (ρ → V) ∧
      ∀ x₀ : ρ → V,
        T ⁻¹' {T x₀} =
          (fun z : ρ → V => x₀ + z) '' (T.ker : Set (ρ → V)) := by
  let T := weightedReadings q w
  let restrict : T.range →ₗ[K] (ι → K) :=
    (LinearMap.pi fun i => LinearMap.proj (e i)).comp T.range.subtype
  have hres : Function.Surjective restrict := by
    intro y
    obtain ⟨x, hx⟩ := weightedReadings_surjective _ _ hq hw y
    exact ⟨⟨T x, ⟨x, rfl⟩⟩, hx⟩
  have hdim : Fintype.card ι ≤ Module.finrank K T.range := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_surjective hres
  refine ⟨hdim, ?_, ?_⟩
  · change Module.finrank K T.ker + Fintype.card ι ≤ Module.finrank K (ρ → V)
    have h := T.finrank_range_add_finrank_ker
    omega
  · intro x₀
    ext x
    constructor
    · intro hx
      change T x = T x₀ at hx
      refine ⟨x - x₀, ?_, ?_⟩
      · change T (x - x₀) = 0
        rw [map_sub, hx, sub_self]
      · abel
    · rintro ⟨z, hz, rfl⟩
      change T z = 0 at hz
      change T (x₀ + z) = T x₀
      rw [map_add, hz, add_zero]

end CriticalEmbedding.ThirdBatch06
