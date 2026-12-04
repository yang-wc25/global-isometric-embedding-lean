import CriticalEmbedding.Coefficients.Continuation.SmallCouplingInverse
import CriticalEmbedding.Incidence.NestedSelectors
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The measuring equation on a used five-slot support

In manuscript lines 783–799 a row belonging to slot `t` of a given color
receives `t²` times the selector-weighted sum of that color's receiving
potentials. Each target refers to the very same table on which the
finite operator acts. The public-character term comes from the given
zero-coupling template on the site's buffer.
-/

set_option autoImplicit false

open Set Function Filter
open scoped Topology Manifold ContDiff Matrix

namespace CriticalEmbedding.Incidence

open Coefficients.Continuation

/-- Each coupled row belongs to one of the five slots of one color.
A row labeled `none` receives no measuring correction. -/
structure MeasuringLayout (σ κ ν : Type*) where
  color : σ → κ
  target : σ → ν
  slot : ν → Option (κ × Fin 5)

namespace MeasuringLayout

variable {σ κ ν X : Type*} [Fintype σ]
  (A : MeasuringLayout σ κ ν)

noncomputable def slotWeight (c : κ) (i : ν) : ℝ := by
  classical
  exact (A.slot i).elim 0 fun p => if p.1 = c then (p.2.val : ℝ) ^ 2 else 0

/-- The summand for a site projects onto its actual target and puts that scalar
in the five rows of its color with the prescribed interpolation weights. -/
noncomputable def operator (η : σ → X → ℝ) (x : X) : (ν → ℝ) →L[ℝ] (ν → ℝ) :=
  ∑ s, η s x • (ContinuousLinearMap.proj (A.target s) : (ν → ℝ) →L[ℝ] ℝ).smulRight
    (A.slotWeight (A.color s))

theorem operator_apply (η : σ → X → ℝ) (x : X) (p : ν → ℝ) (i : ν) :
    A.operator η x p i = ∑ s, η s x * (p (A.target s) * A.slotWeight (A.color s) i) := by
  simp [operator, sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Matrix of the operator in the coordinate basis indexed by the actual names. -/
noncomputable def matrix [Fintype ν] [DecidableEq ν] (η : σ → X → ℝ) (x : X) : Matrix ν ν ℝ :=
  (A.operator η x).toLinearMap.toMatrix'

theorem matrix_mulVec [Fintype ν] [DecidableEq ν] (η : σ → X → ℝ) (x : X) (p : ν → ℝ) :
    A.matrix η x *ᵥ p = A.operator η x p := by
  classical
  exact LinearMap.toMatrix'_mulVec _ _

/-- An entry is the sum over sites whose receiving name is that column. -/
theorem matrix_entry [Fintype ν] [DecidableEq ν] (η : σ → X → ℝ) (x : X) (i j : ν) :
    A.matrix η x i j = ∑ s, η s x *
      ((if A.target s = j then 1 else 0) * A.slotWeight (A.color s) i) := by
  classical
  rw [matrix, LinearMap.toMatrix'_apply]
  simpa [Pi.single_apply, eq_comm] using A.operator_apply η x (Pi.single j 1) i

/-- Same-color disjointness removes every competing site on a unit plateau.
Targets at different sites may coincide or be coupled rows of the other color. -/
theorem operator_on_plateau [TopologicalSpace X] (η : σ → X → ℝ)
    (hdis : ∀ s t, s ≠ t → A.color s = A.color t → Disjoint (tsupport (η s)) (tsupport (η t)))
    (s : σ) (i : ν) (t : Fin 5) (hi : A.slot i = some (A.color s, t))
    {x : X} (hone : η s x = 1) (p : ν → ℝ) :
    A.operator η x p i = (t.val : ℝ)^2 * p (A.target s) := by
  classical
  rw [A.operator_apply, Finset.sum_eq_single s]
  · simp [slotWeight, hi, hone, mul_comm]
  · intro u _ hus
    by_cases hcolor : A.color s = A.color u
    · have hx : x ∈ tsupport (η s) := subset_tsupport _ (by simp [Function.mem_support, hone])
      have hoff : x ∉ tsupport (η u) := fun hu =>
        Set.disjoint_left.mp (hdis s u hus.symm hcolor) hx hu
      simp [image_eq_zero_of_notMem_tsupport hoff]
    · simp [slotWeight, hi, hcolor]
  · simp

variable [Fintype ν]

/-- A row outside all measuring blocks is unchanged, even at a selector transition. -/
theorem solved_unassigned_row (η : σ → X → ℝ) (b p : ν → ℝ) (ε : ℝ) (x : X)
    (hsolve : couplingOperator (A.operator η) (ε, x) p = b) (i : ν) (hi : A.slot i = none) :
    p i = b i := by
  have h := congrFun hsolve i
  change p i - ε * A.operator η x p i = b i at h
  simpa [A.operator_apply, slotWeight, hi] using h

/-- On the closed support of a site, the solution has this identity on an entire
neighborhood. Both the donor and the receiving row are taken from `Φ`. -/
theorem solved_row_germ [TopologicalSpace X] (η : σ → X → ℝ) (χ : X → ℝ)
    (hdis : ∀ s t, s ≠ t → A.color s = A.color t → Disjoint (tsupport (η s)) (tsupport (η t)))
    (s : σ) (i : ν) (t : Fin 5) (hi : A.slot i = some (A.color s, t))
    (hone : ∀ᶠ y in 𝓝ˢ (tsupport χ), η s y = 1) {x : X} (hx : x ∈ tsupport χ)
    (b Φ : X → ν → ℝ) (ε : ℝ)
    (hsolve : ∀ᶠ y in 𝓝 x, couplingOperator (A.operator η) (ε, y) (Φ y) = b y) :
    (fun y => Φ y i) =ᶠ[𝓝 x] fun y => b y i + ((t.val : ℝ)^2 * ε) * Φ y (A.target s) := by
  filter_upwards [hsolve, mem_nhdsSet_iff_forall.mp hone x hx] with y hy hyone
  have h := congrFun hy i
  change Φ y i - ε * A.operator η y (Φ y) i = b y i at h
  rw [A.operator_on_plateau η hdis s i t hi hyone] at h
  linarith only [h, mul_left_comm ε ((t.val : ℝ)^2) (Φ y (A.target s)),
    mul_assoc ((t.val : ℝ)^2) ε (Φ y (A.target s))]

section Material

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- At a used site, differentiate the equation satisfied by the actual mutually coupled
rows. `β` is the public character covector in the original baseline. The only new
covector is the differential of the receiving row of this same solution. -/
theorem measured_first_on_site (η : σ → M → ℝ) (χ : M → ℝ)
    (hdis : ∀ s t, s ≠ t → A.color s = A.color t → Disjoint (tsupport (η s)) (tsupport (η t)))
    (s : σ) (i : ν) (t : Fin 5) (hi : A.slot i = some (A.color s, t))
    (hone : ∀ᶠ y in 𝓝ˢ (tsupport χ), η s y = 1) {x : M} (hx : x ∈ tsupport χ)
    (b Φ : M → ν → ℝ) (ε : ℝ)
    (hsolve : ∀ᶠ y in 𝓝 x, couplingOperator (A.operator η) (ε, y) (Φ y) = b y)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => b y i) x)
    (hv : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Φ y (A.target s)) x)
    (B D β : TangentSpace I x →L[ℝ] ℝ)
    (hbase : mvfderiv I (fun y => b y i) x = B + (t.val : ℝ) • D + (t.val : ℝ)^3 • β) :
    mvfderiv I (fun y => Φ y i) x =
      B + (t.val : ℝ) • D + ((t.val : ℝ)^2 * ε) • mvfderiv I (fun y => Φ y (A.target s)) x +
        (t.val : ℝ)^3 • β := by
  have h := A.solved_row_germ η χ hdis s i t hi hone hx b Φ ε hsolve
  have heq : mvfderiv I (fun y => Φ y i) x =
      mvfderiv I (fun y => b y i + ((t.val : ℝ)^2 * ε) * Φ y (A.target s)) x := by
    unfold mvfderiv
    rw [h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))]
    rfl
  have hc : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun _ : M => (t.val : ℝ)^2 * ε) x :=
    mdifferentiableAt_const
  rw [heq]
  change mvfderiv I ((fun y => b y i) + ((fun _ : M => (t.val : ℝ)^2 * ε) *
    fun y => Φ y (A.target s))) x = _
  rw [mvfderiv_add hb (hc.mul hv), mvfderiv_mul hc hv, mvfderiv_const, hbase]
  simp only [smul_zero, add_zero]
  abel

/-- One positive radius works on the entire compact material space. Feed the compact
image of `x ↦ (L(x),b(x))` to the existing inverse theorem on normed coefficient
space, then pull back the resulting solution along that same map. -/
theorem exists_solved_material [CompactSpace M] {r : ℕ∞ω} (η : σ → M → ℝ) (b : M → ν → ℝ)
    (hη : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) r (η s)) (hb : ContMDiff I 𝓘(ℝ, ν → ℝ) r b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
      ContMDiff I 𝓘(ℝ, ν → ℝ) r (fun x => couplingInverse (A.operator η) (ε, x) (b x)) ∧
      ∀ x, couplingOperator (A.operator η) (ε, x) (couplingInverse (A.operator η) (ε, x) (b x)) = b x := by
  let V := ν → ℝ
  let C := (V →L[ℝ] V) × V
  let data : M → C := fun x => (A.operator η x, b x)
  have hL : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) r (A.operator η) := by
    exact contMDiff_finsetSum fun s _ => (hη s).smul contMDiff_const
  have hdata : ContMDiff I 𝓘(ℝ, C) r data := hL.prodMk_space hb
  obtain ⟨δ, hδ, Ω, hΩ, hcover, hsmooth, hsolve⟩ :=
    smallCouplingMeasuredSolution (r := r) (fun z : C => z.1) (fun z : C => z.2)
      univ (range data) isOpen_univ (isCompact_range hdata.continuous) (subset_univ _)
      contDiff_fst.contDiffOn contDiff_snd.contDiffOn
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  have hmem (x : M) : (ε, data x) ∈ Ω := hcover ⟨hε, x, rfl⟩
  refine ⟨?_, fun x => hsolve (ε, data x) (hmem x)⟩
  intro x
  have hin : ContMDiffAt I 𝓘(ℝ, ℝ × C) r (fun y => (ε, data y)) x :=
    contMDiffAt_const.prodMk_space (hdata x)
  exact (hsmooth.contDiffAt (hΩ.mem_nhds (hmem x))).comp_contMDiffAt (f := fun y : M => (ε, data y)) hin

/-- All used sites and all five rows use one radius, one solved table, and the
same baseline covectors throughout each quintuple. This includes an empty material
space or an empty site list. The interpolated zero-coupling firsts are the local
template input; all selector and inverse contributions are computed here. -/
theorem exists_measured_five_firsts [CompactSpace M] (η χ : σ → M → ℝ) (b : M → ν → ℝ)
    (hη : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (η s)) (hb : ContMDiff I 𝓘(ℝ, ν → ℝ) ∞ b)
    (hone : ∀ s, ∀ᶠ y in 𝓝ˢ (tsupport (χ s)), η s y = 1)
    (hdis : ∀ s u, s ≠ u → A.color s = A.color u → Disjoint (tsupport (η s)) (tsupport (η u))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Icc (-δ) δ,
      let Φ := fun x => couplingInverse (A.operator η) (ε, x) (b x)
      ContMDiff I 𝓘(ℝ, ν → ℝ) ∞ Φ ∧
      ∀ (s : σ) (x : M), x ∈ tsupport (χ s) →
        ∀ row : Fin 5 → ν, (∀ t, A.slot (row t) = some (A.color s, t)) →
        ∀ B D β : TangentSpace I x →L[ℝ] ℝ,
          (∀ t, mvfderiv I (fun y => b y (row t)) x = B + (t.val : ℝ) • D + (t.val : ℝ)^3 • β) →
          ∀ t, mvfderiv I (fun y => Φ y (row t)) x =
            B + (t.val : ℝ) • D + ((t.val : ℝ)^2 * ε) • mvfderiv I (fun y => Φ y (A.target s)) x +
              (t.val : ℝ)^3 • β := by
  obtain ⟨δ, hδ, hall⟩ := A.exists_solved_material η b hη hb
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨hsmooth, hsolve⟩ := hall ε hε
  refine ⟨hsmooth, ?_⟩
  intro s x hx row hrow B D β hbase t
  apply A.measured_first_on_site η (χ s) hdis s (row t) t (hrow t) (hone s) hx b _ ε
    (Eventually.of_forall hsolve) _ _ B D β (hbase t)
  · exact ((contDiff_apply ℝ (fun _ : ν => ℝ) (row t)).comp_contMDiff hb).mdifferentiableAt (by simp)
  · exact ((contDiff_apply ℝ (fun _ : ν => ℝ) (A.target s)).comp_contMDiff hsmooth).mdifferentiableAt
      (by simp)

end Material

section Normed

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smooth scalar selectors give a smooth operator field on the same chart. -/
theorem contDiffOn_operator {r : ℕ∞ω} (η : σ → X → ℝ) {U : Set X}
    (hη : ∀ s, ContDiffOn ℝ r (η s) U) : ContDiffOn ℝ r (A.operator η) U := by
  exact ContDiffOn.sum fun s _ => (hη s).smul contDiffOn_const

/-- Apply the general small-coupling inverse to this specific measuring matrix.
On every fixed coupling slice the same inverse solution satisfies the equation
on a neighborhood of each point in the compact buffer. -/
theorem exists_solved_chart {r : ℕ∞ω} (η : σ → X → ℝ) (b : X → ν → ℝ) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hη : ∀ s, ContDiffOn ℝ r (η s) U) (hb : ContDiffOn ℝ r b U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Ω : Set (ℝ × X), IsOpen Ω ∧ Icc (-δ) δ ×ˢ K ⊆ Ω ∧
      ContDiffOn ℝ r (fun z => couplingInverse (A.operator η) z (b z.2)) Ω ∧
      ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K, ∀ᶠ y in 𝓝 x,
        couplingOperator (A.operator η) (ε, y) (couplingInverse (A.operator η) (ε, y) (b y)) = b y := by
  obtain ⟨δ, hδ, Ω, hΩ, hcover, hΦ, hsolve⟩ :=
    smallCouplingMeasuredSolution (A.operator η) b U K hU hK hKU (A.contDiffOn_operator η hη) hb
  refine ⟨δ, hδ, Ω, hΩ, hcover, hΦ, ?_⟩
  intro ε hε x hx
  have hopen : IsOpen ((fun y : X => (ε, y)) ⁻¹' Ω) :=
    hΩ.preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds (hcover ⟨hε, hx⟩)] with y hy
  exact hsolve (ε, y) hy

end Normed

end MeasuringLayout

end CriticalEmbedding.Incidence
