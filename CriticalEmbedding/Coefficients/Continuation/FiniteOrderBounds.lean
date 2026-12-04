module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Compact

/-! Finite derivative bounds on compact chart buffers. The cutoff and spray discussion at
lines 1226–1248 works chartwise. The small-coupling argument at lines 1465–1476 works on
compact marked data. The bounds here may depend on the chosen data and the finite order. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped ContDiff

private theorem finiteCompactUpperBound {I X : Type*} [Finite I] [TopologicalSpace X]
    (K : I → Set X) (value : I → X → ℝ) (hK : ∀ i, IsCompact (K i))
    (hvalue : ∀ i, ContinuousOn (value i) (K i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i x, x ∈ K i → value i x ≤ C := by
  classical
  have hb (i : I) : ∃ b : ℝ, ∀ x ∈ K i, value i x ≤ b := by
    obtain ⟨b, h⟩ := (hK i).bddAbove_image (hvalue i)
    exact ⟨b, fun x hx => h ⟨x, hx, rfl⟩⟩
  choose b hb using hb
  obtain ⟨c, hc⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro i x hx
  exact ((hb i x hx).trans (hc (Set.mem_range_self i))).trans (le_max_right _ _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One constant bounds every derivative through order `r` for every member of a finite
family on its own compact chart buffer. Each function need only be `C^r` on its open chart. -/
theorem compactChartFiniteOrders {I : Type*} [Finite I] (r : ℕ)
    (f : I → E → F) (K U : I → Set E) (hK : ∀ i, IsCompact (K i))
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, K i ⊆ U i)
    (hf : ∀ i, ContDiffOn ℝ r (f i) (U i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ x ∈ K i, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  let J := I × Fin (r + 1)
  let value (a : J) (x : E) : ℝ := ‖iteratedFDeriv ℝ a.2.val (f a.1) x‖
  have hvalue (a : J) : ContinuousOn (value a) (K a.1) := by
    have hj : a.2.val ≤ r := Nat.le_of_lt_succ a.2.isLt
    have hwithin := (hf a.1).continuousOn_iteratedFDerivWithin
      (m := a.2.val) (by exact_mod_cast hj) (hU a.1).uniqueDiffOn
    have heq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f a.1) a.2.val (hU a.1)
    exact ((hwithin.congr heq.symm).mono (hKU a.1)).norm
  obtain ⟨C, hC, hb⟩ := finiteCompactUpperBound (fun a : J => K a.1) value
    (fun a => hK a.1) hvalue
  exact ⟨C, hC, fun i j hj x hx => hb (i, ⟨j, Nat.lt_succ_of_le hj⟩) x hx⟩

/-- A single smooth map on a compact set, including all derivative orders from zero to `r`. -/
theorem compactIteratedFDerivBound (r : ℕ) (f : E → F) (K : Set E) (hK : IsCompact K)
    (hf : ContDiff ℝ r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ r, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := compactChartFiniteOrders (I := Unit) r (fun _ => f)
    (fun _ => K) (fun _ => univ) (fun _ => hK) (fun _ => isOpen_univ)
    (fun _ => subset_univ K) (fun _ => hf.contDiffOn)
  exact ⟨C, hC, hb ()⟩

/-- Compact parameter families only require joint continuity of the indicated spatial jets
on the tested compact set. The parameter space can have arbitrary topology. -/
theorem compactParameterFiniteOrders {I P : Type*} [Finite I] [TopologicalSpace P]
    (r : ℕ) (f : I → P → E → F) (A : Set P) (K : Set E) (hA : IsCompact A)
    (hK : IsCompact K)
    (hjet : ∀ i j, j ≤ r → ContinuousOn
      (fun z : P × E => iteratedFDeriv ℝ j (f i z.1) z.2) (A ×ˢ K)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ p ∈ A, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (f i p) x‖ ≤ C := by
  let J := I × Fin (r + 1)
  let value (a : J) (z : P × E) : ℝ := ‖iteratedFDeriv ℝ a.2.val (f a.1 z.1) z.2‖
  obtain ⟨C, hC, hb⟩ := finiteCompactUpperBound (fun _ : J => A ×ˢ K) value
    (fun _ => hA.prod hK)
    (fun a => (hjet a.1 a.2.val (Nat.le_of_lt_succ a.2.isLt)).norm)
  exact ⟨C, hC, fun i j hj p hp x hx =>
    hb (i, ⟨j, Nat.lt_succ_of_le hj⟩) (p, x) ⟨hp, hx⟩⟩

/-- Changes of material coordinates can be performed before taking the compact bounds.
The estimates then concern derivatives of the actual pullbacks. -/
theorem compactChartPullbackFiniteOrders {I H : Type*} [Finite I]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (r : ℕ) (f : I → H → F)
    (chart : I → E → H) (K U : I → Set E) (V : I → Set H)
    (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ U i) (hc : ∀ i, ContDiffOn ℝ r (chart i) (U i))
    (hmap : ∀ i, MapsTo (chart i) (U i) (V i))
    (hf : ∀ i, ContDiffOn ℝ r (f i) (V i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ j (f i ∘ chart i) x‖ ≤ C :=
  compactChartFiniteOrders r (fun i => f i ∘ chart i) K U hK hU hKU
    (fun i => (hf i).comp (hc i) (hmap i))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- On an open joint chart the spatial derivative at a fixed parameter is the joint
higher derivative restricted to the spatial factors. No extension across the boundary
of the chart is required. -/
theorem spatialIteratedFDerivOnChart (r j : ℕ) (hj : j ≤ r) (f : P × E → F)
    (U : Set (P × E)) (hU : IsOpen U) (hf : ContDiffOn ℝ r f U)
    (p : P) (x : E) (hx : (p, x) ∈ U) :
    iteratedFDeriv ℝ j (fun y => f (p, y)) x =
      (iteratedFDeriv ℝ j f (p, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ P E) := by
  let L : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  let shift : P × E → P × E := fun z => (p, 0) + z
  let T := shift ⁻¹' U
  let g : P × E → F := fun z => f (shift z)
  have hshift : ContDiff ℝ r shift := contDiff_const.add contDiff_id
  have hT : IsOpen T := hU.preimage hshift.continuous
  have hV : IsOpen (L ⁻¹' T) := hT.preimage L.continuous
  have hxT : L x ∈ T := by simpa [T, shift, L] using hx
  have hg : ContDiffOn ℝ r g T := hf.comp hshift.contDiffOn (fun _ hz => hz)
  have heq : (fun y => f (p, y)) = g ∘ L := by
    funext y
    simp [g, shift, L]
  rw [heq]
  calc
    iteratedFDeriv ℝ j (g ∘ L) x = iteratedFDerivWithin ℝ j (g ∘ L) (L ⁻¹' T) x :=
      ((iteratedFDerivWithin_of_isOpen j hV) hxT).symm
    _ = (iteratedFDerivWithin ℝ j g T (L x)).compContinuousLinearMap (fun _ => L) :=
      L.iteratedFDerivWithin_comp_right hg hT.uniqueDiffOn hV.uniqueDiffOn hxT
        (by exact_mod_cast hj)
    _ = (iteratedFDeriv ℝ j f (p, x)).compContinuousLinearMap (fun _ => L) := by
      rw [(iteratedFDerivWithin_of_isOpen j hT) hxT]
      simp [g, shift, L, iteratedFDeriv_comp_add_left]

/-- Joint smoothness on an open chart gives joint continuity of the actual spatial jets
on that chart, including the top derivative when only finite smoothness is supplied. -/
theorem continuousOn_spatialIteratedFDeriv (r j : ℕ) (hj : j ≤ r) (f : P × E → F)
    (U : Set (P × E)) (hU : IsOpen U) (hf : ContDiffOn ℝ r f U) :
    ContinuousOn (fun z : P × E => iteratedFDeriv ℝ j (fun y => f (z.1, y)) z.2) U := by
  let restrictJet := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin j => ContinuousLinearMap.inr ℝ P E)
  have hwithin := hf.continuousOn_iteratedFDerivWithin
    (m := j) (by exact_mod_cast hj) hU.uniqueDiffOn
  have heq := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) j hU
  have hrestricted := restrictJet.continuous.comp_continuousOn (hwithin.congr heq.symm)
  apply hrestricted.congr
  intro z hz
  exact spatialIteratedFDerivOnChart r j hj f U hU hf z.1 z.2 hz

/-- Genuine jointly `C^r` fields on open marked charts admit one spatial-jet bound for
a compact parameter set, a compact material buffer, all labels and all orders up to `r`. -/
theorem compactSmoothParameterFiniteOrdersOn {I : Type*} [Finite I]
    (r : ℕ) (f : I → P × E → F) (U : I → Set (P × E)) (hU : ∀ i, IsOpen (U i))
    (hf : ∀ i, ContDiffOn ℝ r (f i) (U i)) (A : Set P) (K : Set E)
    (hA : IsCompact A) (hK : IsCompact K) (hAK : ∀ i, A ×ˢ K ⊆ U i) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ p ∈ A, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => f i (p, y)) x‖ ≤ C := by
  apply compactParameterFiniteOrders r (fun i p y => f i (p, y)) A K hA hK
  intro i j hj
  exact (continuousOn_spatialIteratedFDeriv r j hj (f i) (U i) (hU i) (hf i)).mono (hAK i)

/-- The global joint-smoothness specialization. -/
theorem compactSmoothParameterFiniteOrders {I : Type*} [Finite I]
    (r : ℕ) (f : I → P × E → F) (hf : ∀ i, ContDiff ℝ r (f i)) (A : Set P) (K : Set E)
    (hA : IsCompact A) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, j ≤ r → ∀ p ∈ A, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => f i (p, y)) x‖ ≤ C :=
  compactSmoothParameterFiniteOrdersOn r f (fun _ => univ) (fun _ => isOpen_univ)
    (fun i => (hf i).contDiffOn) A K hA hK (fun _ => subset_univ _)

#print axioms compactChartFiniteOrders
#print axioms compactIteratedFDerivBound
#print axioms compactParameterFiniteOrders
#print axioms compactChartPullbackFiniteOrders
#print axioms spatialIteratedFDerivOnChart
#print axioms continuousOn_spatialIteratedFDeriv
#print axioms compactSmoothParameterFiniteOrdersOn
#print axioms compactSmoothParameterFiniteOrders

end CriticalEmbedding.Coefficients.Continuation
