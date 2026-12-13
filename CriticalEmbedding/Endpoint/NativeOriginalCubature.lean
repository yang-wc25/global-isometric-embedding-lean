import CriticalEmbedding.Endpoint.NativeOrdinaryRecursionFamily
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Cubature for the original density at each ordinary lattice site

A continuous density on the compact angular support may vanish on an open
set. Carathéodory's theorem in the moment space applies to its normalized
barycenter even in this case. Splitting a positive weight between copies
of its own node makes the number of slots uniform across all occupied
sites. Multiplication by the original mass restores the unnormalized law.
-/

noncomputable section
open Set Filter Metric Matrix MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical Matrix Matrix.Norms.Elementwise ComplexOrder MatrixOrder ComplexConjugate NNReal ENNReal
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04 Convergence Convergence.Smoothing CriticalEmbedding.Installation
open PrimaryGaussianTransport PhysicalSiteSampling
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1800000

section ConvexReading

variable {Θ V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A positive affine reading of a specified point in the original
range. Here no topological or measure assumptions are used. -/
private structure PositiveReading (φ : Θ → V) (x : V) (N : ℕ) where
  node : Fin N → Θ
  weight : Fin N → ℝ
  positive : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  read : ∑ i, weight i • φ (node i) = x

private theorem PositiveReading.count_positive {φ : Θ → V} {x : V} {m : ℕ}
    (R : PositiveReading φ x m) : 0 < m := by
  cases m with
  | zero => simpa using R.total
  | succ k => exact Nat.succ_pos k

/-- The node with index zero keeps exactly its previous total weight. -/
private def PositiveReading.duplicate {φ : Θ → V} {x : V} {m : ℕ}
    (R : PositiveReading φ x (m+1)) : PositiveReading φ x (m+2) := by
  let node : Fin (m+2) → Θ := Fin.cons (R.node 0) R.node
  let tail : Fin (m+1) → ℝ := Fin.cons (R.weight 0/2) (fun i => R.weight i.succ)
  let weight : Fin (m+2) → ℝ := Fin.cons (R.weight 0/2) tail
  have halves : R.weight 0/2+R.weight 0/2=R.weight 0 := add_halves _
  refine ⟨node,weight,?_,?_,?_⟩
  · intro i
    refine Fin.cases (half_pos (R.positive 0)) (fun j => ?_) i
    exact Fin.cases (half_pos (R.positive 0)) (fun l => R.positive l.succ) j
  · calc
      ∑ i,weight i = R.weight 0/2 + (R.weight 0/2 + ∑ j : Fin m,R.weight j.succ) := by
        rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i : Fin (m+1) => weight i.succ)] <;> rfl
      _ = ∑ i,R.weight i := by rw [← add_assoc,halves,Fin.sum_univ_succ]
      _ = 1 := R.total
  · calc
      ∑ i,weight i • φ (node i) = (R.weight 0/2) • φ (R.node 0) +
          ((R.weight 0/2) • φ (R.node 0) + ∑ j : Fin m,R.weight j.succ • φ (R.node j.succ)) := by
        rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i : Fin (m+1) => weight i.succ • φ (node i.succ))] <;> rfl
      _ = ∑ i,R.weight i • φ (R.node i) := by
        rw [← add_assoc,← add_smul,halves,Fin.sum_univ_succ]
      _ = x := R.read

private theorem PositiveReading.extend {φ : Θ → V} {x : V} {m N : ℕ}
    (R : PositiveReading φ x m) (hm : m ≤ N) : Nonempty (PositiveReading φ x N) := by
  induction N, hm using Nat.le_induction with
  | base => exact ⟨R⟩
  | succ b _ ih =>
    obtain ⟨T⟩ := ih
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 T.count_positive)
    | succ k => exact ⟨T.duplicate⟩

private theorem independentReading_of_mem {φ : Θ → V} {x : V} (mem : x∈convexHull ℝ (range φ)) :
    ∃ N ≤ Module.finrank ℝ V+1,∃ R : PositiveReading φ x N, Function.Injective (φ ∘ R.node) := by
  classical
  obtain ⟨I,fi,z,w,covered,indep,pos,total,read⟩ := eq_pos_convex_span_of_mem_convexHull mem
  letI : Fintype I := fi
  choose node hnode using fun i => covered (mem_range_self i)
  let e := (Fintype.equivFin I).symm
  have ht : ∑ i,w (e i)=1 := (e.sum_comp w).trans total
  have he : ∑ i,w (e i) • φ (node (e i))=x := by
    simpa only [hnode] using (e.sum_comp (fun i => w i • z i)).trans read
  let R : PositiveReading φ x (Fintype.card I) :=
    ⟨fun i => node (e i),fun i => w (e i),fun i => pos (e i),ht,he⟩
  refine ⟨Fintype.card I,indep.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1),R,?_⟩
  intro i j h
  apply e.injective
  apply indep.injective
  change φ (node (e i))=φ (node (e j)) at h
  simpa only [hnode] using h

private theorem convexReading_of_mem {φ : Θ → V} {x : V} (mem : x∈convexHull ℝ (range φ)) :
    Nonempty (PositiveReading φ x (Module.finrank ℝ V+1)) := by
  obtain ⟨N,hN,R,_⟩ := independentReading_of_mem mem
  exact R.extend hN

/-- For a compact source, include all its barycentric readings in the
continuous image of one compact product. This proves closedness even
when the moment image lies in a proper affine subspace. -/
private theorem compact_moment_hull [TopologicalSpace Θ] [CompactSpace Θ]
    (φ : Θ → V) (continuous : Continuous φ) : IsCompact (convexHull ℝ (range φ)) := by
  classical
  let N := Module.finrank ℝ V+1
  let simplex := {w : Fin N → Icc (0:ℝ) 1 | ∑ i,(w i:ℝ)=1}
  have cl : IsClosed simplex := by
    apply isClosed_eq (g:=fun _ => (1:ℝ)) _ continuous_const
    fun_prop
  letI : CompactSpace simplex := isCompact_iff_compactSpace.mp cl.isCompact
  let eval := fun q : simplex × (Fin N → Θ) => ∑ i,((q.1.val i:ℝ) • φ (q.2 i))
  have ce : Continuous eval := by
    apply continuous_finsetSum
    intro i _
    have cw : Continuous (fun q : simplex × (Fin N → Θ) => (q.1.val i : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    exact cw.smul (continuous.comp ((continuous_apply i).comp continuous_snd))
  have eqRange : convexHull ℝ (range φ)=range eval := by
    ext x
    constructor
    · intro hx
      obtain ⟨R⟩ := convexReading_of_mem hx
      let w : Fin N → Icc (0:ℝ) 1 := fun i => ⟨R.weight i,(R.positive i).le,by
        calc
          R.weight i ≤ ∑ j,R.weight j := Finset.single_le_sum (fun j _ => (R.positive j).le) (Finset.mem_univ i)
          _ = 1 := R.total⟩
      exact ⟨(⟨w,R.total⟩,R.node),R.read⟩
    · rintro ⟨⟨w,z⟩,rfl⟩
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => (w.val i).property.1) w.property
        (fun i _ => subset_convexHull ℝ _ (mem_range_self (z i)))
  rw [eqRange]
  exact isCompact_range ce

/-- The unpadded support at one occupied site has distinct moment
vectors. Its cardinal is bounded uniformly before the law is chosen. -/
theorem exists_compact_probability_rule_injective [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (φ : Θ → V) (continuous : Continuous φ)
    (integrable : Integrable φ μ) :
    ∃ N ≤ Module.finrank ℝ V+1,∃ R : PositiveMomentRule μ φ N,0<N ∧ Function.Injective (φ ∘ R.node) := by
  have hx := (convex_convexHull ℝ (range φ)).integral_mem
    (compact_moment_hull φ continuous).isClosed
    (ae_of_all μ (fun θ => subset_convexHull ℝ _ (mem_range_self (f:=φ) θ))) integrable
  obtain ⟨N,bound,R,inj⟩ := independentReading_of_mem hx
  exact ⟨N,bound,⟨R.node,R.weight,R.positive,R.total,R.read⟩,R.count_positive,inj⟩

/-- The prescribed slot count depends only on the ambient moment
dimension. The law may be singular and its support may be disconnected. -/
theorem exists_compact_probability_rule [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (φ : Θ → V) (continuous : Continuous φ)
    (integrable : Integrable φ μ) :
    Nonempty (PositiveMomentRule μ φ (Module.finrank ℝ V+1)) := by
  have hx := (convex_convexHull ℝ (range φ)).integral_mem
    (compact_moment_hull φ continuous).isClosed
    (ae_of_all μ (fun θ => subset_convexHull ℝ _ (mem_range_self (f:=φ) θ))) integrable
  obtain ⟨R⟩ := convexReading_of_mem hx
  exact ⟨⟨R.node,R.weight,R.positive,R.total,R.read⟩⟩

end ConvexReading

section FiniteCorrection

variable {I : Type*} [Fintype I]

/-- Coordinate change from measured columns back to the original slots. -/
private def correctedCoordinates (T : I → I → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := x i + ∑ j, T i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem correctedCoordinates_bound (T : I → I → ℝ) (w : I → ℝ)
    (pos : ∀ i, 0 < w i) {η : ℝ} (small : η < 1)
    (rows : ∀ i, ∑ j, |T i j| * w j ≤ η * w i)
    (x : I → ℝ) {b : ℝ} (read : ∀ i, |correctedCoordinates T x i| ≤ b * w i) (i : I) :
    |x i| ≤ b / (1 - η) * w i := by
  classical
  obtain ⟨k,_,largest⟩ := Finset.exists_max_image Finset.univ
    (fun j => |x j| / w j) ⟨i, Finset.mem_univ i⟩
  let r := |x k| / w k
  have rn : 0 ≤ r := div_nonneg (abs_nonneg _) (pos k).le
  have peak : r * w k = |x k| := div_mul_cancel₀ _ (pos k).ne'
  have cap (j : I) : |x j| ≤ r * w j := (div_le_iff₀ (pos j)).mp (largest j (Finset.mem_univ j))
  have off : |∑ j, T k j * x j| ≤ r * (η * w k) := by
    calc
      _ ≤ ∑ j, |T k j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, r * (|T k j| * w j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (cap j) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (rows k) rn
  have worst : r * w k ≤ b * w k + r * (η * w k) := by
    rw [peak, show x k = correctedCoordinates T x k - ∑ j, T k j * x j from
      (add_sub_cancel_right (x k) (∑ j, T k j * x j)).symm]
    exact (abs_sub _ _).trans (add_le_add (read k) off)
  have paid : r ≤ b / (1-η) := by
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    apply (mul_le_mul_iff_left₀ (pos k)).mp
    linarith only [worst]
  exact (cap i).trans (mul_le_mul_of_nonneg_right paid (pos i).le)

/-- Rebalance positive masses without moving any nodes. The error
estimate is relative even if individual node weights are tiny. -/
theorem exists_positive_cubature_correction (T : I → I → ℝ) (w : I → ℝ)
    (pos : ∀ i, 0 < w i) {η : ℝ} (small : η < 1/2)
    (rows : ∀ i, ∑ j, |T i j| * w j ≤ η * w i) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - w i| ≤ η / (1-η) * w i) ∧
      (∀ i, u i + ∑ j, T i j * u j = w i) ∧
      ((∀ j, ∑ i, T i j = 0) → ∑ i, u i = ∑ i, w i) := by
  have lt : η < 1 := by linarith
  let A := correctedCoordinates T
  have inj : Function.Injective A := by
    intro x y same
    have zero : A (x-y) = 0 := by rw [map_sub, same, sub_self]
    have paid (i : I) : |A (x-y) i| ≤ 0 * w i := by rw [zero]; simp
    funext i
    have h := correctedCoordinates_bound T w pos lt rows (x-y) paid i
    simpa only [Pi.sub_apply, zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] using h
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective (f:=A)).mp inj w
  have eq (i : I) : u i + ∑ j, T i j * u j = w i := congrFun hu i
  have forcing (i : I) : |A (u-w) i| ≤ η * w i := by
    rw [map_sub, hu, Pi.sub_apply]
    change |w i - (w i + ∑ j, T i j * w j)| ≤ _
    rw [show w i - (w i + ∑ j, T i j * w j) = -(∑ j, T i j * w j) by ring, abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans (le_of_eq ?_) (rows i)
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul, abs_of_pos (pos j)]
  have close (i : I) : |u i - w i| ≤ η / (1-η) * w i :=
    correctedCoordinates_bound T w pos lt rows (u-w) forcing i
  refine ⟨u,?_,close,eq,?_⟩
  · intro i
    have ratio : η / (1-η) < 1 := (div_lt_iff₀ (sub_pos.mpr lt)).mpr (by linarith)
    have h := (close i).trans_lt (mul_lt_mul_of_pos_right ratio (pos i))
    linarith only [h,neg_le_abs (u i - w i)]
  · intro mass
    have total : (∑ i, (u i + ∑ j, T i j * u j)) = ∑ i, w i :=
      Finset.sum_congr rfl (fun i _ => eq i)
    rw [Finset.sum_add_distrib, Finset.sum_comm (f:=fun i j => T i j * u j)] at total
    simpa only [← Finset.sum_mul, mass, zero_mul, Finset.sum_const_zero, add_zero] using total

/-- Cancellation holds in any observation space, including functions
of the chart variable. Every term outside the represented span remains
in the explicit error and uses the very same corrected weights. -/
theorem corrected_cubature_readout (T : I → I → ℝ) (w u : I → ℝ)
    (solve : ∀ i, u i + ∑ j, T i j * u j = w i)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (prior measured : I → Y) :
    ∑ j, u j • measured j = (∑ i, w i • prior i) +
      ∑ j, u j • (measured j - prior j - ∑ i, T i j • prior i) := by
  have account : ∑ i, w i • prior i =
      (∑ j, u j • prior j) + ∑ j, u j • (∑ i, T i j • prior i) := by
    simp only [← solve, add_smul, Finset.sum_add_distrib, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [account]
  simp only [smul_sub,Finset.sum_sub_distrib]
  abel

/-- A mass preserving transfer of slot weights. The target stays
the original moment integral even when observations change. -/
theorem PositiveMomentRule.corrected_readout {Θ V : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ν : Measure Θ} {φ : Θ → V} {N : ℕ} (R : PositiveMomentRule ν φ N)
    (T : Fin N → Fin N → ℝ) {η : ℝ} (small : η < 1/2)
    (rows : ∀ i, ∑ j, |T i j| * R.weight j ≤ η * R.weight i)
    (mass : ∀ j, ∑ i, T i j = 0) :
    ∃ u : Fin N → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧
      (∀ i, |u i - R.weight i| ≤ η / (1-η) * R.weight i) ∧
      ∀ measured : Fin N → V, ∑ j, u j • measured j = (∫ θ, φ θ ∂ν) +
        ∑ j, u j • (measured j - φ (R.node j) - ∑ i, T i j • φ (R.node i)) := by
  obtain ⟨u,positive,close,solve,total⟩ :=
    exists_positive_cubature_correction T R.weight R.positive small rows
  refine ⟨u,positive,(total mass).trans R.total,close,?_⟩
  intro measured
  rw [← R.moment]
  exact corrected_cubature_readout T R.weight u solve (fun i => φ (R.node i)) measured

#print axioms exists_positive_cubature_correction
#print axioms corrected_cubature_readout
#print axioms PositiveMomentRule.corrected_readout

/-- The same relative gain controls every normed observation, including
an iterated derivative at any point of the observation domain. -/
theorem cubature_error_of_relative_gain (w u : I → ℝ) {η : ℝ}
    (small : η < 1) (pos : ∀ i, 0 < u i)
    (close : ∀ i, |u i - w i| ≤ η / (1-η) * w i)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (err : I → Y) (cost : I → ℝ) (bound : ∀ i, ‖err i‖ ≤ cost i) :
    ‖∑ j, u j • err j‖ ≤ (∑ j, w j * cost j) / (1-η) := by
  have denom := sub_pos.mpr small
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have cap : u i ≤ w i / (1-η) := by
    calc
      _ ≤ w i + η / (1-η) * w i := by linarith only [le_abs_self (u i - w i), close i]
      _ = _ := by field_simp; ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pos i)]
  calc
    _ ≤ u i * cost i := mul_le_mul_of_nonneg_left (bound i) (pos i).le
    _ ≤ w i / (1-η) * cost i :=
      mul_le_mul_of_nonneg_right cap ((norm_nonneg _).trans (bound i))
    _ = _ := by ring

/-- Sum signed feedback matrices by degree before solving. The same
positive weights work for all observations of the columns. -/
theorem graded_cubature_correction {K : Type*} [Fintype K]
    (T : K → I → I → ℝ) (w : I → ℝ) (pos : ∀ i, 0 < w i)
    (fee : K → ℝ) (small : ∑ k, fee k < 1/2)
    (rows : ∀ k i, ∑ j, |T k i j| * w j ≤ fee k * w i) :
    let η := ∑ k, fee k
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - w i| ≤ η / (1-η) * w i) ∧
      (∀ i, u i + ∑ j, (∑ k, T k i j) * u j = w i) ∧
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        (prior measured : I → Y) (cost : I → ℝ),
        (∀ j, ‖measured j - prior j - ∑ k, ∑ i, T k i j • prior i‖ ≤ cost j) →
        ‖(∑ j, u j • measured j) - ∑ i, w i • prior i‖ ≤ (∑ j, w j * cost j) / (1-η) := by
  intro η
  let A := fun i j => ∑ k, T k i j
  have paid (i : I) : ∑ j, |A i j| * w j ≤ η * w i := by
    calc
      _ ≤ ∑ j, (∑ k, |T k i j|) * w j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pos j).le
      _ = ∑ k, ∑ j, |T k i j| * w j := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
      _ ≤ ∑ k, fee k * w i := Finset.sum_le_sum fun k _ => rows k i
      _ = _ := (Finset.sum_mul _ _ _).symm
  obtain ⟨u,up,close,solve,_⟩ := exists_positive_cubature_correction A w pos small paid
  refine ⟨u,up,close,solve,?_⟩
  intro Y _ _ prior measured cost bound
  rw [corrected_cubature_readout A w u solve prior measured, add_sub_cancel_left]
  refine cubature_error_of_relative_gain w u (η:=η) (by dsimp [η]; linarith) up close _ cost ?_
  intro j
  have column : ∑ i, A i j • prior i = ∑ k, ∑ i, T k i j • prior i := by
    simp only [A, Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [column]
  exact bound j

#print axioms cubature_error_of_relative_gain
#print axioms graded_cubature_correction

/-- Apply the gain estimate to a residual known only on an observer
chart. Smoothness is needed at the point of observation only. -/
theorem corrected_cubature_observer_jet (w u : I → ℝ) {η : ℝ}
    (small : η < 1) (pos : ∀ i, 0 < u i)
    (close : ∀ i, |u i - w i| ≤ η / (1-η) * w i)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set X} (op : IsOpen s) {x : X} (hx : x ∈ s)
    (k : ℕ) (f : X → Y) (err : I → X → Y)
    (same : Set.EqOn f (fun y => ∑ i, u i • err i y) s)
    (reg : ∀ i, ContDiffAt ℝ k (err i) x)
    (cost : I → ℝ) (bound : ∀ i, ‖iteratedFDerivWithin ℝ k (err i) s x‖ ≤ cost i) :
    ‖iteratedFDerivWithin ℝ k f s x‖ ≤ (∑ i, w i * cost i) / (1-η) := by
  have atPoint (i : I) : ‖iteratedFDeriv ℝ k (err i) x‖ ≤ cost i := by
    simpa only [iteratedFDerivWithin_of_isOpen k op hx] using bound i
  have split : iteratedFDerivWithin ℝ k f s x =
      ∑ i, u i • iteratedFDeriv ℝ k (err i) x := by
    rw [same.iteratedFDerivWithin k hx, iteratedFDerivWithin_of_isOpen k op hx,
      iteratedFDeriv_fun_sum_apply (fun i _ => (reg i).const_smul (u i))]
    exact Finset.sum_congr rfl (fun i _ => iteratedFDeriv_const_smul_apply' (reg i))
  rw [split]
  exact cubature_error_of_relative_gain w u small pos close
    (fun i => iteratedFDeriv ℝ k (err i) x) cost atPoint

#print axioms corrected_cubature_observer_jet

end FiniteCorrection

section DegreeTable

variable {σ : Type*} [Fintype σ]

/-- One slot per exponent in the finite coordinatewise degree box,
including the constant. Repetition of nodes is permitted. -/
def originalCubatureSlots (σ : Type*) [Fintype σ] (P : ℕ) : ℕ :=
  Fintype.card (PolynomialMomentIndex σ P)+1

theorem originalCubatureSlots_pos (P : ℕ) : 0 < originalCubatureSlots σ P := Nat.succ_pos _

theorem originalCubatureSlots_eq (P : ℕ) :
    originalCubatureSlots σ P=(P+1)^(Fintype.card σ) := by
  classical
  let zero : σ → Fin (P+1) := fun _ => 0
  have zero_eval : boundedMomentExponent P zero=0 := by
    ext j
    simp [boundedMomentExponent_apply,zero]
  let encode : Option (PolynomialMomentIndex σ P) → (σ → Fin (P+1))
    | none => zero
    | some i => i.val
  have inj : Function.Injective encode := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        exact False.elim (j.property ((congrArg (boundedMomentExponent P) h.symm).trans zero_eval))
    | some i =>
      cases b with
      | none => exact False.elim (i.property ((congrArg (boundedMomentExponent P) h).trans zero_eval))
      | some j => exact congrArg Option.some (Subtype.ext h)
  have surj : Function.Surjective encode := by
    intro v
    by_cases vanishes : boundedMomentExponent P v=0
    · exact ⟨none,(boundedMomentExponent_injective P) (zero_eval.trans vanishes.symm)⟩
    · exact ⟨some ⟨v,vanishes⟩,rfl⟩
  have cards := Fintype.card_congr (Equiv.ofBijective encode ⟨inj,surj⟩)
  simpa [originalCubatureSlots] using cards

variable {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- The same positive nodes integrate the normalized polynomial and
recover the integral against the original finite measure after restoring
its mass. No hypothesis about open sets of positive measure is needed. -/
theorem exists_original_degree_cubature (μ : Measure Θ) [IsFiniteMeasure μ] (occupied : μ univ≠0)
    (coordinates : Θ → σ → ℝ) (continuous : Continuous coordinates) (P : ℕ) :
    ∃ R : PositiveMomentRule (samplingProbability μ)
        (polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates) (originalCubatureSlots σ P),
      (∑ j,μ.real univ*R.weight j=μ.real univ) ∧
      (∀ j,0<μ.real univ*R.weight j) ∧
      ∀ p : MvPolynomial σ ℝ,p.totalDegree≤P →
        (∑ j,R.weight j*MvPolynomial.eval (coordinates (R.node j)) p =
          ∫ θ,MvPolynomial.eval (coordinates θ) p ∂samplingProbability μ) ∧
        (∑ j,(μ.real univ*R.weight j)*MvPolynomial.eval (coordinates (R.node j)) p =
          ∫ θ,MvPolynomial.eval (coordinates θ) p ∂μ) := by
  letI := samplingProbability_univ μ occupied
  let φ := polynomialMoments (polynomialMomentExponent (σ:=σ) P) coordinates
  have integrable : Integrable φ (samplingProbability μ) :=
    polynomialMoments_integrable _ _ _ continuous
  obtain ⟨rule⟩ := exists_compact_probability_rule (samplingProbability μ) φ
    (polynomialMoments_continuous _ _ continuous) integrable
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (PolynomialMomentIndex σ P))+1=originalCubatureSlots σ P := by
    simp only [finrank_euclideanSpace,originalCubatureSlots]
  rw [hr] at rule
  have mass : 0<μ.real univ := ENNReal.toReal_pos occupied (measure_ne_top μ _)
  refine ⟨rule,by rw [← Finset.mul_sum,rule.total,mul_one],fun j => mul_pos mass (rule.positive j),?_⟩
  intro p degree
  have normed := rule.totalDegree_exact integrable p degree
  refine ⟨normed,?_⟩
  rw [show (∑ j,μ.real univ*rule.weight j*MvPolynomial.eval (coordinates (rule.node j)) p) =
      μ.real univ*(∑ j,rule.weight j*MvPolynomial.eval (coordinates (rule.node j)) p) by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
  rw [normed]
  exact samplingProbability_integral μ _

end DegreeTable

section WeightedFiber

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
variable {«ι» : Type*} (μ : Measure Z) (K : Set Z) (w : «ι» → K → ℝ≥0)

/-- The original site law on the actual compact source. -/
def nativeCubatureLaw (i : «ι») : Measure K :=
  (compactMaterialHaar K μ).withDensity (fun θ => (w i θ:ℝ≥0∞))

theorem nativeCubatureLaw_finite [μ.IsAddHaarMeasure] (compact : IsCompact K)
    (i : «ι») (smoothWeight : Continuous (w i)) : IsFiniteMeasure (nativeCubatureLaw μ K w i) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  letI := (compactMaterialHaar_spec K μ compact).1
  exact compactMaterialHaar_weight_finite _ _ smoothWeight

/-- A site is retained exactly when its original measure is nonzero. -/
def nativeOccupiedSites (sites : Finset «ι») : Finset «ι» :=
  sites.filter (fun i => nativeCubatureLaw μ K w i univ ≠ 0)

theorem mem_nativeOccupiedSites {sites : Finset «ι»} {i : «ι»} :
    i∈nativeOccupiedSites μ K w sites ↔ i∈sites ∧ nativeCubatureLaw μ K w i univ≠0 :=
  Finset.mem_filter

theorem nativeOccupiedSites_eq (sites : Finset «ι»)
    (occupied : ∀ i∈sites,nativeCubatureLaw μ K w i univ≠0) :
    nativeOccupiedSites μ K w sites=sites := by
  ext i
  exact ⟨fun h => ((mem_nativeOccupiedSites μ K w).mp h).1,
    fun hi => (mem_nativeOccupiedSites μ K w).mpr ⟨hi,occupied i hi⟩⟩

theorem nativeLaw_of_inactive {sites : Finset «ι»} {i : «ι»}
    (hi : i∈sites) (inactive : i∉nativeOccupiedSites μ K w sites) : nativeCubatureLaw μ K w i=0 := by
  apply Measure.measure_univ_eq_zero.mp
  by_contra occupied
  exact inactive ((mem_nativeOccupiedSites μ K w).mpr ⟨hi,occupied⟩)

/-- Omitting zero sites preserves arbitrary integrable readings, including
signed readings. No choice of a node in an empty support is involved. -/
theorem nativeOccupiedSites_sum [DecidableEq «ι»] {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (sites : Finset «ι») (row : «ι» → K → Y) :
    (∑ i∈nativeOccupiedSites μ K w sites,∫ θ,row i θ ∂nativeCubatureLaw μ K w i)=
      ∑ i∈sites,∫ θ,row i θ ∂nativeCubatureLaw μ K w i := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi omitted
  rw [nativeLaw_of_inactive μ K w hi omitted]
  simp

/-- These are linear coordinates on the entire original mark space. -/
def nativeCubatureCoordinates (x : Z) : Fin (Module.finrank ℝ Z) → ℝ :=
  (Module.finBasis ℝ Z).equivFun x

theorem nativeCubatureCoordinates_continuous : Continuous (nativeCubatureCoordinates (Z:=Z)) :=
  (Module.finBasis ℝ Z).equivFun.toLinearMap.continuous_of_finiteDimensional

/-- In this scalar readout only the nodes and positive weights are used.
It preserves precisely those previously elected for the full degree
table. Its scalar moment is fixed before the image pivot is selected. -/
def PositiveMomentRule.scalarReadout {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ν : Measure Θ} {φ : Θ → V} {N : ℕ}
    (R : PositiveMomentRule ν φ N) : PositiveMomentRule ν (fun _ => (0:ℝ)) N :=
  ⟨R.node,R.weight,R.positive,R.total,by simp⟩

variable {P : ℕ} {Θ : Type*} [MeasurableSpace Θ]

/-- The dependent type of the rule is fixed by the site law and its mark.
Keep these parameters visible when the index runs over the occupied set. -/
abbrev NativeCubatureSiteRule (ν : Measure Θ) (mark : Θ → Z) (P N : ℕ) :=
  PositiveMomentRule (samplingProbability ν)
      (polynomialMoments (polynomialMomentExponent (σ:=Fin (Module.finrank ℝ Z)) P)
        (fun θ => nativeCubatureCoordinates (mark θ))) N

/-- The full set of normalized and unnormalized cubature identities
for the actual affine mark sent to the observer at this site. -/
def OriginalFiberPolynomialReading (ν : Measure Θ) (mark : Θ → Z)
    {N : ℕ} (rule : NativeCubatureSiteRule ν mark P N) : Prop :=
  (∑ j,ν.real univ*rule.weight j=ν.real univ) ∧
  (∀ j,0<ν.real univ*rule.weight j) ∧
  ∀ p : MvPolynomial (Fin (Module.finrank ℝ Z)) ℝ,p.totalDegree≤P →
    (∑ j,rule.weight j*MvPolynomial.eval (nativeCubatureCoordinates (mark (rule.node j))) p =
      ∫ θ,MvPolynomial.eval (nativeCubatureCoordinates (mark θ)) p ∂samplingProbability ν) ∧
    (∑ j,(ν.real univ*rule.weight j)*MvPolynomial.eval (nativeCubatureCoordinates (mark (rule.node j))) p =
      ∫ θ,MvPolynomial.eval (nativeCubatureCoordinates (mark θ)) p ∂ν)

/-- Equivalently, these are the moments of the genuine affine pushforward
of the density times restricted Haar. -/
theorem OriginalFiberPolynomialReading.pushforward {N : ℕ} [TopologicalSpace Θ] [OpensMeasurableSpace Θ]
    {ν : Measure Θ} {mark : Θ → Z} (continuous : Continuous mark)
    {rule : NativeCubatureSiteRule ν mark P N}
    (h : OriginalFiberPolynomialReading ν mark rule)
    (p : MvPolynomial (Fin (Module.finrank ℝ Z)) ℝ) (degree : p.totalDegree≤P) :
    (∑ j,(ν.real univ*rule.weight j)*MvPolynomial.eval (nativeCubatureCoordinates (mark (rule.node j))) p) =
      ∫ u,MvPolynomial.eval (nativeCubatureCoordinates u) p ∂(ν.map mark) := by
  let f := fun u : Z => MvPolynomial.eval (nativeCubatureCoordinates u) p
  have cf : Continuous f := (MvPolynomial.continuous_eval p).comp nativeCubatureCoordinates_continuous
  change _=∫ u,f u ∂(ν.map mark)
  rw [integral_map continuous.aemeasurable cf.aestronglyMeasurable]
  exact (h.2.2 p degree).2

/-- Every occupied site gets an actual positive rule for its unchanged
density. Only the mark read by the polynomial varies between sites. -/
theorem exists_native_site_cubature [μ.IsAddHaarMeasure] (compact : IsCompact K) (sites : Finset «ι»)
    (cw : ∀ i∈sites,Continuous (w i)) (mark : «ι» → K → Z) (cm : ∀ i∈sites,Continuous (mark i))
    (degree : ℕ) :
    let active := nativeOccupiedSites μ K w sites
    let count := originalCubatureSlots (Fin (Module.finrank ℝ Z)) degree
    ∃ rule : ∀ i : ↥active,NativeCubatureSiteRule (nativeCubatureLaw μ K w i.val) (mark i.val) degree count,
      ∀ i : ↥active,OriginalFiberPolynomialReading (P:=degree) (N:=count) (nativeCubatureLaw μ K w i.val) (mark i.val) (rule i) := by
  intro active count
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  have atSite (i : ↥active) :
      ∃ R : NativeCubatureSiteRule (nativeCubatureLaw μ K w i.val) (mark i.val) degree count,
        OriginalFiberPolynomialReading (P:=degree) (N:=count) (nativeCubatureLaw μ K w i.val) (mark i.val) R := by
    obtain ⟨inside,occupied⟩ := (mem_nativeOccupiedSites μ K w).mp i.property
    letI := nativeCubatureLaw_finite μ K w compact i.val (cw i.val inside)
    exact exists_original_degree_cubature (nativeCubatureLaw μ K w i.val) occupied
      (fun θ => nativeCubatureCoordinates (mark i.val θ))
      (nativeCubatureCoordinates_continuous.comp (cm i.val inside)) degree
  choose rules exactness using atSite
  exact ⟨rules,exactness⟩

end WeightedFiber

variable {n k : ℕ} {S M : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "I₀" => Fin n
local notation "Pos" => {t : ℝ // 0<t}
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} {«D» : NormalMeanChart S k F e σ}

section OrdinaryField

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
variable {x₀ : E n} {c : KernelAtlasChart «D».row («D».row x₀).ker x₀}
variable {T : OrdinaryRecursionMaterial «D» c (E n × Z)} {μ : Measure Z} [μ.IsAddHaarMeasure] {support : Set Z}
variable (family : OrdinaryAngularSection T μ support)
variable {κ τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
variable (basis : Module.Basis κ ℝ («D».row x₀).ker) (probe : Matrix τ κ ℂ) (cols : Matrix (Fin n) τ ℂ)

/-- The degree fixes the slot count before widths or centers are
specified. Each node is then selected from the actual angular source
at its site. The differential readout below is the metric variation of
the reconstructed physical field. -/
def OrdinaryAngularSection.CubatureLatticeMetric (ck : IsCompact support) (χ : X → ℝ)
    (s J L degree : ℕ) (ε rad a₀ price : ℝ) : Prop :=
  let count := originalCubatureSlots (Fin (Module.finrank ℝ Z)) degree
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (E k)
  ∀ a∈Ioc (0:ℝ) a₀,∀ (r d v b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
  ∀ sites : Finset (I₀ → ℤ),(∀ i∈sites,physicalLatticeSite (r:ℝ) i∈closedBall x₀ ε) →
  ∀ (weight : (I₀ → ℤ) → support → ℝ≥0) (cw : ∀ i∈sites,Continuous (weight i)),
  let active := nativeOccupiedSites μ support weight sites
  let inSites := fun i : ↥active => ((mem_nativeOccupiedSites μ support weight).mp i.property).1
  let mark := fun (i : I₀ → ℤ) (u : support) => family.point (physicalLatticeSite (r:ℝ) i)+a • u.val
  ∃ rules : ∀ i : ↥active,NativeCubatureSiteRule (nativeCubatureLaw μ support weight i.val) (mark i.val) degree count,
    (∀ i : ↥active,OriginalFiberPolynomialReading (P:=degree) (N:=count) (nativeCubatureLaw μ support weight i.val) (mark i.val) (rules i)) ∧
    let R := originalFiberSampling μ support ck active count (fun i => weight i.val)
      (fun i => cw i.val (inSites i)) (fun _ _ => (0:ℝ)) (fun i => (rules i).scalarReadout)
    let z := fun l : Slot active count => PhysicalSiteSampling.center r l.1
    let p := fun l : Slot active count => (z l,mark l.1.val ((rules l.1).node l.2))
    ∃ member : ∀ l,p l∈T.domain,∀ (θ : X → ℝ) (t : X → ℝ≥0) (cap : ℝ),0≤cap →
      (∀ i,R.centerPrice r θ t i≤cap) → ∀ x∈closedBall x₀ ε,∀ ρ∈Icc (0:ℝ) 1,
      ∀ im : Bool,∀ u w : X,
        let q := fun l => physicalCutChannel χ (T.hessian (p l)) (T.sample _ (member l)).2.2.1
          (T.sample _ (member l)).2.2.2.2.1 (T.frequency (p l)) (z l) d ρ
          (T.history basis probe cols s (p l) (member l)) im
        let field := R.field r d θ t (fun i j => q (i,j))
        ForcingJet J v (ball x₀ rad) {x}
          (primaryMetricVariation G (reconstructedPosition «D».stress σ G field «D».frame str) u w)
          (cap*Real.sqrt count*price*‖«D».stress.symm (symmetricSquareProduct X u w)‖*
            ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2))

theorem OrdinaryAngularSection.cubatureLatticeMetric_of_scalar (ck : IsCompact support) (χ : X → ℝ)
    (s J L : ℕ) (ε rad a₀ price : ℝ)
    (read : family.LatticeMetric basis probe cols ck χ s J L ε rad a₀ price ℝ) :
    ∀ degree,family.CubatureLatticeMetric basis probe cols ck χ s J L degree ε rad a₀ price := by
  intro degree
  unfold OrdinaryAngularSection.CubatureLatticeMetric
  intro count G str a ha r d v b hrd hdb hb hv sites within weight cw active inSites mark
  have cm (i : I₀ → ℤ) (_ : i∈sites) : Continuous (mark i) :=
    continuous_const.add (continuous_subtype_val.const_smul a)
  obtain ⟨rules,readings⟩ := exists_native_site_cubature μ support weight ck sites cw mark cm degree
  refine ⟨rules,readings,?_⟩
  exact read a ha r d v b hrd hdb hb hv active
    (fun i hi => within i ((mem_nativeOccupiedSites μ support weight).mp hi).1)
    count (fun i => weight i.val) (fun i => cw i.val (inSites i)) (fun _ _ => (0:ℝ))
    (fun i => (rules i).scalarReadout)

end OrdinaryField

section Installed

variable {r : ℕ} {P K κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]
variable {x₀ : E n} («D») (c : KernelAtlasChart «D».row («D».row x₀).ker x₀)
variable {ν : Type*} [Fintype ν] [DecidableEq ν] (basis : Module.Basis ν ℝ («D».row x₀).ker)

/-- From one actual installed crossing select one phase cell, one ordinary
image chart and one spatial ball. At every order the finite-divisor collar
and the material prices precede the space widths. The angular degree then
fixes a common count for all occupied sites and all of their densities. -/
theorem exists_original_ordinary_cubature (hr : 4≤r) (hx₀ : x₀∈«D».domain) (sub : c.domain⊆«D».domain)
    (balance : Module.finrank ℝ S=Module.finrank ℝ (E k)+n)
    (s : NativeCubicCenter r «D».stress («D».metric x₀) (EuclideanSpace.basisFun I₀ ℝ).toBasis («D».row x₀) (fderiv ℝ «D».row x₀) P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,X) ∞ X (TangentSpace 𝓘(ℝ,X) : M → Type _))
    (base : X → M) (regular : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ base)
    (law : ∀ d,Measure (NativeMarkSource r d)) (haar : ∀ d,(law d).IsAddHaarMeasure)
    (B : ∀ d,Set (NativeMarkSource r d)) (compact : ∀ d,IsCompact (B d))
    (α : ℝ) (nz : σ≠0) (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (imm : ∀ x∈«D».domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) x))
    (χ : X → ℝ) (cχ : HasCompactSupport χ) (sχ : ContDiff ℝ ∞ χ) (oneχ : ∀ y,‖y‖<1 → χ y=1) :
    ∃ (A : NativeMarkedCell r X P X S (E k) I₀) (op : IsOpen A.guard) (sm : A.smoothOnGuard)
      (hit : A.works «D».stress («D».metric x₀) (EuclideanSpace.basisFun I₀ ℝ).toBasis s (law A.d) (B A.d) («D».nativeChartJet x₀)),
      let T := originalCellRecursionMaterial «D» hx₀ c s A op sm hit
      letI : (law A.d).IsAddHaarMeasure := haar A.d
      ∃ family : OrdinaryAngularSection T (law A.d) (B A.d),
        family.point=(fun x => A.sectionPoint («D».nativeChartJet x)) ∧ family.target=A.surd ∧
        family.scale=A.scale ∧ family.constant=A.constant ∧ family.cutoff=A.cutoff ∧
        let anchor := (x₀,family.point x₀)
        let rank := Module.finrank ℂ (T.symbol basis anchor).mulVecLin.range
        ∃ (probe : Matrix (Fin rank) ν ℂ) (cols : Matrix I₀ (Fin rank) ℂ) (W : T.ImageWindow basis probe cols),
          ∃ ε > (0:ℝ),∃ rad > (0:ℝ),ε≤rad/2 ∧
          (∀ x∈closedBall x₀ ε,NativeFiberSampling (law A.d) T.originalRate x (A.sectionPoint («D».nativeChartJet x))
            T.domain (B A.d) A.scale A.constant A.cutoff) ∧
          ∀ order : ℕ,∃ a₀ > (0:ℝ),a₀≤A.scale ∧ ∃ body : Set (X × NativeMarkSource r A.d),
            IsCompact body ∧ body⊆W.parameters ∧
            (∀ x∈closedBall x₀ ε,∀ a∈Icc (0:ℝ) a₀,∀ θ∈B A.d,
              (x,A.sectionPoint («D».nativeChartJet x)+a • θ)∈body) ∧
            ∃ floor > (0:ℝ),(∀ p∈body,∀ i≤3*order+n,∀ j≤3*order+n,
              floor < |((i:ℝ)+1)*T.branchPlus basis p+((j:ℝ)+1)*T.branchMinus basis p|) ∧
              ∀ J L N : ℕ,∃ C > (0:ℝ),∃ price≥(0:ℝ),T.BufferCoefficientPrice basis probe cols order N body price ∧
                ∀ degree,family.CubatureLatticeMetric basis probe cols (compact A.d) χ order J L degree ε rad a₀ C := by
  obtain ⟨A,op,sm,hit,family,hz,hq,hs,hc,hn,probe,cols,W,ε,he,rad,hr,small,push,schedule⟩ :=
    exists_original_ordinary_lattice «D» c basis hr hx₀ sub balance s g base regular law haar B compact
      α nz phys imm χ cχ sχ oneχ ℝ
  letI := haar A.d
  refine ⟨A,op,sm,hit,family,hz,hq,hs,hc,hn,probe,cols,W,ε,he,rad,hr,small,push,?_⟩
  intro order
  obtain ⟨a₀,ha,cap,body,cb,wb,keys,floor,hf,avoid,fees⟩ := schedule order
  refine ⟨a₀,ha,cap,body,cb,wb,keys,floor,hf,avoid,?_⟩
  intro J L N
  obtain ⟨C,hC,price,hprice,coef,read⟩ := fees J L N
  exact ⟨C,hC,price,hprice,coef,family.cubatureLatticeMetric_of_scalar basis probe cols
    (compact A.d) χ order J L ε rad a₀ C read⟩

end Installed
end CriticalEmbedding.Endpoint
end

/-!
## Scale transfer and finite signed cubature

Compare the diagonal cost with the next allowance, then separate the translated
center integral from the lattice remainder. The finite expansion uses the
original signed feedback equation and controls the remainder in any observer.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set MeasureTheory CriticalEmbedding.Endpoint CriticalEmbedding.Installation CriticalEmbedding.Convergence
open scoped ContDiff BigOperators
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

/-- A positive diagonal remainder at either registered width exceeds
the entire extra mean allowance as soon as its coefficient reaches eps. -/
theorem registered_gauge_scale_shortfall {a x eps K : ℝ} (pos : 0 < a) (small : a < 1)
    (narrow : x ≤ 1/100) (paid : 0 < eps) (mass : eps ≤ K) :
    eps * a^(9/8:ℝ) < K * (Real.sqrt (a^x))^2 := by
  rw [Real.sq_sqrt (Real.rpow_nonneg pos.le x)]
  exact (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt pos small (show x < 9/8 by linarith)) paid).trans_le
      (mul_le_mul_of_nonneg_right mass (Real.rpow_nonneg pos.le x))

/-- The order-dependent gain is measured against the width of the
seed, even if the selected integration chart has a wider window. -/
theorem registered_signed_width_balance (m N q : ℕ) (seed target w : Pos) («D» : ℝ) :
    (target:ℝ)^m * (((target:ℝ)/(w:ℝ))^(q+5) *
      (((w:ℝ)/(seed:ℝ))^(N+(q+5)) * («D»/(seed:ℝ)^m))) =
      (((target:ℝ)/(seed:ℝ))^(m+(q+5)) * ((w:ℝ)/(seed:ℝ))^N) * «D» := by
  rw [pow_add ((w:ℝ)/(seed:ℝ)) N, pow_add ((target:ℝ)/(seed:ℝ)) m]
  simp only [div_pow]
  field_simp [seed.property.ne',w.property.ne']

/-- The absolute price exceeds the allowance at every mesh order.
Cancellation in the signed error may still lower the cost. -/
theorem registered_same_band_price_loss (m N q : ℕ) {h x «D» eps : ℝ}
    (hp : 0 < h) (small : h < 1) (upper : x ≤ 1/100)
    (pos : 0 < eps) (cost : eps ≤ «D») (d w : Pos)
    (same : (d:ℝ) = Real.sqrt (h^x)) (inside : (d:ℝ) ≤ w) :
    eps * h^(9/8:ℝ) < (d:ℝ)^2 *
      ((d:ℝ)^m * (((d:ℝ)/(w:ℝ))^(q+5) *
        (((w:ℝ)/(d:ℝ))^(N+(q+5)) * («D»/(d:ℝ)^m)))) := by
  rw [registered_signed_width_balance,div_self d.property.ne',one_pow,one_mul]
  have short := registered_gauge_scale_shortfall hp small upper pos cost
  rw [← same,mul_comm «D»] at short
  exact short.trans_le (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (pos.le.trans cost)
      (one_le_pow₀ ((one_le_div d.property).mpr inside))) (sq_nonneg _))

/-- The two real bands do have a strict separation. For a source on
the first band, a finite depth chosen before h pays any fixed exponent
of loss when returned through the second band. -/
theorem registered_narrow_return_depth {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (loss : ℝ) :
    ∃ q : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      let a := Real.sqrt (h^blockExponent stage)
      let b := Real.sqrt (h^(blockExponent stage+2*par.β))
      ∀ m : ℕ, (b/a)^(m+(q+5)) * h^(-loss) ≤ h^(9/8:ℝ) := by
  obtain ⟨q,gt⟩ := exists_nat_gt ((9/8+loss)/par.β)
  have fit := (div_lt_iff₀ par.beta_pos).mp gt
  refine ⟨q,?_⟩
  intro h hp small a b m
  have eq : b/a = h^par.β := by
    dsimp only [b,a]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp]
    congr 1
    ring
  rw [eq,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  push_cast
  nlinarith only [fit,par.beta_pos,mul_nonneg par.beta_pos.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- Sum the fine lattice before taking the coarse observer norm.
In the center integral the offset stays fixed under a simultaneous
translation. Only the quadrature remainder pays the change of scale. -/
theorem registered_fine_lattice_coarse_price (n J N : ℕ) (enough : J ≤ N) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K Z : Set (E n)) (compact : IsCompact K) (_ : IsCompact Z)
      (step d w : {s : ℝ // 0 < s}), (step:ℝ) ≤ d →
      (w:ℝ)/(d:ℝ)*((step:ℝ)/(d:ℝ)) ≤ 1 →
    ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B],
    ∀ H : E n × E n → B, ContDiff ℝ ∞ H →
    (∀ z ∉ K, ∀ y, H (z,y) = 0) → (∀ y ∉ Z, ∀ z, H (z,y) = 0) →
    ∀ (O : Set (E n)) (center mixed : ℝ), 0 ≤ center → 0 ≤ mixed →
    (∀ k ≤ J, ∀ x ∈ O, (w:ℝ)^k *
      (∫ y : E n, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center) →
    (∀ k ≤ J, ∀ x ∈ O, (∑ j ∈ Finset.range (N+n+1+1),
      ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤ mixed) →
    let S := physicalLatticeSites K compact step
    WeightedJetBound J w O (fun x => ((step:ℝ)/(d:ℝ))^n •
      (∑ m ∈ S, H (physicalLatticeSite step m,siteOffset d x (physicalLatticeSite step m))))
      (center+C*mixed) := by
  obtain ⟨C,hC,buy⟩ := exists_physicalLattice_fullJet_price.{0} n N
  refine ⟨C,hC,?_⟩
  intro K Z compact smallZ step d w narrow fit B _ _ _ H smooth off tail O center mixed hc hm slow fast S
  let F := fun p : E n × E n => H (p.2-(d:ℝ) • p.1,p.1)
  have sf : ContDiff ℝ ∞ F := smooth.comp
    ((contDiff_snd.sub (contDiff_fst.const_smul (d:ℝ))).prodMk contDiff_fst)
  obtain ⟨si,jet⟩ := compact_center_integral_jet Z smallZ F sf (fun y hy x => tail y hy _)
  let G := fun x => ∫ y : E n, F (y,x)
  let T := fun x => ((step:ℝ)/(d:ℝ))^n •
    (∑ m ∈ S, H (physicalLatticeSite step m,siteOffset d x (physicalLatticeSite step m)))
  have st : ContDiff ℝ ∞ T := by
    apply ContDiff.const_smul
    apply ContDiff.sum
    intro m _
    exact smooth.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹))
  have diff : T - G = physicalLatticeError S step d H := by
    funext x
    exact congrArg (fun v => T x - v) (shiftedBanachSource_original_volume H d.property x)
  refine ⟨add_nonneg hc (mul_nonneg hC.le hm),?_⟩
  intro k hk x hx
  have mid : (w:ℝ)^k * ‖iteratedFDeriv ℝ k G x‖ ≤ center := by
    unfold G
    rw [jet k x]
    exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (pow_nonneg w.property.le k)).trans (slow k hk x hx)
  have ratio : ((step:ℝ)/(d:ℝ))^N ≤ ((step:ℝ)/(d:ℝ))^k :=
    pow_le_pow_of_le_one (div_nonneg step.property.le d.property.le)
      ((div_le_one d.property).mpr narrow) (hk.trans enough)
  have charge : ((w:ℝ)/(d:ℝ))^k * (C*((step:ℝ)/(d:ℝ))^N) ≤ C := by
    rw [mul_left_comm]
    refine mul_le_of_le_one_right hC.le ?_
    apply (mul_le_mul_of_nonneg_left ratio (pow_nonneg (div_nonneg w.property.le d.property.le) k)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (div_nonneg w.property.le d.property.le)
      (div_nonneg step.property.le d.property.le)) fit
  have err : (w:ℝ)^k * ‖iteratedFDeriv ℝ k (T - G) x‖ ≤ C*mixed := by
    rw [diff]
    refine (buy K compact step B H smooth off d narrow w w.property.le k x).trans ?_
    exact (mul_le_mul_of_nonneg_left (fast k hk x hx)
      (mul_nonneg (pow_nonneg (div_nonneg w.property.le d.property.le) _)
        (mul_nonneg hC.le (pow_nonneg (div_nonneg step.property.le d.property.le) _)))).trans
      (mul_le_mul_of_nonneg_right charge hm)
  have sg : ContDiff ℝ ∞ G := si
  rw [iteratedFDeriv_sub_apply (st.contDiffAt.of_le (by simp)) (sg.contDiffAt.of_le (by simp))] at err
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k T x‖ ≤ _
  have tri := norm_add_le (iteratedFDeriv ℝ k G x)
    (iteratedFDeriv ℝ k T x - iteratedFDeriv ℝ k G x)
  rw [add_comm,sub_add_cancel] at tri
  apply (mul_le_mul_of_nonneg_left tri (pow_nonneg w.property.le k)).trans
  rw [mul_add]
  exact add_le_add mid err

/-- The actual fine mesh pays the lattice loss exactly, with no change
of either wavelength or the lattice spacing. -/
theorem registered_fine_lattice_ratio {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    let w := Real.sqrt (h^blockExponent stage)
    let d := Real.sqrt (h^(blockExponent stage+2*par.β))
    let step := d*h^par.β
    step ≤ d ∧ w/d*(step/d) = 1 := by
  intro w d step
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have eq : d/w = h^par.β := by
    dsimp only [d,w]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,
      ← Real.rpow_sub hp]
    congr 1
    ring
  refine ⟨mul_le_of_le_one_right dp.le (Real.rpow_le_one hp.le small par.beta_pos.le),?_⟩
  dsimp only [step]
  rw [← eq]
  field_simp [dp.ne',wp.ne']

/-- Apply the signed read to the assembled coarse jet, keeping the
fine target and the original integration width. -/
theorem registered_fine_assembled_gain {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (loss : ℝ) :
    ∃ q : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ w d : {s : ℝ // 0 < s}, (w:ℝ) = Real.sqrt (h^blockExponent stage) →
      (d:ℝ) = Real.sqrt (h^(blockExponent stage+2*par.β)) →
      ∀ m N : ℕ, ∀ «D» : ℝ, «D» ≤ h^(-loss) →
        (d:ℝ)^m * (((d:ℝ)/(w:ℝ))^(q+5) *
          (((w:ℝ)/(w:ℝ))^(N+(q+5)) * («D»/(w:ℝ)^m))) ≤ h^(9/8:ℝ) := by
  obtain ⟨q,depth⟩ := registered_narrow_return_depth par loss
  refine ⟨q,?_⟩
  intro h hp small w d first second m N «D» bound
  rw [registered_signed_width_balance,div_self w.property.ne',one_pow,mul_one]
  apply (mul_le_mul_of_nonneg_left bound (pow_nonneg (div_nonneg d.property.le w.property.le) _)).trans
  rw [first,second]
  exact depth h hp small m

/-- The powers used by the feedback row are the same powers used by
the triangular normal solve. -/
def registeredSignedResponse {I : Type*} (p : ℕ) (d : ℝ) (density : I → ℕ → I → ℝ)
    (i j : I) : ℝ :=
  -(∑ m : Fin (p+1), d^m.val * density j m.val i)

theorem registered_signed_response_row {I : Type*} [Fintype I] (p : ℕ) (d : ℝ)
    (density : I → ℕ → I → ℝ) (i : I) :
    ∑ j, |registeredSignedResponse p d density i j| ≤
      ∑ m : Fin (p+1), |d^m.val| * ∑ j, |density j m.val i| := by
  simp only [registeredSignedResponse,abs_neg,Finset.mul_sum,← abs_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _


/-- The center price is used only on the common kernel. Angular
quadrature can vary with the lattice site, and only its residual pays
the fine-to-coarse conversion. -/
theorem registered_fine_angular_price (n J N : ℕ) (enough : J ≤ N) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K Z : Set (E n)) (compact : IsCompact K) (_ : IsCompact Z)
      (step d w : {s : ℝ // 0 < s}), (step:ℝ) ≤ d →
      (w:ℝ)/(d:ℝ)*((step:ℝ)/(d:ℝ)) ≤ 1 →
    ∀ H : E n × E n → ℝ, ContDiff ℝ ∞ H →
    (∀ z ∉ K, ∀ y, H (z,y) = 0) → (∀ y ∉ Z, ∀ z, H (z,y) = 0) →
    ∀ (O : Set (E n)) (center mixed : ℝ), 0 ≤ center → 0 ≤ mixed →
    (∀ k ≤ J, ∀ x ∈ O, (w:ℝ)^k *
      (∫ y : E n, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center) →
    (∀ k ≤ J, ∀ x ∈ O, (∑ j ∈ Finset.range (N+n+1+1),
      ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤ mixed) →
    let S := physicalLatticeSites K compact step
    let c := fun m : ↥S => physicalLatticeSite (step:ℝ) m.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    IsOpen O →
    ∀ (W actual : ↥S → E n → ℝ) (eps : ↥S → ℝ),
      (∀ m, ∀ x ∈ O, W m x = jac * actual m (siteOffset d x (c m))) →
      (∀ m, ForcingJet J d O O (fun x =>
        actual m (siteOffset d x (c m)) - H (c m,siteOffset d x (c m))) (eps m)) →
      ForcingJet J w O O (fun x => ∑ m, W m x)
        ((center+C*mixed)+|jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ m, eps m)) := by
  obtain ⟨C,cp,buy⟩ := registered_fine_lattice_coarse_price n J N enough
  refine ⟨C,cp,?_⟩
  intro K Z compact smallZ step d w narrow fit H smooth off tail O center mixed hc hm slow fast S c jac
    op W actual eps eq paid
  let T := fun x => ((step:ℝ)/(d:ℝ))^n •
    (∑ m ∈ S, H (physicalLatticeSite step m,siteOffset d x (physicalLatticeSite step m)))
  have st : ContDiff ℝ ∞ T := by
    apply ContDiff.const_smul
    apply ContDiff.sum
    intro m _
    exact smooth.comp (contDiff_const.prodMk ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹))
  have price := buy K Z compact smallZ step d w narrow fit ℝ H smooth off tail O center mixed hc hm slow fast
  have first : ForcingJet J w O O T (center+C*mixed) :=
    ⟨st.contDiffOn,st.contDiffOn.of_le (by simp),price⟩
  let diff := fun (m : ↥S) (x : E n) =>
    actual m (siteOffset d x (c m)) - H (c m,siteOffset d x (c m))
  have each := ForcingJet.sum op (Subset.rfl : O ⊆ O) Finset.univ diff eps (fun m _ => paid m)
  have err := ForcingJet.scale op (Subset.rfl : O ⊆ O) jac
    (each.change_width (v:=w) le_rfl Subset.rfl Subset.rfl)
  refine ForcingJet.congr op Subset.rfl (ForcingJet.add op Subset.rfl first err) ?_
  intro x hx
  have common : T x = jac * ∑ m : ↥S, H (c m, siteOffset d x (c m)) := by
    exact congrArg (jac * ·) (Finset.sum_coe_sort S
      (fun m => H (physicalLatticeSite step m,siteOffset d x (physicalLatticeSite step m)))).symm
  calc
    _ = jac * ∑ m : ↥S, actual m (siteOffset d x (c m)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => eq m x hx
    _ = _ := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,common,diff,Finset.sum_sub_distrib]
      ring

/-- Choose the number of angular moments before the price of the finite
rule is known. The amplitude is chosen last. This allows the coefficient
to depend on the degree and all spatial derivatives in the observation. -/
theorem registered_angular_degree {β : ℝ} (positive : 0 < β) (J : ℕ) (loss target : ℝ) :
    ∃ first : ℕ, ∀ degree : ℕ, first ≤ degree → ∀ C radius : ℝ, 0 ≤ C → 0 ≤ radius →
    ∃ cap : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
    ∀ w d step : {s : ℝ // 0 < s}, (step:ℝ) = (d:ℝ) * h^β →
    (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 →
    ∀ (n : ℕ) (charge : ℝ), charge ≤ C * h^(-loss) * (radius * h^β)^(degree+1) →
      |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ h^target := by
  obtain ⟨q,hq⟩ := exists_nat_gt ((target + 1 + loss) / β)
  refine ⟨J+q,?_⟩
  intro degree enough C radius nn nr
  let A := C * radius^(degree+1)
  have na : 0 ≤ A := mul_nonneg nn (pow_nonneg nr _)
  have buy := fixedSourceThreshold_spec na zero_lt_one zero_lt_one
  refine ⟨⟨fixedSourceThreshold A 1 1,buy.1⟩,?_⟩
  intro h hp entered w d step hs fit n charge paid
  have small : h ≤ 1 := entered.trans buy.2.1.le
  have budget : h * A ≤ 1 := by
    simpa only [one_mul,pow_one,Real.rpow_one] using
      buy.2.2 h 1 hp entered zero_lt_one le_rfl 1 le_rfl A na le_rfl
  have ratio : (step:ℝ)/(d:ℝ) = h^β := by rw [hs,mul_div_cancel_left₀ _ d.property.ne']
  rw [ratio] at fit ⊢
  have hpβ := Real.rpow_pos_of_pos hp β
  have narrow := Real.rpow_le_one hp.le small positive.le
  have eq : (w:ℝ)/(d:ℝ) = h^(-β) := by
    rw [Real.rpow_neg hp.le]
    exact eq_inv_of_mul_eq_one_left fit
  have large : 1 ≤ (w:ℝ)/(d:ℝ) := by
    exact fit.symm.le.trans (mul_le_of_le_one_right (div_nonneg w.property.le d.property.le) narrow)
  have expo : target + 1 ≤ -β * (J:ℝ) + -loss + β * ((degree+1:ℕ):ℝ) := by
    have ht := (div_lt_iff₀ positive).mp hq
    have extra : (J:ℝ) + q ≤ ((degree+1:ℕ):ℝ) := by exact_mod_cast enough.trans (Nat.le_succ _)
    nlinarith only [ht,mul_le_mul_of_nonneg_left extra positive.le]
  rw [max_eq_right large,eq,abs_of_nonneg (pow_nonneg hpβ.le _)]
  calc
    _ ≤ (h^β)^n * ((h^(-β))^J * (C * h^(-loss) * (radius * h^β)^(degree+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid (by positivity)) (by positivity)
    _ ≤ (h^(-β))^J * (C * h^(-loss) * (radius * h^β)^(degree+1)) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ hpβ.le narrow)
    _ = A * h^(-β * (J:ℝ) + -loss + β * ((degree+1:ℕ):ℝ)) := by
      rw [mul_pow radius,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
        Real.rpow_add hp,Real.rpow_add hp]
      unfold A
      ring
    _ ≤ A * h^(target+1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small expo) na
    _ = h * A * h^target := by rw [Real.rpow_add hp,Real.rpow_one]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) budget

section FineNeumann
variable {I : Type*} [Fintype I]

/-- The sign matches the subtraction in the original feedback equation. -/
def registeredNeumannRow (B : I → ℝ) (R : I → I → ℝ) :
    (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v i := -(∑ j, v j * R i j) / B i
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    funext i
    change -(∑ j, c * v j * R i j) / B i = c * (-(∑ j, v j * R i j) / B i)
    simp only [mul_assoc,← Finset.mul_sum]
    ring

/-- Uniform row estimate for any starting vector, also for signed data. -/
theorem registered_neumann_row_bound (B : I → ℝ) (R : I → I → ℝ)
    (floor : ∀ i, 0 < B i) {η «D» : ℝ} (nn : 0 ≤ η)
    (rows : ∀ i, ∑ j, |R i j| ≤ η * B i) (hd : 0 ≤ «D»)
    (v : I → ℝ) (bound : ∀ i, |v i| ≤ «D») (t : ℕ) :
    ∀ i, |((registeredNeumannRow B R)^t) v i| ≤ η^t * «D» := by
  induction t with
  | zero =>
    intro i
    rw [pow_zero,pow_zero,one_mul]
    exact bound i
  | succ t ih =>
    intro i
    rw [pow_succ']
    change |-(∑ j, ((registeredNeumannRow B R)^t) v j * R i j) / B i| ≤ _
    rw [abs_div,abs_neg,abs_of_pos (floor i),div_le_iff₀ (floor i)]
    calc
      _ ≤ ∑ j, |((registeredNeumannRow B R)^t) v j * R i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (η^t*«D»)*|R i j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ih j) (abs_nonneg _)
      _ = (η^t*«D») * ∑ j, |R i j| := (Finset.mul_sum _ _ _).symm
      _ ≤ (η^t*«D») * (η*B i) := mul_le_mul_of_nonneg_left (rows i) (by positivity)
      _ = _ := by ring

/-- Every finite term is a read of the *sum* of the previous columns.
The denominator is the original intensity of the receiving sheet. -/
theorem registered_neumann_density_step (q : ℕ) (d a : ℝ)
    (density : I → ℕ → I → ℝ) (B v : I → ℝ) (t : ℕ) :
    let R := fun i j => a * registeredSignedResponse q d density i j
    let term := fun k : ℕ => ((registeredNeumannRow B R)^k) v
    ∀ i, term (t+1) i = a * (∑ m : Fin (q+1), d^m.val *
      ∑ j, term t j * density j m.val i) / B i := by
  intro R term i
  change ((registeredNeumannRow B R)^(t+1)) v i = _
  rw [pow_succ']
  change -(∑ j, term t j * (a * registeredSignedResponse q d density i j)) / B i = _
  simp only [registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,neg_neg]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact congrArg (· / B i) (Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => by ring)

/-- Truncate the read, keeping the positive weights in the actual field.
The last estimate applies to tensor values and to every derivative slot. -/
theorem registered_neumann_read (B : I → ℝ) (R : I → I → ℝ)
    (floor : ∀ i, 0 < B i) {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2)
    (rows : ∀ i, ∑ j, |R i j| ≤ η * B i)
    (u : I → ℝ) (close : ∀ i, |u i - 1| ≤ η/(1-η))
    (solve : ∀ i, u i * B i = B i - ∑ j, u j * R i j) (t : ℕ) :
    let T := registeredNeumannRow B R
    let term := fun k : ℕ => (T^k) (fun _ => 1)
    let tail := (T^t) u
    (∀ i, u i = (∑ k ∈ Finset.range t, term k i) + tail i) ∧
    (∀ i, |tail i| ≤ η^t * 2) ∧
    ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (price : I → V),
      ‖(∑ j, u j • price j) - (∑ k ∈ Finset.range t, ∑ j, term k j • price j)‖ ≤
        (η^t * 2) * ∑ j, ‖price j‖ := by
  intro T term tail
  have one : u = (fun _ => 1) + T u := by
    funext i
    change u i = 1 + (-(∑ j, u j * R i j) / B i)
    apply mul_right_cancel₀ (floor i).ne'
    rw [solve i,add_mul,one_mul,div_mul_cancel₀ _ (floor i).ne',sub_eq_add_neg]
  have expand (k : ℕ) : (T^k) u = term k + (T^(k+1)) u := by
    have h := congrArg (fun w => (T^k) w) one
    rw [pow_succ]
    exact h.trans (map_add (T^k) _ _)
  have point (i : I) : u i = (∑ k ∈ Finset.range t, term k i) + tail i := by
    change u i = (∑ k ∈ Finset.range t, term k i) + (T^t) u i
    clear tail
    induction t with
    | zero => simp
    | succ k ih =>
      have changeRow : (T^k) u i = term k i + (T^(k+1)) u i := congrFun (expand k) i
      rw [Finset.sum_range_succ,add_assoc,← changeRow]
      exact ih
  have absolute (i : I) : |u i| ≤ 2 := by
    have ratio : η/(1-η) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ((close i).trans ratio)).1,
      (abs_le.mp ((close i).trans ratio)).2])
  have tailPrice := registered_neumann_row_bound B R floor nn rows (by norm_num : (0:ℝ) ≤ 2)
    u absolute t
  refine ⟨point,tailPrice,?_⟩
  intro V _ _ price
  have split : (∑ j, u j • price j) =
      (∑ k ∈ Finset.range t, ∑ j, term k j • price j) + ∑ j, tail j • price j := by
    conv_rhs => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [point j,add_smul,Finset.sum_smul]
  rw [split,add_sub_cancel_left,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (tailPrice j) (norm_nonneg _)

/-- Choose the truncation depth before the failed state. -/
theorem registered_neumann_depth {γ : ℝ} (pos : 0 < γ) (loss : ℝ) :
    ∃ t : ℕ, ∀ h η : ℝ, 0 < h → h ≤ 1/2 → 0 ≤ η → η ≤ h^γ →
      ∀ «D» : ℝ, «D» ≤ h^(-loss) → (η^t * 2) * «D» ≤ h^(9/8:ℝ) := by
  obtain ⟨t,ht⟩ := exists_nat_gt ((9/8+1+loss)/γ)
  have extra := (div_lt_iff₀ pos).mp ht
  refine ⟨t,?_⟩
  intro h η hp small nn gain «D» price
  calc
    _ ≤ (η^t * 2) * h^(-loss) := mul_le_mul_of_nonneg_left price (by positivity)
    _ ≤ ((h^γ)^t * 2) * h^(-loss) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn gain t) (by norm_num)) (by positivity)
    _ = 2 * h^(γ*(t:ℝ)+ -loss) := by
      rw [← Real.rpow_mul_natCast hp.le, Real.rpow_add hp]
      ring
    _ ≤ 2 * h^(9/8+1:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp (by linarith) (by linarith only [extra])) (by norm_num)
    _ = (2*h)*h^(9/8:ℝ) := by rw [Real.rpow_add hp,Real.rpow_one]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)

/-- Specialize to the solution returned by the normalized upgrade. -/
theorem registered_neumann_residual (q : ℕ) (d a : ℝ)
    (density : I → ℕ → I → ℝ) (B : I → ℝ) (floor : ∀ i, 0 < B i)
    {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2)
    (u : I → ℝ) (close : ∀ i, |u i - 1| ≤ η/(1-η))
    (solve : ∀ i, u i * B i = B i +
      ∑ j, u j * (a * ∑ m : Fin (q+1), d^m.val * density j m.val i))
    (t : ℕ) :
    let R := fun i j => a * registeredSignedResponse q d density i j
    let term := fun k : ℕ => ((registeredNeumannRow B R)^k) (fun _ => 1)
    (∀ i, ∑ j, |R i j| ≤ η * B i) →
    ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (price : I → V),
      ‖(∑ j, u j • price j) - (∑ k ∈ Finset.range t, ∑ j, term k j • price j)‖ ≤
        (η^t * 2) * ∑ j, ‖price j‖ := by
  intro R term rows
  have eq (i : I) : u i * B i = B i - ∑ j, u j * R i j := by
    simpa only [R,registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add] using solve i
  exact (registered_neumann_read B R floor nn small rows u close eq t).2.2

/-- The exact scale remaining after the paid node loss and the live
count are both charged. The velocity loses one power of the width. -/
theorem registered_signed_live_scale (stage : ℕ) {h x : ℝ} (hp : 0 < h)
    (K C : ℝ) :
    let d := Real.sqrt (h^x)
    let nodes := C * h^(-(blockExponent stage/1024))
    let bill := d^2 * (K * h^(-(blockExponent stage/4096)))
    nodes * bill = C*K*h^(x-5*blockExponent stage/4096) ∧
      nodes * (bill/d) = C*K*h^(x/2-5*blockExponent stage/4096) := by
  intro d nodes bill
  have dd : d^2 = h^x := Real.sq_sqrt (Real.rpow_pos_of_pos hp _).le
  have pos : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have width : d = h^(x/2) := by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show x * (1/2:ℝ) = x/2 by ring]
  have factors (a : ℝ) :
      nodes * (h^a * (K * h^(-(blockExponent stage/4096)))) =
        C*K*h^(a-5*blockExponent stage/4096) := by
    rw [show a-5*blockExponent stage/4096 =
      -(blockExponent stage/1024)+a+(-(blockExponent stage/4096)) by ring,
      Real.rpow_add hp,Real.rpow_add hp]
    dsimp only [nodes]
    ring
  constructor
  · dsimp only [bill]
    rw [dd]
    exact factors x
  · have ratio : bill / d = h^(x/2) * (K * h^(-(blockExponent stage/4096))) := by
      rw [← width]
      dsimp only [bill]
      field_simp [pos.ne']
    rw [ratio]
    exact factors (x/2)

/-- Differentiate the mass, keeping the preceding nodes fixed. For each
receiving sheet the only variable is its center. There is no division
by the moving strength, even at the highest retained derivative. -/
theorem registered_neumann_mass_jet {n : ℕ} (q J t : ℕ)
    (d w : {s : ℝ // 0 < s}) (narrow : (d:ℝ) ≤ w)
    (B : I → ℝ) (floor : ∀ i, 0 < B i)
    (center : I → E n) (field : I → ℕ → I → E n → ℝ) (v : I → ℝ)
    (i : I) (O : Set (E n)) (op : IsOpen O) (fees : Fin (q+1) → ℝ) :
    let a := (d:ℝ)^2
    let density := fun j m k => field j m k (center k)
    let R := fun k j => a * registeredSignedResponse q d density k j
    let term := fun k : ℕ => ((registeredNeumannRow B R)^k) v
    let read := fun (m : Fin (q+1)) (z : E n) => ∑ j, term t j * field j m.val i z
    let mass := fun z => a * ∑ m : Fin (q+1), (d:ℝ)^m.val * read m z
    term (t+1) i * B i = mass (center i) ∧
      ((∀ m : Fin (q+1), ForcingJet J w O O (fun z => (w:ℝ)^m.val * read m z) (fees m)) →
       ForcingJet J w O O mass (a * ∑ m, fees m)) := by
  intro a density R term read mass
  constructor
  · have eq : term (t+1) i = mass (center i) / B i :=
      registered_neumann_density_step q d a density B v t i
    exact (eq_div_iff (floor i).ne').mp eq
  intro paid
  let f := fun (m : Fin (q+1)) (z : E n) => (d:ℝ)^m.val * read m z
  have each (m : Fin (q+1)) : ForcingJet J w O O (f m) (fees m) := by
    let c := ((d:ℝ)/(w:ℝ))^m.val
    have nn : 0 ≤ c := pow_nonneg (div_nonneg d.property.le w.property.le) _
    have le : c ≤ 1 := pow_le_one₀ (div_nonneg d.property.le w.property.le) ((div_le_one w.property).mpr narrow)
    have sm := ForcingJet.scale op (Subset.rfl : O ⊆ O) c (paid m)
    rw [abs_of_nonneg nn] at sm
    refine ForcingJet.congr op Subset.rfl
      (sm.increase (mul_le_of_le_one_left (paid m).budget.2.1 le)) ?_
    intro z _
    change (d:ℝ)^m.val * read m z = ((d:ℝ)/(w:ℝ))^m.val * ((w:ℝ)^m.val * read m z)
    rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
  have total := ForcingJet.sum op (Subset.rfl : O ⊆ O) Finset.univ f fees (fun m _ => each m)
  have paidMass := ForcingJet.scale op (Subset.rfl : O ⊆ O) a total
  rw [abs_of_nonneg (show 0 ≤ a from sq_nonneg _)] at paidMass
  exact paidMass

/-- Purchase a decaying row bound for the normalized upgrade before
choosing the amplitude. The loss in the live count and the node bill
is charged at the original two exponents. -/
theorem registered_live_contraction_cap (stage : ℕ) (C K : ℝ)
    (cn : 0 ≤ C) (kn : 0 ≤ K) :
    ∃ cap : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
    let e := blockExponent stage
    let η := h^(e/2)
    0 < η ∧ η < 1/2 ∧
    ∀ x : ℝ, e ≤ x → ∀ (B read price : ℝ), 1/2 ≤ B →
      read * price ≤ K * h^(-(e/4096)) →
      C * h^(-(e/1024)) * (read * (Real.sqrt (h^x))^2 * price) ≤ η * B := by
  let e := blockExponent stage
  have ep : 0 < e := blockExponent_pos _
  let A := max 4 (2*C*K)
  have hA : 0 ≤ A := le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_left _ _)
  have buy := fixedSourceThreshold_spec hA (show 0 < e/4 by positivity) zero_lt_one
  refine ⟨⟨fixedSourceThreshold A (e/4) 1,buy.1⟩,?_⟩
  intro h hp small entered exponent η
  have charge : A * h^(e/4) ≤ 1 := by
    simpa only [one_mul,pow_one,mul_comm] using buy.2.2 h 1 hp entered zero_lt_one le_rfl 1 le_rfl A hA le_rfl
  have pos : 0 < η := Real.rpow_pos_of_pos hp _
  have quarter : 4 * h^(e/4) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp.le _)).trans charge
  have fee : 2*C*K * h^(e/4) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)).trans charge
  have shrink : η ≤ h^(e/4) := Real.rpow_le_rpow_of_exponent_ge hp small
    (show e/4 ≤ e/2 by linarith)
  refine ⟨pos,by linarith,?_⟩
  intro x ex B read price floor cost
  change e ≤ x at ex
  calc
    _ = C * h^(-(e/1024)) * ((Real.sqrt (h^x))^2 * (read*price)) := by
      change C * h^(-(e/1024)) * _ = _
      ring
    _ ≤ C * h^(-(e/1024)) * ((Real.sqrt (h^x))^2 * (K*h^(-(e/4096)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cost (sq_nonneg _)) (by positivity)
    _ = C*K*h^(x-5*e/4096) := (registered_signed_live_scale (x:=x) stage hp K C).1
    _ ≤ C*K*h^(e/2+e/4) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [ep,ex])) (mul_nonneg cn kn)
    _ = η * (C*K*h^(e/4)) := by
      change _ = h^(e/2) * _
      rw [Real.rpow_add hp]
      ring
    _ ≤ η * B := mul_le_mul_of_nonneg_left (by linarith only [fee,floor]) pos.le


/-- Solve the original row equation using the receiving intensity. One
positive vector works for every order and every choice of observable. -/
theorem registered_neumann_positive (B : I → ℝ) (R : I → I → ℝ)
    (floor : ∀ i, 0 < B i) {η : ℝ} (nn : 0 ≤ η) (small : η < 1/2)
    (rows : ∀ i, ∑ j, |R i j| ≤ η * B i) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η / (1-η)) ∧
      (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
      ∀ (t : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : I → V),
      ‖(∑ j, u j • f j) - ∑ k ∈ Finset.range t, ∑ j,
        (((registeredNeumannRow B R)^k) (fun _ => 1)) j • f j‖ ≤
        (η^t * 2) * ∑ j, ‖f j‖ := by
  let A := fun i j => R i j / B i
  have bound (i : I) : ∑ j, |A i j| * (1:ℝ) ≤ η * 1 := by
    simp only [A,abs_div,abs_of_pos (floor i),mul_one,← Finset.sum_div]
    exact (div_le_iff₀ (floor i)).mpr (rows i)
  obtain ⟨u,pos,isClose,paid,_⟩ := exists_positive_cubature_correction A (fun _ => 1)
    (fun _ => zero_lt_one) small bound
  have close (i : I) : |u i - 1| ≤ η / (1-η) := by simpa only [mul_one] using isClose i
  have solve (i : I) : u i * B i = B i - ∑ j, u j * R i j := by
    have eq := congrArg (fun x => x * B i) (paid i)
    change (u i + ∑ j, A i j * u j) * B i = 1 * B i at eq
    rw [add_mul,one_mul,Finset.sum_mul] at eq
    apply eq_sub_iff_add_eq.mpr
    refine Eq.trans (congrArg (u i * B i + ·) (Finset.sum_congr rfl ?_)) eq
    intro j _
    dsimp only [A]
    rw [mul_right_comm,div_mul_cancel₀ _ (floor i).ne',mul_comm]
  exact ⟨u,pos,close,solve,fun t => (registered_neumann_read B R floor nn small rows
    u close solve t).2.2⟩

/-- The depth and amplitude cap precede the choice of finite grid.
All observations use that grid's exact positive solution. -/
theorem registered_live_truncation (stage : ℕ) (C K loss : ℝ) (cn : 0 ≤ C) (kn : 0 ≤ K) :
    ∃ (t : ℕ) (cap : {s : ℝ // 0 < s}), ∀ h : ℝ, 0 < h → h ≤ 1/2 → h ≤ (cap:ℝ) →
    let e := blockExponent stage
    let η := h^(e/2)
    ∀ (I : Type*) [Fintype I] (B : I → ℝ) (R : I → I → ℝ)
      (x read price : I → ℝ), (∀ i, 1/2 ≤ B i) → (∀ i, e ≤ x i) →
      (∀ i, read i * price i ≤ K * h^(-(e/4096))) →
      (∀ i, ∑ j, |R i j| ≤ C * h^(-(e/1024)) * (read i * (Real.sqrt (h^(x i)))^2 * price i)) →
      ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
        (∀ i, u i * B i = B i - ∑ j, u j * R i j) ∧
        ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : I → V),
          (∑ j, ‖f j‖) ≤ h^(-loss) →
          ‖(∑ j, u j • f j) - ∑ k ∈ Finset.range t, ∑ j,
             (((registeredNeumannRow B R)^k) (fun _ => 1)) j • f j‖ ≤ h^(9/8:ℝ) := by
  obtain ⟨t,deep⟩ := registered_neumann_depth (half_pos (blockExponent_pos stage)) loss
  obtain ⟨cap,buy⟩ := registered_live_contraction_cap stage C K cn kn
  refine ⟨t,cap,?_⟩
  intro h hp hs hc e η I inst B R x read price floor wide charge rows
  obtain ⟨pos,small,estimate⟩ := buy h hp (by linarith) hc
  have fee (i : I) : ∑ j, |R i j| ≤ η * B i :=
    (rows i).trans (estimate (x i) (wide i) _ _ _ (floor i) (charge i))
  obtain ⟨u,up,close,solve,err⟩ := registered_neumann_positive B R
    (fun i => lt_of_lt_of_le (by norm_num) (floor i)) pos.le small fee
  refine ⟨u,up,close,solve,?_⟩
  intro V _ _ f budget
  exact (err t V f).trans (deep h η hp hs pos.le le_rfl _ budget)

/-- Number of center derivatives needed on the mass, counted backwards
from the last retained Neumann term. At a step with output order j we
use the lattice rule N=j. -/
def registeredIntegralDepth (n q L : ℕ) : ℕ → ℕ
  | 0 => L+(L+n+1)
  | k+1 => let j := registeredIntegralDepth n q L k + q
           j+(j+n+1)

theorem registered_integral_depth_cost (n q L k : ℕ) :
    registeredIntegralDepth n q L k + (2*q+n+1) =
      2^k * (L+(L+n+1)+(2*q+n+1)) := by
  induction k with
  | zero => simp [registeredIntegralDepth]
  | succ k ih =>
    rw [pow_succ',mul_assoc,← ih,registeredIntegralDepth]
    omega

theorem registered_integral_depth_schedule (n q L t : ℕ) :
    let output := fun k : ℕ => if k = t then L else registeredIntegralDepth n q L (t-(k+1)) + q
    let need := fun k => registeredIntegralDepth n q L (t-k)
    (∀ k ≤ t, need k = output k + (output k+n+1)) ∧
    (∀ k < t, output k = need (k+1) + q) ∧
    ∀ k ≤ t, need k ≤ registeredIntegralDepth n q L t := by
  intro output need
  have mono : Monotone (registeredIntegralDepth n q L) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [registeredIntegralDepth]
    omega
  refine ⟨?_,?_,fun k _ => mono (Nat.sub_le _ _)⟩
  · intro k hk
    by_cases same : k = t
    · simp [same,need,output,registeredIntegralDepth]
    · dsimp only [need,output]
      rw [ite_eq_right same,show t-k = (t-(k+1))+1 by omega,registeredIntegralDepth]
  · intro k hk
    exact ite_eq_right (Nat.ne_of_lt hk)

theorem registered_integral_budget (n p q L t : ℕ) :
    let budget := registeredIntegralDepth n q L t + p
    registeredIntegralDepth n q L t + p ≤ budget ∧
    (∀ k ≤ t, registeredIntegralDepth n q L (t-k) ≤ budget) ∧
    ∀ k < t, registeredIntegralDepth n q L (t-(k+1)) + q ≤ budget := by
  intro budget
  obtain ⟨step,previous,small⟩ := registered_integral_depth_schedule n q L t
  have all (k) (hk : k ≤ t) : registeredIntegralDepth n q L (t-k) ≤ budget :=
    (small k hk).trans (Nat.le_add_right _ p)
  refine ⟨le_rfl,all,?_⟩
  intro k hk
  have fit := all k hk.le
  have first := step k hk.le
  have second := previous k hk
  dsimp only at first second
  rw [first,second] at fit
  exact (Nat.le_add_right _ _).trans fit


/-- A single choice of truncation, derivative budget and moment degree works
on every grid. The finite rule and the material budget can both enter the
constant C. Only the amplitude bound is chosen after that constant. -/
theorem registered_integral_orders (n p q L : ℕ) {β γ : ℝ}
    (bp : 0 < β) (gp : 0 < γ) (tailLoss angularLoss target : ℝ) :
    ∃ (t budget first : ℕ), 0 < t ∧
      registeredIntegralDepth n q L t + p ≤ budget ∧
      registeredIntegralDepth n q L t + 1 ≤ budget ∧
      (∀ k ≤ t, registeredIntegralDepth n q L (t-k) ≤ budget) ∧
      (∀ k < t, registeredIntegralDepth n q L (t-(k+1)) + q ≤ budget) ∧
      ∀ degree ≥ first, ∀ C radius : ℝ, 0 ≤ C → 0 ≤ radius →
      ∃ cap : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
        (∀ η price : ℝ, 0 ≤ η → η ≤ h^γ → price ≤ h^(-tailLoss) →
          (η^t * 2) * price ≤ h^(9/8:ℝ)) ∧
        ∀ w d step : {s : ℝ // 0 < s}, (step:ℝ) = (d:ℝ) * h^β →
          (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 →
        ∀ J ≤ budget, ∀ charge : ℝ, 0 ≤ charge →
          charge ≤ C * h^(-angularLoss) * (radius * h^β)^(degree+1) →
          |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ h^target := by
  obtain ⟨k,deep⟩ := registered_neumann_depth gp tailLoss
  let t := k+1
  let budget := registeredIntegralDepth n q L t + max p 1
  obtain ⟨initial,stages,prior⟩ := registered_integral_budget n (max p 1) q L t
  obtain ⟨first,order⟩ := registered_angular_degree bp budget angularLoss target
  refine ⟨t,budget,first,Nat.succ_pos k,Nat.add_le_add_left (le_max_left p 1) _,
    Nat.add_le_add_left (le_max_right p 1) _,stages,prior,?_⟩
  intro degree high C radius nc nr
  obtain ⟨limit,paid⟩ := order degree high C radius nc nr
  refine ⟨⟨min (limit:ℝ) (1/2),lt_min limit.property (by norm_num)⟩,?_⟩
  intro h hp entered
  obtain ⟨hc,small⟩ := le_min_iff.mp entered
  constructor
  · intro η price nn upper size
    have one : η ≤ 1 := upper.trans (Real.rpow_le_one hp.le (by linarith) gp.le)
    have less : η^t ≤ η^k := pow_le_pow_of_le_one nn one (Nat.le_succ _)
    calc
      _ ≤ (η^t * 2) * h^(-tailLoss) := mul_le_mul_of_nonneg_left size (by positivity)
      _ ≤ (η^k * 2) * h^(-tailLoss) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right less (by norm_num)) (by positivity)
      _ ≤ _ := deep h η hp small nn upper _ le_rfl
  · intro w d step spacing fit J hj charge nonneg cost
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left 1 ((w:ℝ)/(d:ℝ))) hj) nonneg)
        (abs_nonneg _)).trans (paid h hp hc w d step spacing fit n charge cost)

end FineNeumann

section ActualTail
open Filter
open scoped Topology

/-- First choose the degree independently of the angular price constant.
The same amplitude cap then works for every room, including empty tables. -/
theorem registered_fine_room_degree {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (J : ℕ) (loss target : ℝ) :
    ∃ first : ℕ, ∀ degree : ℕ, first ≤ degree → ∀ B radius : ℝ, 0 ≤ B → 0 ≤ radius →
    ∃ cap : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
      ∀ w d step : Pos, (w:ℝ) = Real.sqrt (h^blockExponent stage) →
        (d:ℝ) = Real.sqrt (h^(blockExponent stage+2*par.β)) → (step:ℝ) = (d:ℝ) * h^par.β →
        (step:ℝ) ≤ d ∧ (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 ∧
          ∀ charge : ℝ, charge ≤ B * h^(-loss) * (radius * h^par.β)^(degree+1) →
            |((step:ℝ)/(d:ℝ))^n| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * charge) ≤ h^target := by
  obtain ⟨first,selectDegree⟩ := registered_angular_degree par.beta_pos J loss target
  refine ⟨first,?_⟩
  intro degree enough B radius nn nr
  obtain ⟨cap,buy⟩ := selectDegree degree enough B radius nn nr
  refine ⟨cap,?_⟩
  intro h hp small entered w d step hw hd hs
  have mesh : (step:ℝ) ≤ d ∧ (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) = 1 := by
    rw [hs,hd,hw]
    exact registered_fine_lattice_ratio par hp small
  exact ⟨mesh.1,mesh.2,buy h hp entered w d step hs mesh.2 n⟩

/-- Sum only the active functions at each point. Vanishing on a neighborhood
removes all derivatives of an inactive contribution. -/
theorem registered_tail_sum {X I V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : I → X → V) (smooth : ∀ j, ContDiff ℝ ∞ (f j))
    (live : X → I → Prop) [∀ z, DecidablePred (live z)]
    (J : ℕ) (d : Pos) (O : Set X) (a cost active : ℝ)
    (ap : 0 < a) (nn : 0 ≤ cost) (an : 0 ≤ active)
    (each : ∀ j, WeightedJetBound J d O (a • f j) cost)
    (count : ∀ z ∈ O, ((Finset.univ.filter (live z)).card:ℝ) ≤ active)
    (off : ∀ z ∈ O, ∀ j, ¬ live z j → f j =ᶠ[𝓝 z] (fun _ => (0 : V)))
    (b : I → ℝ) (cap : ℝ) (cp : 0 ≤ cap) (small : ∀ j, |b j| ≤ cap) :
    WeightedJetBound J d O (fun z => ∑ j, b j • f j z) (cap * (active * (cost/a))) := by
  refine ⟨by positivity,?_⟩
  intro k hk z hz
  have reg (j) : ContDiffAt ℝ k (f j) z := (smooth j).contDiffAt.of_le (by simp)
  have eq : (fun y => ∑ j, b j • f j y) = ∑ j, b j • f j := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply]
  rw [eq,iteratedFDeriv_sum_apply (f := fun j => b j • f j)
    (u := Finset.univ) (fun j _ => (reg j).const_smul (b j))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d.property.le _)).trans ?_
  rw [Finset.mul_sum]
  let fee := cap*(cost/a)
  have per (j : I) : (d:ℝ)^k * ‖iteratedFDeriv ℝ k (b j • f j) z‖ ≤
      if live z j then fee else 0 := by
    rw [iteratedFDeriv_const_smul_apply (reg j),norm_smul,Real.norm_eq_abs,mul_left_comm]
    by_cases hit : live z j
    · rw [if_pos hit]
      have pay := (each j).2 k hk z hz
      rw [iteratedFDeriv_const_smul_apply (reg j),norm_smul,Real.norm_eq_abs,abs_of_pos ap,
        mul_left_comm] at pay
      exact mul_le_mul (small j) ((le_div_iff₀ ap).mpr (by rw [mul_comm _ a]; exact pay))
        (mul_nonneg (pow_nonneg d.property.le _) (norm_nonneg _)) cp
    · rw [if_neg hit,((off z hz j hit).iteratedFDeriv ℝ k).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero,le_refl]
  refine (Finset.sum_le_sum (fun j _ => per j)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_left_comm cap]
  exact mul_le_mul_of_nonneg_right (count z hz) (by dsimp only [fee]; positivity)

/-- Loss after rescaling the source by the inner mesh factor. -/
def registeredTailLoss (stage J : ℕ) (β : ℝ) :=
  blockExponent stage/1024 + ((J:ℝ)+2)*β + 1

theorem registered_tail_threshold (stage J : ℕ) (β C K cost : ℝ)
    (cn : 0 ≤ C) (kn : 0 ≤ K) (nn : 0 ≤ cost) :
    ∃ cap : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (cap:ℝ) →
      let e := blockExponent stage
      let η := h^(e/2)
      let τ := h^β
      let active := C*h^(-(e/1024))
      0 < η ∧ η < 1/2 ∧
      (∀ B : ℝ, 1/2 ≤ B → active*((Real.sqrt (h^e))^2*K) ≤ η*B) ∧
      (1/τ)^J*(active*(cost/τ^2)) ≤ h^(-registeredTailLoss stage J β) := by
  obtain ⟨cap,pay⟩ := registered_live_contraction_cap stage C K cn kn
  have spend := fixedSourceThreshold_spec (mul_nonneg cn nn) one_pos one_pos
  refine ⟨⟨min (cap:ℝ) _,lt_min cap.property spend.1⟩,?_⟩
  intro h hp small under e η τ active
  obtain ⟨pos,low,buy⟩ := pay h hp small (under.trans (min_le_left _ _))
  refine ⟨pos,low,?_,?_⟩
  · intro B floor
    have ep : 0 < e := blockExponent_pos _
    have room : 1 ≤ h^(-(e/4096)) :=
      by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small
          (show -(e/4096) ≤ 0 by linarith)
    simpa only [one_mul] using buy e le_rfl B 1 K floor
      (by rw [one_mul]; exact le_mul_of_one_le_right kn room)
  · have fee : C*cost*h ≤ 1 := by
      simpa only [one_mul,mul_one,pow_one,Real.rpow_one,mul_comm] using
        spend.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
          (C*cost) (mul_nonneg cn nn) le_rfl
    have raw : C*cost ≤ h^(-(1:ℝ)) := by
      rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div]
      exact (le_div_iff₀ hp).mpr fee
    let z := -(e/1024) + -(β*(J:ℝ)) + -(β*2)
    calc
      _ = (C*cost)*h^z := by
        dsimp only [z,active,τ]
        rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_neg hp.le (β*(J:ℝ)),
          Real.rpow_neg hp.le (β*2),Real.rpow_mul_natCast hp.le,
          show h^(β*2) = (h^β)^2 by rw [Real.rpow_mul hp.le,Real.rpow_two]]
        rw [one_div,inv_pow]
        simp only [div_eq_mul_inv]
        ring
      _ ≤ h^(-(1:ℝ))*h^z := mul_le_mul_of_nonneg_right raw (Real.rpow_nonneg hp.le _)
      _ = _ := by
        rw [← Real.rpow_add hp]
        dsimp only [z,e,registeredTailLoss]
        congr 1
        ring

/-- One degree suffices for the full decreasing order schedule. -/
def registeredIterateDegree {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (budget : ℕ) (target : ℝ) : ℕ :=
  (Finset.range (budget+1)).sup fun J =>
    (registered_fine_room_degree P J ((blockExponent stage/2+2*P.β)*(n:ℝ)) target).choose

theorem registered_iterate_threshold {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (budget : ℕ) (target : ℝ) (degree : ℕ)
    (high : registeredIterateDegree P budget target ≤ degree)
    (limit : ℕ → ℝ) (nn : ∀ J, 0 ≤ limit J) {r : ℝ} (nr : 0 ≤ r) :
    let loss := (blockExponent stage/2+2*P.β)*(n:ℝ)
    ∃ cap : {s:ℝ // 0<s}, ∀ J ≤ budget,
      ∃ fit : (registered_fine_room_degree P J loss target).choose ≤ degree,
        (cap:ℝ) ≤ (((registered_fine_room_degree P J loss target).choose_spec
          degree fit (limit J) r (nn J) nr).choose:ℝ) := by
  intro loss
  have fit (J : Fin (budget+1)) :
      (registered_fine_room_degree P J.val loss target).choose ≤ degree :=
    (Finset.le_sup (s:=Finset.range (budget+1))
      (f:=fun k => (registered_fine_room_degree P k loss target).choose)
      (Finset.mem_range.mpr J.isLt)).trans high
  let cap := fun J : Fin (budget+1) =>
    ((registered_fine_room_degree P J.val loss target).choose_spec
      degree (fit J) (limit J.val) r (nn J.val) nr).choose
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ (fun J => (cap J:ℝ)) Finset.univ_nonempty
  exact ⟨cap j,fun J hj => ⟨fit ⟨J,Nat.lt_succ_of_le hj⟩,
    least ⟨J,Nat.lt_succ_of_le hj⟩ (Finset.mem_univ _)⟩⟩

theorem registered_iterate_density_threshold {β : ℝ} (bp : 0 < β) (p : ℕ) (fees : ℕ → ℝ × ℝ) :
    ∃ cap : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      h^β * (1 + ∑ j : Fin (p+1), ∑ s : Fin j.val, |(fees (s.val+1)).2|) ≤ 1/2 := by
  have nn : 0 ≤ (1 + ∑ j : Fin (p+1), ∑ s : Fin j.val, |(fees (s.val+1)).2|) := by positivity
  have spend := fixedSourceThreshold_spec nn bp (by norm_num : (0:ℝ) < 1/2)
  refine ⟨⟨_,spend.1⟩,?_⟩
  intro h hp under
  simpa only [one_mul,mul_one,pow_one] using
    spend.2.2 h 1 hp under one_pos le_rfl 1 le_rfl ((1 + ∑ j : Fin (p+1), ∑ s : Fin j.val, |(fees (s.val+1)).2|)) nn le_rfl


/-- Pick the truncation, rectangular derivative budget and the least
admissible rule degree before measuring any constants. -/
theorem registered_actual_iterate_orders {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (p q last : ℕ) {γ : ℝ} (gp : 0 < γ) (tailLoss target : ℝ) :
    ∃ trunc budget first : ℕ, 0 < trunc ∧
      registeredIntegralDepth n q last trunc + p ≤ budget ∧
      registeredIntegralDepth n q last trunc + 1 ≤ budget ∧
      ∀ degree ≥ first, ∃ high : registeredIterateDegree P budget target ≤ degree,
        ∀ (limit : ℕ → ℝ) (nn : ∀ J, 0 ≤ limit J) (r : ℝ) (nr : 0 ≤ r)
          (fees : ℕ → ℝ × ℝ),
        ∃ cap : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
          h ≤ min ((registered_iterate_threshold P budget target degree high limit nn nr).choose:ℝ)
            ((registered_iterate_density_threshold P.beta_pos p fees).choose:ℝ) ∧
          ∀ η price : ℝ, 0 ≤ η → η ≤ h^γ → price ≤ h^(-tailLoss) →
            (η^trunc * 2) * price ≤ h^(9/8:ℝ) := by
  obtain ⟨trunc,budget,first,hp,fit,extra,_,_,material⟩ :=
    registered_integral_orders n p q last P.beta_pos gp tailLoss
      ((blockExponent stage/2+2*P.β)*(n:ℝ)) target
  refine ⟨trunc,budget,max first (registeredIterateDegree P budget target),hp,fit,extra,?_⟩
  intro degree hd
  obtain ⟨deep,high⟩ := max_le_iff.mp hd
  refine ⟨high,?_⟩
  intro limit nn r nr fees
  obtain ⟨small,tail⟩ := material degree deep 0 r le_rfl nr
  let grid := (registered_iterate_threshold P budget target degree high limit nn nr).choose
  let reserve := (registered_iterate_density_threshold P.beta_pos p fees).choose
  refine ⟨⟨min (min (grid:ℝ) (reserve:ℝ)) (small:ℝ),
    lt_min (lt_min grid.property reserve.property) small.property⟩,?_⟩
  intro h pos entered
  exact ⟨entered.trans (min_le_left _ _),(tail h pos (entered.trans (min_le_right _ _))).1⟩

theorem registered_tail_depth (n q last t : ℕ) :
    last ≤ registeredIntegralDepth n q last t := by
  induction t with
  | zero => rw [registeredIntegralDepth]; omega
  | succ t ih => simp only [registeredIntegralDepth]; omega

theorem registered_actual_tail_orders {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (p q last : ℕ) (target : ℝ) :
    ∃ trunc budget first : ℕ, 0 < trunc ∧
      registeredIntegralDepth n q last trunc + p ≤ budget ∧
      registeredIntegralDepth n q last trunc + 1 ≤ budget ∧
      ∀ degree ≥ first, ∃ high : registeredIterateDegree P budget target ≤ degree,
        ∀ (limit : ℕ → ℝ) (nn : ∀ J, 0 ≤ limit J) (r : ℝ) (nr : 0 ≤ r)
          (fees : ℕ → ℝ × ℝ) (C K cost : ℝ) (cn : 0 ≤ C) (kn : 0 ≤ K) (cp : 0 ≤ cost),
        ∃ cap : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
          h ≤ min ((registered_iterate_threshold P budget target degree high limit nn nr).choose:ℝ)
            ((registered_iterate_density_threshold P.beta_pos p fees).choose:ℝ) ∧
          h ≤ ((registered_tail_threshold stage last P.β C K cost cn kn cp).choose:ℝ) ∧
          ∀ price : ℝ, price ≤ h^(-registeredTailLoss stage last P.β) →
            ((h^(blockExponent stage/2))^trunc * 2) * price ≤ h^(9/8:ℝ) := by
  obtain ⟨t,b,f,hp,fit,more,buy⟩ :=
    registered_actual_iterate_orders P p q last (half_pos (blockExponent_pos stage))
      (registeredTailLoss stage last P.β) target
  refine ⟨t,b,f,hp,fit,more,?_⟩
  intro degree hd
  obtain ⟨high,useCap⟩ := buy degree hd
  refine ⟨high,?_⟩
  intro limit nn r nr fees C K cost cn kn cp
  obtain ⟨cap,paidCap⟩ := useCap limit nn r nr fees
  let top := (registered_tail_threshold stage last P.β C K cost cn kn cp).choose
  refine ⟨⟨min (cap:ℝ) (top:ℝ),lt_min cap.property top.property⟩,?_⟩
  intro h pos entered
  obtain ⟨old,tail⟩ := paidCap h pos (entered.trans (min_le_left _ _))
  exact ⟨old,entered.trans (min_le_right _ _),fun price =>
    tail _ price (Real.rpow_nonneg pos.le _) le_rfl⟩

end ActualTail

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
