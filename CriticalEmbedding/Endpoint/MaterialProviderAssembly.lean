import CriticalEmbedding.Endpoint.JointMaterialElection
import CriticalEmbedding.Coefficients.SparseRealExclusion
import CriticalEmbedding.Coefficients.RetainedMaskElection
import CriticalEmbedding.Incidence.AffineLargeSupportM1

/-!
# Physical scalar providers on one parameter space

First choose the three numerical registers. Fix a countable family of
material planes and whole M1 charts before electing a scalar perturbation.
A relation on a retained score table then restricts to a zero on its
registered plane by the linear row identities. Whole-support charts use
the identical scalar values and first derivatives at their footpoints.
-/

noncomputable section

namespace CriticalEmbedding.Endpoint

open Set MeasureTheory Manifold Matrix Module Coefficients Coefficients.Continuation Incidence
open Incidence.LargeSupport
open scoped Classical ContDiff Topology BigOperators AtlasParameterInstances

/-- Both constants in the additional threshold concern the three numerical
registers and their bounded-rank incidence. Neither sees a manifold,
register inventory, plane, chart, nor parameter window. -/
def materialProviderThreshold : ℕ :=
  max fixedDimensionThreshold
    (max (absoluteBoundedSparseGramFee 846).choose (absoluteSmallPivotRegisterCapacity 846).choose)

/-- The closed-star fee of the actual score bill also fits the convention
used for register submersions. -/
theorem materialProvider_degree (n : ℕ) : 846 * ceilSqrt n - 1 ≤ 846 * (Nat.sqrt n + 1) :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 846 (ceilSqrt_le_natSqrt_add_one n))

section Planes

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {O Lf Rt Jh A₁ B₁ U : Type*}
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  {n p v : ℕ}

local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt

/-- Actual data of one registered test. Only a countable family of these
tests will be combined; rank exclusion is uniform in the material point
and in the nonzero symmetric witness at that point. -/
structure MaterialRegisteredPlane (E M N O Lf Rt Jh A₁ B₁ U : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n v : ℕ) where
  center : M
  basis : Module.Basis (Fin n) ℝ E
  names : RegisteredInputs Lf Rt U Jh ↪ N
  plane : Fin (n - 2) ↪ Fin n
  label : Fin v ≃ RegisteredNames O A₁ B₁ Jh
  oldLeft : Matrix O Lf ℝ
  oldRight : Matrix O Rt ℝ
  star : Fin v → Finset (Fin v)
  degree : ∀ i, (star i).card ≤ 846 * ceilSqrt n - 1 + 1

local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v

def MaterialRegisteredPlane.samples (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (t : Fin p → ℝ) (y : E) : Matrix (Fin (n - 2)) (Fin v) ℝ :=
  Matrix.of (affineRegisteredPlaneTable A coords f₀ T.basis T.names T.plane T.center T.label
    T.oldLeft T.oldRight w (t,y))

/-- No externally supplied frame ranks enter this reading of a test. -/
def MaterialRegisteredPlane.avoids (T : Plane) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (t : Fin p → ℝ) : Prop :=
  ∀ y ∈ (extChartAt I T.center).target, ∀ D : Matrix (Fin v) (Fin v) ℝ,
    D.IsSymm → D ≠ 0 → (∀ i j, j ∉ T.star i → D i j = 0) → 3 ≤ D.rank → D.rank ≤ 10000 →
      let P := T.samples A coords f₀ w t y
      P * D * P.transpose ≠ 0

/-- The numerical window is independent of the later list of planes.
The null union is over the nominated tests, never over the uncountable
space of bases, planes and coefficients. -/
theorem elect_registered_material_planes (hn : materialProviderThreshold ≤ n)
    (h₀ : n/20 - 2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card Lf) (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    (window : Set (Cells → ℝ)) (ho : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, ∀ (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
      (f₀ : N → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) →
      ∀ {Γ : Type*} [Countable Γ] (T : Γ → Plane),
        ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ γ, (T γ).avoids A coords f₀ w t := by
  have hdim : max (absoluteBoundedSparseGramFee 846).choose
      (absoluteSmallPivotRegisterCapacity 846).choose ≤ n := (le_max_right _ _).trans hn
  obtain ⟨w, hw, all⟩ := electAffineBoundedRealSparseExclusion (I := I) (M := M) (N := N) (J := Jh)
    (p := p) (a := n - 2) (v := v) 846 hdim h₀ h₁ h₂ window ho hne
  refine ⟨w, hw, ?_⟩
  intro A coords f₀ hf Γ _ T
  apply ae_all_iff.mpr
  intro γ
  let t₀ := T γ
  have small := all (846 * ceilSqrt n - 1) (materialProvider_degree n) t₀.star t₀.degree
    A coords f₀ hf t₀.basis t₀.names
  have null := small t₀.plane le_rfl t₀.center t₀.label t₀.oldLeft t₀.oldRight
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with t good
  intro y hy D hsym hD supp lo hi
  dsimp only
  intro zero
  exact good ⟨(t,y), ⟨⟨mem_univ _,hy⟩,D,hsym,hD,supp,lo,hi,zero⟩,rfl⟩

end Planes

section RowIdentities

variable {a d m n v : ℕ}

/-- The restriction of a true score relation is a zero of the actual
sampled Gram matrix. Each row identity is tested separately; no statement
about the kernel of the synthesized matrix is needed as input. -/
theorem sampled_gram_zero_of_score_relation
    (R : Matrix (Fin m) (Fin d) ℝ) (row : Fin m → Matrix (Fin v) (Fin v) ℝ)
    (P : Matrix (Fin a) (Fin v) ℝ)
    (restrict : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℝ)
    (reading : ∀ i, restrict (R i) = P * row i * P.transpose)
    (c : Fin m → ℝ) (hc : c ∈ R.transpose.mulVecLin.ker) :
    P * (fundedFormalCombination row c) * P.transpose = 0 := by
  let gram : Matrix (Fin v) (Fin v) ℝ →ₗ[ℝ] Matrix (Fin a) (Fin a) ℝ :=
    { toFun := fun D ↦ P * D * P.transpose
      map_add' := fun S T ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun k S ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have sumZero : ∑ i, c i • R i = 0 := by
    have ker : R.transpose.mulVec c = 0 := hc
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply, mul_comm] using congrFun ker j
  calc
    _ = gram (∑ i, c i • row i) := rfl
    _ = ∑ i, c i • restrict (R i) := by simp only [map_sum, map_smul, reading] <;> rfl
    _ = restrict (∑ i, c i • R i) := by simp only [map_sum, map_smul]
    _ = 0 := by rw [sumZero, map_zero]

/-- One actual table, with its true coordinate transformation on each row.
The remaining high-rank question is about ranks strictly above 10000 on
short supports. The candidate count uses the indicated coefficients after
the physical diagonal weights have been applied. -/
structure MeasuredScoreRows (R : Matrix (Fin m) (Fin d) ℝ)
    (P : Matrix (Fin a) (Fin v) ℝ) (star : Fin v → Finset (Fin v)) (n : ℕ) where
  row : Fin m → Matrix (Fin v) (Fin v) ℝ
  symmetric : ∀ i, (row i).IsSymm
  support : ∀ k i j, j ∉ star i → row k i j = 0
  faithful : Function.Injective (fundedFormalCombination row)
  restrict : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin a) (Fin a) ℝ
  reading : ∀ i, restrict (R i) = P * row i * P.transpose
  unrelated : Finset (Fin m)
  weight : Fin m → ℝ
  bounded : ∀ c ∈ R.transpose.mulVecLin.ker,
    unrelatedCount unrelated (fun i ↦ weight i * c i) ≤ 3*n →
    (fundedFormalCombination row c).rank ≤ 10000

/-- The weighted support branch is the only place where the long M1
incidence is used. On the other branch, the registered test excludes
every remaining rank at least three, including rank exactly 10000. -/
theorem MeasuredScoreRows.sparse_of_registered_tests
    {R : Matrix (Fin m) (Fin d) ℝ} {P : Matrix (Fin a) (Fin v) ℝ}
    {star : Fin v → Finset (Fin v)} (T : MeasuredScoreRows R P star n) {Δ : ℕ}
    (degree : ∀ i, (star i).card ≤ Δ+1)
    (small : ∀ D : Matrix (Fin v) (Fin v) ℝ, D.IsSymm → D ≠ 0 →
      (∀ i j, j ∉ star i → D i j = 0) → 3 ≤ D.rank → D.rank ≤ 10000 → P * D * P.transpose ≠ 0)
    (long : ∀ c ∈ R.transpose.mulVecLin.ker,
      3*n < unrelatedCount T.unrelated (fun i ↦ T.weight i * c i) → False) :
    SparseSpecialSynthesis R v Δ := by
  refine ⟨fundedFormalCombination T.row, star, T.faithful, degree, ?_⟩
  intro c hc
  let Z := fundedFormalCombination T.row c
  have sym : Z.IsSymm := by
    ext i j
    change (∑ k, c k • T.row k) j i = (∑ k, c k • T.row k) i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (fun x : ℝ ↦ c k * x) ((T.symmetric k).apply i j)
  have supp (i j : Fin v) (h : j ∉ star i) : Z i j = 0 := by
    change (∑ k, c k • T.row k) i j = 0
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [T.support k i j h, mul_zero]
  refine ⟨sym, ?_, supp⟩
  by_contra! rank
  change 2 < Z.rank at rank
  have nz : Z ≠ 0 := by
    intro h
    change 2 < Z.rank at rank
    simp [h] at rank
  have count : unrelatedCount T.unrelated (fun i ↦ T.weight i * c i) ≤ 3*n :=
    le_of_not_gt (long c hc)
  exact small Z sym nz supp (show 3 ≤ Z.rank by omega) (T.bounded c hc count)
    (sampled_gram_zero_of_score_relation R T.row P T.restrict T.reading c hc)

end RowIdentities

section PhysicalTests

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {O Lf Rt Jh A₁ B₁ U Γ Ω : Type*} [Countable Γ] [Countable Ω]
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  {n p v k m d f : ℕ}

local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt
local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v
local notation "MarkX" => Mark n d f m
local notation "Support" => MaterialSupportChart n (f+1) k m E N MarkX

/-- The raw ordinary names of a prospective set of free firsts. No
independence condition is part of this inventory. -/
structure OrdinaryFirstInventory (E M N : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  center : M
  basis : Module.Basis (Fin n) ℝ E
  count : ℕ
  names : Fin count ↪ N

/-- On the same raw family all long supports have an eligible set of
true, spanning firsts. The exceptional set is chosen independently of
the eventual support, conditioned labels and scalar coefficients. -/
def OrdinaryFirstInventory.free (B : OrdinaryFirstInventory E M N n) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ) (t : Fin p → ℝ) : Prop :=
  ∀ y ∈ (extChartAt I B.center).target, ∀ unrelated conditioned : Finset (Fin B.count),
    ∀ z : Fin B.count → ℝ, 3*n < unrelatedCount unrelated z → conditioned.card ≤ n →
    ∃ s : Finset (Fin B.count), s.card = 2*n ∧ s ⊆ unrelated ∧
      (∀ i ∈ s, i ∉ conditioned ∧ z i ≠ 0) ∧
      Submodule.span ℝ (range (fun j : s ↦
        ordinaryRead B.basis B.names (materialScoreJets A coords f₀ B.center (t,y)) j.val)) = ⊤

theorem OrdinaryFirstInventory.ae_free (B : OrdinaryFirstInventory E M N n)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f₀ i)) (hn : 0 < n) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), B.free A coords f₀ t := by
  let Sets := {s : Finset (Fin B.count) // s.card = 2*n}
  have all : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ s : Sets,
      ∀ y ∈ (extChartAt I B.center).target, Submodule.span ℝ (range (fun j : s.val ↦
        ordinaryRead B.basis B.names (materialScoreJets A coords f₀ B.center (t,y)) j.val)) = ⊤ := by
    apply ae_all_iff.mpr
    intro s
    let emb : s.val ↪ N := ⟨fun i ↦ B.names i.val,
      fun i j h ↦ Subtype.ext (B.names.injective h)⟩
    exact ae_chart_ordinary_spans A coords f₀ hf B.center B.basis emb
      (by simpa using s.property) hn
  filter_upwards [all] with t good
  intro y hy unrelated conditioned z hbig hcond
  exact select_free_spanning_firsts unrelated conditioned _ z hbig hcond
    (fun s _ hs ↦ good ⟨s,hs⟩ y hy)

/-- Every component reads the one affine field at the indicated parameter.
The M1 test uses its whole symmetric matrix, including both nuisance terms. -/
structure MaterialIncidenceReadings {Λ : Type*} (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (w : Cells → ℝ) (T : Γ → Plane) (B : Λ → OrdinaryFirstInventory E M N n)
    (center : Ω → M) (S : Ω → Support) (t : Fin p → ℝ) : Prop where
  plane : ∀ γ, (T γ).avoids A coords f₀ w t
  ordinary : ∀ j, (B j).free A coords f₀ t
  whole : ∀ j (x : MarkX), x ∈ (S j).host → (S j).active x →
    (S j).test (x,materialScoreJets A coords f₀ (center j) (t,(S j).foot x)) ≠ 0

/-- Long supports are represented by actual marks and by the linear
restriction of the original row relation at the identical chart point.
This interface requests a parametrization, not a rank or an exclusion. -/
def MarkedRowReading {r b : ℕ} (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (center : Ω → M) (S : Ω → Support) (t : Fin p → ℝ) (base : M) (y : E)
    (R : Matrix (Fin r) (Fin b) ℝ) (unrelated : Finset (Fin r)) (weight : Fin r → ℝ) : Prop :=
  ∃ read : (Fin b → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
    ∀ c : Fin r → ℝ, 3*n < unrelatedCount unrelated (fun i ↦ weight i * c i) →
      ∃ (j : Ω) (x : MarkX), center j = base ∧ (S j).foot x = y ∧ x ∈ (S j).host ∧ (S j).active x ∧
        ∃ scale : ℝ, scale ≠ 0 ∧
          (S j).test (x,materialScoreJets A coords f₀ base (t,y)) = scale • read (R.transpose.mulVec c)

/-- The short and long support alternatives apply to the very same
matrix. For a long relation even one true mark suffices, since the whole
zero set was removed simultaneously at every point of every marked chart. -/
theorem MaterialIncidenceReadings.sparse_rows {Λ : Type*} {A : FiniteJetAtlas I M}
    {coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N} {f₀ : N → M → ℝ}
    {w : Cells → ℝ} {T : Γ → Plane} {B : Λ → OrdinaryFirstInventory E M N n}
    {center : Ω → M} {S : Ω → Support} {t : Fin p → ℝ}
    (h : MaterialIncidenceReadings A coords f₀ w T B center S t) (γ : Γ)
    (y : E) (hy : y ∈ (extChartAt I (T γ).center).target) {r b : ℕ}
    (R : Matrix (Fin r) (Fin b) ℝ)
    (rows : MeasuredScoreRows R ((T γ).samples A coords f₀ w t y) (T γ).star n)
    (marks : MarkedRowReading A coords f₀ center S t (T γ).center y R rows.unrelated rows.weight) :
    SparseSpecialSynthesis R v (846*ceilSqrt n-1) := by
  apply rows.sparse_of_registered_tests (T γ).degree ((h.plane γ) y hy)
  intro c hc hlong
  obtain ⟨read,cover⟩ := marks
  obtain ⟨j,x,hbase,hfoot,hx,ha,scale,_,heq⟩ := cover c hlong
  apply h.whole j x hx ha
  rw [hbase,hfoot,heq,show R.transpose.mulVec c = 0 from hc,map_zero,smul_zero]

variable {K L : Type*} [Fintype K] [Fintype L]

/-- Row measurements of all material score recipes at their admissible
points. The row index is the actual retained special name type used by
the score matrix; it varies with both the erased and optional lists. -/
def MaterialScoreChart.measured (Q : MaterialScoreChart n E K L)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (T : Γ → Plane) (center : Ω → M)
    (S : Ω → Support) (t : Fin p → ℝ) (c : M)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) :
    Prop :=
  ∀ y ∈ (extChartAt I c).target,
    let u := materialScoreInput protectedNames names (fun z ↦ materialScoreJets A coords f₀ c (t,z)) y
    u ∈ Q.domain → ∀ e : Finset (Fin (verticalSlotCount n)), e.card ≤ 35*ceilSqrt n →
      ∀ s : Finset L, s.card = (123*n+39)/40 →
        let R := Matrix.of (retainedSpecialScoreTable protectedNames e s (Q.old u) (Q.optional u))
        ∃ γ, (T γ).center = c ∧
          ∃ rows : MeasuredScoreRows R ((T γ).samples A coords f₀ w t y) (T γ).star n,
            MarkedRowReading A coords f₀ center S t (T γ).center y R rows.unrelated rows.weight

/-- Read a retained score exclusion at every material point from its actual
row measurements, using exactly the charts in the joint election. -/
theorem MaterialIncidenceReadings.excludes {Λ : Type*} {A : FiniteJetAtlas I M}
    {coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N} {f₀ : N → M → ℝ}
    {w : Cells → ℝ} {T : Γ → Plane} {B : Λ → OrdinaryFirstInventory E M N n}
    {center : Ω → M} {S : Ω → Support} {t : Fin p → ℝ}
    (h : MaterialIncidenceReadings A coords f₀ w T B center S t)
    (Q : A.centers → MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (raw : AllMaterialScoreCharts A (affineGlobalField A f₀ (coords t)) Q protectedNames names v)
    (c : A.centers) (actual : (Q c).measured A coords f₀ w T center S t c protectedNames names) :
    (Q c).excludes protectedNames names (extChartAt I (c : M)).target
      (fun y ↦ materialScoreJets A coords f₀ c (t,y)) := by
  apply raw c
  dsimp only [MaterialScoreChart.sparse]
  intro y hy hdom e he s hs
  obtain ⟨γ,hc,rows,marks⟩ := actual y hy hdom e he s hs
  exact h.sparse_rows γ y (by rw [hc]; exact hy) _ rows marks

/-- Transport the actual global held and optional scores at a stress into
one admissible chart. Every excluded list is then read from that chart.
Choice of chart and coordinate vector can depend on the point and the
stress, without changing the elected scalar parameter. -/
theorem raw_deletion_of_material_score_providers {V : Type*} [Zero V]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (w : Cells → ℝ) (T : Γ → Plane) (center : Ω → M)
    (S : Ω → Support) (t : Fin p → ℝ) (Q : A.centers → MaterialScoreChart n E K L)
    (protectedNames : Finset (Fin (verticalSlotCount n))) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (excluded : ∀ c : A.centers, (Q c).measured A coords f₀ w T center S t c protectedNames names →
      (Q c).excludes protectedNames names (extChartAt I (c : M)).target
        (fun y ↦ materialScoreJets A coords f₀ c (t,y)))
    (held : M → Fin (verticalSlotCount n) → V → ℝ) (optional : M → L → V → ℝ)
    (read : ∀ (x : M) (z : V), ∃ c : A.centers,
      let e := extChartAt I (c : M)
      let jets := fun y ↦ materialScoreJets A coords f₀ c (t,y)
      let u := materialScoreInput protectedNames names jets (e x)
      x ∈ e.source ∧ u ∈ (Q c).domain ∧
      (Q c).measured A coords f₀ w T center S t c protectedNames names ∧
      ∃ z' : Fin (criticalDim n) → ℝ, (z' = 0 → z = 0) ∧
        (∀ i, held x i z = 0 → actualRawHeldScore protectedNames names (Q c).pack
          (jets (e x)) ((Q c).old u) i z' = 0) ∧
        (∀ i, optional x i z = 0 → dotProduct ((Q c).optional u i) z' = 0)) :
    RawDeletionExclusion held optional (35*ceilSqrt n) ((123*n+39)/40) := by
  intro x e he s hs z hold hopt
  obtain ⟨c,hx,hdom,rows,z',hz,ha,hb⟩ := read x z
  apply hz
  exact excluded c rows _ ((extChartAt I (c : M)).map_source hx) hdom e he s hs z'
    (fun i hi ↦ ha i (hold i hi)) (fun i hi ↦ hb i (hopt i hi))

/-- The incidence complement uses a countable union of nominated tests
and the explicit mark dimension of M1. The initial plane estimate is the
output of the earlier numerical register election. -/
theorem ae_material_incidence_readings {Λ : Type*} [Countable Λ]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (w : Cells → ℝ) (T : Γ → Plane) (B : Λ → OrdinaryFirstInventory E M N n)
    (center : Ω → M) (S : Ω → Support)
    (hp : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ γ, (T γ).avoids A coords f₀ w t)
    (hn : 0 < n) (hq : f+1 = (n-1).choose 2) (hm : d+1+2*m < n)
    (foot : ∀ j, MapsTo (S j).foot (S j).host (extChartAt I (center j)).target) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), MaterialIncidenceReadings A coords f₀ w T B center S t := by
  have hB := ae_all_iff.mpr (fun j ↦ (B j).ae_free A coords f₀ hf hn)
  have hS := (elect_material_support_charts A coords f₀ hf center S hn foot
    (fun _ ↦ physical_mark_dim_lt hn hq hm)).1
  filter_upwards [hp,hB,hS] with t ht hfirst hwhole
  exact ⟨ht,hfirst,hwhole⟩

end PhysicalTests

section CommonParameter

variable {E H M N O Lf Rt Jh A₁ B₁ U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  [Fintype O] [Fintype Lf] [Fintype Rt] [Fintype Jh] [Fintype A₁] [Fintype B₁] [Fintype U]
  {n p v : ℕ}
local notation "Cells" => RegisterCells O U A₁ Lf B₁ Rt
local notation "Plane" => MaterialRegisteredPlane E M N O Lf Rt Jh A₁ B₁ U n v

/-- Choose the register coefficients before the atlas and the lists of
tests. In each later parameter window a single global scalar field
satisfies the full-jet rank and inertia tests, the ordinary firsts tests,
and the two incidence estimates. At every chart where the finite row
identities are available, this same field gives the measured score
exclusion on every allowed deletion and every allowed optional list. -/
theorem elect_material_score_providers
    {Γ Λ Ω D Site K L : Type*} [Countable Γ] [Countable Λ] [Countable Ω] [Countable D]
    [Fintype K] [Fintype L] {k m d f : ℕ} (hn : materialProviderThreshold ≤ n)
    (h₀ : n/20 - 2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card Lf) (h₂ : (n/20)/5 ≤ Fintype.card Rt)
    (window : Set (Cells → ℝ)) (ho : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, ∀ (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
      (f₀ : N → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) →
      ∀ (b : Module.Basis (Fin n) ℝ E) (joint : Fin (2*(n/2)) ↪ N) (basic : Fin (n/20) ↪ N)
        (color : Fin (2*(n/2)) → Bool) (count : D → ℕ) (live : ∀ j, Fin (count j) ↪ N)
        (active : D → Finset Site) (name : Site → Finset (Fin (2*(n/2)))) (siteColor : Site → Fin (fundedColors n)),
      (∀ j, Set.InjOn siteColor (↑(active j) : Set Site)) →
      (∀ j, verticalSlotCount n ≤ count j + inertiaBatchSlots n + 13579*(n*ceilSqrt n)) →
      (∀ j a, a ∈ (active j).image name → a.card ≤ 2) →
      ∀ (Q : A.centers → MaterialScoreChart n E K L) (protectedNames : Finset (Fin (verticalSlotCount n)))
        (names : K ⊕ OrdinaryScoreName protectedNames ↪ N) (T : Γ → Plane)
        (B : Λ → OrdinaryFirstInventory E M N n) (center : Ω → M)
        (S : Ω → MaterialSupportChart n (f+1) k m E N (Mark n d f m)),
      f+1 = (n-1).choose 2 → d+1+2*m < n →
      (∀ j, MapsTo (S j).foot (S j).host (extChartAt I (center j)).target) →
      ∀ (extra : FiniteJetParameters A N → Prop), (∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), extra (coords u)) →
      ∀ near : Set (FiniteJetParameters A N), IsOpen near → near.Nonempty →
        ∃ u : Fin p → ℝ, coords u ∈ near ∧ extra (coords u) ∧
          (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (affineGlobalField A f₀ (coords u) i)) ∧
          MaterialRankInertia I (affineGlobalField A f₀ (coords u)) joint basic color count live active name ∧
          MaterialIncidenceReadings A coords f₀ w T B center S u ∧
          ∀ c : A.centers, (Q c).measured A coords f₀ w T center S u c protectedNames names →
            (Q c).excludes protectedNames names (extChartAt I (c : M)).target
              (fun y ↦ materialScoreJets A coords f₀ c (u,y)) := by
  obtain ⟨w,hw,planes⟩ := elect_registered_material_planes (I := I) (M := M) (N := N) (p := p)
    (v := v) (Jh := Jh) hn h₀ h₁ h₂ window ho hne
  refine ⟨w,hw,?_⟩
  intro A coords f₀ hf b joint basic color count live active name siteColor hc hinv hnames
    Q protectedNames names T B center S hq hm hfoot extra hx near hopen hnear
  have fixed : fixedDimensionThreshold ≤ n := (le_max_left _ _).trans hn
  have large := (fixedDimensionThreshold_covers fixed).1
  have dim : Module.finrank ℝ E = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have inc := ae_material_incidence_readings A coords f₀ hf w T B center S
    (planes A coords f₀ hf T) (by omega) hq hm hfoot
  let tests := fun t : FiniteJetParameters A N ↦
    extra t ∧ MaterialIncidenceReadings A coords f₀ w T B center S (coords.symm t)
  have all : ∀ᵐ u ∂(volume : Measure (Fin p → ℝ)), tests (coords u) := by
    simpa [tests] using hx.and inc
  obtain ⟨t,ht,⟨he,hinc⟩,smooth,ranks,raw⟩ := electJointMaterialScalar fixed A coords f₀ hf b dim
    joint basic color count live active name siteColor hc hinv hnames Q protectedNames names v tests all
    near hopen hnear
  let u := coords.symm t
  have eq : coords u = t := coords.apply_symm_apply t
  refine ⟨u,by simpa only [eq] using ht,by simpa only [eq] using he,
    by simpa only [eq] using smooth,by simpa only [eq] using ranks,hinc,?_⟩
  intro c rows
  have rawAt : AllMaterialScoreCharts A (affineGlobalField A f₀ (coords u)) Q protectedNames names v := by
    simpa only [eq] using raw
  exact hinc.excludes Q protectedNames names rawAt c rows

end CommonParameter

/-- The physical cutoff cost is paid by the original absolute threshold
in the maximum. The two extra constants only serve the three registers. -/
theorem materialProvider_mask_fee {n : ℕ} (hn : materialProviderThreshold ≤ n) :
    6400*(2048+1) ≤ n :=
  (by decide : 6400*(2048+1) ≤ 2^40).trans
    (fixedDimensionThreshold_covers ((le_max_left _ _).trans hn)).1

theorem materialProvider_pos {n : ℕ} (hn : materialProviderThreshold ≤ n) : 0 < n := by
  have h := materialProvider_mask_fee hn
  omega

/-- A list sees its true diagonal mask at its own material point. At least
`rawSize` of its original names survive, and on those names the masked
and unmasked zero equations agree. -/
theorem masked_raw_deletion_of_loss {X V J : Type*} [Zero V] [Fintype J]
    {q erased rawSize loss listSize : ℕ} {held : X → Fin q → V → ℝ} {optional : X → J → V → ℝ}
    (hraw : RawDeletionExclusion held optional erased rawSize) (mask : J → X → ℝ)
    (hfee : rawSize + loss ≤ listSize)
    (hm : ∀ x, (Finset.univ.filter fun i ↦ mask i x = 0).card ≤ loss) :
    RawDeletionExclusion held (fun x i v ↦ mask i x * optional x i v) erased listSize := by
  classical
  intro x e he l hl v hold hopt
  let lost : Finset J := Finset.univ.filter fun i ↦ mask i x = 0
  have hs : l ⊆ (l \ lost) ∪ lost := by
    intro i hi
    by_cases h : i ∈ lost
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have bill := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have bound : lost.card ≤ loss := hm x
  obtain ⟨s,hsub,card⟩ := Finset.exists_subset_card_eq (show rawSize ≤ (l \ lost).card by omega)
  apply hraw x e he s card v hold
  intro i hi
  obtain ⟨hil,hin⟩ := Finset.mem_sdiff.mp (hsub hi)
  have hnon : mask i x ≠ 0 := fun h ↦ hin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact (mul_eq_zero.mp (hopt i hil)).resolve_left hnon

section RetainedMasks

open Bundle Incidence.OldClassification

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _

local instance {n : ℕ} (hn : 0 < n) : Fintype (OldRows.Edge (OldRetainedInc hn)) := Fintype.ofFinite _

variable {Site O M H E S T : Type*} [Fintype Site] [Fintype O]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {W D : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S W)] [FiberBundle S W] [VectorBundle ℝ S W] [IsContinuousRiemannianBundle S W]
  [TopologicalSpace (TotalSpace T D)] [FiberBundle T D] [VectorBundle ℝ T D] [IsContinuousRiemannianBundle T D]

/-- Elect the masks from physical vector-bundle firsts and held rows.
The same two switch arrays serve every retained list at every material
point. Neither the erased lines nor a list of mask arrays is input. The
menus precede the colored closed site cores; a score family can be read
after the actual switches have been chosen. -/
theorem exists_physical_masks_for_score_lists {n q d : ℕ} (hn : materialProviderThreshold ≤ n) (hd : 3 ≤ d)
    (c : OldRows.Edge (OldRetainedInc (n := n) (materialProvider_pos hn)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (materialProvider_pos hn)) O)
    (held : (x : M) → Fin q → W x)
    (firsts : (x : M) → OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O → D x)
    (hh : ∀ i, Continuous (fun x => TotalSpace.mk' S x (held x i)))
    (hf : ∀ i, Continuous (fun x => TotalSpace.mk' T x (firsts x i)))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • held x i) = 0 → (∀ i ∉ range (oldPointSlot name), w i = 0) →
      (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (hshort : ∀ x u v, u ≠ 0 → supportCard u ≤ d → (∑ i, u i • firsts x i) = 0 →
      v ≠ 0 → supportCard v ≤ d → (∑ i, v i • firsts x i) = 0 → ∃ c : ℝ, c ≠ 0 ∧ v = c • u)
    (Upt : RetainedPlanePoint n → Set M) (hUpt : ∀ a, IsOpen (Upt a))
    (hcore : ∀ a, purePointCore (oldPointSlot name) (fun x => fiberHeldRows (held x)) a ⊆ Upt a) :
    let r := inverseShifts (O := O) c
    let P := fun x => fiberGram (firsts x)
    let F := criticalLine r P
    let Vf := fun l => regularRegion r P (fun j => j.1 ≠ l)
    ∃ siteMenu : Set (Site → M → ℝ), ∃ lineMenu : Set (RetainedOldLineName n → M → ℝ),
      siteMenu.Countable ∧ lineMenu.Countable ∧ ∃ A : RetainedPlanePoint n → Set M,
      (∀ p, IsOpen (A p) ∧ closure (A p) ⊆ Upt p) ∧
      (∀ (x : M) (w : Fin q → ℝ), w ≠ 0 → (∑ i, w i • held x i) = 0 →
        (∀ i ∉ range (oldPointSlot name), w i = 0) →
        ∃ p, x ∈ A p) ∧
      (∀ l x, x ∈ F l ↔ ∃ j : FlagLabel (RetainedOldLineName n) (RetainedPlanePoint n ⊕ O),
        j.1 = l ∧ Issued r j ∧ (∑ a, flagVector r j a • firsts x a) = 0) ∧
      ∀ (tag : Site → RetainedPlanePoint n ⊕ RetainedOldLineName n) (K U : Site → Set M)
        (color : Site → Fin (siteColorBound (2^retainedPlaneExponent n+1))),
      (∀ s, IsCompact (K s) ∧ IsOpen (U s) ∧ K s ⊆ U s) →
      (∀ s t, s ≠ t → color s = color t → Disjoint (K s) (K t)) →
      (∀ s p, tag s = .inl p → K s ⊆ closure (A p)) →
      ∃ flag ∈ lineMenu, ∃ sf ∈ lineMenu, ∃ donor ∈ siteMenu, ∃ sw ∈ siteMenu,
        OldMaskLayout I (retainedPointStar (n := n) (materialProvider_pos hn)) tag K U F Vf
          (retainedOldMaskLoss n) flag sf donor sw ∧
        ∀ {V : Type*} [Zero V] (old : M → Fin (verticalSlotCount n) → V → ℝ)
          (optional : M → RetainedOldLineName n → V → ℝ),
        RawDeletionExclusion old optional (35*ceilSqrt n) ((123*n+39)/40) →
        RawDeletionExclusion old (fun x i z ↦
          oldOptionalMask (retainedPointStar (materialProvider_pos hn)) tag sf sw i x * optional x i z)
          (35*ceilSqrt n) ((31*n+9)/10) := by
  intro r P F Vf
  obtain ⟨siteMenu,lineMenu,hsite,hline,A,hA,hcover,_,hflags,choose⟩ :=
    exists_physical_retained_masks (Site := Site) I (materialProvider_mask_fee hn) hd c name held firsts
      hh hf hcor hformal hshort Upt hUpt hcore
  refine ⟨siteMenu,lineMenu,hsite,hline,A,hA,hcover,hflags,?_⟩
  intro tag K U color hKU hc ha
  obtain ⟨flag,hflag,sf,hsf,donor,hdonor,sw,hsw,layout,fee,loss⟩ := choose tag K U color hKU hc ha
  refine ⟨flag,hflag,sf,hsf,donor,hdonor,sw,hsw,layout,?_⟩
  intro V _ old optional raw
  exact masked_raw_deletion_of_loss raw _ fee loss

end RetainedMasks

#print axioms elect_registered_material_planes
#print axioms MaterialIncidenceReadings.sparse_rows
#print axioms elect_material_score_providers
#print axioms raw_deletion_of_material_score_providers
#print axioms exists_physical_masks_for_score_lists

end CriticalEmbedding.Endpoint
