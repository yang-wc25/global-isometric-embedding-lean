module

public import CriticalEmbedding.Coefficients.Continuation.RectangularSchurNormal
public import CriticalEmbedding.Coefficients.Continuation.RectangularMinorCover
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fintype

/-! Analytic coordinates on the rank stratum over an invertible rectangular pivot. -/

@[expose] public noncomputable section

namespace CriticalEmbedding.NewBatch01

open Matrix Set Filter Topology CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

abbrev PivotAmbient (k m n : ℕ) := Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin n) ℝ
abbrev PivotRankStratum (k m n : ℕ) := {M : PivotAmbient k m n // M.rank = k}

/-- Read the pivot and its two adjacent blocks in the original matrix. -/
def pivotRead {k m n : ℕ} : PivotAmbient k m n →L[ℝ] RectPivotData k m n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => (M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₁)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def assemblePivot {k m n : ℕ} :
    RectPivotData k m n × Matrix (Fin m) (Fin n) ℝ →L[ℝ] PivotAmbient k m n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => fromBlocks z.1.1 z.1.2.1 z.1.2.2 z.2
    map_add' := by
      intro _ _
      ext i j
      cases i <;> cases j <;> rfl
    map_smul' := by
      intro _ _
      ext i j
      cases i <;> cases j <;> rfl }

/-- Insert the Schur-determined fourth block. -/
def pivotGraph {k m n : ℕ} (z : RectPivotData k m n) : PivotAmbient k m n :=
  fromBlocks z.1 z.2.1 z.2.2 (rectangularCorrection z)

theorem rank_pivotGraph {k m n : ℕ} (z : RectPivotData k m n) (hz : (of z.1).det ≠ 0) :
    (pivotGraph z).rank = k := by
  apply le_antisymm
  · exact (rectangularRankIffSchurZero _ _ _ _ hz).mpr (sub_self _)
  · have h : (of z.1).rank ≤ (pivotGraph z).rank :=
      (pivotGraph z).rank_submatrix_le Sum.inl Sum.inl
    simpa only [rank_of_det_ne_zero hz, Fintype.card_fin] using h

private def entriesMatrix (a b : ℕ) :
    RectBlock a b ≃L[ℝ] Matrix (Fin a) (Fin b) ℝ :=
  (ofLinearEquiv ℝ).toContinuousLinearEquiv

private theorem analyticAt_matrixProduct {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b c : ℕ} {f : X → Matrix (Fin a) (Fin b) ℝ} {g : X → Matrix (Fin b) (Fin c) ℝ}
    {x : X} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix (Fin a) (Fin b) ℝ →ₗ[ℝ]
      Matrix (Fin b) (Fin c) ℝ →ₗ[ℝ] Matrix (Fin a) (Fin c) ℝ := mulLinearMap ℝ
  exact (B.toContinuousBilinearMap.analyticAt_bilinear (f x, g x)).comp (f := fun y => (f y, g y)) (hf.prod hg)

theorem analyticAt_pivotGraph {k m n : ℕ} (z : RectPivotData k m n)
    (hz : (of z.1).det ≠ 0) : AnalyticAt ℝ pivotGraph z := by
  have h₁ : AnalyticAt ℝ (fun p : RectPivotData k m n => of p.1) z :=
    ((entriesMatrix k k).analyticAt _).comp ((ContinuousLinearMap.fst ℝ _ _).analyticAt z)
  have h₂ : AnalyticAt ℝ (fun p : RectPivotData k m n => p.2) z :=
    (ContinuousLinearMap.snd ℝ _ _).analyticAt z
  have hB : AnalyticAt ℝ (fun p : RectPivotData k m n => of p.2.1) z :=
    ((entriesMatrix k n).analyticAt _).comp (((ContinuousLinearMap.fst ℝ (RectBlock k n) (RectBlock m k)).analyticAt _).comp (f := fun p : RectPivotData k m n => p.2) h₂)
  have hC : AnalyticAt ℝ (fun p : RectPivotData k m n => of p.2.2) z :=
    ((entriesMatrix m k).analyticAt _).comp (((ContinuousLinearMap.snd ℝ (RectBlock k n) (RectBlock m k)).analyticAt _).comp (f := fun p : RectPivotData k m n => p.2) h₂)
  have hu : IsUnit (of z.1) := (of z.1).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hz)
  have hI : AnalyticAt ℝ (fun p : RectPivotData k m n => (of p.1)⁻¹) z := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticOnNhd_inverse (𝕜 := ℝ) _ hu).comp (f := fun p : RectPivotData k m n => of p.1) h₁
  exact (assemblePivot.analyticAt _).comp (analyticAt_id.prod
    (analyticAt_matrixProduct hC (analyticAt_matrixProduct hI hB)))

def pivotLift {k m n : ℕ} (z : RectPivotData k m n) : PivotRankStratum k m n :=
  if hz : (of z.1).det ≠ 0 then ⟨pivotGraph z, rank_pivotGraph z hz⟩
  else ⟨pivotGraph (k := k) (m := m) (n := n) ((1 : Matrix (Fin k) (Fin k) ℝ),0,0), rank_pivotGraph _ (by
    change (1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0
    simp)⟩

theorem pivotLift_val {k m n : ℕ} {z : RectPivotData k m n}
    (hz : (of z.1).det ≠ 0) : (pivotLift z).val = pivotGraph z := by
  simp only [pivotLift, dite_eq_left hz]

theorem open_pivotSource (k m n : ℕ) :
    IsOpen {p : RectPivotData k m n | (of p.1).det ≠ 0} :=
  isOpen_ne_fun (((entriesMatrix k k).continuous.comp continuous_fst).matrix_det) continuous_const

/-- The parameter chart onto the relatively open exact-rank locus of this same minor. -/
def rankStratumPivotChart (k m n : ℕ) :
    OpenPartialHomeomorph (RectPivotData k m n) (PivotRankStratum k m n) where
  toFun := pivotLift
  invFun := fun M => pivotRead M.val
  source := {z | (of z.1).det ≠ 0}
  target := {M | M.val.toBlocks₁₁.det ≠ 0}
  map_source' := by
    intro z hz
    change (pivotLift z).val.toBlocks₁₁.det ≠ 0
    rw [pivotLift_val hz]
    exact hz
  map_target' := fun _ hz => hz
  left_inv' := by
    intro z hz
    rw [pivotLift_val hz]
    rfl
  right_inv' := by
    intro M hM
    apply Subtype.ext
    change (pivotLift (pivotRead M.val)).val = M.val
    rw [pivotLift_val (z := pivotRead M.val) hM]
    have h := (rectangularRankIffSchurZero M.val.toBlocks₁₁ M.val.toBlocks₁₂
      M.val.toBlocks₂₁ M.val.toBlocks₂₂ hM).mp (by rw [fromBlocks_toBlocks]; exact M.property.le)
    exact (congrArg (fromBlocks M.val.toBlocks₁₁ M.val.toBlocks₁₂ M.val.toBlocks₂₁)
      (sub_eq_zero.mp h).symm).trans M.val.fromBlocks_toBlocks
  open_source := open_pivotSource k m n
  open_target := (open_pivotSource k m n).preimage (pivotRead.continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    intro z hz
    apply (analyticAt_pivotGraph z hz).continuousAt.continuousWithinAt.congr
    · intro y hy
      exact pivotLift_val hy
    · exact pivotLift_val hz
  continuousOn_invFun := (pivotRead.continuous.comp continuous_subtype_val).continuousOn

/-- In ambient matrix coordinates the forward chart is analytic at every source point. -/
theorem analyticAt_rankStratumPivotChart {k m n : ℕ} {z : RectPivotData k m n}
    (hz : z ∈ (rankStratumPivotChart k m n).source) :
    AnalyticAt ℝ (fun w => ((rankStratumPivotChart k m n) w).val) z := by
  apply (analyticAt_pivotGraph z hz).congr
  filter_upwards [(open_pivotSource k m n).mem_nhds hz] with w hw
  exact (pivotLift_val hw).symm

/-- Independently permute the row and column indexing of the actual ambient matrix. -/
def ordinaryPivotReindex {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r) :
    PivotAmbient k 2 2 ≃L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  (Matrix.reindexLinearEquiv ℝ ℝ row col).toContinuousLinearEquiv

def ordinaryWithFreeHomeomorph {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    (F : Type*) [TopologicalSpace F] :
    PivotRankStratum k 2 2 × F ≃ₜ {p : Matrix (Fin r) (Fin r) ℝ × F // p.1.rank = k} where
  toFun := fun p => ⟨(ordinaryPivotReindex row col p.1.val, p.2),
    (Matrix.rank_reindex row col p.1.val).trans p.1.property⟩
  invFun := fun p => (⟨(ordinaryPivotReindex row col).symm p.val.1,
    (Matrix.rank_reindex row.symm col.symm p.val.1).trans p.property⟩, p.val.2)
  left_inv := by
    intro p
    apply Prod.ext
    · exact Subtype.ext ((ordinaryPivotReindex row col).symm_apply_apply p.1.val)
    · rfl
  right_inv := by
    intro p
    apply Subtype.ext
    exact Prod.ext ((ordinaryPivotReindex row col).apply_symm_apply p.val.1) rfl
  continuous_toFun := (((ordinaryPivotReindex row col).continuous.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd).subtype_mk _
  continuous_invFun := (((ordinaryPivotReindex row col).symm.continuous.comp
    continuous_subtype_val.fst).subtype_mk _).prodMk continuous_subtype_val.snd

/-- An ordinary chart with the two independent index choices and every free coordinate. -/
def ordinaryPivotChart {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    (F : Type*) [TopologicalSpace F] :
    OpenPartialHomeomorph (RectPivotData k 2 2 × F)
      {p : Matrix (Fin r) (Fin r) ℝ × F // p.1.rank = k} :=
  ((rankStratumPivotChart k 2 2).prod (OpenPartialHomeomorph.refl F)).transHomeomorph
    (ordinaryWithFreeHomeomorph row col F)

/-- The source consists of all free coordinates over invertible pivots. -/
theorem mem_ordinaryPivotChart_source {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    {F : Type*} [TopologicalSpace F] (w : RectPivotData k 2 2 × F) :
    w ∈ (ordinaryPivotChart row col F).source ↔ (of w.1.1).det ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- The target consists of the points with this particular row and column minor invertible. -/
theorem mem_ordinaryPivotChart_target {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    {F : Type*} [TopologicalSpace F] (p : {z : Matrix (Fin r) (Fin r) ℝ × F // z.1.rank = k}) :
    p ∈ (ordinaryPivotChart row col F).target ↔
      (p.val.1.submatrix (fun i => row (Sum.inl i)) (fun i => col (Sum.inl i))).det ≠ 0 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem analyticAt_ordinaryPivotChart {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : RectPivotData k 2 2 × F}
    (hw : w ∈ (ordinaryPivotChart row col F).source) :
    AnalyticAt ℝ (fun z => ((ordinaryPivotChart row col F) z).val) w := by
  have h := analyticAt_rankStratumPivotChart (k := k) (m := 2) (n := 2) (z := w.1) hw.1
  exact (((ordinaryPivotReindex row col).analyticAt _).comp
    (h.comp ((ContinuousLinearMap.fst ℝ _ _).analyticAt w))).prod
      ((ContinuousLinearMap.snd ℝ _ _).analyticAt w)

/-- A continuous linear ambient extension of the inverse coordinate map. -/
def ordinaryPivotRead {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (Matrix (Fin r) (Fin r) ℝ × F) →L[ℝ] (RectPivotData k 2 2 × F) :=
  ((pivotRead.comp (ordinaryPivotReindex row col).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

theorem ordinaryPivotChart_symm_eq {k r : ℕ} (row col : Fin k ⊕ Fin 2 ≃ Fin r)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : {z : Matrix (Fin r) (Fin r) ℝ × F // z.1.rank = k}) :
    (ordinaryPivotChart row col F).symm p = ordinaryPivotRead row col F p.val := rfl

private theorem extendPivotEmbedding {k r : ℕ} (hr : k + 2 = r) (i : Fin k ↪ Fin r) :
    ∃ e : Fin k ⊕ Fin 2 ≃ Fin r, ∀ a, e (Sum.inl a) = i a := by
  let e : Fin k ⊕ Fin 2 ≃ Fin r := finSumFinEquiv.trans (finCongr hr)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : Fin k => e (Sum.inl a)) i
    (e.injective.comp Sum.inl_injective) i.injective
  exact ⟨e.trans σ, hσ⟩

/-- Every ordinary point, with arbitrary free coordinate, lies on a concrete analytic chart. -/
theorem exists_ordinaryPivotChart {k r : ℕ} (hr : k + 2 = r) {F : Type*}
    [TopologicalSpace F] (p : {z : Matrix (Fin r) (Fin r) ℝ × F // z.1.rank = k}) :
    ∃ row col : Fin k ⊕ Fin 2 ≃ Fin r, p ∈ (ordinaryPivotChart row col F).target := by
  obtain ⟨M, hM⟩ := p
  change M.1.rank = k at hM
  subst k
  obtain ⟨i, j, hij⟩ := existsInvertibleRectangularPivot M.1
  obtain ⟨row, hrow⟩ := extendPivotEmbedding hr i
  obtain ⟨col, hcol⟩ := extendPivotEmbedding hr j
  refine ⟨row, col, (mem_ordinaryPivotChart_target _ _ _).mpr ?_⟩
  simpa only [hrow, hcol] using hij

end CriticalEmbedding.NewBatch01
