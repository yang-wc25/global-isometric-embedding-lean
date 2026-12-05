module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-! Bounded diagonal multiplication and injective coordinate reindexing on complex ℓ². -/

@[expose] public section
noncomputable section

namespace CriticalEmbedding.NewBatch04

abbrev L2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

variable {ι κ : Type*}

theorem scalar_norm_le (z : ℂ) :
    ‖z • ContinuousLinearMap.id ℂ ℂ‖ ≤ ‖z‖ := by
  simp [norm_smul]

/-- Multiplication by a bounded scalar sequence, coordinate by coordinate. -/
def weightedDiagonal (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    L2 ι →L[ℂ] L2 ι :=
  lp.mapCLM 2 (fun i => w i • ContinuousLinearMap.id ℂ ℂ) hC
    (fun i => (scalar_norm_le _).trans (hw i))

theorem weightedDiagonal_apply (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (x : L2 ι) (i : ι) : weightedDiagonal w C hC hw x i = w i * x i := rfl

theorem weightedDiagonal_norm_le (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    ‖weightedDiagonal w C hC hw‖ ≤ C :=
  lp.norm_mapCLM_le 2 _ hC _

theorem weightedDiagonal_single [DecidableEq ι] (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (i : ι) (z : ℂ) :
    weightedDiagonal w C hC hw (lp.single 2 i z) = lp.single 2 i (w i * z) := by
  apply lp.ext
  funext a
  by_cases h : a = i
  · subst a
    simp [weightedDiagonal_apply]
  · simp [weightedDiagonal_apply, lp.single_apply, Pi.single_eq_of_ne h]

def coordinateLine [DecidableEq κ] (i : κ) : ℂ →ₗᵢ[ℂ] L2 κ where
  toLinearMap := lp.lsingle (𝕜 := ℂ) (E := fun _ : κ => ℂ) 2 i
  norm_map' x := lp.norm_single (E := fun _ : κ => ℂ) (p := 2) (by norm_num) i x

theorem coordinateLines_orthogonal [DecidableEq κ] (f : ι ↪ κ) :
    OrthogonalFamily ℂ (fun _ : ι => ℂ) (fun i => coordinateLine (f i)) := by
  intro i j hij z t
  change inner ℂ (lp.single 2 (f i) z : L2 κ) (lp.single 2 (f j) t) = _
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_eq_of_ne (f.injective.ne hij)]

/-- Isometrically send coordinate `i` to coordinate `f i` and fill the complement by zero. -/
def coordinateEmbedding [DecidableEq κ] (f : ι ↪ κ) : L2 ι →ₗᵢ[ℂ] L2 κ :=
  (coordinateLines_orthogonal f).linearIsometry

theorem coordinateEmbedding_single [DecidableEq ι] [DecidableEq κ] (f : ι ↪ κ) (i : ι) (z : ℂ) :
    coordinateEmbedding f (lp.single 2 i z) = lp.single 2 (f i) z :=
  (coordinateLines_orthogonal f).linearIsometry_apply_single (i := i) z

end CriticalEmbedding.NewBatch04
