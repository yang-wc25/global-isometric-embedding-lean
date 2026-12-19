import Mathlib.Analysis.Normed.Module.FiniteDimension
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumWindow

/-!
# Shared linear tables at a high group and at its ordinary opening

The position and velocity maps are obtained once. On the original high
columns the change of coordinates is cancelled by the stress reading. On
the two moving columns we keep that reading in the table itself.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OrdinarySpectrumWindow

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical Matrix Matrix.Norms.Elementwise

section CommonTables

variable {I K A Y S : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The number of original columns is arbitrary. Both opened readings
use the same covector arguments and the same pair of stresses. -/
theorem common_tables
    (read : Y → S) (row : I → A → S → ℝ) (speed : I → A → A → S → ℝ)
    (u : A) (right : Fin 2 → A) (ref : K → Y) (original : K → S)
    (same : ∀ t, read (ref t) = original t)
    (entries : ∃ (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (V : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      ∀ (i : I) (ξ v : A) (l : Y),
        X i v l = row i v (read l) ∧ V i ξ v l = speed i ξ v (read l)) :
    ∃ (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (V : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      (∀ ν : Fin 2, openingReadTable X right ref (Pi.single ν 1) =
          Matrix.of (fun i t => row i (right ν) (original t)) ∧
        openingReadTable (fun i => V i u) right ref (Pi.single ν 1) =
          Matrix.of (fun i t => speed i u (right ν) (original t))) ∧
      ∀ (ξ : A) (r : Fin 2 → A) (l : Fin 2 → Y),
        openingReadTable X r l = (Pi.basisFun ℝ (Fin 2)).constr ℝ
          (fun ν => Matrix.of (fun i t => row i (r ν) (read (l t)))) ∧
        openingReadTable (fun i => V i ξ) r l = (Pi.basisFun ℝ (Fin 2)).constr ℝ
          (fun ν => Matrix.of (fun i t => speed i ξ (r ν) (read (l t)))) := by
  obtain ⟨X, V, h⟩ := entries
  refine ⟨X,V,?_,?_⟩
  · intro ν
    exact ⟨table_basis X right ref ν _ (fun i t =>
        (h i u (right ν) (ref t)).1.trans (congrArg (row i (right ν)) (same t))),
      table_basis (fun i => V i u) right ref ν _ (fun i t =>
        (h i u (right ν) (ref t)).2.trans (congrArg (speed i u (right ν)) (same t)))⟩
  · intro ξ r l
    refine ⟨table_eq X r l _ (fun ν i t => (h i ξ (r ν) (l t)).1),
      table_eq (fun i => V i ξ) r l _ (fun ν i t => (h i ξ (r ν) (l t)).2)⟩

/-- Package `common_tables` with pre-proved target matrix/map identifications so
callers never unfold concrete table definitions next to `openingReadTable`. -/
theorem common_tables_eq
    (read : Y → S) (row : I → A → S → ℝ) (speed : I → A → A → S → ℝ)
    (u : A) (right : Fin 2 → A) (ref : K → Y) (original : K → S)
    (pair₁ pair₂ : Fin 2 → Matrix I K ℝ)
    (tab₁ tab₂ : A → (Fin 2 → A) → (Fin 2 → Y) → ((Fin 2 → ℝ) →ₗ[ℝ] Matrix I (Fin 2) ℝ))
    (same : ∀ t, read (ref t) = original t)
    (entries : ∃ (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (V : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      ∀ (i : I) (ξ v : A) (l : Y),
        X i v l = row i v (read l) ∧ V i ξ v l = speed i ξ v (read l))
    (hp₁ : ∀ ν, Matrix.of (fun i t => row i (right ν) (original t)) = pair₁ ν)
    (hp₂ : ∀ ν, Matrix.of (fun i t => speed i u (right ν) (original t)) = pair₂ ν)
    (ht₁ : ∀ ξ r l, (Pi.basisFun ℝ (Fin 2)).constr ℝ
        (fun ν => Matrix.of (fun i t => row i (r ν) (read (l t)))) = tab₁ ξ r l)
    (ht₂ : ∀ ξ r l, (Pi.basisFun ℝ (Fin 2)).constr ℝ
        (fun ν => Matrix.of (fun i t => speed i ξ (r ν) (read (l t)))) = tab₂ ξ r l) :
    ∃ (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (V : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      (∀ ν : Fin 2, openingReadTable X right ref (Pi.single ν 1) = pair₁ ν ∧
        openingReadTable (fun i => V i u) right ref (Pi.single ν 1) = pair₂ ν) ∧
      ∀ (ξ : A) (r : Fin 2 → A) (l : Fin 2 → Y),
        openingReadTable X r l = tab₁ ξ r l ∧ openingReadTable (fun i => V i ξ) r l = tab₂ ξ r l := by
  obtain ⟨X, V, hHigh, hOpen⟩ := common_tables read row speed u right ref original same entries
  exact ⟨X, V, fun ν => ⟨(hHigh ν).1.trans (hp₁ ν), (hHigh ν).2.trans (hp₂ ν)⟩,
    fun ξ r l => ⟨(hOpen ξ r l).1.trans (ht₁ ξ r l), (hOpen ξ r l).2.trans (ht₂ ξ r l)⟩⟩

end CommonTables

set_option backward.isDefEq.respectTransparency false in
/-- Rebuild bilinear/trilinear `ContinuousLinearMap` tables purely from their scalar
evaluations, severing any `NormedAddCommGroup`/`TopologicalSpace` instance diamond
between `ContinuousLinearMap` towers from upstream files. -/
theorem rebuild_bilinear_trilinear {I A Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (f : I → A → Y → ℝ) (g : I → A → A → Y → ℝ)
    (hf_add₁ : ∀ i u₁ u₂ l, f i (u₁ + u₂) l = f i u₁ l + f i u₂ l)
    (hf_smul₁ : ∀ i (c : ℝ) u l, f i (c • u) l = c * f i u l)
    (hf_add₂ : ∀ i u l₁ l₂, f i u (l₁ + l₂) = f i u l₁ + f i u l₂)
    (hf_smul₂ : ∀ i (c : ℝ) u l, f i u (c • l) = c * f i u l)
    (hg_add₁ : ∀ i ξ₁ ξ₂ v l, g i (ξ₁ + ξ₂) v l = g i ξ₁ v l + g i ξ₂ v l)
    (hg_smul₁ : ∀ i (c : ℝ) ξ v l, g i (c • ξ) v l = c * g i ξ v l)
    (hg_add₂ : ∀ i ξ v₁ v₂ l, g i ξ (v₁ + v₂) l = g i ξ v₁ l + g i ξ v₂ l)
    (hg_smul₂ : ∀ i (c : ℝ) ξ v l, g i ξ (c • v) l = c * g i ξ v l)
    (hg_add₃ : ∀ i ξ v l₁ l₂, g i ξ v (l₁ + l₂) = g i ξ v l₁ + g i ξ v l₂)
    (hg_smul₃ : ∀ i (c : ℝ) ξ v l, g i ξ v (c • l) = c * g i ξ v l) :
    ∃ (X : I → A →L[ℝ] Y →L[ℝ] ℝ) (V : I → A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ),
      ∀ i ξ v l, X i v l = f i v l ∧ V i ξ v l = g i ξ v l := by
  let xInner (i : I) (v : A) : Y →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun l => f i v l
        map_add' := hf_add₂ i v
        map_smul' := fun c l => hf_smul₂ i c v l }
  let X (i : I) : A →L[ℝ] Y →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := xInner i
        map_add' := fun u₁ u₂ => ContinuousLinearMap.ext fun l => hf_add₁ i u₁ u₂ l
        map_smul' := fun c u => ContinuousLinearMap.ext fun l => hf_smul₁ i c u l }
  let vInner (i : I) (ξ v : A) : Y →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun l => g i ξ v l
        map_add' := hg_add₃ i ξ v
        map_smul' := fun c l => hg_smul₃ i c ξ v l }
  let vMid (i : I) (ξ : A) : A →L[ℝ] Y →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := vInner i ξ
        map_add' := fun v₁ v₂ => ContinuousLinearMap.ext fun l => hg_add₂ i ξ v₁ v₂ l
        map_smul' := fun c v => ContinuousLinearMap.ext fun l => hg_smul₂ i c ξ v l }
  let V (i : I) : A →L[ℝ] A →L[ℝ] Y →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := vMid i
        map_add' := fun ξ₁ ξ₂ => ContinuousLinearMap.ext fun v =>
          ContinuousLinearMap.ext fun l => by
            simp only [ContinuousLinearMap.add_apply]
            exact hg_add₁ i ξ₁ ξ₂ v l
        map_smul' := fun c ξ => ContinuousLinearMap.ext fun v =>
          ContinuousLinearMap.ext fun l => by
            simp only [ContinuousLinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
            exact hg_smul₁ i c ξ v l }
  exact ⟨X, V, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

#print axioms common_tables
#print axioms common_tables_eq
#print axioms rebuild_bilinear_trilinear
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.OrdinarySpectrumWindow
