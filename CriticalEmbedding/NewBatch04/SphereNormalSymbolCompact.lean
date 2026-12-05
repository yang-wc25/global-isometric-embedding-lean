import CriticalEmbedding.NewBatch04.SphereNormalSymbols
import CriticalEmbedding.NewBatch04.SphereNormalSymbolSpan
import CriticalEmbedding.NewBatch04.MonomialToeplitz

/-! Compact multiplication errors on the coordinate star algebra of the actual sphere. -/

noncomputable section

namespace CriticalEmbedding.NewBatch04

theorem sphereToeplitz_normalWord_defect_compact {m : ℕ} (hm : 0 < m)
    (β α δ γ : List (Fin m)) :
    let f := star (sphereCoordinateWord β) * sphereCoordinateWord α
    let g := star (sphereCoordinateWord δ) * sphereCoordinateWord γ
    IsCompactOperator
      (sphereToeplitz hm f * sphereToeplitz hm g - sphereToeplitz hm (f * g)) := by
  let f := star (sphereCoordinateWord β) * sphereCoordinateWord α
  let g := star (sphereCoordinateWord δ) * sphereCoordinateWord γ
  let T := sphereToeplitz hm
  let U := sphereHardyCoefficientUnitary hm
  let K := normalMonomial β α * normalMonomial δ γ - normalMonomial (β ++ δ) (α ++ γ)
  have hfg : f * g = star (sphereCoordinateWord (β ++ δ)) * sphereCoordinateWord (α ++ γ) := by
    simp only [f, g, sphereCoordinateWord, List.map_append, List.prod_append, star_mul]
    ac_rfl
  have hword (b a : List (Fin m)) (v : SphereHardySpace hm) :
      U (T (star (sphereCoordinateWord b) * sphereCoordinateWord a) v) =
        normalMonomial b a (U v) := sphereToeplitz_normalMonomial_intertwines hm b a v
  have hd (v : SphereHardySpace hm) : U ((T f * T g - T (f * g)) v) = K (U v) := by
    change U (T f (T g v) - T (f * g) v) =
      normalMonomial β α (normalMonomial δ γ (U v)) - normalMonomial (β ++ δ) (α ++ γ) (U v)
    rw [map_sub, hfg]
    exact congrArg₂ (· - ·)
      ((hword β α (T g v)).trans (congrArg (normalMonomial β α) (hword δ γ v)))
      (hword (β ++ δ) (α ++ γ) v)
  have he : (fun v : SphereHardySpace hm => (T f * T g - T (f * g)) v) =
      U.symm ∘ K ∘ U := by
    funext v
    exact (U.symm_apply_apply _).symm.trans (congrArg U.symm (hd v))
  have hk : IsCompactOperator K := normalMonomial_mul_compact β α δ γ
  change IsCompactOperator (fun v : SphereHardySpace hm => (T f * T g - T (f * g)) v)
  rw [he]
  exact (hk.comp_clm U.toLinearIsometry.toContinuousLinearMap).clm_comp
    U.symm.toLinearIsometry.toContinuousLinearMap

private abbrev sphereDefectCongruence {m : ℕ} (hm : 0 < m)
    (x y : C(ComplexUnitSphere m, ℂ)) :=
  compactCongruent (sphereToeplitz hm x * sphereToeplitz hm y) (sphereToeplitz hm (x * y))

private theorem sphereDefect_add_left {m : ℕ} (hm : 0 < m)
    (x y z : C(ComplexUnitSphere m, ℂ))
    (hx : sphereDefectCongruence hm x z) (hy : sphereDefectCongruence hm y z) :
    sphereDefectCongruence hm (x + y) z := by
  let T := sphereToeplitz hm
  have he : (T x + T y) * T z = T x * T z + T y * T z := rfl
  change compactCongruent (T (x + y) * T z) (T ((x + y) * z))
  rw [T.map_add, he, add_mul x y z, T.map_add]
  exact compactCongruent_add hx hy

private theorem sphereDefect_add_right {m : ℕ} (hm : 0 < m)
    (x y z : C(ComplexUnitSphere m, ℂ))
    (hy : sphereDefectCongruence hm x y) (hz : sphereDefectCongruence hm x z) :
    sphereDefectCongruence hm x (y + z) := by
  let T := sphereToeplitz hm
  have he : T x * (T y + T z) = T x * T y + T x * T z := by
    apply ContinuousLinearMap.ext
    intro v
    exact (T x).map_add (T y v) (T z v)
  change compactCongruent (T x * T (y + z)) (T (x * (y + z)))
  rw [T.map_add, he, mul_add x y z, T.map_add]
  exact compactCongruent_add hy hz

private theorem sphereDefect_smul_left {m : ℕ} (hm : 0 < m)
    (r : ℂ) (x y : C(ComplexUnitSphere m, ℂ))
    (h : sphereDefectCongruence hm x y) : sphereDefectCongruence hm (r • x) y := by
  let T := sphereToeplitz hm
  have he : T (r • x) * T y = r • (T x * T y) := by
    rw [map_smul]
    rfl
  change compactCongruent (T (r • x) * T y) (T ((r • x) * y))
  rw [he, smul_mul_assoc r x y, T.map_smul]
  exact compactCongruent_smul (A := T x * T y) (B := T (x * y)) r h

private theorem sphereDefect_smul_right {m : ℕ} (hm : 0 < m)
    (r : ℂ) (x y : C(ComplexUnitSphere m, ℂ))
    (h : sphereDefectCongruence hm x y) : sphereDefectCongruence hm x (r • y) := by
  let T := sphereToeplitz hm
  have he : T x * T (r • y) = r • (T x * T y) := by
    rw [map_smul]
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul (T x) r (T y v)
  change compactCongruent (T x * T (r • y)) (T (x * (r • y)))
  rw [he, mul_smul_comm r x y, T.map_smul]
  exact compactCongruent_smul (A := T x * T y) (B := T (x * y)) r h

theorem sphereToeplitz_adjoin_defect_compact {m : ℕ} (hm : 0 < m)
    (f g : C(ComplexUnitSphere m, ℂ))
    (hf : f ∈ StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m)))
    (hg : g ∈ StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))) :
    IsCompactOperator
      (sphereToeplitz hm f * sphereToeplitz hm g - sphereToeplitz hm (f * g)) := by
  let R := Set.range (fun p : List (Fin m) × List (Fin m) =>
    star (sphereCoordinateWord p.1) * sphereCoordinateWord p.2)
  have span_mem (a : C(ComplexUnitSphere m, ℂ))
      (ha : a ∈ StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))) :
      a ∈ Submodule.span ℂ R := by
    change a ∈ (StarAlgebra.adjoin ℂ (Set.range (sphereCoordinate m))).toSubalgebra.toSubmodule at ha
    rw [sphereCoordinates_adjoin_eq_span_normalSymbols] at ha
    exact ha
  let p := sphereDefectCongruence hm
  change p f g
  refine Submodule.span_induction₂ (p := fun x y _ _ => p x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (span_mem f hf) (span_mem g hg)
  · rintro _ _ ⟨⟨β, α⟩, rfl⟩ ⟨⟨δ, γ⟩, rfl⟩
    exact sphereToeplitz_normalWord_defect_compact hm β α δ γ
  · intro y _
    simpa only [p, sphereDefectCongruence, map_zero, zero_mul] using compactCongruent_refl (0 : SphereHardySpace hm →L[ℂ] _)
  · intro x _
    simpa only [p, sphereDefectCongruence, map_zero, mul_zero] using compactCongruent_refl (0 : SphereHardySpace hm →L[ℂ] _)
  · exact fun x y z _ _ _ => sphereDefect_add_left hm x y z
  · exact fun x y z _ _ _ => sphereDefect_add_right hm x y z
  · exact fun r x y _ _ => sphereDefect_smul_left hm r x y
  · exact fun r x y _ _ => sphereDefect_smul_right hm r x y

end CriticalEmbedding.NewBatch04
