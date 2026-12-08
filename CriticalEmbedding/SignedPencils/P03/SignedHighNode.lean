import CriticalEmbedding.SignedPencils.P02.RealPencilCorank
import CriticalEmbedding.SignedPencils.P02.AbsolutePencilDimension
import CriticalEmbedding.SignedPencils.P03.SignedSheetCoordinates
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A signed high node and its projective exact-corank sheet

On a definite real material plane, the square matrix pencil is the matrix
of the mixed Riesz pencil of the held stress tensor. The real pencil theorem
finds a nonzero direction in the prescribed test subspace. Normalizing this
direction preserves its intrinsic kernel and puts it on the unit sphere.

If the elected test plane supplies the ordinary Schur normal at its good
directions, deleting the radial direction leaves the same normal image.
The transverse arc and the local exact-corank sheet then live in the
affine chart of the original definite plane where a fixed functional is one.
-/

noncomputable section

open Module Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open SignedPencilScratch (pencilTestDim)

namespace CriticalEmbedding.SignedPencils.P03

variable {X S E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section CoordinatePencil

variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)

/-- Rows use a basis of the actual residual kernel, columns a basis of material
covectors. Both bases may be changed independently. -/
def mixedRieszMatrixPencil {n : ℕ} (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (e : Basis (Fin n) ℝ C.ker) : StrongDual ℝ X →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun u := LinearMap.toMatrix b e (mixedStressRieszPencil j C u).toLinearMap
  map_add' u v := by
    rw [map_add]
    exact map_add (LinearMap.toMatrix b e) _ _
  map_smul' a u := by
    rw [map_smul]
    exact map_smul (LinearMap.toMatrix b e) _ _

theorem mixedRieszMatrixPencil_entry {n : ℕ} (b : Basis (Fin n) ℝ (StrongDual ℝ X))
    (e : Basis (Fin n) ℝ C.ker) (u : StrongDual ℝ X) (i k : Fin n) :
    mixedRieszMatrixPencil j C b e u i k =
      e.repr ((InnerProductSpace.toDual ℝ C.ker).symm (mixedStressPencil j C u (b k))) i := by
  change LinearMap.toMatrix b e _ i k = _
  rw [LinearMap.toMatrix_apply] <;> rfl

theorem mixedRieszMatrixPencil_rank_add_nullity {n : ℕ}
    (b : Basis (Fin n) ℝ (StrongDual ℝ X)) (e : Basis (Fin n) ℝ C.ker) (u : StrongDual ℝ X) :
    (mixedRieszMatrixPencil j C b e u).rank + finrank ℝ (mixedStressPencil j C u).ker =
      finrank ℝ (StrongDual ℝ X) := by
  let B := mixedStressRieszPencil j C u
  change (LinearMap.toMatrix b e B.toLinearMap).rank + _ = _
  rw [Matrix.rank_eq_finrank_range_toLin _ e b,Matrix.toLin_toMatrix,← mixedStressRieszPencil_ker]
  exact B.toLinearMap.finrank_range_add_finrank_ker

/-- The intrinsic left stresses are exactly the orthogonal cokernel used
by the Schur normal. This identifies their original physical evaluations. -/
theorem mem_mixedRiesz_left_iff (u : StrongDual ℝ X) (q : C.ker) :
    q ∈ (mixedStressRieszPencil j C u).rangeᗮ ↔ ∀ b : StrongDual ℝ X, mixedStressPencil j C u b q = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h b
    have hv := h _ ⟨b,rfl⟩
    change inner ℝ ((InnerProductSpace.toDual ℝ C.ker).symm (mixedStressPencil j C u b)) q = 0 at hv
    rwa [InnerProductSpace.toDual_symm_apply] at hv
  · rintro h _ ⟨b,rfl⟩
    change inner ℝ ((InnerProductSpace.toDual ℝ C.ker).symm (mixedStressPencil j C u b)) q = 0
    rw [InnerProductSpace.toDual_symm_apply,h]

theorem mixedStress_right_left_finrank (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X) (u : StrongDual ℝ X) :
    finrank ℝ (mixedStressPencil j C u).ker = finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ := by
  let B := mixedStressRieszPencil j C u
  let d : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  have hd : finrank ℝ (StrongDual ℝ X) = finrank ℝ X := d.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hCnull := C.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hCnull
  rw [LinearMap.range_eq_top.mpr hC,finrank_top] at hCnull
  have hB := B.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ (StrongDual ℝ X) at hB
  have horth := B.range.finrank_add_finrank_orthogonal
  rw [← mixedStressRieszPencil_ker]
  change finrank ℝ B.ker = finrank ℝ B.rangeᗮ
  omega

theorem mixedStress_ker_of_nonzero_scale (u : StrongDual ℝ X) {a : ℝ} (ha : a ≠ 0) :
    (mixedStressPencil j C (a • u)).ker = (mixedStressPencil j C u).ker := by
  rw [← mixedStressRieszPencil_ker,← mixedStressRieszPencil_ker,map_smul]
  ext b
  change a • mixedStressRieszPencil j C u b = 0 ↔ mixedStressRieszPencil j C u b = 0
  simp [ha]

/-- The global P02 obstruction acts on the actual mixed-stress pencil in
the input test subspace. Its witness has unit norm and its true physical
right kernel has dimension at least r. -/
theorem exists_unit_mixedStress_highNode (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X) {r : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ finrank ℝ X) (T : Submodule ℝ (StrongDual ℝ X))
    (hT : pencilTestDim r (finrank ℝ X) + 1 ≤ finrank ℝ T) :
    ∃ u : T, ‖u‖ = 1 ∧ r ≤ finrank ℝ (mixedStressPencil j C (u : StrongDual ℝ X)).ker := by
  let n := finrank ℝ X
  let d : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  have hd : finrank ℝ (StrongDual ℝ X) = n := d.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hCnull := C.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hCnull
  rw [LinearMap.range_eq_top.mpr hC,finrank_top] at hCnull
  have he : finrank ℝ C.ker = n := by dsimp [n]; omega
  let b := finBasisOfFinrankEq ℝ (StrongDual ℝ X) hd
  let e := finBasisOfFinrankEq ℝ C.ker he
  let A := mixedRieszMatrixPencil j C b e
  let restricted : T →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    A.comp (T.subtype : T →ₗ[ℝ] StrongDual ℝ X)
  obtain ⟨v,hv,hdrop⟩ := P02.exists_highCorank_of_parameter_dimension
    (V := ↥T) (c := r) (n := n) hr hrn restricted hT
  have hnull := mixedRieszMatrixPencil_rank_add_nullity j C b e (v : StrongDual ℝ X)
  change (A (v : StrongDual ℝ X)).rank + r ≤ n at hdrop
  change (A (v : StrongDual ℝ X)).rank + _ = _ at hnull
  have high : r ≤ finrank ℝ (mixedStressPencil j C (v : StrongDual ℝ X)).ker := by omega
  let u : T := ‖v‖⁻¹ • v
  have hvnorm : 0 < ‖v‖ := by
    exact (norm_pos_iff (E := ↥T) (a := v)).mpr hv
  have hu : ‖u‖ = 1 := by
    have upper := ContinuousLinearMap.opNorm_smul_le (‖v‖⁻¹ : ℝ) (v : StrongDual ℝ X)
    change ‖u‖ ≤ ‖(‖v‖⁻¹ : ℝ)‖ * ‖v‖ at upper
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvnorm), inv_mul_cancel₀ hvnorm.ne'] at upper
    have lower := ContinuousLinearMap.opNorm_smul_le (‖v‖ : ℝ) (u : StrongDual ℝ X)
    have recover : ‖v‖ • (u : StrongDual ℝ X) = (v : StrongDual ℝ X) := by
      change ‖v‖ • (‖v‖⁻¹ • (v : StrongDual ℝ X)) = _
      rw [smul_smul, mul_inv_cancel₀ hvnorm.ne', one_smul]
    rw [recover, Real.norm_eq_abs, abs_of_pos hvnorm] at lower
    change ‖v‖ ≤ ‖v‖ * ‖u‖ at lower
    refine le_antisymm upper (le_of_not_gt ?_)
    intro bad
    exact (not_lt_of_ge lower) (by simpa only [mul_one] using mul_lt_mul_of_pos_left bad hvnorm)
  refine ⟨u,hu,?_⟩
  change r ≤ finrank ℝ (mixedStressPencil j C (‖v‖⁻¹ • (v : StrongDual ℝ X))).ker
  rw [mixedStress_ker_of_nonzero_scale j C _ (inv_ne_zero hvnorm.ne')]
  exact high

end CoordinatePencil

/-- Strict definiteness on a real material subspace for the nominated
actual stress, with s=1 and s=−1 giving the two requested choices. -/
def StressDefiniteOn (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E) (τ : C.ker)
    (s : ℝ) (D : Submodule ℝ (StrongDual ℝ X)) : Prop :=
  ∀ u ∈ D, u ≠ 0 → 0 < s * mixedStressPencil j C u u τ

theorem exists_signed_highNode_on_testPlane (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X) (τ : C.ker) (s : ℝ)
    (D T : Submodule ℝ (StrongDual ℝ X)) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C τ s D) (hT : pencilTestDim r (finrank ℝ X)+1 ≤ finrank ℝ T) :
    ∃ u : T, ‖u‖ = 1 ∧ (u : StrongDual ℝ X) ≠ 0 ∧ (u : StrongDual ℝ X) ∈ D ∧
      0 < s * mixedStressPencil j C u u τ ∧ r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
      finrank ℝ (mixedStressPencil j C u).ker = finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ := by
  obtain ⟨u,hu,hker⟩ := exists_unit_mixedStress_highNode j C hC hdim hr hrn T hT
  have hne : (u : StrongDual ℝ X) ≠ 0 := by
    intro h
    have h0 : u = 0 := Subtype.ext h
    simp [h0] at hu
  exact ⟨u,hu,hne,hTD u.property,hdef _ (hTD u.property) hne,hker,
    mixedStress_right_left_finrank j C hC hdim _⟩

section AffineSlice

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- The hyperplane of a projective chart in D, expressed in the ambient
space so that the physical continuation APIs can use its actual inclusion. -/
def materialChartTangent (D : Submodule ℝ A) (l : StrongDual ℝ A) : Submodule ℝ A :=
  (l.comp D.subtypeL).ker.map D.subtype

theorem mem_materialChartTangent (D : Submodule ℝ A) (l : StrongDual ℝ A) (p : A) :
    p ∈ materialChartTangent D l ↔ p ∈ D ∧ l p = 0 := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property,hq⟩
  · rintro ⟨hD,h0⟩
    exact ⟨⟨p,hD⟩,h0,rfl⟩

theorem materialChartTangent_finrank (D : Submodule ℝ A) (l : StrongDual ℝ A)
    (u : D) (hu : l u = 1) : finrank ℝ (materialChartTangent D l) + 1 = finrank ℝ D := by
  let f := l.comp D.subtypeL
  have honto : Function.Surjective f := fun t => ⟨t • u,by simp [f,hu]⟩
  have hnull := f.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ f.range + finrank ℝ f.ker = finrank ℝ D at hnull
  rw [LinearMap.range_eq_top.mpr honto,finrank_top,CommSemiring.finrank_self] at hnull
  have he := (Submodule.equivMapOfInjective D.subtype Subtype.val_injective f.ker).finrank_eq
  change finrank ℝ f.ker = finrank ℝ (materialChartTangent D l) at he
  omega

theorem materialChart_add (D : Submodule ℝ A) (l : StrongDual ℝ A) {u : A} (huD : u ∈ D)
    (hu : l u = 1) (p : materialChartTangent D l) :
    u + (p : A) ∈ D ∧ l (u + (p : A)) = 1 ∧ u + (p : A) ≠ 0 := by
  have hp := (mem_materialChartTangent D l p).mp p.property
  have hl : l (u + (p : A)) = 1 := by rw [map_add,hu,hp.2,add_zero]
  refine ⟨D.add_mem huD hp.1,hl,?_⟩
  intro hz
  rw [hz,map_zero] at hl
  exact zero_ne_one hl

/-- Removing the radial coordinate of a genuine pencil does not remove
any Schur normal. A preimage is corrected inside D by subtracting l(v)u. -/
theorem materialChart_normal_surjective
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : A →L[ℝ] (V →L[ℝ] W)) (D T : Submodule ℝ A) (hTD : T ≤ D)
    (u : T) (l : StrongDual ℝ A) (hu : l u = 1)
    (hn : Function.Surjective ((rankQNormalBlock (L u)).comp (L.comp T.subtypeL))) :
    Function.Surjective ((rankQNormalBlock (L u)).comp (L.comp (materialChartTangent D l).subtypeL)) := by
  let B := L (u : A)
  let F := (rankQNormalBlock B).comp L
  have hrad : F (u : A) = 0 := rankQBlockD_self B
  intro y
  obtain ⟨v,hv⟩ := hn y
  let p := (v : A) - (l v) • (u : A)
  have hp : p ∈ materialChartTangent D l := by
    apply (mem_materialChartTangent D l p).mpr
    refine ⟨D.sub_mem (hTD v.property) (D.smul_mem _ (hTD u.property)),?_⟩
    simp [p,hu]
  refine ⟨⟨p,hp⟩,?_⟩
  change F ((v : A) - l v • (u : A)) = y
  have vanish : l v • F (u : A) = 0 :=
    (congrArg (fun t : B.ker →L[ℝ] B.rangeᗮ => l v • t) hrad).trans (by
      ext x
      simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,smul_zero])
  calc
    F ((v : A) - l v • (u : A)) = F (v : A) - l v • F (u : A) := by rw [map_sub,map_smul]
    _ = F (v : A) := (congrArg (fun t : B.ker →L[ℝ] B.rangeᗮ => F (v : A) - t) vanish).trans (sub_zero _)
    _ = y := hv

end AffineSlice

section SignedContinuation

variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ E + finrank ℝ X)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ finrank ℝ X)
    (τ : C.ker) (s : ℝ) (D T : Submodule ℝ (StrongDual ℝ X)) (hTD : T ≤ D)
    (hdef : StressDefiniteOn j C τ s D) (hT : pencilTestDim r (finrank ℝ X)+1 ≤ finrank ℝ T)
    (hgood : ∀ u : T, ‖u‖ = 1 → r ≤ finrank ℝ (mixedStressPencil j C u).ker →
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
        ((mixedStressRieszPencil j C).comp T.subtypeL)))

include hC hdim hr hrn hTD hdef hT hgood

/-- A common high node for the definite plane and its elected test
subspace, with an actual normalized affine coordinate on the radial line. -/
theorem signed_highNode_with_projective_normal :
    ∃ (u : T) (l : StrongDual ℝ (StrongDual ℝ X)), ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧
      (u : StrongDual ℝ X) ∈ D ∧ 0 < s * mixedStressPencil j C u u τ ∧
      r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
      finrank ℝ (mixedStressPencil j C u).ker = finrank ℝ (mixedStressRieszPencil j C u).rangeᗮ ∧
      Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp
        ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL)) := by
  obtain ⟨u,hu,hne,huD,hs,high,hleft⟩ :=
    exists_signed_highNode_on_testPlane j C hC hdim hr hrn τ s D T hTD hdef hT
  obtain ⟨l,hl,hlu⟩ := exists_dual_vector ℝ (u : StrongDual ℝ X) (norm_ne_zero_iff.mpr hne)
  have hlu' : l u = 1 := hlu.trans hu
  exact ⟨u,l,hu,hl,hlu',huD,hs,high,hleft,
    materialChart_normal_surjective (mixedStressRieszPencil j C) D T hTD u l hlu' (hgood u hu high)⟩

/-- The analytic arc opens from the normalized high node. Every indicated
point is a nonzero representative of a line in D with the prescribed sign
and with its own surjective angular normal on the same projective chart. -/
theorem signed_exact_corank_arc_from_definite_plane :
    ∃ (u : T) (l : StrongDual ℝ (StrongDual ℝ X)), ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧
      r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
      0 < s * mixedStressPencil j C u u τ ∧
      ∃ γ : ℝ → materialChartTangent D l, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          let v := (u : StrongDual ℝ X) + (γ t : StrongDual ℝ X)
          v ∈ D ∧ l v = 1 ∧ v ≠ 0 ∧ finrank ℝ (mixedStressPencil j C v).ker = r ∧
            finrank ℝ (mixedStressRieszPencil j C v).rangeᗮ = r ∧ 0 < s * mixedStressPencil j C v v τ ∧
            Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C v)).comp
              ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL)) := by
  obtain ⟨u,l,hu,hl,hlu,huD,hs,high,_,hn⟩ :=
    signed_highNode_with_projective_normal j C hC hdim hr hrn τ s D T hTD hdef hT hgood
  let P := materialChartTangent D l
  obtain ⟨γ,hγ,han,hnear⟩ := physical_signed_transverse_exact_corank_arc high j C hC hdim
    (u : StrongDual ℝ X) P.subtypeL τ s hs rfl hn
  refine ⟨u,l,hu,hl,hlu,high,hs,γ,hγ,han,?_⟩
  filter_upwards [hnear] with t ht
  obtain ⟨hD,hlv,hnz⟩ := materialChart_add D l huD hlu (γ t)
  obtain ⟨hker,hsg,honto⟩ := ht
  exact ⟨hD,hlv,hnz,hker,(mixedStress_right_left_finrank j C hC hdim _).symm.trans hker,hsg,honto⟩

/-- The exact-corank sheet has dimension dim D minus one radial direction
and r² normal equations. The chart covers the entire local exact-r locus,
and its guard preserves the stress sign and a fixed projective section. -/
theorem signed_exact_corank_sheet_from_definite_plane :
    ∃ (u : T) (l : StrongDual ℝ (StrongDual ℝ X)), ‖u‖ = 1 ∧ ‖l‖ = 1 ∧ l u = 1 ∧
      0 < s * mixedStressPencil j C u u τ ∧ r ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
      ∃ γ : ℝ → materialChartTangent D l, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        let ξ := (u : StrongDual ℝ X) + (γ t : StrongDual ℝ X)
        ξ ∈ D ∧ l ξ = 1 ∧ finrank ℝ (mixedStressPencil j C ξ).ker = r ∧
        ∃ d : ℕ, d + r*r + 1 = finrank ℝ D ∧
          ∃ (φ : (Fin d → ℝ) → materialChartTangent D l) (read : materialChartTangent D l →L[ℝ] (Fin d → ℝ))
            (U : Set (Fin d → ℝ)) (O : Set (materialChartTangent D l)),
            IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ 0 ∈ O ∧ φ 0 = 0 ∧ AnalyticOnNhd ℝ φ U ∧
            BijOn φ U (O ∩ {p | finrank ℝ (mixedStressPencil j C (ξ + p)).ker = r}) ∧
            (∀ y ∈ U, read (φ y) = y) ∧
            (∀ p ∈ O, finrank ℝ (mixedStressPencil j C (ξ + p)).ker = r → φ (read p) = p) ∧
            ∀ p ∈ O, let v := ξ + (p : StrongDual ℝ X)
              v ∈ D ∧ l v = 1 ∧ v ≠ 0 ∧ 0 < s * mixedStressPencil j C v v τ ∧
              Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C v)).comp
                ((mixedStressRieszPencil j C).comp (materialChartTangent D l).subtypeL)) := by
  obtain ⟨u,l,hu,hl,hlu,huD,hs,high,_,hn⟩ :=
    signed_highNode_with_projective_normal j C hC hdim hr hrn τ s D T hTD hdef hT hgood
  let P := materialChartTangent D l
  have hdimP := materialChartTangent_finrank D l ⟨u.val,huD⟩ hlu
  obtain ⟨γ,hγ,han,hnear⟩ := physical_signed_exact_corank_sheet_coordinates high j C hC hdim
    (u : StrongDual ℝ X) P τ s hs rfl hn
  refine ⟨u,l,hu,hl,hlu,hs,high,γ,hγ,han,?_⟩
  filter_upwards [hnear] with t ht
  let ξ := (u : StrongDual ℝ X) + (γ t : StrongDual ℝ X)
  obtain ⟨d,hd,φ,read,U,O,hU,hU₀,hO,hO₀,hφ,hφan,hbij,hread,hback,hguard⟩ := ht
  have hbase := hbij.mapsTo hU₀
  have hkernel : finrank ℝ (mixedStressPencil j C ξ).ker = r := by
    have h := hbase.2
    change finrank ℝ (mixedStressPencil j C (ξ + (φ 0 : StrongDual ℝ X))).ker = r at h
    have hz : (φ 0 : StrongDual ℝ X) = 0 :=
      congrArg (fun p : P => (p : StrongDual ℝ X)) hφ
    have base : ξ + (φ 0 : StrongDual ℝ X) = ξ :=
      (congrArg (fun v : StrongDual ℝ X => ξ + v) hz).trans (add_zero ξ)
    exact (congrArg (fun v : StrongDual ℝ X => finrank ℝ (mixedStressPencil j C v).ker) base).symm.trans h
  have hξ := materialChart_add D l huD hlu (γ t)
  have dim : d + r*r + 1 = finrank ℝ D :=
    (congrArg (fun a : ℕ => a + 1) hd).trans hdimP
  refine ⟨hξ.1,hξ.2.1,hkernel,d,dim,φ,read,U,O,hU,hU₀,hO,hO₀,hφ,hφan,hbij,hread,hback,?_⟩
  intro p hp
  obtain ⟨hD,hlv,hnz⟩ := materialChart_add D l hξ.1 hξ.2.1 p
  exact ⟨hD,hlv,hnz,(hguard p hp).1,(hguard p hp).2⟩

end SignedContinuation

/-- At the manuscript value 96, the threshold is independent of the plane,
the nominated stress and the material data. The two signs use the same
pencil and the same stress and are achieved on their specified planes. -/
theorem eventually_both_signed_highNodes :
    ∃ N : ℕ, ∀ (j : S ≃ₗ[ℝ] SymmetricSquare X) (C : S →L[ℝ] E),
      Function.Surjective C → finrank ℝ S = finrank ℝ E + finrank ℝ X → N ≤ finrank ℝ X →
      ∀ (τ : C.ker) (Dpos Dneg : Submodule ℝ (StrongDual ℝ X)),
        finrank ℝ X / 9 ≤ finrank ℝ Dpos → finrank ℝ X / 9 ≤ finrank ℝ Dneg →
        StressDefiniteOn j C τ 1 Dpos → StressDefiniteOn j C τ (-1) Dneg →
        ∃ (u : Dpos) (v : Dneg), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
          0 < mixedStressPencil j C u u τ ∧ mixedStressPencil j C v v τ < 0 ∧
          96 ≤ finrank ℝ (mixedStressPencil j C u).ker ∧
          96 ≤ finrank ℝ (mixedStressPencil j C v).ker ∧
          (u : StrongDual ℝ X) ≠ (v : StrongDual ℝ X) := by
  obtain ⟨N,hN⟩ := P02.absolutePencilDimension96
  refine ⟨N,?_⟩
  intro j C hC hdim hlarge τ Dpos Dneg hpos hneg hspos hsneg
  obtain ⟨hn,hd⟩ := hN _ hlarge
  obtain ⟨u,hu,_,_,hp,hku,_⟩ := exists_signed_highNode_on_testPlane j C hC hdim
    (by norm_num : 1 ≤ 96) hn τ 1 Dpos Dpos le_rfl hspos (hd.trans hpos)
  obtain ⟨v,hv,_,_,hm,hkv,_⟩ := exists_signed_highNode_on_testPlane j C hC hdim
    (by norm_num : 1 ≤ 96) hn τ (-1) Dneg Dneg le_rfl hsneg (hd.trans hneg)
  have hp' : 0 < mixedStressPencil j C u u τ := by simpa only [one_mul] using hp
  have hm' : mixedStressPencil j C v v τ < 0 := by simpa only [neg_one_mul,neg_pos] using hm
  refine ⟨u,v,hu,hv,hp',hm',hku,hkv,?_⟩
  intro he
  rw [he] at hp'
  exact (lt_asymm hp' hm')

#print axioms exists_unit_mixedStress_highNode
#print axioms signed_exact_corank_arc_from_definite_plane
#print axioms signed_exact_corank_sheet_from_definite_plane
#print axioms eventually_both_signed_highNodes

end CriticalEmbedding.SignedPencils.P03
