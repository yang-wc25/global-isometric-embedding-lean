import CriticalEmbedding.SignedPencils.P02.BundleClosedExtension
import CriticalEmbedding.SignedPencils.P02.TensorComplexPair
import Mathlib.Topology.PartitionOfUnity

/-!
# Weighted inverses from two actual closed pieces

On the open neighborhood given by the extension theorem, the two
ambient defects are units. Correcting by the first inverse gives an
exact inverse on the image bundles there. A subordinate partition of
unity and extension from the closed support turn the local inverses
into continuous global operators with complementary scalar weights.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

open Set Function Topology

universe u v

variable {B : Type u} [TopologicalSpace B] [NormalSpace B]

private theorem neighborhood_with_inverse (P Q : FiniteProjectorBundle.{u,v} B) {Y : Set B}
    (hY : IsClosed Y) (e : Iso (P.restrictTo Y) (Q.restrictTo Y)) :
    ∃ (d : SupportedMap P Q) (U : Set B), IsOpen U ∧ Y ⊆ U ∧
      ∃ g : U → Q.space →L[ℂ] P.space, Continuous g ∧
        ∀ x, (g x).comp (d.map x.val) = P.projection x.val ∧
          (d.map x.val).comp (g x) = Q.projection x.val ∧
          (g x).comp (Q.projection x.val) = g x ∧ (P.projection x.val).comp (g x) = g x := by
  obtain ⟨f,k,U,hU,hYU,hf,hk,hfp,hqf,hkq,hpk,_,hu⟩ :=
    Iso.exists_supported_extension_neighborhood P Q hY e
  let d : SupportedMap P Q := ⟨f, hf, hfp, hqf⟩
  let L (x : B) := (k x).comp (f x) + (1 - P.projection x)
  let R (x : B) := (f x).comp (k x) + (1 - Q.projection x)
  let g (x : U) := (Ring.inverse (L x.val)).comp (k x.val)
  have hL : Continuous L := (hk.clm_comp hf).add (continuous_const.sub P.continuous_projection)
  have hi : Continuous (fun x : U => Ring.inverse (L x.val)) := by
    letI := FiniteDimensional.complete ℂ P.space
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨a,ha⟩ := (hu x.val x.property).1
    have h := NormedRing.inverse_continuousAt a
    change (a : P.space →L[ℂ] P.space) = L x.val at ha
    rw [ha] at h
    exact h.comp (f := fun x : U => L x.val) (hL.comp continuous_subtype_val).continuousAt
  refine ⟨d,U,hU,hYU,g,hi.clm_comp (hk.comp continuous_subtype_val),?_⟩
  intro x
  let b := x.val
  have hLi : IsUnit (L b) := (hu _ x.property).1
  have hRi : IsUnit (R b) := (hu _ x.property).2
  have hp (v : P.space) : P.projection b (P.projection b v) = P.projection b v :=
    DFunLike.congr_fun (P.idempotent b) v
  have hq (v : Q.space) : Q.projection b (Q.projection b v) = Q.projection b v :=
    DFunLike.congr_fun (Q.idempotent b) v
  have fp (v : P.space) : f b (P.projection b v) = f b v := DFunLike.congr_fun (hfp b) v
  have qf (v : P.space) : Q.projection b (f b v) = f b v := DFunLike.congr_fun (hqf b) v
  have kq (v : Q.space) : k b (Q.projection b v) = k b v := DFunLike.congr_fun (hkq b) v
  have hLP (v : P.space) : L b (P.projection b v) = k b (f b v) := by
    change k b (f b (P.projection b v)) + (P.projection b v - P.projection b (P.projection b v)) = _
    rw [fp, hp, sub_self, add_zero]
  have hRQ (v : Q.space) : R b (Q.projection b v) = f b (k b v) := by
    change f b (k b (Q.projection b v)) + (Q.projection b v - Q.projection b (Q.projection b v)) = _
    rw [kq, hq, sub_self, add_zero]
  have hcomm (v : P.space) : R b (f b v) = f b (L b v) := by
    change f b (k b (f b v)) + (f b v - Q.projection b (f b v)) =
      f b (k b (f b v) + (v - P.projection b v))
    rw [map_add, map_sub, fp, qf]
  have hgf (v : P.space) : g x (f b v) = P.projection b v := by
    change Ring.inverse (L b) (k b (f b v)) = P.projection b v
    rw [← hLP]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel (L b) hLi) (P.projection b v)
  have hfg (v : Q.space) : f b (g x v) = Q.projection b v := by
    have leftInv (w : Q.space) : Ring.inverse (R b) (R b w)=w :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel (R b) hRi) w
    have hinj : Function.Injective (R b) := by
      intro u v he
      exact (leftInv u).symm.trans
        ((congrArg (fun w : Q.space => Ring.inverse (R b) w) he).trans (leftInv v))
    apply hinj
    rw [hcomm, hRQ]
    exact congrArg (fun w : P.space => f b w) (DFunLike.congr_fun (Ring.mul_inverse_cancel (L b) hLi) (k b v))
  have hgq (v : Q.space) : g x (Q.projection b v) = g x v :=
    congrArg (fun w : P.space => Ring.inverse (L b) w) (kq v)
  refine ⟨ContinuousLinearMap.ext hgf, ContinuousLinearMap.ext hfg,
    ContinuousLinearMap.ext hgq, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change P.projection b (g x v) = g x v
  rw [← hgf, hfg, hgq]

/-- Cut off the inverse on a closed support inside its neighborhood.
Only the extended inverse is multiplied by the scalar. -/
private theorem weightedFromNeighborhood {P Q : FiniteProjectorBundle.{u,v} B}
    (d : SupportedMap P Q) {U : Set B} (g : U → Q.space →L[ℂ] P.space)
    (hg : Continuous g) (hinv : ∀ x, (g x).comp (d.map x.val) = P.projection x.val ∧
      (d.map x.val).comp (g x) = Q.projection x.val ∧
      (g x).comp (Q.projection x.val) = g x ∧ (P.projection x.val).comp (g x) = g x)
    (w : C(B, ℝ)) (hw : tsupport w ⊆ U) :
    Nonempty (WeightedContraction P Q (fun b => (w b : ℂ))) := by
  let K := tsupport w
  let i (x : K) : U := ⟨x.val, hw x.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  obtain ⟨G,hG,hGx⟩ := exists_continuous_finite_complex_extension
    (show IsClosed K from isClosed_closure) (fun x => g (i x)) (hg.comp hi)
  let J (b : B) := (P.projection b).comp ((G b).comp (Q.projection b))
  have hJ : Continuous J := P.continuous_projection.clm_comp (hG.clm_comp Q.continuous_projection)
  have hJq (b : B) : (J b).comp (Q.projection b) = J b := by
    change ((P.projection b).comp ((G b).comp (Q.projection b))).comp (Q.projection b) = _
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      show (Q.projection b).comp (Q.projection b) = _ from Q.idempotent b]
  have hpJ (b : B) : (P.projection b).comp (J b) = J b := by
    change (P.projection b).comp ((P.projection b).comp ((G b).comp (Q.projection b))) = _
    rw [← ContinuousLinearMap.comp_assoc,
      show (P.projection b).comp (P.projection b) = _ from P.idempotent b]
  have hJK (b : B) (hb : b ∈ K) : J b = g ⟨b,hw hb⟩ := by
    have he := hGx ⟨b,hb⟩
    change G b = g ⟨b,hw hb⟩ at he
    change (P.projection b).comp ((G b).comp (Q.projection b)) = _
    rw [he, (hinv ⟨b,hw hb⟩).2.2.1, (hinv ⟨b,hw hb⟩).2.2.2]
  have hz (b : B) (hb : b ∉ K) : w b = 0 := by
    by_contra hn
    exact hb (subset_closure (show b ∈ support w from hn))
  let back : SupportedMap Q P := ⟨J, hJ, hJq, hpJ⟩
  let bwd := back.smul (fun b => (w b : ℂ)) (Complex.continuous_ofReal.comp w.continuous)
  refine ⟨⟨d,bwd,?_,?_⟩⟩
  · intro b
    change ((w b : ℂ) • J b).comp (d.map b) = _
    rw [ContinuousLinearMap.smul_comp]
    by_cases hb : b ∈ K
    · rw [hJK b hb, (hinv ⟨b,hw hb⟩).1]
    · simp [hz b hb]
  · intro b
    change (d.map b).comp ((w b : ℂ) • J b) = _
    rw [ContinuousLinearMap.comp_smul]
    by_cases hb : b ∈ K
    · rw [hJK b hb, (hinv ⟨b,hw hb⟩).2.1]
    · simp [hz b hb]

/-- The two closed pieces supply global contractions with scalar weights
summing to one. Empty pieces are permitted. -/
theorem exists_weightedContractions_of_closed_cover (P Q R S : FiniteProjectorBundle.{u,v} B)
    (Y Z : Set B) (hY : IsClosed Y) (hZ : IsClosed Z) (hcover : Y ∪ Z = univ)
    (e : Iso (P.restrictTo Y) (Q.restrictTo Y)) (f : Iso (R.restrictTo Z) (S.restrictTo Z)) :
    ∃ φ ψ : B → ℂ, (∀ b, φ b + ψ b = 1) ∧
      Nonempty (WeightedContraction P Q φ) ∧ Nonempty (WeightedContraction R S ψ) := by
  classical
  obtain ⟨d,U,hU,hYU,g,hg,hinv⟩ := neighborhood_with_inverse P Q hY e
  obtain ⟨d',V,hV,hZV,g',hg',hinv'⟩ := neighborhood_with_inverse R S hZ f
  let cover : Fin 2 → Set B := ![U,V]
  have hopen : ∀ i, IsOpen (cover i) := by
    intro i
    fin_cases i <;> assumption
  have hall : univ ⊆ ⋃ i, cover i := by
    intro b _
    have h : b ∈ Y ∪ Z := hcover.symm ▸ mem_univ b
    rcases h with hy | hz
    · exact mem_iUnion.mpr ⟨0, hYU hy⟩
    · exact mem_iUnion.mpr ⟨1, hZV hz⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    isClosed_univ cover hopen (locallyFinite_of_finite _) hall
  refine ⟨fun b => (ρ 0 b : ℂ), fun b => (ρ 1 b : ℂ), ?_,
    weightedFromNeighborhood d g hg hinv (ρ 0) (hρ 0),
    weightedFromNeighborhood d' g' hg' hinv' (ρ 1) (hρ 1)⟩
  intro b
  have h : (ρ 0 b : ℝ) + ρ 1 b = 1 := by
    simpa only [finsum_eq_sum_of_fintype, Fin.sum_univ_two] using ρ.sum_eq_one (mem_univ b)
  change ((ρ 0 b : ℝ) : ℂ)+((ρ 1 b : ℝ) : ℂ)=1
  rw [← Complex.ofReal_add,h,Complex.ofReal_one]

#print axioms exists_weightedContractions_of_closed_cover

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
