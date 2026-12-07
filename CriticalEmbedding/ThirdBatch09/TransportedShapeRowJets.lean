import CriticalEmbedding.ThirdBatch09.WeightedPolarResponse
import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.Installation.ShapeResponse
import CriticalEmbedding.NewBatch09.Normal.FrameShapeRows
import NormalPolar.ConstructionCompression

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets Installation.PolarGap

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)

set_option maxHeartbeats 1000000 in
private theorem transportedRow_eqOn_sum
    (μ : ℝ) (hμ : μ ≠ 0) (f u ν : X → Y) (O : Set X) (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) (hu : ContDiffOn ℝ 2 u O)
    (hn : ∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x)) :
    EqOn (NewBatch09.normalizedNormalShapeRow μ (f + μ • u)
      (ShapeResponse.transportedColumn f u μ ν))
      (NewBatch09.normalizedNormalShapeRow μ f ν +
        (fun x => NewBatch09.normalHessianPair (NormalColumns.actualColumnResponse f u μ ν x)
          (ShapeResponse.rawHessian f x)) +
        (fun x => NewBatch09.normalHessianPair (ShapeResponse.transportedColumn f u μ ν x)
          (ShapeResponse.rawHessian u x))) O := by
  let D := NormalColumns.actualColumnResponse f u μ ν
  let N := ShapeResponse.transportedColumn f u μ ν
  have hnNew (x : X) (_hx : x ∈ O) : N x ∈ firstJetNormal (fderiv ℝ (f + μ • u) x) := by
    change GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ (f + μ • u) x)).starProjection
      (firstJetNormal (fderiv ℝ f x)).starProjection (ν x) ∈ _
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have readRow (g c : X → Y) (hc : ∀ x ∈ O, c x ∈ firstJetNormal (fderiv ℝ g x))
      (x : X) (hx : x ∈ O) (v w : X) :
      NewBatch09.normalizedNormalShapeRow μ g c x v w =
        μ⁻¹ * inner ℝ (c x) (ShapeResponse.rawHessian g x v w) := by
    calc
      _ = (μ⁻¹ • NewBatch09.normalHessianPair (c x) (ShapeResponse.rawHessian g x)) v w :=
        congrArg (fun A : X →L[ℝ] X →L[ℝ] ℝ => A v w)
          (NewBatch09.normalizedNormalShapeRow_eqOn_hessian μ g c hc hx)
      _ = _ := by simp only [_root_.smul_apply, smul_eq_mul, NewBatch09.normalHessianPair_apply]
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change NewBatch09.normalizedNormalShapeRow μ (f + μ • u) N x v w =
    NewBatch09.normalizedNormalShapeRow μ f ν x v w +
      NewBatch09.normalHessianPair (D x) (ShapeResponse.rawHessian f x) v w +
      NewBatch09.normalHessianPair (N x) (ShapeResponse.rawHessian u x) v w
  simp only [NewBatch09.normalHessianPair_apply]
  rw [readRow (f + μ • u) N hnNew x hx, readRow f ν hn x hx]
  have h := (ShapeResponse.dividedEntry_eventuallyEq f u hμ ν v w O hO hf hu x hx).eq_of_nhds
  change μ⁻¹ * (inner ℝ (N x) (ShapeResponse.rawHessian (f + μ • u) x v w) -
    inner ℝ (ν x) (ShapeResponse.rawHessian f x v w)) =
    inner ℝ (D x) (ShapeResponse.rawHessian f x v w) +
      inner ℝ (N x) (ShapeResponse.rawHessian u x v w) at h
  rw [mul_sub] at h
  exact (sub_eq_iff_eq_add.mp h).trans ((add_comm _ _).trans (add_assoc _ _ _).symm)

set_option maxHeartbeats 1000000 in
private theorem transportedRow_budget_of_eqOn
    {D V₀ H G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (σ : {r : ℝ // 0 < r}) (O : Set D) (hO : IsOpen O)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (L : V₀ →L[ℝ] H →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (oldCol resp newCol : D → V₀) (Fh Uh : D → H) (oldRow newRow : D → G)
    (V Q Rold Hf Hu : ℝ) (hupdate : newCol = oldCol + μ • resp)
    (heq : EqOn newRow (oldRow + (fun x => L (resp x) (Fh x)) +
      (fun x => L (newCol x) (Uh x))) O)
    (hν : JetBudget J σ O O oldCol V) (hQ : JetBudget J σ O O resp Q)
    (hold : JetBudget J σ O O oldRow Rold)
    (hHf : JetBudget J σ O O Fh Hf) (hHu : JetBudget J σ O O Uh Hu) :
    JetBudget J σ O O newRow (Rold + 2 ^ J * Q * Hf + 2 ^ J * (V + Q) * Hu) := by
  have hN : JetBudget J σ O O newCol (V + Q) := by
    rw [hupdate]
    apply (JetBudget.add hO Subset.rfl hν (JetBudget.const_smul hO Subset.rfl μ hQ)).le
    rw [abs_of_pos hμ]
    exact add_le_add (le_refl V) (mul_le_of_le_one_left hQ.2.1 hμ₁)
  have hS := JetBudget.bilinear (f := resp) (g := Fh) hO Subset.rfl L hL hQ hHf
  have hT := JetBudget.bilinear (f := newCol) (g := Uh) hO Subset.rfl L hL hN hHu
  have bsum := JetBudget.add hO Subset.rfl (JetBudget.add hO Subset.rfl hold hS) hT
  refine ⟨bsum.1.congr heq, bsum.2.1, ?_⟩
  intro j hj x hx
  rw [((heq.eventuallyEq_of_mem (hO.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
  exact bsum.2.2 j hj x hx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem normalizedNormalShapeRow_transport_jetBudget
    (J : ℕ) (σ : {r : ℝ // 0 < r}) (O : Set X) (hO : IsOpen O)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (f u ν : X → Y)
    (hf : ContDiffOn ℝ 2 f O) (hu : ContDiffOn ℝ 2 u O)
    (hn : ∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x))
    (V Q Rold Hf Hu : ℝ)
    (hν : JetBudget J σ O O ν V)
    (hQ : JetBudget J σ O O (NormalColumns.actualColumnResponse f u μ ν) Q)
    (hold : JetBudget J σ O O (NewBatch09.normalizedNormalShapeRow μ f ν) Rold)
    (hHf : JetBudget J σ O O (ShapeResponse.rawHessian f) Hf)
    (hHu : JetBudget J σ O O (ShapeResponse.rawHessian u) Hu) :
    JetBudget J σ O O
      (NewBatch09.normalizedNormalShapeRow μ (f + μ • u) (ShapeResponse.transportedColumn f u μ ν))
      (Rold + 2 ^ J * Q * Hf + 2 ^ J * (V + Q) * Hu) := by
  exact transportedRow_budget_of_eqOn
    (D := X) (V₀ := Y) (H := X →L[ℝ] X →L[ℝ] Y) (G := X →L[ℝ] X →L[ℝ] ℝ)
    J σ O hO μ hμ hμ₁
    (NewBatch09.normalHessianPair («X» := X) (H := Y))
    (by
      unfold NewBatch09.normalHessianPair
      apply (ContinuousLinearMap.norm_precompR_le X _).trans
      exact (ContinuousLinearMap.norm_precompR_le X _).trans (norm_innerSL_le ℝ))
    ν (NormalColumns.actualColumnResponse f u μ ν) (ShapeResponse.transportedColumn f u μ ν)
    (ShapeResponse.rawHessian f) (ShapeResponse.rawHessian u)
    (NewBatch09.normalizedNormalShapeRow μ f ν)
    (NewBatch09.normalizedNormalShapeRow μ (f + μ • u) (ShapeResponse.transportedColumn f u μ ν))
    V Q Rold Hf Hu (ShapeResponse.transportedColumn_eq f u hμ.ne' ν)
    (by
      intro x hx
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      have h := transportedRow_eqOn_sum (n := n) (N := N)
        μ hμ.ne' f u ν O hO hf hu hn hx
      have hvw := congrArg (fun A : X →L[ℝ] X →L[ℝ] ℝ => A v w) h
      simpa only [Pi.add_apply, ContinuousLinearMap.add_apply,
        NewBatch09.normalHessianPair_apply] using hvw) hν hQ hold hHf hHu

open Installation.FirstJetClass

theorem normalizedNormalShapeRow_transport_refined_jetBound (p : ℕ) (hp : 1 ≤ p) (B a Hf Hu : ℝ) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V Rold b μ : ℝ), 0 < b → b ≤ 1 → 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (f u ν : X → Y),
        ContDiffOn ℝ ∞ f O → ContDiffOn ℝ ∞ u O → ContDiffOn ℝ p ν O →
        (∀ x ∈ O, fderiv ℝ f x ∈ firstJets B a) →
        (∀ x ∈ O, ‖fderiv ℝ u x‖ ≤ a / 12) →
        (∀ x ∈ O, ν x ∈ firstJetNormal (fderiv ℝ f x)) →
        (∀ j ≤ p, ∀ x ∈ O,
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian f) x‖ ≤ Hf ∧
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian u) x‖ ≤ Hu ∧
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j ν x‖ ≤ V ∧
          b ^ (j - 1) * ‖iteratedFDeriv ℝ j (NewBatch09.normalizedNormalShapeRow μ f ν) x‖ ≤ Rold) →
        let Q := 2 ^ p * K * V
        ∀ x ∈ O,
          b ^ (p - 1) * ‖iteratedFDeriv ℝ p
            (NewBatch09.normalizedNormalShapeRow μ (f + μ • u)
              (ShapeResponse.transportedColumn f u μ ν)) x‖ ≤
            Rold + 2 ^ p * Q * Hf + 2 ^ p * (V + Q) * Hu
    := by
  let Ejet := max (max B Hf) (max (a / 12) Hu)
  have hB : B ≤ Ejet := (le_max_left _ _).trans (le_max_left ..)
  have hF : Hf ≤ Ejet := (le_max_right _ _).trans (le_max_left ..)
  have haE : a / 12 ≤ Ejet := (le_max_left _ _).trans (le_max_right ..)
  have hU : Hu ≤ Ejet := (le_max_right _ _).trans (le_max_right ..)
  have hE : 0 ≤ Ejet := (show 0 ≤ a / 12 by positivity).trans haE
  obtain ⟨K, hK, hframe⟩ :=
    exists_weighted_frameResponse_jets (n := n) (N := N) p a Ejet ha hE
  refine ⟨K, hK, ?_⟩
  intro V Rold b μ hb hb₁ hμ hμ₁ O hO f u ν hf hu hν hfirst hsmall hn htable Q x hx
  let t : ℝ := b ^ ((p : ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hb _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hb.le hb₁ (inv_nonneg.mpr (Nat.cast_nonneg p))
  have htp : t ^ p = b := Real.rpow_inv_natCast_pow hb.le (by omega : p ≠ 0)
  let η : {r : ℝ // 0 < r} := ⟨t ^ (p - 1), pow_pos ht _⟩
  have hη₁ : (η : ℝ) ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ ht.le ht₁ (p - 1)
  have hweight (j : ℕ) (hj : j ≤ p) : (η : ℝ) ^ j ≤ b ^ (j - 1) := by
    have he : p * (j - 1) ≤ (p - 1) * j := by
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.one_mul]
      omega
    calc
      (η : ℝ) ^ j = t ^ ((p - 1) * j) := (pow_mul t _ _).symm
      _ ≤ t ^ (p * (j - 1)) := pow_le_pow_of_le_one ht.le ht₁ he
      _ = b ^ (j - 1) := by rw [pow_mul, htp]
  have hlast : (η : ℝ) ^ p = b ^ (p - 1) := calc
    (η : ℝ) ^ p = t ^ ((p - 1) * p) := (pow_mul t _ _).symm
    _ = t ^ (p * (p - 1)) := by rw [Nat.mul_comm (p - 1) p]
    _ = b ^ (p - 1) := by rw [pow_mul, htp]
  have weighted {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (g : X → Z) (C : ℝ)
      (hg : ∀ j ≤ p, ∀ y ∈ O, b ^ (j - 1) * ‖iteratedFDeriv ℝ j g y‖ ≤ C) :
      WeightedJetBound p η O g C := by
    have hzero : ‖iteratedFDeriv ℝ 0 g x‖ ≤ C := by
      simpa only [Nat.zero_sub, pow_zero, one_mul] using hg 0 (Nat.zero_le _) x hx
    refine ⟨(norm_nonneg _).trans hzero, ?_⟩
    intro j hj y hy
    exact (mul_le_mul_of_nonneg_right (hweight j hj) (norm_nonneg _)).trans (hg j hj y hy)
  have bf := weighted (ShapeResponse.rawHessian f) Hf
    (fun j hj y hy => (htable j hj y hy).1)
  have bu := weighted (ShapeResponse.rawHessian u) Hu
    (fun j hj y hy => (htable j hj y hy).2.1)
  have bν := weighted ν V (fun j hj y hy => (htable j hj y hy).2.2.1)
  have br := weighted (NewBatch09.normalizedNormalShapeRow μ f ν) Rold
    (fun j hj y hy => (htable j hj y hy).2.2.2)
  have firstTable (g : X → Y) (C : ℝ) (hC : C ≤ Ejet)
      (hlo : ∀ y ∈ O, ‖fderiv ℝ g y‖ ≤ Ejet)
      (bH : WeightedJetBound p η O (ShapeResponse.rawHessian g) C) :
      WeightedJetBound (p+1) η O (fderiv ℝ g) Ejet := by
    refine ⟨hE, ?_⟩
    intro k hk y hy
    cases k with
    | zero => simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hlo y hy
    | succ j =>
      have hw : (η : ℝ) ^ (j+1) ≤ (η : ℝ) ^ j := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg η.property.le _) hη₁
      have hs : ‖iteratedFDeriv ℝ (j+1) (fderiv ℝ g) y‖ =
          ‖iteratedFDeriv ℝ j (ShapeResponse.rawHessian g) y‖ := by
        simp only [ShapeResponse.rawHessian, norm_iteratedFDeriv_fderiv]
      rw [hs]
      exact ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
        (bH.2 j (by omega) y hy)).trans hC
  have bdf := firstTable f Hf hF (fun y hy => (hfirst y hy).1.trans hB) bf
  have bdu := firstTable u Hu hU (fun y hy => (hsmall y hy).trans haE) bu
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
  have hdu : ContDiffOn ℝ ∞ (fderiv ℝ u) O := hu.fderiv_of_isOpen hO (by simp)
  let op := NormalResponse.frameResponse (fderiv ℝ f) (fderiv ℝ u) μ
  have bop : NativeAccelerationJets.JetBudget p η O O op K :=
    hframe η μ hμ hμ₁ O hO (fderiv ℝ f) (fderiv ℝ u) hdf hdu
      (fun y hy => (hfirst y hy).2) hsmall bdf bdu
  have bcol : NativeAccelerationJets.JetBudget p η O O ν V := ⟨hν, bν⟩
  have heval : NativeAccelerationJets.JetBudget p η O O (fun y => op y (ν y)) Q :=
    NativeAccelerationJets.JetBudget.bilinear (f := op) (g := ν) hO Subset.rfl
      (ContinuousLinearMap.id ℝ (Y →L[ℝ] Y)) ContinuousLinearMap.norm_id_le bop bcol
  have heq : EqOn (NormalColumns.actualColumnResponse f u μ ν) (fun y => op y (ν y)) O := by
    intro y hy
    have hc := NormalColumns.actualColumnResponse_eventuallyEq f u ν μ y
      (Filter.mem_of_superset (hO.mem_nhds hy) (fun z hz => hn z hz))
    have ho := NormalResponse.actualNormalResponse_eventuallyEq f u μ O hO y hy
      (hf.of_le (by simp)) (hu.of_le (by simp))
    exact hc.eq_of_nhds.trans (congrArg (fun P : Y →L[ℝ] Y => P (ν y)) ho.eq_of_nhds)
  have bQ : NativeAccelerationJets.JetBudget p η O O
      (NormalColumns.actualColumnResponse f u μ ν) Q := by
    refine ⟨heval.1.congr heq, heval.2.1, ?_⟩
    intro j hj y hy
    rw [((heq.eventuallyEq_of_mem (hO.mem_nhds hy)).iteratedFDeriv ℝ j).eq_of_nhds]
    exact heval.2.2 j hj y hy
  have bold : NativeAccelerationJets.JetBudget p η O O
      (NewBatch09.normalizedNormalShapeRow μ f ν) Rold :=
    ⟨NewBatch09.contDiffOn_normalizedNormalShapeRow μ f ν hO p (hf.of_le (by simp)) hν hn, br⟩
  have bHf : NativeAccelerationJets.JetBudget p η O O (ShapeResponse.rawHessian f) Hf :=
    ⟨(hdf.fderiv_of_isOpen hO (m := ∞) (by simp)).of_le (by simp), bf⟩
  have bHu : NativeAccelerationJets.JetBudget p η O O (ShapeResponse.rawHessian u) Hu :=
    ⟨(hdu.fderiv_of_isOpen hO (m := ∞) (by simp)).of_le (by simp), bu⟩
  have hrow := normalizedNormalShapeRow_transport_jetBudget p η O hO μ hμ hμ₁ f u ν
    (hf.of_le (by simp)) (hu.of_le (by simp)) hn V Q Rold Hf Hu bcol bQ bold bHf bHu
  simpa only [hlast] using hrow.2.2 p le_rfl x hx

end CriticalEmbedding.ThirdBatch09
end
