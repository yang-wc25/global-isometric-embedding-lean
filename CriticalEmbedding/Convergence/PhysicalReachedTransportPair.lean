import CriticalEmbedding.Convergence.PhysicalReachedHermitePair

/-! Restore the same two solved rows with explicit Cartesian source orders. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter MeasureTheory Module LineDeriv MvPolynomial
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Matrix ComplexConjugate ComplexOrder Classical BigOperators ContDiff Topology InnerProductSpace NNReal ENNReal LineDeriv
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 4096
variable {n : ℕ}
local notation "Model" => CriticalEmbedding.E n


private theorem restored_real_complex_rectangle
    (s : Finset (ℕ × ℕ)) (f : SchwartzMap Model ℂ) :
    (s.sup (schwartzSeminormFamily ℝ Model ℂ)) f = (s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
  rfl

theorem registered_transport_pair (R : ℝ) (one : 1 ≤ R) :
    ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ (U : Matrix (Fin n) (Fin 2) ℂ), (twoColumnGram U).PosDef →
      ∀ (ε : ℝ), 0<ε → spectralMinus (gramCross U) (gramDet U)<0 →
      (∀ a b : ℕ, |spectralMinus (gramCross U) (gramDet U)| * ε/((a:ℝ)+1)^2 ≤
         |((a:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
          ((b:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)|) →
      ∀ (realH : Model →L[ℝ] Model →L[ℝ] ℝ) (e : Model ≃L[ℝ] Model),
        ‖((2:ℝ),(0:StrongDual ℝ Model),realH,(0:Model))‖ ≤ R →
        ‖e.toContinuousLinearMap‖ ≤ R → ‖e.symm.toContinuousLinearMap‖ ≤ R →
        let tr := physicalSchwartzTransport 2 0 realH e (0:Model)
        let inv := physicalSchwartzUntransport 2 0 realH e (0:Model)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ X Y : SchwartzMap Model ℂ,
          (∀ i, physicalSchwartzRow 2 (U.col i) false X - physicalSchwartzRow 2 (U.col i) true Y =
            inv (g i)) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l (tr X) + SchwartzMap.seminorm ℂ k l (tr Y) ≤
            C k l * ordinaryDoubleLoss U ε *
              ∑ i : Fin 2, ((restoredSlot n k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  choose cf hf forward using (fun k l ↦ registered_transport (X:=Model) R one k l)
  choose cb hb backward using (fun k l ↦ registered_untransport (X:=Model) R one k l)
  obtain ⟨cp,hp,pairSolve⟩ := registered_pair_rectangle (n:=n)
  let s₁ := fun k l ↦ (Finset.Iic (l+k,l)).biUnion fun i ↦ pairedSlot n i.1 i.2
  let s₂ := restoredSlot n
  let c₁ := fun (k l : ℕ) ↦ 2*∑ i ∈ Finset.Iic (l+k,l), cp i.1 i.2
  have h₁ (k l : ℕ) : 0 ≤ c₁ k l := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ hp _ _)
  choose c₂ h₂ restore using (fun k l ↦ registered_collect_rectangle (n:=n)
    (fun a b ↦ Finset.Iic (b+a,b)) cb hb (s₁ k l))
  refine ⟨fun k l ↦ cf k l*c₁ k l*c₂ k l,fun k l ↦
    mul_nonneg (mul_nonneg (hf k l) (h₁ k l)) (h₂ k l),?_⟩
  intro U gram ε hε negative separated realH e parameters fwd bwd tr inv g
  let gap := 2*(|spectralMinus (gramCross U) (gramDet U)| * ε)
  obtain ⟨X,Y,eqn,cost⟩ := pairSolve 2 (by norm_num) U gram ε hε negative separated (fun i ↦ inv (g i))
  refine ⟨X,Y,eqn,?_⟩
  · intro k l
    let fee := (1+ordinaryPrimitiveGramPrice 2 U)*(1+registeredPhysicalRowPrice 2 U)^2*(1+gap⁻¹)
    have gg : 0 ≤ gap⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hε.le))
    have gp : 0 ≤ ordinaryPrimitiveGramPrice 2 U := by dsimp only [ordinaryPrimitiveGramPrice]; positivity
    have hr : 0 ≤ registeredPhysicalRowPrice 2 U := by dsimp only [registeredPhysicalRowPrice]; positivity
    have nf : 0 ≤ fee := by dsimp only [fee]; positivity
    let sr := Finset.Iic (l+k,l)
    have fCost (f : SchwartzMap Model ℂ) : SchwartzMap.seminorm ℂ k l (tr f) ≤ cf k l*(sr.sup p) f := by
      have h := forward k l 2 0 realH e 0 parameters fwd bwd f
      rw [restored_real_complex_rectangle] at h
      exact h
    have iCost (i : Fin 2) : ((s₁ k l).sup p) (inv (g i)) ≤ c₂ k l*((s₂ k l).sup p) (g i) := by
      have h := restore k l (inv (g i)) (g i) 1 (by norm_num) (fun a b ↦ by
        have o := backward a b 2 0 realH e parameters fwd bwd (g i)
        rw [restored_real_complex_rectangle] at o
        simp only [mul_one]
        exact o)
      simp only [mul_one] at h
      exact h
    have mid : (sr.sup p) X + (sr.sup p) Y ≤
        c₁ k l * fee * ∑ i : Fin 2, ((s₁ k l).sup p) (inv (g i)) :=
      registered_signed_schwartz_cap sr (pairedSlot n) cp hp (fun i ↦ inv (g i)) X Y nf le_rfl
        (fun a b ↦ by simpa only [fee,mul_assoc] using cost a b)
    change _ ≤ (cf k l * c₁ k l * c₂ k l) * fee * ∑ i : Fin 2, ((s₂ k l).sup p) (g i)
    apply (add_le_add (fCost X) (fCost Y)).trans
    rw [←mul_add]
    apply (mul_le_mul_of_nonneg_left mid (hf k l)).trans
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2) _ ↦ iCost i)
    rw [← Finset.mul_sum] at h
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (mul_nonneg (h₁ k l) nf)) (hf k l)).trans_eq
    ring

#print axioms registered_transport_pair
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
