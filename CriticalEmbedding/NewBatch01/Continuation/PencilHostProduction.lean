import CriticalEmbedding.NewBatch01.Continuation.PencilSchurBlock
import CriticalEmbedding.NewBatch01.Continuation.OrdinaryHostProduction
import CriticalEmbedding.NewBatch01.Continuation.OrdinaryHostDimension
import CriticalEmbedding.NewBatch01.Continuation.LocalPredicateChart
import CriticalEmbedding.NewBatch01.Continuation.CompactHostJetGuard

/-!
# Actual ordinary hosts of the same square operator pencil

The coordinate Schur rank and the original operator's kernel dimension are
identified only on the genuine invertible-pivot neighborhood. The produced
host has the original corank-two subtype as its target.
-/

noncomputable section

open Module GlobalEmbedding.Upgrade Set Filter Topology
open CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {V W X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- On the true pivot neighborhood, the original operator has kernel dimension
two exactly when its coordinate Schur block has rank r-2. -/
theorem original_corank_two_iff_schur_rank {r : ℕ} (hr : 2 ≤ r)
    (B C : V →L[ℝ] W) (b : Basis (Fin r) ℝ B.ker) (c : Basis (Fin r) ℝ B.rangeᗮ)
    (hA : (rankQBlockA B C).IsInvertible) :
    finrank ℝ C.ker = 2 ↔
      (schurOperatorCoordinates B b c (rankQSchur B C)).rank = r - 2 := by
  have hB := B.toLinearMap.finrank_range_add_finrank_ker
  have hC := C.toLinearMap.finrank_range_add_finrank_ker
  have hb : finrank ℝ B.ker = r := by simpa using Module.finrank_eq_card_basis b
  have hsplit := actual_pencil_rank_eq_add_schur_matrix_rank B C b c hA
  omega

/-- The actual square pencil produces charts of its own corank-two locus.
Their analytic ambient readings detect every original nonzero quadratic germ;
the model's dimension is also derived from the same onto normal differential. -/
theorem exists_square_pencil_ordinary_hosts {r : ℕ} (hr : 4 ≤ r)
    (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hcorank : finrank ℝ B.ker = r)
    (D : X →L[ℝ] (V →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 4 = finrank ℝ X ∧
      (0 : X) ∈ closure {y : X | finrank ℝ (B + D y).ker = 2} ∧
      ∀ (x : X), x ∈ U → finrank ℝ (B + D x).ker = 2 →
        ∃ (e : OpenPartialHomeomorph
            (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
            {y : X // finrank ℝ (B + D y).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ)),
          z ∈ e.source ∧ (e z).val = x ∧
          AnalyticOnNhd ℝ (fun w => (e w).val) e.source ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × X)), Q ≠ 0 →
            ∀ w ∈ e.source, (e w).val ∈ U →
              ¬ (fun t => Q (1, (e t).val)) =ᶠ[𝓝 w] 0 := by
  have hnull := B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hc : finrank ℝ B.rangeᗮ = r := by omega
  let b := finBasisOfFinrankEq ℝ B.ker hcorank
  let c := finBasisOfFinrankEq ℝ B.rangeᗮ hc
  let A := schurOperatorCoordinates B b c
  let K := fun x : X => A (rankQSchur B (B + D x))
  let T := A.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)
  obtain ⟨h0,ha,hd⟩ := actual_pencil_schur_data B b c D
  have ht : Function.Surjective T := A.surjective.comp hD
  obtain ⟨U₀,hU₀,hU₀0,hhosts⟩ := exists_analytic_ordinary_hosts hr K T h0 ha hd ht
  let O := {x : X | (rankQBlockA B (B + D x)).IsInvertible}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff B).continuous.comp (continuous_const.add D.continuous))
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have hO0 : (0 : X) ∈ O := by simpa [O] using hi
  let p : X → Prop := fun x => (K x).rank = r - 2
  let q : X → Prop := fun x => finrank ℝ (B + D x).ker = 2
  have hiff (x : X) (hx : x ∈ O) : p x ↔ q x :=
    (original_corank_two_iff_schur_rank (by omega) B (B + D x) b c hx).symm
  have hacc : (0 : X) ∈ closure {x : X | q x} := by
    have hKacc := zero_mem_closure_ordinary_of_analytic_submersion K T h0 ha hd ht
    apply mem_closure_iff.mpr
    intro V hV hV0
    obtain ⟨x,hx,hkx⟩ := mem_closure_iff.mp hKacc (V ∩ O) (hV.inter hO) ⟨hV0,hO0⟩
    exact ⟨x,hx.1,(hiff x hx.2).mp hkx⟩
  refine ⟨finrank ℝ T.ker,U₀ ∩ O,hU₀.inter hO,⟨hU₀0,hO0⟩,
    ordinary_host_dimension_add_four (by omega) T ht,hacc,?_⟩
  intro x hx hxq
  have hxp : p x := (hiff x hx.2).mpr hxq
  obtain ⟨G,⟨hpx,hxt⟩,hGan,hGgerm⟩ := hhosts x hx.1 hxp
  let a : Subtype p := ⟨x,hpx⟩
  let R := localPredicateChart p q O hO hiff x hx.2 hxp
  let e := G.trans R
  let z := G.symm a
  have hzG : z ∈ G.source := G.map_target hxt
  have hGz : G z = a := G.right_inv hxt
  have hz : z ∈ e.source := by
    refine ⟨hzG,?_⟩
    change (G z).val ∈ O
    rw [hGz]
    exact hx.2
  have hval (w) (hw : w ∈ e.source) : (e w).val = (G w).val :=
    localPredicateChart_apply_val p q O hO hiff x hx.2 hxp (G w) hw.2
  have heq (w) (hw : w ∈ e.source) :
      (fun t => (e t).val) =ᶠ[𝓝 w] fun t => (G t).val :=
    localPredicateChart_comp_val_eventuallyEq p q O hO hiff x hx.2 hxp G
      (G.continuousAt hw.1) hw.2
  have hez : (e z).val = x := (hval z hz).trans (congrArg Subtype.val hGz)
  refine ⟨e,z,hz,hez,fun w hw => (hGan w hw.1).congr (heq w hw).symm,?_⟩
  intro Q hQ w hw hwu hzero
  have hGU : (G w).val ∈ U₀ := by
    rw [← hval w hw]
    exact hwu.1
  apply hGgerm Q hQ w hw.1 hGU
  have hQeq : (fun t => Q (1, (G t).val)) =ᶠ[𝓝 w] fun t => Q (1, (e t).val) :=
    (heq w hw).mono fun t ht' => congrArg (fun v => Q (1,v)) ht'.symm
  exact hQeq.trans hzero

/-- The same actual ordinary operator host has a positive compact coordinate
guard and one finite jet floor for all normalized original quadratics. -/
theorem exists_square_pencil_host_jet_floor {r : ℕ} (hr : 4 ≤ r)
    (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hcorank : finrank ℝ B.ker = r)
    (D : X →L[ℝ] (V →L[ℝ] W)) (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 4 = finrank ℝ X ∧
      (0 : X) ∈ closure {y : X | finrank ℝ (B + D y).ker = 2} ∧
      ∀ (x : X), x ∈ U → finrank ℝ (B + D x).ker = 2 →
        ∃ (e : OpenPartialHomeomorph
            (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
            {y : X // finrank ℝ (B + D y).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ e.source ∧ (e z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ e.source ∧
          (∀ y ∈ Metric.closedBall z δ, (e y).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun y => (e y).val) e.source ∧ 0 < c ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × X)), homogeneousCoefficientNorm Q = 1 →
            ∀ y ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun w => Q (1, (e w).val)) y (fun _ => j.2)| := by
  obtain ⟨d,U,hU,hU0,hdim,hacc,hhosts⟩ :=
    exists_square_pencil_ordinary_hosts hr B hsquare hcorank D hD
  refine ⟨d,U,hU,hU0,hdim,hacc,?_⟩
  intro x hx hxk
  obtain ⟨e,z,hz,hez,hean,hgerm⟩ := hhosts x hx hxk
  have hzu : (e z).val ∈ U := by rw [hez]; exact hx
  obtain ⟨δ,s,N,c,hδ,hK,hsource,hguard,hc,hfloor⟩ :=
    exists_compact_affine_host_jet_guard e U hU z hz hzu hean hgerm
  exact ⟨e,z,δ,s,N,c,hδ,hz,hez,hK,hsource,hguard,hean,hc,hfloor⟩

end CriticalEmbedding.NewBatch01
