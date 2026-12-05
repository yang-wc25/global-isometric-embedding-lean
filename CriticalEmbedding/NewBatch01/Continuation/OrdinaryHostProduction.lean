module

public import CriticalEmbedding.NewBatch01.Continuation.SubmersionRankChart
public import CriticalEmbedding.NewBatch01.Continuation.RankStratumChart

/-!
# Producing analytic ordinary hosts in the original coordinates

The same actual Schur submersion supplies its local inverse, the exact-rank
restriction and the pivot charts. No ordinary chart is an input of this result.
-/

@[expose] public noncomputable section

open Set Filter Topology Module CriticalEmbedding.Coefficients.Continuation
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- One neighborhood of the original high node supports genuine analytic
ordinary charts through every ordinary point in it. The chart is chosen before
the nonzero quadratic, and every indicated reading uses that same chart and Q. -/
theorem exists_analytic_ordinary_hosts {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      ∀ (x : E), x ∈ U → (S x).rank = r - 2 →
        ∃ e : OpenPartialHomeomorph
          (RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ))
          {y : E // (S y).rank = r - 2},
          (∃ hx : (S x).rank = r - 2, (⟨x,hx⟩ : {y : E // (S y).rank = r - 2}) ∈ e.target) ∧
          AnalyticOnNhd ℝ (fun z => (e z).val) e.source ∧
          ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 →
            ∀ z ∈ e.source, (e z).val ∈ U →
              ¬ (fun w => Q (1, (e w).val)) =ᶠ[𝓝 z] 0 := by
  let P := RectPivotData (r - 2) 2 2 × (Fin (finrank ℝ T.ker) → ℝ)
  obtain ⟨Uq,hUq,hUq0,hgerm⟩ :=
    exists_ordinary_host_germ_neighborhood_of_analytic_submersion (Z := P) hr S T h0 ha hd ht
  obtain ⟨A,H,_,hH,hH0,_,_,hHan⟩ := exists_analytic_submersion_openChart S T h0 ha hd ht
  let U := H.source ∩ Uq
  refine ⟨U,H.open_source.inter hUq,⟨hH0,hUq0⟩,?_⟩
  intro x hx hxrank
  have hfirst : ∀ y, (H y).1 = S y := fun y => congrArg Prod.fst (hH y)
  let p : Matrix (Fin r) (Fin r) ℝ → Prop := fun Z => Z.rank = r - 2
  let seed : {y : E // (S y).rank = r - 2} := ⟨x,hxrank⟩
  let R := submersionPredicateChart H S hfirst p seed
  have hdim : (r - 2) + 2 = r := Nat.sub_add_cancel (by omega)
  obtain ⟨row,col,hpivot⟩ := exists_ordinaryPivotChart hdim (R seed)
  let G := ordinaryPivotChart row col (Fin (finrank ℝ T.ker) → ℝ)
  let e := G.trans R.symm
  have hxTarget : seed ∈ e.target := by
    change seed ∈ R.source ∩ R ⁻¹' G.target
    exact ⟨hx.1,hpivot⟩
  have hean : AnalyticOnNhd ℝ (fun z => (e z).val) e.source := by
    intro z hz
    have hz' : z ∈ G.source ∧ (G z).val ∈ H.target := hz
    exact analyticAt_submersionPredicate_host H S hfirst p seed G z
      (analyticAt_ordinaryPivotChart row col hz'.1) hz'.2 (hHan _ hz'.2)
  refine ⟨e,⟨hxrank,hxTarget⟩,hean,?_⟩
  intro Q hQ z hz hzu
  exact hgerm e z hz hzu.2 Q hQ

end CriticalEmbedding.NewBatch01
