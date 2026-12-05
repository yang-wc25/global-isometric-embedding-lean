module

public import CriticalEmbedding.NewBatch01.SubmersiveOrdinary

/-!
# Ordinary points and quadratic germs in physical chart coordinates

The ordinary stratum accumulates at the actual high node of the analytic Schur
submersion. In a chart of that stratum, an identically zero germ would give a
relatively open zero patch for the same quadratic on the original covectors.
-/

public noncomputable section

open Set Filter Topology Module
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact ordinary points occur arbitrarily close to the original high node.
The Euclidean parameter space may have no free coordinates. -/
theorem zero_mem_closure_ordinary_of_analytic_submersion {r : ℕ}
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    (0 : E) ∈ closure {x : E | (S x).rank = r - 2} := by
  obtain ⟨A,φ,ε,hε,_,hφ0,_,hφan,hR,_⟩ := exists_analytic_submersion_chart S T h0 ha hd ht
  let d := finrank ℝ T.ker
  apply mem_closure_iff.mpr
  intro O hO hx
  let B := Metric.ball (0 : SchurPoint r d) ε
  let P := B ∩ interior (φ ⁻¹' O)
  have hb : (0 : SchurPoint r d) ∈ B := Metric.mem_ball_self hε
  have hp : (0 : SchurPoint r d) ∈ P := by
    refine ⟨hb,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (hφan 0 hb).continuousAt (hO.mem_nhds (hφ0.symm ▸ hx))
  have hc := schurCone_mem_closure_ordinary (Metric.isOpen_ball.inter isOpen_interior) hp
    (zero_mem_schurCone r d)
  obtain ⟨z,hz,hr⟩ := (Set.nonempty_of_mem hc).of_closure
  refine ⟨φ z,interior_subset (s := φ ⁻¹' O) hz.2,?_⟩
  have hback := congrArg Prod.fst (hR z hz.1)
  change S (φ z) = z.1 at hback
  change (S (φ z)).rank = r - 2
  rwa [hback]

variable {Z : Type*} [TopologicalSpace Z]

omit [FiniteDimensional ℝ E] in
/-- If every ambient open set detects the fixed quadratic whenever it meets the
ordinary stratum in `U`, its reading cannot have a zero germ in a genuine chart
of this same stratum. -/
theorem ordinary_host_germ_of_open_patch_detection {r : ℕ}
    (S : E → Matrix (Fin r) (Fin r) ℝ) (U : Set E)
    (Q : QuadraticForm ℝ (ℝ × E))
    (hdetect : ∀ O : Set E, IsOpen O → (∃ x ∈ O ∩ U, (S x).rank = r - 2) →
      ∃ x ∈ O ∩ U, (S x).rank = r - 2 ∧ Q (1,x) ≠ 0)
    (e : OpenPartialHomeomorph Z {x : E // (S x).rank = r - 2})
    (y : Z) (hy : y ∈ e.source) (hU : (e y : E) ∈ U) :
    ¬ (fun z => Q (1, (e z : E))) =ᶠ[𝓝 y] 0 := by
  intro hzero
  have he : {a : {x : E // (S x).rank = r - 2} | Q (1,(a : E)) = 0} ∈ 𝓝 (e y) := by
    rw [← e.map_nhds_eq hy]
    exact hzero
  obtain ⟨W,hW,hopen,hyW⟩ := mem_nhds_iff.mp he
  obtain ⟨O,hO,heq⟩ := isOpen_induced_iff.mp hopen
  have hyO : (e y : E) ∈ O := by
    change e y ∈ Subtype.val ⁻¹' O
    rwa [heq]
  obtain ⟨x,hx,hr,hq⟩ := hdetect O hO ⟨e y,⟨hyO,hU⟩,(e y).property⟩
  have hxW : (⟨x,hr⟩ : {x : E // (S x).rank = r - 2}) ∈ W := by
    rw [← heq]
    exact hx.1
  exact hq (hW hxW)

/-- Choose one original-coordinate neighborhood before the ordinary chart, its
point, and the nonzero ambient quadratic. Every resulting chart reading is
nonzero as a germ at that point. -/
theorem exists_ordinary_host_germ_neighborhood_of_analytic_submersion {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      ∀ (e : OpenPartialHomeomorph Z {x : E // (S x).rank = r - 2})
        (y : Z), y ∈ e.source → (e y : E) ∈ U →
        ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 → ¬ (fun z => Q (1, (e z : E))) =ᶠ[𝓝 y] 0 := by
  obtain ⟨U,ho,hU,h⟩ := exists_ordinary_test_neighborhood_of_analytic_submersion hr S T h0 ha hd ht
  refine ⟨U,ho,hU,?_⟩
  intro e y hy hUy Q hQ
  exact ordinary_host_germ_of_open_patch_detection S U Q (fun O hO hn => h O hO hn Q hQ)
    e y hy hUy

end CriticalEmbedding.NewBatch01
