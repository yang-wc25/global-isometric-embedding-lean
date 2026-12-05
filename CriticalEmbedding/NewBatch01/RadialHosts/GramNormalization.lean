import CriticalEmbedding.NewBatch01.HostRefinements.MixedStressSublevel
import CriticalEmbedding.NewBatch07.Sublevel.PositiveMultiplierSublevel

/-!
# The original mixed-stress readings on a positive Gram unit shell
-/

noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set Filter MeasureTheory Measure
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped Topology

namespace CriticalEmbedding.NewBatch01

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ P] in
private theorem projective_gram_pos (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef) (p : P) :
    0 < G (e (1, p)) := by
  apply hG
  intro h
  have hz : (1, p) = (0 : ℝ × P) := e.injective (h.trans e.map_zero.symm)
  exact one_ne_zero (congrArg Prod.fst hz)

omit [FiniteDimensional ℝ V] in
private theorem gram_unit_eval (G Q : QuadraticForm ℝ (StrongDual ℝ V))
    (ξ : StrongDual ℝ V) (hξ : 0 < G ξ) :
    Q ((Real.sqrt (G ξ))⁻¹ • ξ) = (G ξ)⁻¹ * Q ξ := by
  rw [Q.map_smul, smul_eq_mul, ← mul_inv_rev, Real.mul_self_sqrt hξ.le]

omit [FiniteDimensional ℝ P] in
/-- Unit normalization in the specified positive definite Gram form preserves the
kernel of the original pencil and rescales every original quadratic explicitly. -/
theorem mixedStress_gram_unit_readings
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef) (p : P) :
    let ξ := e (1, p)
    let v := (Real.sqrt (G ξ))⁻¹ • ξ
    0 < G ξ ∧ G v = 1 ∧ (mixedStressPencil j C v).ker = (mixedStressPencil j C ξ).ker ∧
      ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q v = (G ξ)⁻¹ * Q ξ := by
  let ξ := e (1,p)
  have hξ : 0 < G ξ := projective_gram_pos e G hG p
  let a := (Real.sqrt (G ξ))⁻¹
  have ha : a ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hξ)).ne'
  refine ⟨hξ, (gram_unit_eval G G ξ hξ).trans (inv_mul_cancel₀ hξ.ne'), ?_,
    fun Q => gram_unit_eval G Q ξ hξ⟩
  change ((mixedStressAngularPencil j C) (a • ξ)).ker = ((mixedStressAngularPencil j C) ξ).ker
  rw [map_smul]
  ext b
  change a • (mixedStressAngularPencil j C ξ b) = 0 ↔ mixedStressAngularPencil j C ξ b = 0
  exact smul_eq_zero_iff_right ha

/-- Transfer a uniform bound to the Gram unit shell on the original guard
and measure, retaining the supplied real exponent and displaying the new constants. -/
theorem mixedStress_gram_sublevel_on_guard
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : Measure Z) {K : Set Z} (hK : IsCompact K) (h : Z → P) (hh : ContinuousOn h K)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    {C ε β : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hbound : ∀ (Q : QuadraticForm ℝ (StrongDual ℝ V)), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
      ∀ t : ℝ, 0 < t → t < ε →
        μ {w ∈ K | |Q (e (1,h w))| ≤ t} ≤ ENNReal.ofReal (C * t ^ β)) :
    let ξ := fun w => e (1,h w)
    ∃ m : ℝ, 0 < m ∧ (∀ w ∈ K, m ≤ (G (ξ w))⁻¹) ∧
      0 < C * m ^ (-β) ∧ 0 < m * ε ∧
      ∀ (Q : QuadraticForm ℝ (StrongDual ℝ V)), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
        ∀ t : ℝ, 0 < t → t < m * ε →
          μ {w ∈ K | |Q ((Real.sqrt (G (ξ w)))⁻¹ • ξ w)| ≤ t} ≤
            ENNReal.ofReal ((C * m ^ (-β)) * t ^ β) := by
  let ξ (w : Z) := e (1,h w)
  have hpos (w : Z) : 0 < G (ξ w) := projective_gram_pos e G hG (h w)
  have hξ : ContinuousOn ξ K :=
    e.continuous.comp_continuousOn (continuousOn_const.prodMk hh)
  have hg : Continuous (fun x => G x) :=
    continuous_iff_continuousAt.mpr fun x => (analyticAt_quadratic_of_finiteDimensional G x).continuousAt
  have hρ : ContinuousOn (fun w => (G (ξ w))⁻¹) K :=
    (hg.comp_continuousOn hξ).inv₀ fun w _ => (hpos w).ne'
  let n := finrank ℝ (ℝ × P)
  let χ := homogeneousCoordinateEquiv P
  let L := e.symm.trans χ
  let coeff (Q : QuadraticForm ℝ (StrongDual ℝ V)) := Q.comp L.symm.toLinearMap
  let f (b : ((Fin n × Fin n) → ℝ) →L[ℝ] ℝ) (w : Z) :=
    b (fun ij => L (ξ w) ij.1 * L (ξ w) ij.2)
  have hval (Q : QuadraticForm ℝ (StrongDual ℝ V)) (w : Z) :
      f (quadraticCoefficientFunctional (coeff Q)) w = Q (ξ w) := by
    change quadraticCoefficientFunctional (coeff Q) (fun ij => L (ξ w) ij.1 * L (ξ w) ij.2) = _
    rw [quadraticCoefficientFunctional_apply_outer]
    exact congrArg Q (L.symm_apply_apply (ξ w))
  have hnorm (Q : QuadraticForm ℝ (StrongDual ℝ V)) :
      ‖quadraticCoefficientFunctional (coeff Q)‖ = homogeneousCoefficientNorm (Q.comp e.toLinearMap) := rfl
  have hmem (Q : QuadraticForm ℝ (StrongDual ℝ V)) (hu : homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1) :
      quadraticCoefficientFunctional (coeff Q) ∈ quadraticCoefficientSphere n :=
    ⟨by simpa using (hnorm Q).trans hu, ⟨coeff Q, rfl⟩⟩
  obtain ⟨m,hm,hfloor,hC',hε',hscale⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.positive_multiplier_sublevel_bound μ
      (quadraticCoefficientSphere n) K (isCompact_quadraticCoefficientSphere n) hK
      (fun z => (G (ξ z.2))⁻¹)
      (hρ.comp continuous_snd.continuousOn (fun _ hz => hz.2))
      (fun z _ => inv_pos.mpr (hpos z.2)) f hC hε (β := β) (by
        rintro b ⟨hb, q, rfl⟩ t ht htε
        let Q := q.comp L.toLinearMap
        have hq : coeff Q = q := by
          ext u
          exact congrArg q (L.apply_symm_apply u)
        have hQ : homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 := by
          rw [← hnorm, hq]
          change ‖quadraticCoefficientLinearMap n q‖ = 1
          simpa using hb
        have hread (w : Z) : f (quadraticCoefficientLinearMap n q) w = Q (ξ w) := by
          change f (quadraticCoefficientFunctional q) w = _
          simpa only [hq] using hval Q w
        simpa only [hread] using hbound Q hQ t ht htε)
  let g := G.comp e.toLinearMap
  have hg0 : g ≠ 0 := by
    intro he
    exact (projective_gram_pos e G hG 0).ne' (congrArg (fun B : QuadraticForm ℝ (ℝ × P) => B (1,0)) he)
  have hgn : homogeneousCoefficientNorm g ≠ 0 := fun he =>
    hg0 ((homogeneousCoefficientNorm_eq_zero_iff g).mp he)
  let a := (homogeneousCoefficientNorm g)⁻¹
  have ha : 0 < a := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hgn.symm)
  have htest : homogeneousCoefficientNorm ((a • G).comp e.toLinearMap) = 1 := by
    change homogeneousCoefficientNorm (a • g) = 1
    rw [homogeneousCoefficientNorm_smul, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ hgn]
  refine ⟨m,hm,fun w hw => hfloor (_,w) ⟨hmem _ htest, hw⟩,hC',hε',?_⟩
  intro Q hu t ht htε
  have hread (w : Z) : (G (ξ w))⁻¹ * f (quadraticCoefficientFunctional (coeff Q)) w =
      Q ((Real.sqrt (G (ξ w)))⁻¹ • ξ w) := by
    rw [hval]
    exact (gram_unit_eval G Q (ξ w) (hpos w)).symm
  simpa only [hread] using hscale _ (hmem Q hu) t ht htε

/-- The actual raw and Gram-unit readings use one mixed-stress chart, one closed ball,
and the same Haar measure and power exponent. The directional menu detects the raw readings. -/
theorem exists_physical_mixed_stress_gram_unit_host {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ V ∧
      (0 : P) ∈ closure {p : P | finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (e (1,x))).ker = 2 →
        ∃ (H : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : P // finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2})
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          AnalyticOnNhd ℝ (fun w => (H w).val) H.source ∧ 0 < c ∧
          (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)|) ∧

          (∀ w ∈ Metric.closedBall z δ,
            let ξ := e (1,(H w).val)
            let v := (Real.sqrt (G ξ))⁻¹ • ξ
            0 < G ξ ∧ G v = 1 ∧ (mixedStressPencil j C v).ker = (mixedStressPencil j C ξ).ker ∧
              ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q v = (G ξ)⁻¹ * Q ξ) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
              (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (e (1,(H w).val))| ≤ t} ≤
                    ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹))) ∧
              let ξ := fun w => e (1,(H w).val)
              let β := ((A : ℝ)⁻¹)
              ∃ m : ℝ, 0 < m ∧ (∀ w ∈ Metric.closedBall z δ, m ≤ (G (ξ w))⁻¹) ∧
                0 < C₀ * m ^ (-β) ∧ 0 < m * ε ∧
                ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                  ∀ t : ℝ, 0 < t → t < m * ε →
                    μ {w ∈ Metric.closedBall z δ | |Q ((Real.sqrt (G (ξ w)))⁻¹ • ξ w)| ≤ t} ≤
                      ENNReal.ofReal ((C₀ * m ^ (-β)) * t ^ β) := by
  obtain ⟨d,U,hU,hU0,hdim',hacc,hosts⟩ :=
    exists_physical_mixed_stress_host_jet_and_sublevel hr j C hC hdim e hrank hn
  refine ⟨d,U,hU,hU0,hdim',hacc,?_⟩
  intro x hx hxk
  obtain ⟨H,z,δ,s,N,c,hδ,hz,hHz,hK,hsub,hguard,han,hpos,hfloor,hμ⟩ := hosts x hx hxk
  refine ⟨H,z,δ,s,N,c,hδ,hz,hHz,hK,hsub,hguard,han,hpos,hfloor,?_,?_⟩
  · exact fun w _ => mixedStress_gram_unit_readings j C e G hG (H w).val
  · intro μ hHaar
    obtain ⟨C₀,ε,A,hC₀,hε,hA,hbound⟩ := hμ μ hHaar
    refine ⟨C₀,ε,A,hC₀,hε,hA,hbound,?_⟩
    have hcon : ContinuousOn (fun w => (H w).val) (Metric.closedBall z δ) :=
      fun w hw => (han w (hsub hw)).continuousAt.continuousWithinAt
    exact mixedStress_gram_sublevel_on_guard μ hK (fun w => (H w).val) hcon e G hG hC₀ hε hbound

end CriticalEmbedding.NewBatch01
