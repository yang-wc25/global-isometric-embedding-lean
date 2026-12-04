import CriticalEmbedding.Installation.UniformInitialShape
import CriticalEmbedding.Installation.FourPartDebit

/-!
# A single initial graph for the actual four-part slow debit

Fixed TeX 2080–2097 and 2277–2293. All scalar installation data precede
A, the chosen H2 map, and the absolute scale. The relative debit constant
is produced for the reserved metric g′, then used to choose a safe A range.
One horizontal H2 witness serves all finite native grades and coupled scales.
The horizontal realization/H2 producer and profile mean identifications
remain separate obligations; no final embedding theorem is asserted here.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Topology Set GlobalEmbedding.Paper
open scoped ContDiff Manifold
namespace CriticalEmbedding.Installation
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The H5 smooth tensor and relative price are constructed from the actual
finite scalar data. All geometry precedes the choice of that data and its
index types. The amplitude threshold also enforces the quarter debit. -/
theorem exists_initialGraph_for_fourPartDebit (hn : 7 ≤ n)
    (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ b : M → E (2*n+1),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b ∧ IsEmbedding b ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ g' : Reference.Draft.Metric n M, ∃ cb db : ℝ,
      0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w -
        δ^2 * inducedMetric (I := 𝓘(ℝ, E n)) b x v w) ∧
      (∀ x v, (1/2 : ℝ) * g.inner x v v ≤ g'.inner x v v ∧
        g'.inner x v v ≤ g.inner x v v) ∧
    ∃ (t : Finset M) (P : t → Set M) (K : t → Set (E n)),
      (∀ i : t, let e := chartAt (E n) (i : M)
        IsCompact (P i) ∧ P i ⊆ e.source ∧ K i = e '' P i ∧
          IsCompact (K i) ∧ K i ⊆ e.target) ∧
    ∃ chartFor : M → t, ∃ r > (0 : ℝ),
      (∀ x : M, let i := chartFor x
        x ∈ interior (P i) ∧ ∀ (s : {d : ℝ // 0 < d}), (s : ℝ) ≤ r →
          ∀ y : E n, ‖y‖ ≤ 1 →
            chartAt (E n) (i : M) x + (s : ℝ) • y ∈ interior (K i)) ∧
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ (Ord Res Ax Mode Site : Type*), ∀ D : SlowDebit.FourPartData Ord Res Ax Mode Site M,
      D.Smooth (n := n) → ∃ L > (0 : ℝ),
      (∀ A : ℝ, Phase1.IsSmoothSymmetricTensor (D.family (n := n) A) ∧
        ∀ x v, |D.family A x v v| ≤ L * A^2 * g'.inner x v v) ∧
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
        Reference.Draft.approximationContract g' f →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ A : ℝ, 0 < A → A < A₀ →
        ∀ μ ε : ℝ, 0 < μ → 0 < ε →
        ∃ η > (0 : ℝ), η ≤ 1/4 ∧ ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
          (∀ x, ‖u x - f x‖ ≤ C * A) ∧
          let F := initialCriticalGraph hn δ u b
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsEmbedding F ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
          Reference.Draft.heightMargins F d cb db ∧
          (∀ x v w, originalResidual g F x v w =
            g'.inner x v w - inducedMetric (I := 𝓘(ℝ, E n)) u x v w) ∧
          (∀ x v, v ≠ 0 →
            let err := originalResidual g F x v v - D.family A x v v
            0 < err ∧ err < η * g'.inner x v v ∧ err < η * g.inner x v v) ∧
          (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ) * g.inner x v v) ∧
          ∀ J : ℕ, ∃ s₀ > (0 : ℝ), s₀ ≤ r ∧ ∀ x : M,
            let e := chartAt (E n) ((chartFor x : t) : M)
            ∀ R : ℝ, ∀ hR : 0 < R, R ≤ s₀ → ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 →
              let s : {v : ℝ // 0 < v} := ⟨R*τ, mul_pos hR hτ⟩
              ∀ y : E n, ‖y‖ ≤ 1 →
              fderiv ℝ (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y ∈
                FirstJetClass.firstJets B a ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (nativeSecondFormArray
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s)) y‖ / (A*τ) ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ (j+2)
                (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / (A*τ) ≤ ε) ∧
              (∀ k, 2 ≤ k → k ≤ J →
                ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (e.symm : E n → M)) (e x) s) y‖ / μ ≤ ε) ∧
              (∀ j ≤ J, ‖iteratedFDeriv ℝ j (fun z => (μ^2)⁻¹ •
                initialSlowDefectCoordinates g (D.family A) F e (e x + (s : ℝ) • z)) y‖ ≤ ε) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
      t, P, K, hblocks, chartFor, r, hr, hball, B, hB, a, ha, hH2⟩ :=
    exists_initialGraph_all_orders_coupled_shape hn g
  refine ⟨b, hb, hi, hd, δ, hδ, g', cb, db, hcb, hdb, hbase, hcomp,
    t, P, K, hblocks, chartFor, r, hr, hball, B, hB, a, ha, ?_⟩
  intro Ord Res Ax Mode Site D hD
  obtain ⟨L, hL, hfamily⟩ := D.amplitude_family g' hD
  refine ⟨L, hL, hfamily, ?_⟩
  intro f hf hcontract
  obtain ⟨A₀, C, hA₀, hC, hpick⟩ := hH2 f hf hcontract L hL.le
  have hden : 0 < 4 * (L+1) := by linarith
  refine ⟨min A₀ (min 1 (1/(4*(L+1)))), C,
    lt_min hA₀ (lt_min zero_lt_one (one_div_pos.mpr hden)), hC, ?_⟩
  intro A hA hsmall μ ε hμ hε
  have hAA₀ : A < A₀ := hsmall.trans_le (min_le_left _ _)
  have hA1 : A ≤ 1 := hsmall.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAprice : A ≤ 1/(4*(L+1)) :=
    hsmall.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hquarter : L * A^2 ≤ 1/4 := by
    have hsq : A^2 ≤ A := by nlinarith
    calc
      _ ≤ L * A := mul_le_mul_of_nonneg_left hsq hL.le
      _ ≤ (L+1) * A := mul_le_mul_of_nonneg_right (by linarith) hA.le
      _ ≤ (L+1) * (1/(4*(L+1))) := mul_le_mul_of_nonneg_left hAprice (by linarith)
      _ = 1/4 := by field_simp [show L+1 ≠ 0 by linarith]
  exact hpick D.family A hA hAA₀ hquarter (hfamily A).1 (hfamily A).2 μ ε hμ hε

#print axioms exists_initialGraph_for_fourPartDebit
end CriticalEmbedding.Installation
