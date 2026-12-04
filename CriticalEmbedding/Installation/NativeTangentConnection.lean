import CriticalEmbedding.Installation.InitialTangentBounds
import CriticalEmbedding.Installation.UniformInitialShape
import CriticalEmbedding.Installation.ShapeResponse

/-!
# The slow tangent strain from a true native position Hessian

In TeX 2098–2106 and 2281–2289 the old graph and the transported covector
live at the same material point. A bound for the full divided native
position Hessian controls the tangent connection in this strain.
-/

noncomputable section
set_option autoImplicit false

open GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.Installation.NativeTangentConnection

open InitialTangentBounds TangentPrimitive FirstJetClass DonorGramJets NormalStrain

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- Affine rescaling gives the exact derivative cost of the original
covector field, even when no differentiability certificate is supplied. -/
theorem rescaled_covector_derivative_norm (p : X → StrongDual ℝ X)
    (c : X) (s : {v : ℝ // 0 < v}) (y : X) :
    ‖fderiv ℝ (fun z => p (c + (s : ℝ) • z)) y‖ =
      (s : ℝ) * ‖fderiv ℝ p (c + (s : ℝ) • y)‖ := by
  have h := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    p c (inv_ne_zero s.property.ne') 1 y
  simp only [inv_inv, pow_one] at h
  have hn := congrArg norm h
  simpa only [norm_iteratedFDeriv_one, norm_smul, Real.norm_eq_abs, abs_of_pos s.property] using hn

/-- On any pair of unit inputs the old tangent projection costs no more
than the entire actual second derivative of the same position. -/
theorem tangentHessian_le_position_jet (P : X → V) (y v w : X)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(LinearMap.range (fderiv ℝ P y).toLinearMap).starProjection
      (fderiv ℝ (fderiv ℝ P) y v w)‖ ≤ ‖iteratedFDeriv ℝ 2 P y‖ := by
  let T := LinearMap.range (fderiv ℝ P y).toLinearMap
  have hu {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (L : X →L[ℝ] G) (x : X) (hx : ‖x‖ ≤ 1) : ‖L x‖ ≤ ‖L‖ :=
    (L.le_opNorm x).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (norm_nonneg L))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ P) y v w‖ := T.norm_starProjection_apply_le _
    _ ≤ ‖fderiv ℝ (fderiv ℝ P) y v‖ := hu _ w hw
    _ ≤ ‖fderiv ℝ (fderiv ℝ P) y‖ := hu _ v hv
    _ = _ := (ShapeResponse.raw_jet_norms P y).1

/-- The native old graph and the original chart covector give an actual
factor tau in the slow strain. The angle has no influence on this bound. -/
theorem slowStrain_of_divided_position (P : X → V) (p : X → StrongDual ℝ X) (θ : X → ℝ)
    (c y v w : X) (r τ A : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hA : 0 < A) {B a ε : ℝ}
    (ha : 0 < a) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
    let z := c + (s : ℝ) • y
    let Xp := fun q => p (c + (s : ℝ) • q)
    fderiv ℝ P y ∈ firstJets B a → ‖iteratedFDeriv ℝ 2 P y‖ / (A*τ) ≤ ε →
      |slowStrain P Xp θ y v w| ≤ 2*τ*
        (r * ‖fderiv ℝ p z‖ + A*ε*(‖p z‖/a)) := by
  intro s z Xp hclass hraw
  have hc := (tangentHessian_le_position_jet P y v w hv hw).trans
    ((div_le_iff₀ (mul_pos hA hτ)).mp hraw)
  have h := slowStrain_unit_bound P Xp θ ha y v w hclass hv hw
  dsimp only at h
  rw [show ‖fderiv ℝ Xp y‖ = (s : ℝ) * ‖fderiv ℝ p z‖ from
    rescaled_covector_derivative_norm p c s y] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (div_nonneg (norm_nonneg _) ha.le))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  dsimp only [Xp, z, s]
  ring

/-- The two original physical costs from the preceding estimate feed the
complete Gram increment. Its metric amplitude can be chosen independently
of the stage slope A*tau. -/
theorem full_metric_of_divided_position (P Z : X → V) (p : X → StrongDual ℝ X) (θ : X → ℝ)
    (c y v w : X) (r τ A : ℝ) (hr : 0 < r) (hτ : 0 < τ) (hA : 0 < A)
    {μ B a ε : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let s : {v : ℝ // 0 < v} := ⟨r*τ, mul_pos hr hτ⟩
    let z := c + (s : ℝ) • y
    let Xp := fun q => p (c + (s : ℝ) • q)
    let Y := sinePosition P Xp θ
    ContDiffAt ℝ 2 P y → DifferentiableAt ℝ Z y → DifferentiableAt ℝ Xp y →
      DifferentiableAt ℝ θ y → fderiv ℝ P y ∈ firstJets B a →
      ‖iteratedFDeriv ℝ 2 P y‖ / (A*τ) ≤ ε →
      |(coordinateGram ((P + μ • Z) + μ^2 • Y) y v w - coordinateGram (P + μ • Z) y v w) / μ^2 -
        Real.cos (θ y) * (fderiv ℝ θ y v * Xp y w + fderiv ℝ θ y w * Xp y v)| ≤
        2*τ*(r * ‖fderiv ℝ p z‖ + A*ε*(‖p z‖/a)) +
          μ*(2*‖fderiv ℝ Z y‖*‖fderiv ℝ Y y‖) + μ^2*‖fderiv ℝ Y y‖^2 := by
  intro s z Xp Y hP hZ hXp hθ hclass hraw
  have hc := (tangentHessian_le_position_jet P y v w hv hw).trans
    ((div_le_iff₀ (mul_pos hA hτ)).mp hraw)
  have h := full_divided_remainder_unit_bound P Z Xp θ hμ ha y v w hP hZ hXp hθ hclass hv hw
  dsimp only at h
  rw [show ‖fderiv ℝ Xp y‖ = (s : ℝ)*‖fderiv ℝ p z‖ from
    rescaled_covector_derivative_norm p c s y] at h
  apply h.trans
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (div_nonneg (norm_nonneg _) ha.le))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  dsimp only [Xp, z, s]
  ring


section InitialGraph

open Bundle Manifold Topology Set
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

set_option synthInstance.maxHeartbeats 160000 in
/-- On the single graph supplied by H2 the old tangent connection has a
factor tau at every material point. A new covector field and phase may be
tested after choosing the graph and radius. The original zero-order
metric deficit keeps the fixed H2 denominator. -/
theorem exists_initial_graph_slow_tangent_strain (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ, E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M) (cb db : ℝ),
      0 < δ ∧ 0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
    ∃ (t : Finset M) (chartFor : M → t) (r B a : ℝ), 0 < r ∧ 0 < B ∧ 0 < a ∧
      ∀ f : M → E (2*n-1), Reference.Draft.c1Realizes g' f →
        Reference.Draft.approximationContract g' f → ∀ L : ℝ, 0 ≤ L →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
        ∀ (H : ℝ → Phase1.CovariantTwoTensorField n M) (A : ℝ),
        0 < A → A < A₀ → L*A^2 ≤ 1/4 → Phase1.IsSmoothSymmetricTensor (H A) →
        (∀ x v, |H A x v v| ≤ L*A^2*g'.inner x v v) →
        ∀ μ ε : ℝ, 0 < μ → 0 < ε → ∃ η > (0:ℝ), η ≤ 1/4 ∧ ∃ u : M → E (2*n-1),
          (∀ x, ‖u x-f x‖ ≤ C*A) ∧
          let F := initialCriticalGraph hn δ u b
          IsEmbedding F ∧ Reference.Draft.heightMargins F d cb db ∧
          (∀ x v w, originalResidual g F x v w = g'.inner x v w -
            inducedMetric (I := 𝓘(ℝ,E n)) u x v w) ∧
          (∀ x v, v ≠ 0 → let err := originalResidual g F x v v - H A x v v
            0 < err ∧ err < η*g'.inner x v v ∧ err < η*g.inner x v v) ∧
          ∃ s₀ > (0 : ℝ), s₀ ≤ r ∧ ∀ x : M,
            let e := chartAt (E n) ((chartFor x : t) : M)
            ∀ R : ℝ, ∀ hR : 0 < R, R ≤ s₀ → ∀ τ : ℝ, ∀ hτ : 0 < τ, τ ≤ 1 →
            let s : {v : ℝ // 0 < v} := ⟨R*τ, mul_pos hR hτ⟩
            let P := nativePosition (F ∘ (e.symm : E n → M)) (e x) s
            ∀ y : E n, ‖y‖ ≤ 1 →
              let z := e x + (s : ℝ) • y
              fderiv ℝ P y ∈ firstJets B a ∧
              ‖(μ^2)⁻¹ • initialSlowDefectCoordinates g (H A) F e z‖ ≤ ε ∧
              ∀ (p : E n → StrongDual ℝ (E n)) (θ : E n → ℝ) (v w : E n),
                ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
                |slowStrain P (fun q => p (e x + (s : ℝ) • q)) θ y v w| ≤
                  2*τ*(R*‖fderiv ℝ p z‖ + A*ε*(‖p z‖/a)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b, _, _, _, δ, hδ, g', cb, db, hcb, hdb, hbase, _, t, _, _, _, chartFor, r,
    hr, _, B, hB, a, ha, hH2⟩ := exists_initialGraph_all_orders_coupled_shape hn g
  refine ⟨b, δ, g', cb, db, hδ, hcb, hdb, hbase, t, chartFor, r, B, a, hr, hB, ha, ?_⟩
  intro f hf hcontract L hL
  obtain ⟨A₀, C, hA₀, hC, hpick⟩ := hH2 f hf hcontract L hL
  refine ⟨A₀, C, hA₀, hC, ?_⟩
  intro H A hA hsmall hquarter hsym hdebit μ ε hμ hε
  obtain ⟨η, hη, hηq, u, _, hclose, _, hemb, _, hmargins, hres, herr, _, horders⟩ :=
    hpick H A hA hsmall hquarter hsym hdebit μ ε hμ hε
  obtain ⟨s₀, hs₀, hle, hall⟩ := horders 0
  refine ⟨η, hη, hηq, u, hclose, hemb, hmargins, hres, herr, s₀, hs₀, hle, ?_⟩
  intro x e R hR hRsmall τ hτ hτ1 s P y hy z
  obtain ⟨hjet, _, hposition, _, hdefect⟩ := hall x R hR hRsmall τ hτ hτ1 y hy
  refine ⟨hjet, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using hdefect 0 le_rfl
  · intro p θ v w hv hw
    exact slowStrain_of_divided_position P p θ (e x) y v w R τ A hR hτ hA ha hv hw
      hjet (hposition 0 le_rfl)

end InitialGraph

#print axioms exists_initial_graph_slow_tangent_strain
#print axioms rescaled_covector_derivative_norm
#print axioms tangentHessian_le_position_jet
#print axioms slowStrain_of_divided_position
#print axioms full_metric_of_divided_position

end CriticalEmbedding.Installation.NativeTangentConnection
