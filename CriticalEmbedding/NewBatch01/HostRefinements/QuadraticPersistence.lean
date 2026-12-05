import CriticalEmbedding.NewBatch01.ActualHosts.UnitJetMenu

/-! A fixed finite angular jet menu persists near a reference material parameter. -/

noncomputable section

namespace CriticalEmbedding.NewBatch01

open Set Filter Topology
open scoped ContDiff

variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial Z]

/-- At the reference material point, analytic nonzero quadratic germs give one
finite menu on the whole compact coefficient and angular guard. Its open
witness sets continue to cover that guard under smooth material perturbations. -/
theorem exists_persistent_quadratic_ray_menu {m : ℕ}
    (σ : P × Z → Fin m → ℝ) (p₀ : P) {K : Set Z} {O : Set (P × Z)}
    (hK : IsCompact K) (hO : IsOpen O) (hguard : {p₀} ×ˢ K ⊆ O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (ha : ∀ x ∈ K, AnalyticAt ℝ (fun y => σ (p₀, y)) x)
    (hne : ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (σ (p₀, y))) =ᶠ[𝓝 x] 0) :
    ∃ (V : Set P) (s : Finset (ℕ × {v : Z // ‖v‖ = 1})) (N : ℕ) (c : ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ×ˢ K ⊆ O ∧ 0 < c ∧ (∀ j ∈ s, j.1 ≤ N) ∧
      ∀ p ∈ V, ∀ (Q : QuadraticForm ℝ (Fin m → ℝ)), ‖quadraticCoefficientFunctional Q‖ = 1 →
        ∀ x ∈ K, ∃ j ∈ s,
          c < |iteratedDeriv j.1 (fun t : ℝ => Q (σ (p, x + t • (j.2 : Z)))) 0| := by
  let C := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let feature (w : P × Z) (ij : Fin m × Fin m) := σ w ij.1 * σ w ij.2
  let f (w : (P × C) × Z) := w.1.2 (feature (w.1.1, w.2))
  let U : Set ((P × C) × Z) := (fun w => (w.1.1, w.2)) ⁻¹' O
  let G := (({p₀} : Set P) ×ˢ quadraticCoefficientSphere m) ×ˢ K
  have hopen : IsOpen U := hO.preimage (by fun_prop)
  have hG : IsCompact G := (isCompact_singleton.prod (isCompact_quadraticCoefficientSphere m)).prod hK
  have hGU : G ⊆ U := fun w hw => hguard ⟨hw.1.1, hw.2⟩
  have hfeature (x : Z) (hx : x ∈ K) : AnalyticAt ℝ (fun y => feature (p₀, y)) x := by
    apply AnalyticAt.pi
    intro ij
    exact ((ContinuousLinearMap.proj (R := ℝ) ij.1).analyticAt _ |>.comp (ha x hx)).mul
      ((ContinuousLinearMap.proj (R := ℝ) ij.2).analyticAt _ |>.comp (ha x hx))
  have hf : ContDiffOn ℝ ∞ f U := by
    intro w hw
    have hs : ContDiffAt ℝ ∞ (fun z : (P × C) × Z => σ (z.1.1, z.2)) w :=
      (hσ.contDiffAt (hO.mem_nhds hw)).comp w (by fun_prop)
    have ht : ContDiffAt ℝ ∞ (fun z : (P × C) × Z => feature (z.1.1, z.2)) w := by
      apply contDiffAt_pi.mpr
      intro ij
      exact (((ContinuousLinearMap.proj (R := ℝ) ij.1).contDiff).contDiffAt.comp w hs).mul
        (((ContinuousLinearMap.proj (R := ℝ) ij.2).contDiff).contDiffAt.comp w hs)
    have hb : ContDiffAt ℝ ∞ (fun z : (P × C) × Z => z.1.2) w := by fun_prop
    exact (hb.clm_apply ht).contDiffWithinAt
  have hqa : ∀ z ∈ G, AnalyticAt ℝ (fun y => f (z.1, y)) z.2 := by
    rintro ⟨⟨p, b⟩, x⟩ ⟨⟨hp, _⟩, hx⟩
    have hp₀ : p = p₀ := hp
    subst p
    exact (b.analyticAt _).comp (hfeature x hx)
  have hqn : ∀ z ∈ G, ¬ ∀ᶠ y in 𝓝 z.2, f (z.1, y) = 0 := by
    rintro ⟨⟨p, b⟩, x⟩ ⟨⟨hp, ⟨hb, Q, rfl⟩⟩, hx⟩ hzero
    have hp₀ : p = p₀ := hp
    subst p
    have hnorm : ‖quadraticCoefficientLinearMap m Q‖ = 1 := by simpa using hb
    have hQ : Q ≠ 0 := by rintro rfl; simp at hnorm
    apply hne Q hQ x hx
    filter_upwards [hzero] with y hy
    exact (quadraticCoefficientFunctional_apply_outer Q (σ (p₀, y))).symm.trans hy
  obtain ⟨s, N, c, hc, hN, hwin, hcover⟩ :=
    CriticalEmbedding.NewBatch07.Sublevel.exists_finite_unit_angular_menu_of_smooth_family
      hopen hf hG hGU hqa hqn
  let window (j : ℕ × {v : Z // ‖v‖ = 1}) := U ∩ {w |
    c < |iteratedDeriv j.1 (fun t : ℝ => f (w.1, w.2 + t • (j.2 : Z))) 0|}
  let pack (w : P × (C × Z)) := ((w.1, w.2.1), w.2.2)
  have hpatch : IsOpen (pack ⁻¹' (⋃ j ∈ s, window j)) :=
    (isOpen_iUnion fun j => isOpen_iUnion fun _ => hwin j).preimage (by dsimp [pack]; fun_prop)
  have hin : ({p₀} : Set P) ×ˢ (quadraticCoefficientSphere m ×ˢ K) ⊆
      pack ⁻¹' (⋃ j ∈ s, window j) :=
    fun w hw => hcover (show pack w ∈ G from ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩)
  obtain ⟨V, W, hV, _, hpV, hW, hall⟩ := generalized_tube_lemma isCompact_singleton
    ((isCompact_quadraticCoefficientSphere m).prod hK) hpatch hin
  obtain ⟨V₀, W₀, hV₀, _, hpV₀, hW₀, hall₀⟩ :=
    generalized_tube_lemma isCompact_singleton hK hO hguard
  refine ⟨V ∩ V₀, s, N, c, hV.inter hV₀, ⟨hpV rfl, hpV₀ rfl⟩,
    fun _ hw => hall₀ ⟨hw.1.2, hW₀ hw.2⟩, hc, hN, ?_⟩
  intro p hp Q hQ x hx
  have hmem : quadraticCoefficientFunctional Q ∈ quadraticCoefficientSphere m :=
    ⟨by simpa using hQ, ⟨Q, rfl⟩⟩
  have hwindow : ((p, quadraticCoefficientFunctional Q), x) ∈ ⋃ j ∈ s, window j :=
    hall (show (p, (quadraticCoefficientFunctional Q, x)) ∈ V ×ˢ W from
      ⟨hp.1, hW ⟨hmem, hx⟩⟩)
  obtain ⟨j, hj, _, hfloor⟩ := mem_iUnion₂.mp hwindow
  refine ⟨j, hj, ?_⟩
  have heval (y : Z) : f ((p, quadraticCoefficientFunctional Q), y) = Q (σ (p, y)) :=
    quadraticCoefficientFunctional_apply_outer Q (σ (p, y))
  change c < |iteratedDeriv j.1 (fun t : ℝ =>
    f ((p, quadraticCoefficientFunctional Q), x + t • (j.2 : Z))) 0| at hfloor
  simpa only [heval] using hfloor

/-- All perturbations in one open material neighborhood use the same unit-ray
menu for the original affine-slice readings and the same homogeneous coefficient norm. -/
theorem exists_persistent_affine_host_ray_menu
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (σ : P × Z → E) (p₀ : P) {K : Set Z} {O : Set (P × Z)}
    (hK : IsCompact K) (hO : IsOpen O) (hguard : {p₀} ×ˢ K ⊆ O)
    (hσ : ContDiffOn ℝ ∞ σ O)
    (ha : ∀ x ∈ K, AnalyticAt ℝ (fun y => σ (p₀, y)) x)
    (hne : ∀ (Q : QuadraticForm ℝ (ℝ × E)), Q ≠ 0 → ∀ x ∈ K,
      ¬ (fun y => Q (1, σ (p₀, y))) =ᶠ[𝓝 x] 0) :
    ∃ (V : Set P) (s : Finset (ℕ × {v : Z // ‖v‖ = 1})) (N : ℕ) (c : ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ×ˢ K ⊆ O ∧ 0 < c ∧ (∀ j ∈ s, j.1 ≤ N) ∧
      ∀ p ∈ V, ∀ (Q : QuadraticForm ℝ (ℝ × E)), homogeneousCoefficientNorm Q = 1 →
        ∀ x ∈ K, ∃ j ∈ s,
          c < |iteratedDeriv j.1 (fun t : ℝ => Q (1, σ (p, x + t • (j.2 : Z)))) 0| := by
  let χ := homogeneousCoordinateEquiv E
  let τ (w : P × Z) := χ (1, σ w)
  have hs : ContDiffOn ℝ ∞ τ O := χ.contDiff.comp_contDiffOn (contDiffOn_const.prodMk hσ)
  have ha' (x) (hx : x ∈ K) : AnalyticAt ℝ (fun y => τ (p₀, y)) x :=
    (χ.analyticAt _).comp (analyticAt_const.prod (ha x hx))
  have hne' (q : QuadraticForm ℝ (Fin (Module.finrank ℝ (ℝ × E)) → ℝ)) (hq : q ≠ 0)
      (x) (hx : x ∈ K) : ¬ (fun y => q (τ (p₀, y))) =ᶠ[𝓝 x] 0 := by
    apply hne (q.comp χ.toLinearEquiv.toLinearMap) _ x hx
    intro h
    apply hq
    ext v
    simpa using congrArg (fun Q : QuadraticForm ℝ (ℝ × E) => Q (χ.symm v)) h
  obtain ⟨V, s, N, c, hV, hp, hVK, hc, hN, h⟩ :=
    exists_persistent_quadratic_ray_menu τ p₀ hK hO hguard hs ha' hne'
  refine ⟨V, s, N, c, hV, hp, hVK, hc, hN, ?_⟩
  intro p hp Q hQ x hx
  simpa [τ] using h p hp (Q.comp χ.symm.toLinearEquiv.toLinearMap) hQ x hx

end CriticalEmbedding.NewBatch01
