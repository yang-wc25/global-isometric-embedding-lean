import CriticalEmbedding.Coefficients.NativeFiniteGaussianRooms
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings
import CriticalEmbedding.Coefficients.NativeGaussianSuccessNeighborhood

/-! Opaque chart-neighborhood extraction and target agreement for a single
selected Gaussian neighborhood. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option profiler true
set_option profiler.threshold 500
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section PaidRoomCore
open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06

theorem real_top_eq_normed :
    (inferInstance : TopologicalSpace ℝ) =
      (inferInstance : NormedAddCommGroup ℝ).toUniformSpace.toTopologicalSpace := rfl

theorem euclidean_top_eq_normed (k : ℕ) :
    (inferInstance : TopologicalSpace (EuclideanSpace ℝ (Fin k))) =
      (inferInstance : NormedAddCommGroup (EuclideanSpace ℝ (Fin k))).toUniformSpace.toTopologicalSpace := rfl

theorem pi_top_eq_normed_base {I : Type*} [Fintype I] {A : Type*}
    [NormedAddCommGroup A] :
    (@Pi.topologicalSpace I (fun _ => A) _ : TopologicalSpace (I → A)) =
      (@Pi.normedAddCommGroup I (fun _ => A) _ _).toUniformSpace.toTopologicalSpace := by
  let tN : TopologicalSpace (I → A) := (@Pi.normedAddCommGroup I (fun _ => A) _ _).toUniformSpace.toTopologicalSpace
  apply le_antisymm
  · intro s hs
    have hball : ∀ a ∈ s, ∃ ε > 0, ∀ b, (∀ j, dist (b j) (a j) < ε) → b ∈ s := by
      letI : NormedAddCommGroup (I → A) := Pi.normedAddCommGroup
      intro a ha
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs a ha
      exact ⟨ε, hε, fun b hb => hsub ((dist_pi_lt_iff hε).mpr hb)⟩
    exact (@isOpen_iff_forall_mem_open (I → A) Pi.topologicalSpace s).mpr fun a ha => by
      obtain ⟨ε, hε, hsub⟩ := hball a ha
      exact ⟨Set.univ.pi fun j => Metric.ball (a j) ε,
        fun b hb => hsub b fun j => hb j (Set.mem_univ j),
        isOpen_set_pi Set.finite_univ fun j _ => Metric.isOpen_ball,
        fun j _ => Metric.mem_ball_self hε⟩
  · change tN ≤ Pi.topologicalSpace
    rw [← @continuous_id_iff_le (I → A) tN Pi.topologicalSpace]
    letI : NormedAddCommGroup (I → A) := Pi.normedAddCommGroup
    exact continuous_pi fun j =>
      Metric.continuous_iff.mpr fun a ε hε =>
        ⟨ε, hε, fun b hb => by
          rw [dist_eq_norm]
          exact (norm_le_pi_norm (b - a) j).trans_lt (by simpa only [dist_eq_norm] using hb)⟩

theorem prod_top_eq_normed_base {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] :
    (@instTopologicalSpaceProd A B _ _ : TopologicalSpace (A × B)) =
      (Prod.normedAddCommGroup (E := A) (F := B)).toUniformSpace.toTopologicalSpace := by
  let tN : TopologicalSpace (A × B) := (Prod.normedAddCommGroup (E := A) (F := B)).toUniformSpace.toTopologicalSpace
  apply le_antisymm
  · intro s hs
    have hball : ∀ p ∈ s, ∃ ε > 0, ∀ q, dist q.1 p.1 < ε → dist q.2 p.2 < ε → q ∈ s := by
      letI : NormedAddCommGroup (A × B) := Prod.normedAddCommGroup
      intro p hp
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs p hp
      exact ⟨ε, hε, fun q h1 h2 => hsub (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt h1 h2)⟩
    exact (@isOpen_iff_forall_mem_open (A × B) (@instTopologicalSpaceProd A B _ _) s).mpr fun p hp => by
      obtain ⟨ε, hε, hsub⟩ := hball p hp
      exact ⟨Metric.ball p.1 ε ×ˢ Metric.ball p.2 ε,
        fun q hq => hsub q hq.1 hq.2,
        Metric.isOpen_ball.prod Metric.isOpen_ball,
        ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩⟩
  · change tN ≤ @instTopologicalSpaceProd A B _ _
    rw [← @continuous_id_iff_le (A × B) tN (@instTopologicalSpaceProd A B _ _)]
    change @Continuous (A × B) (A × B) tN (@instTopologicalSpaceProd A B _ _) (fun p => (p.1, p.2))
    letI : NormedAddCommGroup (A × B) := Prod.normedAddCommGroup
    refine Continuous.prodMk ?_ ?_
    · exact Metric.continuous_iff.mpr fun p ε hε => ⟨ε, hε, fun q hq => by
        rw [Prod.dist_eq] at hq; exact (le_max_left _ _).trans_lt hq⟩
    · exact Metric.continuous_iff.mpr fun p ε hε => ⟨ε, hε, fun q hq => by
        rw [Prod.dist_eq] at hq; exact (le_max_right _ _).trans_lt hq⟩

theorem prod_top_eq_normed {A B : Type*}
    [nA : NormedAddCommGroup A] [nB : NormedAddCommGroup B]
    {tA : TopologicalSpace A} {tB : TopologicalSpace B}
    (hA : tA = nA.toUniformSpace.toTopologicalSpace)
    (hB : tB = nB.toUniformSpace.toTopologicalSpace) :
    @instTopologicalSpaceProd A B tA tB =
      (Prod.normedAddCommGroup (E := A) (F := B)).toUniformSpace.toTopologicalSpace := by
  subst hA; subst hB; exact prod_top_eq_normed_base

theorem pi_top_eq_normed {I : Type*} [Fintype I] {A : Type*}
    [nA : NormedAddCommGroup A] {tA : TopologicalSpace A}
    (hA : tA = nA.toUniformSpace.toTopologicalSpace) :
    @Pi.topologicalSpace I (fun _ => A) (fun _ => tA) =
      (@Pi.normedAddCommGroup I (fun _ => A) _ (fun _ => nA)).toUniformSpace.toTopologicalSpace := by
  subst hA; exact pi_top_eq_normed_base

theorem paid_room_contDiff_core
    {E S Y W I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [Fintype I] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [TopologicalSpace Y] [TopologicalSpace W]
    (strip : W → E) (hstrip : Continuous strip) (w0 : W)
    (proj : W → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : E → I → S) (reg : Set E) (opReg : IsOpen reg) (h0 : strip w0 ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : I)
    (V : Set E) (opV : IsOpen V) (atV : strip w0 ∈ V) (inReg : V ⊆ reg)
    {r : ℝ} (hr : 0 < r) :
    ∃ (O : Set Y) (K : Set E),
      IsOpen O ∧ y ∈ O ∧ IsCompact K ∧ K ⊆ reg ∧
      (∀ w ∈ K, w ∈ V ∧ dist (F w j) (F (strip w0) j) < r / 2) ∧
      (∀ y' ∈ O, ∃ w : W, strip w ∈ K ∧ proj w = y') := by
  let c := strip w0
  have hR : ContinuousAt (fun w => F w j) c :=
    (contDiffOn_pi.mp hsmooth j).continuousOn.continuousAt (opReg.mem_nhds h0)
  have hnear : V ∩ (fun w => F w j) ⁻¹' Metric.ball (F c j) (r / 2) ∈ 𝓝 c :=
    Filter.inter_mem (opV.mem_nhds atV) (hR (Metric.ball_mem_nhds _ (half_pos hr)))
  obtain ⟨K, hK, inside, kc⟩ := local_compact_nhds hnear
  have ks : K ⊆ reg := fun w hw => inReg (inside hw).1
  have hnb : proj '' (strip ⁻¹' K) ∈ 𝓝 y := by
    have h0' := hopen (strip ⁻¹' K) (hstrip.continuousAt.preimage_mem_nhds hK)
    rwa [hit] at h0'
  obtain ⟨O, sub, op, member⟩ := mem_nhds_iff.mp hnb
  refine ⟨O, K, op, member, kc, ks, fun w hw => inside hw, fun y' hy' => ?_⟩
  obtain ⟨w, mem, atY⟩ := sub hy'
  exact ⟨w, mem, atY⟩

theorem gaussianSuccessWindow_ball_pair {I : Type*} [Fintype I]
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (rank : 9 ≤ ((phaseRowGram (columnsOfRealImag (pair.1 0) (pair.1 1))
      (columnsOfRealImag (pair.2 0) (pair.2 1))).map Complex.re).rank)
    (ind : ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun k =>
      physicalReadingForms (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1)) k v)) :
    ∃ v : Fin 96 → ℝ, ∃ r > 0,
      Metric.closedBall (pairStructuredReading pair) r ⊆ gaussianSuccessWindow v :=
  gaussianSuccessWindow_ball _ _ rank ind

theorem gaussianSuccessWindow_ball_of_eq {I : Type*} [Fintype I]
    {target : CubicStructuredTarget}
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (heq : target = pairStructuredReading pair)
    (rank : 9 ≤ ((phaseRowGram (columnsOfRealImag (pair.1 0) (pair.1 1))
      (columnsOfRealImag (pair.2 0) (pair.2 1))).map Complex.re).rank)
    (ind : ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun k =>
      physicalReadingForms (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1)) k v)) :
    ∃ v : Fin 96 → ℝ, ∃ r > 0,
      Metric.closedBall target r ⊆ gaussianSuccessWindow v := by
  subst heq
  exact gaussianSuccessWindow_ball _ _ rank ind

theorem dite_apply_eq {p : Prop} [Decidable p] {α β : Type*}
    (f : α → β) (g : p → α) (a₀ : α) (b₀ : β) (hp : p) :
    (if h : p then f (g h) else b₀) = f (if h : p then g h else a₀) := by
  rw [dite_eq_left hp, dite_eq_left hp]

theorem paid_room_ball_transfer {T : Type*} [PseudoMetricSpace T]
    {Good : T → Prop} {c w : T} {r a₀ : ℝ}
    (all : ∀ u ∈ Metric.closedBall c r, Good u)
    (hw : dist w c < r / 2) :
    ∀ u ∈ Metric.closedBall w (min a₀ (r / 2)), Good u := by
  intro u hu
  apply all
  exact (dist_triangle u w c).trans (by
    have h1 : dist u w ≤ min a₀ (r / 2) := hu
    have h2 : min a₀ (r / 2) ≤ r / 2 := min_le_right _ _
    linarith only [h1, h2, hw])

theorem paid_room_abstract
    {E Y W I H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [Fintype I] [Fintype H]
    [TopologicalSpace Y] [TopologicalSpace W]
    (strip : W → E) (hstrip : Continuous strip) (w0 : W)
    (proj : W → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : E → I → CubicStructuredTarget) (reg : Set E) (opReg : IsOpen reg) (h0 : strip w0 ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : I)
    (pair : (Fin 2 → Matrix H (Fin 96) ℝ) × (Fin 2 → Matrix H (Fin 96) ℝ))
    (heq : F (strip w0) j = pairStructuredReading pair)
    (rank : 9 ≤ ((phaseRowGram (columnsOfRealImag (pair.1 0) (pair.1 1))
      (columnsOfRealImag (pair.2 0) (pair.2 1))).map Complex.re).rank)
    (ind : ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun k =>
      physicalReadingForms (columnsOfRealImag (pair.1 0) (pair.1 1))
        (columnsOfRealImag (pair.2 0) (pair.2 1)) k v))
    (V : Set E) (opV : IsOpen V) (atV : strip w0 ∈ V) (inReg : V ⊆ reg) :
    ∃ (O : Set Y) (v : Fin 96 → ℝ) (r : ℝ) (K : Set E),
      IsOpen O ∧ y ∈ O ∧ 0 < r ∧ IsCompact K ∧ K ⊆ reg ∧
      (∀ w ∈ K, w ∈ V ∧ ∀ a₀ : ℝ,
        Metric.closedBall (F w j) (min a₀ (r / 2)) ⊆ gaussianSuccessWindow v) ∧
      (∀ y' ∈ O, ∃ w : W, strip w ∈ K ∧ proj w = y') := by
  obtain ⟨v, r, hr, all⟩ := gaussianSuccessWindow_ball_pair pair rank ind
  rw [← heq] at all
  obtain ⟨O, K, op, member, kc, ks, inside, cover⟩ :=
    paid_room_contDiff_core strip hstrip w0 proj y hit hopen F reg opReg h0 hsmooth j V opV atV inReg hr
  refine ⟨O, v, r, K, op, member, hr, kc, ks, ?_, cover⟩
  intro w hw
  exact ⟨(inside w hw).1, fun a₀ => paid_room_ball_transfer all (inside w hw).2⟩

theorem paid_room_combine_core
    {E Y W I : Type*} {Goal : Prop}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [Fintype I] [TopologicalSpace Y] [TopologicalSpace W]
    (strip : W → E) (hstrip : Continuous strip) (w0 : W)
    (proj : W → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : E → I → CubicStructuredTarget) (reg : Set E) (opReg : IsOpen reg) (h0 : strip w0 ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : I)
    (V : Set E) (opV : IsOpen V) (atV : strip w0 ∈ V) (inReg : V ⊆ reg)
    (hball : ∃ (v : Fin 96 → ℝ) (r : ℝ), 0 < r ∧ Metric.closedBall (F (strip w0) j) r ⊆ gaussianSuccessWindow v)
    {P_schur : E → Prop} (hschur : ∀ w ∈ V, P_schur w)
    {P_bounds : E → ℝ → Prop}
    (hbounds : ∀ K : Set E, IsCompact K → K ⊆ reg → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ K, P_bounds w a₀)
    {P_jets : Set E → ℝ → Prop}
    (hjets : ∀ K : Set E, IsCompact K → K ⊆ reg → ∃ price : ℝ, 0 < price ∧ P_jets K price)
    {P_core : (Fin 96 → ℝ) → Set E → ℝ → Prop}
    (hassemble : ∀ (v : Fin 96 → ℝ) (K : Set E) (κ a₀ : ℝ), κ ≤ a₀ →
      (∀ w ∈ K, Metric.closedBall (F w j) κ ⊆ gaussianSuccessWindow v) →
      (∀ w ∈ K, P_schur w) → (∀ w ∈ K, P_bounds w a₀) → P_core v K κ)
    (mkGoal : ∀ (O : Set Y) (κ price : ℝ) (v : Fin 96 → ℝ) (K : Set E),
      IsOpen O → y ∈ O → 0 < κ → 0 < price → IsCompact K → K ⊆ reg →
      P_core v K κ → P_jets K price →
      (∀ y' ∈ O, ∃ w : W, strip w ∈ K ∧ proj w = y') → Goal) :
    Goal := by
  obtain ⟨v, r, hr, all⟩ := hball
  obtain ⟨O, K, op, member, kc, ks, inside, cover⟩ :=
    paid_room_contDiff_core strip hstrip w0 proj y hit hopen F reg opReg h0 hsmooth j V opV atV inReg hr
  obtain ⟨a₀, ha₀, bounds⟩ := hbounds K kc ks
  obtain ⟨price, hprice, paid⟩ := hjets K kc ks
  exact mkGoal O (min a₀ (r / 2)) price v K op member (lt_min ha₀ (half_pos hr)) hprice kc ks
    (hassemble v K (min a₀ (r / 2)) a₀ (min_le_left _ _)
      (fun w hw => paid_room_ball_transfer all (inside w hw).2)
      (fun w hw => hschur w (inside w hw).1)
      bounds)
    paid cover

theorem paid_room_combine_core_eq
    {E Y W I : Type*} {Goal : Prop}
    [nE : NormedAddCommGroup E] [NormedSpace ℝ E]
    (tE : TopologicalSpace E) (htE : tE = nE.toUniformSpace.toTopologicalSpace)
    [lcE : @LocallyCompactSpace E tE]
    [Fintype I] [TopologicalSpace Y] [TopologicalSpace W]
    (strip : W → E) (hstrip : @Continuous W E _ tE strip) (w0 : W)
    (proj : W → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : E → I → CubicStructuredTarget)
    (reg : Set E) (opReg : @IsOpen E tE reg) (h0 : strip w0 ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : I)
    (V : Set E) (opV : @IsOpen E tE V) (atV : strip w0 ∈ V) (inReg : V ⊆ reg)
    (hball : ∃ (v : Fin 96 → ℝ) (r : ℝ), 0 < r ∧ Metric.closedBall (F (strip w0) j) r ⊆ gaussianSuccessWindow v)
    {P_schur : E → Prop} (hschur : ∀ w ∈ V, P_schur w)
    {P_bounds : E → ℝ → Prop}
    (hbounds : ∀ K : Set E, @IsCompact E tE K → K ⊆ reg → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ w ∈ K, P_bounds w a₀)
    {P_jets : Set E → ℝ → Prop}
    (hjets : ∀ K : Set E, @IsCompact E tE K → K ⊆ reg → ∃ price : ℝ, 0 < price ∧ P_jets K price)
    {P_core : (Fin 96 → ℝ) → Set E → ℝ → Prop}
    (hassemble : ∀ (v : Fin 96 → ℝ) (K : Set E) (κ a₀ : ℝ), κ ≤ a₀ →
      (∀ w ∈ K, Metric.closedBall (F w j) κ ⊆ gaussianSuccessWindow v) →
      (∀ w ∈ K, P_schur w) → (∀ w ∈ K, P_bounds w a₀) → P_core v K κ)
    (mkGoal : ∀ (O : Set Y) (κ price : ℝ) (v : Fin 96 → ℝ) (K : Set E),
      IsOpen O → y ∈ O → 0 < κ → 0 < price → @IsCompact E tE K → K ⊆ reg →
      P_core v K κ → P_jets K price →
      (∀ y' ∈ O, ∃ w : W, strip w ∈ K ∧ proj w = y') → Goal) :
    Goal := by
  subst htE
  exact paid_room_combine_core strip hstrip w0 proj y hit hopen F reg opReg h0 hsmooth j
    V opV atV inReg hball hschur hbounds hjets hassemble mkGoal

theorem paid_room_neighborhood_core_eq
    {E Y W I : Type*}
    [nE : NormedAddCommGroup E] [NormedSpace ℝ E]
    (tE : TopologicalSpace E) (htE : tE = nE.toUniformSpace.toTopologicalSpace)
    [lcE : @LocallyCompactSpace E tE]
    [Fintype I] [TopologicalSpace Y] [TopologicalSpace W]
    (strip : W → E) (hstrip : @Continuous W E _ tE strip) (w0 : W)
    (proj : W → Y) (y : Y) (hit : proj w0 = y)
    (hopen : ∀ t ∈ 𝓝 w0, proj '' t ∈ 𝓝 (proj w0))
    (F : E → I → CubicStructuredTarget)
    (reg : Set E) (opReg : @IsOpen E tE reg) (h0 : strip w0 ∈ reg)
    (hsmooth : ContDiffOn ℝ ∞ F reg) (j : I)
    (V : Set E) (opV : @IsOpen E tE V) (atV : strip w0 ∈ V) (inReg : V ⊆ reg)
    (hball : ∃ (v : Fin 96 → ℝ) (r : ℝ), 0 < r ∧ Metric.closedBall (F (strip w0) j) r ⊆ gaussianSuccessWindow v) :
    ∃ (O : Set Y) (K : Set E) (v : Fin 96 → ℝ) (r : ℝ),
      IsOpen O ∧ y ∈ O ∧ 0 < r ∧ @IsCompact E tE K ∧ K ⊆ reg ∧
      (∀ w ∈ K, w ∈ V ∧ ∀ a₀ : ℝ, Metric.closedBall (F w j) (min a₀ (r / 2)) ⊆ gaussianSuccessWindow v) ∧
      (∀ y' ∈ O, ∃ w : W, strip w ∈ K ∧ proj w = y') := by
  subst htE
  obtain ⟨v, r, hr, all⟩ := hball
  obtain ⟨O, K, op, member, kc, ks, inside, cover⟩ :=
    paid_room_contDiff_core strip hstrip w0 proj y hit hopen F reg opReg h0 hsmooth j V opV atV inReg hr
  exact ⟨O, K, v, r, op, member, hr, kc, ks,
    fun w hw => ⟨(inside w hw).1, fun a₀ => paid_room_ball_transfer all (inside w hw).2⟩, cover⟩

end PaidRoomCore

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end StressFiberNorms
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "SiteAt" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (SiteAt P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)

attribute [local irreducible]
  MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap
  MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.movingGaussianMatrices
  materialPencilRead
  SmallEndpoint.weak
  NativePhysicalSprayAt
  originalIntegerHeld terminalSolvedScalars

theorem paid_room_target_eq
    {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {q : Parameter} {sign : ℝ}
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)}
    {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)}
    {piv : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) piv (P.cubicBeta (SiteAt P q a))
      (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm F)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := IM) f (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (w0 : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (j : Fin (n / (17 * 96))) :
    P.continuedGaussianTarget b q a ha imm names basis coords L.u L.right L.left (w0.1.val, w0.2) j =
      pairStructuredReading (L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j) :=
  dite_apply_eq pairStructuredReading
    (fun hx => P.movingGaussianMatrices b q a ha imm names basis coords
      w0.1.val.1 w0.1.val.2 hx (L.u j (w0.1.val, w0.2)) (L.right j (w0.1.val, w0.2)) (L.left j (w0.1.val, w0.2)))
    0 0 w0.1.property

attribute [local irreducible]
  pairStructuredReading
  columnsOfRealImag phaseRowGram physicalReadingForms gaussianSuccessWindow
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices
  MaterialKernelPatch.continuedGaussianTarget

theorem paid_room_ball_for_witness
    {ord : lo ≤ hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
    {imm : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)}
    {q : Parameter} {sign : ℝ}
    {μ : ChartSpace → UnitMark}
    {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
    {a : ChartSpace} {ha : (q,a) ∈ P.rawSource}
    {onto : Surjective (Cmp P q a ha imm)}
    {τ : (Cmp P q a ha imm).ker}
    {plane : Submodule ℝ (Model →L[ℝ] ℝ)}
    {piv : CubicWitnessPivot (Model →L[ℝ] ℝ) ℝ}
    {F : RegularSignedGroupFamily (X := Model →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Label)
      (materialCubicHeld (P.cubicOperator b (SiteAt P q a))) (Cmp P q a ha imm) onto τ sign plane
      (Submodule.span ℝ (Set.range (P.cubicBeta (SiteAt P q a)))) piv (P.cubicBeta (SiteAt P q a))
      (P.cubicMask (SiteAt P q a)) n}
    (L : P.RawSignedProgram b q a ha imm F)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := IM) f (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (w0 : P.rawSource × CubicKernelCoordinates (Cmp P q a ha imm).ker)
    (j : Fin (n / (17 * 96)))
    (rank : 9 ≤ ((phaseRowGram
      (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 0)
                         ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 1))
      (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 0)
                         ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 1))).map Complex.re).rank)
    (ind : ∃ v : Fin 96 → ℝ, LinearIndependent ℝ (fun k =>
      physicalReadingForms
        (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 0)
                           ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).1 1))
        (columnsOfRealImag ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 0)
                           ((L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j).2 1)) k v)) :
    ∃ (v : Fin 96 → ℝ) (rad : ℝ), 0 < rad ∧
      Metric.closedBall
        (P.continuedGaussianTarget b q a ha imm names basis coords L.u L.right L.left (w0.1.val, w0.2) j) rad
        ⊆ gaussianSuccessWindow v :=
  gaussianSuccessWindow_ball_of_eq
    (L.gaussianMatrices b P names basis coords (w0.1.val, w0.2) j)
    (paid_room_target_eq b «D» raw z m ρ sf θ d ds ε δ C code L names basis coords w0 j)
    rank ind

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
