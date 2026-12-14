import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

/-! Price the two original covectors before any state, scale or
draw is supplied. The allowed variation is half the original guard
radius, so closure of a possibly nonclosed set of anchors is harmless. -/

noncomputable section
open Set Metric Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal
namespace CriticalEmbedding.SignedPencils.P04
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem protected_tube {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {anchors : Set X} (compact : IsCompact (closure anchors))
    {r : ℝ} (pos : 0 < r) :
    ∃ H : Set X, IsCompact H ∧
      (∀ z ∈ anchors, ∀ w : X, dist w z ≤ r/2 → w ∈ H) ∧
      ∀ w ∈ H, ∃ z ∈ anchors, dist w z ≤ r := by
  let F : X × X → X := fun p => p.1+p.2
  refine ⟨F '' (closure anchors ×ˢ closedBall 0 (r/2)),
    (compact.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd),?_,?_⟩
  · intro z hz w hw
    refine ⟨(z,w-z),⟨subset_closure hz,?_⟩,?_⟩
    · simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hw
    · change z + (w-z) = w
      abel
  · rintro _ ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    obtain ⟨z,hz,near⟩ := mem_closure_iff.mp hs (r/2) (half_pos pos)
    refine ⟨z,hz,(dist_triangle _ s _).trans ?_⟩
    have half : dist (F (s,u)) s ≤ r/2 := by
      change dist (s+u) s ≤ r/2
      rw [dist_eq_norm,add_sub_cancel_left]
      simpa only [mem_closedBall,dist_zero_right] using hu
    linarith only [half,near]

private theorem compact_shift_price {X Y Z : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    {H : Set X} {L : Set Y} (hH : IsCompact H) (hL : IsCompact L)
    {sectionPoint : X → Y} (center : ContinuousOn sectionPoint H)
    {U : Set (X × Y)} {ρ : ℝ}
    (guard : ∀ w ∈ H, ∀ a ∈ Icc (0:ℝ) ρ, ∀ t ∈ L, (w,sectionPoint w+a • t) ∈ U)
    (right : X × Y → Fin 2 → Z) (smooth : ∀ l, ContinuousOn (fun p => right p l) U) :
    ∃ B > (0:ℝ), ∀ w ∈ H, ∀ a ∈ Icc (0:ℝ) ρ, ∀ t ∈ L, ∀ l,
      ‖right (w,sectionPoint w+a • t) l‖ ≤ B := by
  let box := H ×ˢ (Icc (0:ℝ) ρ ×ˢ L)
  let tube (p : X × (ℝ × Y)) := (p.1,sectionPoint p.1 + p.2.1 • p.2.2)
  have bounded : IsCompact box := hH.prod (isCompact_Icc.prod hL)
  have shift : ContinuousOn (fun p : X × (ℝ × Y) => sectionPoint p.1) box :=
    center.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have cont : ContinuousOn tube box := continuous_fst.continuousOn.prodMk
    (shift.add (((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd)).continuousOn))
  have inside : MapsTo tube box U :=
    fun p hp => guard p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  have regular : ContinuousOn (fun t => right (tube t)) box :=
    continuousOn_pi.mpr fun l => (smooth l).comp cont inside
  obtain ⟨B,bound⟩ := bounded.exists_bound_of_continuousOn regular
  refine ⟨|B|+1,by positivity,?_⟩
  intro w hw a ha t ht l
  exact (norm_le_pi_norm _ l).trans ((bound (w,a,t) ⟨hw,ha,ht⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

variable {V S N P K A ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Shape" => S →L[ℝ] N
local notation "Jet" => V →L[ℝ] S →L[ℝ] N
local notation "Host" => A × (Shape × Jet)

/-- No smooth extension of either covector is used. The estimate,
null equations and nonzero frequency refer to the actual angular
argument in the original guard, uniformly down to radius zero. -/
theorem NativeMarkedCell.prepaid_native_right {r : ℕ}
    (c : NativeMarkedCell r A P V S N ι) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V)
    {C₀ : Shape} {D₀ : Jet} (s : NativeCubicCenter r j metric e C₀ D₀ P K κ)
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)}
    {anchors : Set Host} (compact : IsCompact (closure anchors)) (body : IsCompact L)
    (smooth : c.smoothOnGuard) {ρ : ℝ} (pos : 0 < ρ) (cap : ρ ≤ c.scale)
    (works : ∀ z ∈ anchors, ∀ w : Host, dist w z ≤ ρ → c.works j metric e s μ L w) :
    ∃ right > (0:ℝ), ∀ z ∈ anchors, ∀ w : Host, dist w z ≤ ρ/2 →
      ∀ a ∈ Icc (0:ℝ) ρ, ∀ θ ∈ L,
      let p := (w,c.sectionPoint w + a • θ)
      let ξ := s.chart (1,c.angle p)
      p ∈ c.guard ∧ ξ ≠ 0 ∧ (∀ l, ‖c.right p l‖ ≤ right) ∧
      NativePhysicalSampleAt j metric e w.2.1 w.2.2 ξ (c.right p) (c.left p) (c.hessian p) := by
  letI : NormedAddCommGroup (S →L[ℝ] N) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (V →L[ℝ] S →L[ℝ] N) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (Shape × Jet) := @Prod.normedAddCommGroup Shape Jet _ _
  letI : NormedAddCommGroup Host := @Prod.normedAddCommGroup A (Shape × Jet) _ _
  obtain ⟨H,hH,shield,cover⟩ := protected_tube compact pos
  have active (w : Host) (hw : w ∈ H) : c.works j metric e s μ L w := by
    obtain ⟨z,hz,near⟩ := cover w hw
    exact works z hz w near
  have center : ContinuousOn c.sectionPoint H :=
    fun w hw => (active w hw).2.1.continuousAt.continuousWithinAt
  have guard (w : Host) (hw : w ∈ H) (a : ℝ) (ha : a ∈ Icc 0 ρ) (t) (ht : t ∈ L) :
      (w,c.sectionPoint w + a • t) ∈ c.guard := by
    rcases eq_or_lt_of_le ha.1 with zero|positive
    · subst a
      simpa only [zero_smul,add_zero] using (active w hw).1
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := active w hw
      exact (fiber a positive (ha.2.trans cap)).1 ht
  obtain ⟨B,bp,bound⟩ := compact_shift_price hH body center guard c.right
    (fun l => (smooth.1 l).continuousOn)
  refine ⟨B,bp,?_⟩
  intro z hz w hw a ha θ hθ p ξ
  have inside := shield z hz w hw
  have valid : p ∈ c.guard := guard w inside a ha θ hθ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,physical,_,_⟩ := active w inside
  refine ⟨valid,?_,?_,(physical p valid).1⟩
  · intro h
    have eq : ((1:ℝ),c.angle p) = 0 := s.chart.injective (h.trans (map_zero s.chart).symm)
    exact one_ne_zero (congrArg Prod.fst eq)
  · exact bound w inside a ha θ hθ

#print axioms NativeMarkedCell.prepaid_native_right
end CriticalEmbedding.SignedPencils.P04
