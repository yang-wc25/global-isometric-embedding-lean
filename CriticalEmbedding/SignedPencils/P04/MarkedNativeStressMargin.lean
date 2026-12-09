import CriticalEmbedding.SignedPencils.P04.GlobalNativeMarkCover

/-! # The prescribed material stress on the continued native Gaussian

Continuity of the elected scalar contraction on the actual joint
material, full shape, derivative, tested stress and sign is used before
nominating the finite cover. Thus a mark can carry its own stress.
-/

noncomputable section
open Set Filter Topology Module MeasureTheory Measure Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace ENNReal

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N A P K M ι κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "Shape" => S →L[ℝ] N
local notation "Jet" => V →L[ℝ] S →L[ℝ] N
local notation "Raw" => A × ((S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N))
local notation "Cov" => StrongDual ℝ V

private abbrev markedRawPseudoMetric : PseudoMetricSpace Raw :=
  @Prod.pseudoMetricSpaceMax A (Shape × Jet) inferInstance
    (@Prod.pseudoMetricSpaceMax Shape Jet ContinuousLinearMap.toPseudoMetricSpace
      ContinuousLinearMap.toPseudoMetricSpace)

def NativeMarkedCell.stressValue {r : ℕ} (c : NativeMarkedCell r A P V S N ι)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (chart : (ℝ × P) ≃L[ℝ] Cov) (v : Raw) (σ : S) (sg : ℝ) : ℝ :=
  let u := chart (1,c.angle (v,c.sectionPoint v))
  sg * mixedStressCovector j u u σ

/-- The complete sampling/correction conclusion and a quantitative signed
margin at every material, shape, derivative, stress and sign in one ball. -/
theorem exists_smooth_native_marked_stress_ball {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C : Shape) (D : Jet) (s : NativeCubicCenter r j metric e C D P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N ι, 0 < c.scale ∧ 0 < c.constant ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧
        ∀ y ∈ Metric.ball (((x,(C,D)):Raw),((s.stress:S),s.sign)) δ,
          c.works j metric e s (μ c.d) (L c.d) y.1 ∧ m < c.stressValue j s.chart y.1 y.2.1 y.2.2 := by
  letI : PseudoMetricSpace Raw := markedRawPseudoMetric (A := A) (V := V) (S := S) (N := N)
  letI : PseudoMetricSpace (Raw × (S × ℝ)) :=
    @Prod.pseudoMetricSpaceMax Raw (S × ℝ) inferInstance inferInstance
  obtain ⟨c,hscale,hc,hG,hsmooth,ρ,hρ,hworks⟩ :=
    exists_smooth_native_marked_cell hr j metric hm e hdim C D s g x base hbase μ haar L hL
  let o : Raw := (x,(C,D))
  let w := (o,c.sectionPoint o)
  let y₀ := (o,((s.stress:S),s.sign))
  have h₀ := hworks o (Metric.mem_ball_self hρ)
  obtain ⟨_,hz,_,_,_,hs,_,_,_,_,ha,_,_,_⟩ := h₀
  let u := fun v : Raw => s.chart (1,c.angle (v,c.sectionPoint v))
  have hangle : ContinuousAt (fun v : Raw => c.angle (v,c.sectionPoint v)) o :=
    ContinuousAt.comp (f := fun v : Raw => (v,c.sectionPoint v)) (g := c.angle)
      ha.continuousAt (continuousAt_id.prodMk hz.continuousAt)
  have hu : ContinuousAt u o :=
    ContinuousAt.comp (f := fun v : Raw => ((1 : ℝ),c.angle (v,c.sectionPoint v))) (g := ⇑s.chart)
      s.chart.continuous.continuousAt (continuousAt_const.prodMk hangle)
  let f := fun y : Raw × (S × ℝ) => c.stressValue j s.chart y.1 y.2.1 y.2.2
  have hsrc : ContinuousAt (fun y : Raw × (S × ℝ) => u y.1) y₀ :=
    ContinuousAt.comp (f := (Prod.fst : Raw × (S × ℝ) → Raw)) (g := u)
      hu (continuous_fst.continuousAt (x := y₀))
  have hf : ContinuousAt f y₀ :=
    (continuous_snd.comp continuous_snd).continuousAt.mul
      (((ContinuousAt.comp (f := fun y : Raw × (S × ℝ) => u y.1) (g := ⇑(ambientMixedAngularPencil j))
        (ambientMixedAngularPencil j).continuous.continuousAt hsrc).clm_apply hsrc).clm_apply
        (continuous_fst.comp continuous_snd).continuousAt)
  have hpos : 0 < f y₀ := by
    change 0 < s.sign * mixedStressCovector j (u o) (u o) (s.stress:S)
    have hkg : rankQKernelGraph C o.2.1 s.stress = (s.stress : S) := by
      change rankQKernelGraph C C s.stress = (s.stress : S)
      simp only [rankQKernelGraph,rankQBlockN_self,ContinuousLinearMap.comp_zero,sub_zero]
      rfl
    rwa [hkg] at hs
  let m := f y₀ / 2
  have hnear : ∀ᶠ y : Raw × (S × ℝ) in 𝓝 y₀, y.1 ∈ Metric.ball o ρ ∧ m < f y :=
    Filter.Eventually.and
      ((continuous_fst.continuousAt (x:=y₀)).eventually (Metric.ball_mem_nhds o hρ))
      (hf.eventually (isOpen_Ioi.mem_nhds (half_lt_self hpos)))
  let good : Set (Raw × (S × ℝ)) := {y | y.1 ∈ Metric.ball o ρ ∧ m < f y}
  have ball : ∃ δ > 0, Metric.ball y₀ δ ⊆ good := by
    apply (Metric.mem_nhds_iff (x := y₀) (s := good)).mp
    with_unfolding_all exact hnear
  obtain ⟨δ,hδ,hball⟩ := ball
  exact ⟨c,hscale,hc,hG,hsmooth,δ,m,hδ,half_pos hpos,fun y hy => ⟨hworks _ (hball hy).1,(hball hy).2⟩⟩

/-- The original stress margin is retained on this same smooth cell. -/
theorem exists_native_marked_stress_ball {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C : Shape) (D : Jet) (s : NativeCubicCenter r j metric e C D P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N ι, 0 < c.scale ∧ 0 < c.constant ∧ IsOpen c.guard ∧
      ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧
        ∀ y ∈ Metric.ball (((x,(C,D)):Raw),((s.stress:S),s.sign)) δ,
          c.works j metric e s (μ c.d) (L c.d) y.1 ∧ m < c.stressValue j s.chart y.1 y.2.1 y.2.2 := by
  obtain ⟨c,hscale,hconstant,hguard,_,δ,m,hδ,hm',hworks⟩ :=
    exists_smooth_native_marked_stress_ball hr j metric hm e hdim C D s g x base hbase μ haar L hL
  exact ⟨c,hscale,hconstant,hguard,δ,m,hδ,hm',hworks⟩

set_option synthInstance.maxHeartbeats 80000 in
/-- Shrink the original native source at each marked stress *before*
taking a finite subcover. The centers may live in different native
coordinate spaces. Both the admissible full-jet tolerance and the signed
stress floor are positive and uniform. -/
theorem elected_native_marked_stress_cover
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → Jet)
    (hc : ContinuousOn C₀ B) (hd : ContinuousOn D₀ B)
    (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ) (ht : ContinuousOn (fun x => ((τ x : (C₀ x).ker) : S)) B) (hs : ContinuousOn sg B)
    (elect : ∀ x ∈ B, InstalledCubicSuccess j metric e (C₀ x) (D₀ x) (τ x) (sg x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    ∃ l : B → StrongDual ℝ Cov, ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker V S N ι,
      ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : Jet, ‖D-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D)) ∧
            ρ < (c i).stressValue j (s i.val).chart (p,(C,D)) σ a := by
  classical
  letI : PseudoMetricSpace Raw := markedRawPseudoMetric (A := A) (V := V) (S := S) (N := N)
  letI : PseudoMetricSpace (Raw × (S × ℝ)) :=
    @Prod.pseudoMetricSpaceMax Raw (S × ℝ) inferInstance inferInstance
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose l s hτ hsg _ _ using fun x : B =>
    InstalledCubicSuccess.exists_native_cubic_center j metric e (C₀ x) (D₀ x) hdim (τ x) (sg x) (elect x x.property)
  choose c hscale hconst hguard δ m hδ hm' hwork using fun x : B =>
    exists_native_marked_stress_ball (by decide) j metric hm e hdim (C₀ x) (D₀ x) (s x) g x.val base hbase (μ x) (haar x) (L x) (hL x)
  let T := Raw × (S × ℝ)
  let nom := fun x : B => (((x:A),(C₀ x,D₀ x)),((τ x:S),sg x))
  have hnom : Continuous nom := (continuous_subtype_val.prodMk
    ((continuousOn_iff_continuous_restrict.mp hc).prodMk (continuousOn_iff_continuous_restrict.mp hd))).prodMk
    ((continuousOn_iff_continuous_restrict.mp ht).prodMk (continuousOn_iff_continuous_restrict.mp hs))
  let W := fun x : B => nom ⁻¹' Metric.ball (nom x) (δ x/2)
  have hopen (x : B) : IsOpen (W x) := Metric.isOpen_ball.preimage hnom
  have hx (x : B) : x ∈ W x := Metric.mem_ball_self (half_pos (hδ x))
  obtain ⟨t,ht'⟩ := isCompact_univ.elim_finite_subcover W hopen
    (show (univ : Set B) ⊆ ⋃ x, W x from fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let f := fun x : B => min (δ x/2) (min (m x) (c x).scale)
  obtain ⟨ρ,hρ,hfloor⟩ := positive_floor_on_finset f
    (fun x => lt_min (half_pos (hδ x)) (lt_min (hm' x) (hscale x))) t
  refine ⟨l,s,(fun x => ⟨hτ x,hsg x⟩),t,(fun i => c i.val),(fun i => W i.val),ρ,hρ,?_,?_⟩
  · intro z
    obtain ⟨x,h⟩ := mem_iUnion.mp (ht' (mem_univ z))
    obtain ⟨hxt,hw⟩ := mem_iUnion.mp h
    exact ⟨⟨x,hxt⟩,hw⟩
  · intro i
    let x := i.val
    have hi := hfloor x i.property
    have hsmall : ρ ≤ δ x/2 := hi.trans (min_le_left _ _)
    have hmin : ρ ≤ min (m x) (c x).scale := hi.trans (min_le_right _ _)
    refine ⟨hopen _,hx _,hmin.trans (min_le_right _ _),hconst _,hguard _,?_⟩
    intro z hz p hp C hC D hD σ hσ a ha
    let y : T := ((p,(C,D)),(σ,a))
    have hdist : dist y (nom z) ≤ ρ := by
      change max (max (dist p (z:A)) (max (dist C (C₀ z)) (dist D (D₀ z)))) (max (dist σ (τ z:S)) (dist a (sg z))) ≤ ρ
      have hD' : dist D (D₀ z) ≤ ρ := by
        with_unfolding_all
          calc
            dist D (D₀ z) = ‖D - D₀ z‖ :=
              @dist_eq_norm (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup D (D₀ z)
            _ ≤ ρ := hD
      exact max_le (max_le hp (max_le (by simpa only [dist_eq_norm] using hC) hD'))
        (max_le (by simpa only [dist_eq_norm] using hσ) (by simpa only [Real.dist_eq] using ha))
    have hz' : dist (nom z) (nom x) < δ x/2 := Metric.mem_ball.mp hz
    have hy : y ∈ Metric.ball (nom x) (δ x) := Metric.mem_ball.mpr
      ((dist_triangle y (nom z) (nom x)).trans_lt (by linarith))
    have hcenter : nom x = (((x:A),(C₀ x,D₀ x)),(((s x).stress:S),(s x).sign)) := by
      simp only [nom,hτ,hsg]
    obtain ⟨hphys,hfloor'⟩ := hwork x y (hcenter ▸ hy)
    exact ⟨hphys,(hmin.trans (min_le_left _ _)).trans_lt hfloor'⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_native_marked_stress_ball
#print axioms CriticalEmbedding.SignedPencils.P04.elected_native_marked_stress_cover

#print axioms CriticalEmbedding.SignedPencils.P04.exists_smooth_native_marked_stress_ball
