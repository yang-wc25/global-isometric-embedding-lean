import CriticalEmbedding.SignedPencils.P04.MarkedNativeStressMargin
import CriticalEmbedding.SignedPencils.P04.NativeHaarCorrections

/-! # A single signed tolerance on the full compact sampling support -/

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

private abbrev sampledShapeJetMetric : PseudoMetricSpace (Shape × Jet) :=
  @Prod.pseudoMetricSpaceMax Shape Jet ContinuousLinearMap.toPseudoMetricSpace
    ContinuousLinearMap.toPseudoMetricSpace

def NativeMarkedCell.sampledStress {r : ℕ} (c : NativeMarkedCell r A P V S N ι)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (chart : (ℝ × P) ≃L[ℝ] Cov)
    (v : Raw) (σ : S) (sg a : ℝ) (t : NativeMarkSource r c.d) : ℝ :=
  let u := chart (1,c.angle (v,c.sectionPoint v + a • t))
  sg * mixedStressCovector j u u σ

/-- On the prescribed compact Haar support all sampled angular points
retain the same strict physical stress sign. The underlying frames and
Hessian are the ones used for the Gaussian and the original Haar law. -/
theorem exists_smooth_native_sampled_stress_window {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C : Shape) (D : Jet) (s : NativeCubicCenter r j metric e C D P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N ι, 0 < c.constant ∧ IsOpen c.guard ∧ c.smoothOnGuard ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ c.scale ∧
      ∀ y ∈ Metric.ball (((x,(C,D)):Raw),((s.stress:S),s.sign)) η,
        c.works j metric e s (μ c.d) (L c.d) y.1 ∧
        ∀ a : ℝ, 0 ≤ a → a ≤ η → ∀ t ∈ L c.d, η < c.sampledStress j s.chart y.1 y.2.1 y.2.2 a t := by
  obtain ⟨c,hscale,hc,hG,hsmooth,δ,m,hδ,hm',hworks⟩ :=
    exists_smooth_native_marked_stress_ball hr j metric hm e hdim C D s g x base hbase μ haar L hL
  let o : Raw := (x,(C,D))
  let y₀ := (o,((s.stress:S),s.sign))
  let Y := Raw × (S × ℝ)
  letI : PseudoMetricSpace (Shape × Jet) := sampledShapeJetMetric (V := V) (S := S) (N := N)
  letI : PseudoMetricSpace Raw := Prod.pseudoMetricSpaceMax
  letI : PseudoMetricSpace Y := Prod.pseudoMetricSpaceMax
  letI : PseudoMetricSpace (Y × ℝ) := Prod.pseudoMetricSpaceMax
  let Z := NativeMarkSource r c.d
  let Dom := (Y × ℝ) × Z
  let v := fun z : Dom => z.1.1.1
  let σ := fun z : Dom => z.1.1.2.1
  let sg := fun z : Dom => z.1.1.2.2
  let a := fun z : Dom => z.1.2
  let zsample := fun z : Dom => (v z,c.sectionPoint (v z) + a z • z.2)
  let u := fun z : Dom => s.chart (1,c.angle (zsample z))
  let F := fun z : Dom => c.sampledStress j s.chart (v z) (σ z) (sg z) (a z) z.2
  let good := {z : Dom | m < F z}
  obtain ⟨hphys,h₀⟩ := hworks y₀ (Metric.mem_ball_self hδ)
  obtain ⟨_,hz,_,_,_,_,_,_,_,_,ha,_,_,_⟩ := hphys
  have hreg (t : Z) : ContinuousAt F ((y₀,0),t) := by
    let o' : Dom := ((y₀,0),t)
    have hv : Continuous v := continuous_fst.comp (continuous_fst.comp continuous_fst)
    have he : zsample o' = (o,c.sectionPoint o) := by simp only [zsample,v,a,o',y₀,zero_smul,add_zero]
    have hsection : ContinuousAt (fun z : Dom => c.sectionPoint (v z)) o' :=
      ContinuousAt.comp (f := v) (g := c.sectionPoint) hz.continuousAt (hv.continuousAt (x := o'))
    have hsamp : ContinuousAt zsample o' := hv.continuousAt.prodMk
      (hsection.add (((continuous_snd.comp continuous_fst).continuousAt).smul continuous_snd.continuousAt))
    have hφ : ContinuousAt c.angle (zsample o') := by rw [he]; exact ha.continuousAt
    have hangle : ContinuousAt (fun z : Dom => c.angle (zsample z)) o' :=
      ContinuousAt.comp (f := zsample) (g := c.angle) hφ hsamp
    have hu : ContinuousAt u o' :=
      ContinuousAt.comp (f := fun z : Dom => ((1 : ℝ),c.angle (zsample z))) (g := ⇑s.chart)
        s.chart.continuous.continuousAt (continuousAt_const.prodMk hangle)
    have hs' : Continuous sg := continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have hσ : Continuous σ := continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
    exact hs'.continuousAt.mul (((ContinuousAt.comp (f := u) (g := ⇑(ambientMixedAngularPencil j))
      (ambientMixedAngularPencil j).continuous.continuousAt hu).clm_apply hu).clm_apply hσ.continuousAt)
  have good₀ (t : L c.d) : good ∈ 𝓝 ((y₀,0),(t:Z)) :=
    (hreg t).eventually (isOpen_Ioi.mem_nhds (by simpa only [Set.mem_Ioi,F,NativeMarkedCell.sampledStress,NativeMarkedCell.stressValue,
      v,σ,sg,a,y₀,zero_smul,add_zero] using h₀))
  have hnb := uniform_state_on_compact_marks (y₀,(0:ℝ)) (L c.d) (hL c.d) good good₀
  let states : Set (Y × ℝ) := {p | ∀ t : L c.d, (p,(t:Z)) ∈ good}
  have ball : ∃ ε > 0, Metric.ball (y₀,(0:ℝ)) ε ⊆ states := by
    apply (Metric.mem_nhds_iff (x := (y₀,(0:ℝ))) (s := states)).mp
    with_unfolding_all exact hnb
  obtain ⟨ε,hε,hball⟩ := ball
  let η := min δ (min (ε/2) (min m c.scale))
  have hη : 0 < η := lt_min hδ (lt_min (half_pos hε) (lt_min hm' hscale))
  have hδ' : η ≤ δ := min_le_left _ _
  have he' : η ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm'' : η ≤ min m c.scale := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,hG,hsmooth,η,hη,hm''.trans (min_le_right _ _),?_⟩
  intro y hy
  refine ⟨(hworks y (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le hδ'))).1,?_⟩
  intro b hb hbη t ht
  have hnear : (y,b) ∈ Metric.ball (y₀,(0:ℝ)) ε := by
    apply Metric.mem_ball.mpr
    change max (dist y y₀) (dist b 0) < ε
    have hdist : dist b 0 ≤ η := by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hb] using hbη
    exact (max_le (Metric.mem_ball.mp hy).le hdist).trans_lt (he'.trans_lt (half_lt_self hε))
  exact (hm''.trans (min_le_left _ _)).trans_lt (hball hnear ⟨t,ht⟩)

/-- The signed sampling window uses the same cell and source after
forgetting its additional joint smoothness conclusion. -/
theorem exists_native_sampled_stress_window {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (C : Shape) (D : Jet) (s : NativeCubicCenter r j metric e C D P K κ)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (x : A) (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : ∀ d, Measure (NativeMarkSource r d)) (haar : ∀ d, (μ d).IsAddHaarMeasure)
    (L : ∀ d, Set (NativeMarkSource r d)) (hL : ∀ d, IsCompact (L d)) :
    ∃ c : NativeMarkedCell r A P V S N ι, 0 < c.constant ∧ IsOpen c.guard ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ c.scale ∧
      ∀ y ∈ Metric.ball (((x,(C,D)):Raw),((s.stress:S),s.sign)) η,
        c.works j metric e s (μ c.d) (L c.d) y.1 ∧
        ∀ a : ℝ, 0 ≤ a → a ≤ η → ∀ t ∈ L c.d, η < c.sampledStress j s.chart y.1 y.2.1 y.2.2 a t := by
  obtain ⟨c,hconstant,hguard,_,η,hη,hscale,hworks⟩ :=
    exists_smooth_native_sampled_stress_window hr j metric hm e hdim C D s g x base hbase μ haar L hL
  exact ⟨c,hconstant,hguard,η,hη,hscale,hworks⟩

/-- A finite material cover on which every admissible compact-source
sample has the prescribed stress sign. The Gaussian correction applies
almost everywhere by `NativeMarkedCell.haar_samples_have_gaussian_correction`
at precisely the same material parameter and with precisely this Hessian. -/
def NativeSignedSamplingCover (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (B : Set A) (C₀ : A → Shape) (D₀ : A → Jet) (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (L : B → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
    ∃ l : B → StrongDual ℝ Cov, ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker V S N ι,
      ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : Jet, ‖D-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D)) ∧
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ t ∈ L i.val (c i).d,
              ρ < (c i).sampledStress j (s i.val).chart (p,(C,D)) σ a scale t

/-- The finite signed source retains smoothness of its actual frames,
Hessian and angular map on each original guard. -/
def SmoothNativeSignedSamplingCover (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (B : Set A) (C₀ : A → Shape) (D₀ : A → Jet) (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (L : B → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
    ∃ l : B → StrongDual ℝ Cov, ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker V S N ι,
      ∃ U : centers → Set B, ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : Jet, ‖D-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D)) ∧
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ t ∈ L i.val (c i).d,
              ρ < (c i).sampledStress j (s i.val).chart (p,(C,D)) σ a scale t

/-- Forget regularity without choosing new charts, stresses, source
measures, compact supports or tolerance. -/
theorem SmoothNativeSignedSamplingCover.toNativeSignedSamplingCover
    {j : S ≃ₗ[ℝ] SymmetricSquare V} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis ι ℝ V} {B : Set A} {C₀ : A → Shape} {D₀ : A → Jet}
    {τ : ∀ x, (C₀ x).ker} {sg : A → ℝ}
    {μ : B → ∀ d, Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d, Set (NativeMarkSource 96 d)}
    (h : SmoothNativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L) :
    NativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L := by
  obtain ⟨l,s,hmark,centers,c,U,ρ,hρ,hcover,hcell⟩ := h
  refine ⟨l,s,hmark,centers,c,U,ρ,hρ,hcover,?_⟩
  intro i
  obtain ⟨hU,hi,hscale,hconstant,hguard,_,hworks⟩ := hcell i
  exact ⟨hU,hi,hscale,hconstant,hguard,hworks⟩

theorem compact_smooth_native_sampled_stress_cover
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
    SmoothNativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L := by
  classical
  letI : PseudoMetricSpace (Shape × Jet) := sampledShapeJetMetric (V := V) (S := S) (N := N)
  letI : PseudoMetricSpace Raw := Prod.pseudoMetricSpaceMax
  letI : PseudoMetricSpace (Raw × (S × ℝ)) := Prod.pseudoMetricSpaceMax
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose l s hτ hsg _ _ using fun x : B =>
    InstalledCubicSuccess.exists_native_cubic_center j metric e (C₀ x) (D₀ x) hdim (τ x) (sg x) (elect x x.property)
  choose c hconst hguard hsmooth δ hδ hscale hwork using fun x : B =>
    exists_smooth_native_sampled_stress_window (by decide) j metric hm e hdim (C₀ x) (D₀ x) (s x) g x.val base hbase (μ x) (haar x) (L x) (hL x)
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
  obtain ⟨ρ,hρ,hfloor⟩ := positive_floor_on_finset (fun x => δ x/2) (fun x => half_pos (hδ x)) t
  refine ⟨l,s,(fun x => ⟨hτ x,hsg x⟩),t,(fun i => c i.val),(fun i => W i.val),ρ,hρ,?_,?_⟩
  · intro z
    obtain ⟨x,h⟩ := mem_iUnion.mp (ht' (mem_univ z))
    obtain ⟨hxt,hw⟩ := mem_iUnion.mp h
    exact ⟨⟨x,hxt⟩,hw⟩
  · intro i
    let x := i.val
    have hsmall : ρ ≤ δ x/2 := hfloor x i.property
    have hδx : ρ ≤ δ x := hsmall.trans (half_le_self (hδ x).le)
    refine ⟨hopen _,hx _,hδx.trans (hscale x),hconst _,hguard _,hsmooth _,?_⟩
    intro z hz p hp C hC D hD σ hσ a ha
    let y : T := ((p,(C,D)),(σ,a))
    have hdist : dist y (nom z) ≤ ρ := by
      change max (max (dist p (z:A)) (max (dist C (C₀ z)) (dist D (D₀ z)))) (max (dist σ (τ z:S)) (dist a (sg z))) ≤ ρ
      have jetDist : dist D (D₀ z) ≤ ρ := by
        with_unfolding_all
          calc
            dist D (D₀ z) = ‖D-D₀ z‖ :=
              @dist_eq_norm (V →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup D (D₀ z)
            _ ≤ ρ := hD
      exact max_le (max_le hp (max_le (by simpa only [dist_eq_norm] using hC) jetDist))
        (max_le (by simpa only [dist_eq_norm] using hσ) (by simpa only [Real.dist_eq] using ha))
    have hz' : dist (nom z) (nom x) < δ x/2 := Metric.mem_ball.mp hz
    have hy : y ∈ Metric.ball (nom x) (δ x) := Metric.mem_ball.mpr
      ((dist_triangle y (nom z) (nom x)).trans_lt (by linarith))
    have hcenter : nom x = (((x:A),(C₀ x,D₀ x)),(((s x).stress:S),(s x).sign)) := by
      simp only [nom,hτ,hsg]
    obtain ⟨hphys,hfloor'⟩ := hwork x y (hcenter ▸ hy)
    exact ⟨hphys,fun a ha hρa t ht => hδx.trans_lt (hfloor' a ha (hρa.trans hδx) t ht)⟩

/-- The original finite signed cover is obtained from its constructed
smooth family by projection. -/
theorem compact_native_sampled_stress_cover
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
    NativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L := by
  exact (compact_smooth_native_sampled_stress_cover j metric hm e hdim B hB C₀ D₀ hc hd
    τ sg ht hs elect g base hbase μ haar L hL).toNativeSignedSamplingCover

section PricedSignedCover

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {W Y : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace Y] [ChartedSpace W Y] [IsManifold 𝓘(ℝ,W) ∞ Y]

local notation "JetW" => W →L[ℝ] Shape
local notation "RawW" => A × (Shape × JetW)

/-- The original signed sampling cover together with one bound for the fixed sections
of all radial mixed pencils on its cells. The strict sign uses the cover tolerance,
and the section estimate holds up to each cell's own sampling scale. -/
def PricedSmoothNativeSignedSamplingCover (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ W) (B : Set A) (C₀ : A → Shape) (D₀ : A → JetW) (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (L : B → ∀ d, Set (NativeMarkSource 96 d)) : Prop :=
    ∃ l : B → StrongDual ℝ (StrongDual ℝ W), ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker W S N ι,
      ∃ U : centers → Set B, ∃ ρ price : ℝ, 0 < ρ ∧ 0 < price ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ D : JetW, ‖D-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,D)) ∧
          (∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ t ∈ L i.val (c i).d,
            ρ < (c i).sampledStress j (s i.val).chart (p,(C,D)) σ a scale t) ∧ Function.Surjective C ∧
          ∀ scale ∈ Icc (0 : ℝ) (c i).scale, ∀ t ∈ L i.val (c i).d, ∀ radius : ℝ, 1 ≤ radius →
            ContinuousLinearMap.opNorm (E := StrongDual ℝ C.ker) (F := StrongDual ℝ W) (σ₁₂ := RingHom.id ℝ)
              (mixedStressRangeSection j C (radius • (s i.val).chart
                (1,(c i).angle ((p,(C,D)),(c i).sectionPoint (p,(C,D)) + scale • t)))) ≤ radius⁻¹ * price

theorem PricedSmoothNativeSignedSamplingCover.toSmoothNativeSignedSamplingCover
    {j : S ≃ₗ[ℝ] SymmetricSquare W} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis ι ℝ W} {B : Set A} {C₀ : A → Shape} {D₀ : A → JetW}
    {τ : ∀ x, (C₀ x).ker} {sg : A → ℝ}
    {μ : B → ∀ d, Measure (NativeMarkSource 96 d)} {L : B → ∀ d, Set (NativeMarkSource 96 d)}
    (h : PricedSmoothNativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L) :
    SmoothNativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L := by
  obtain ⟨l,s,hmark,centers,c,U,ρ,_,hρ,_,cover,hcell⟩ := h
  refine ⟨l,s,hmark,centers,c,U,ρ,hρ,cover,?_⟩
  intro i
  obtain ⟨hU,hi,hscale,hconstant,hguard,hsmooth,hraw⟩ := hcell i
  refine ⟨hU,hi,hscale,hconstant,hguard,hsmooth,?_⟩
  intro z hz p hp C hC D hD σ hσ a ha
  have raw := hraw z hz p hp C hC D hD σ hσ a ha
  exact ⟨raw.1,raw.2.1⟩

/-- Price each original signed cell before taking a finite subcover of the joint
material, stress and sign neighborhoods. -/
theorem compact_priced_smooth_native_sampled_stress_cover [FiniteDimensional ℝ A]
    (j : S ≃ₗ[ℝ] SymmetricSquare W) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ W) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ W)
    (B : Set A) (hB : IsCompact B) (C₀ : A → Shape) (D₀ : A → JetW)
    (hc : ContinuousOn C₀ B) (hd : ContinuousOn D₀ B)
    (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ) (ht : ContinuousOn (fun x => ((τ x : (C₀ x).ker) : S)) B) (hs : ContinuousOn sg B)
    (elect : ∀ x ∈ B, InstalledCubicSuccess j metric e (C₀ x) (D₀ x) (τ x) (sg x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,W) ∞ W (TangentSpace 𝓘(ℝ,W) : Y → Type _))
    (base : A → Y) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,W) ∞ base)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (haar : ∀ x d, (μ x d).IsAddHaarMeasure)
    (L : B → ∀ d, Set (NativeMarkSource 96 d)) (hL : ∀ x d, IsCompact (L x d)) :
    PricedSmoothNativeSignedSamplingCover j metric e B C₀ D₀ τ sg μ L := by
  classical
  letI : PseudoMetricSpace (Shape × JetW) := sampledShapeJetMetric (V := W) (S := S) (N := N)
  letI : PseudoMetricSpace RawW := Prod.pseudoMetricSpaceMax
  letI : PseudoMetricSpace (RawW × (S × ℝ)) := Prod.pseudoMetricSpaceMax
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  choose l s hτ hsg _ _ using fun x : B =>
    InstalledCubicSuccess.exists_native_cubic_center j metric e (C₀ x) (D₀ x) hdim (τ x) (sg x) (elect x x.property)
  choose c hconst hguard hsmooth η hη hscale hwork using fun x : B =>
    exists_smooth_native_sampled_stress_window (by decide) j metric hm e hdim (C₀ x) (D₀ x) (s x) g x.val base hbase (μ x) (haar x) (L x) (hL x)
  let o := fun x : B => ((x:A),(C₀ x,D₀ x))
  have rawWorks (x : B) (v : RawW) (hv : v ∈ Metric.ball (o x) (η x)) :
      (c x).works j metric e (s x) (μ x (c x).d) (L x (c x).d) v := by
    let mark : S × ℝ := ((s x).stress,(s x).sign)
    have inside : (v,mark) ∈ Metric.ball (o x,mark) (η x) := by
      change max (dist v (o x)) (dist mark mark) < η x
      rw [dist_self]
      exact max_lt (Metric.mem_ball.mp hv) (hη x)
    exact (hwork x (v,mark) inside).1
  choose rad fee hrad _shrink hfee closed using fun x : B =>
    (c x).exists_closedBall_radial_mixedStressRangeSection_bound j metric e (s x) x.val
      (hL x (c x).d) (hη x) (rawWorks x) (hsmooth x) ((hη x).trans_le (hscale x))
  let width := fun x : B => min (η x) (rad x)
  have positive (x : B) : 0 < width x := lt_min (hη x) (hrad x)
  let nom := fun x : B => (o x,((τ x:S),sg x))
  have cont : Continuous nom := (continuous_subtype_val.prodMk
    ((continuousOn_iff_continuous_restrict.mp hc).prodMk (continuousOn_iff_continuous_restrict.mp hd))).prodMk
    ((continuousOn_iff_continuous_restrict.mp ht).prodMk (continuousOn_iff_continuous_restrict.mp hs))
  let U := fun x : B => nom ⁻¹' Metric.ball (nom x) (width x/2)
  have opened (x : B) : IsOpen (U x) := Metric.isOpen_ball.preimage cont
  have center (x : B) : x ∈ U x := Metric.mem_ball_self (half_pos (positive x))
  obtain ⟨centers, cover⟩ := isCompact_univ.elim_finite_subcover U opened
    (show (univ : Set B) ⊆ ⋃ x, U x from fun x _ => mem_iUnion.mpr ⟨x,center x⟩)
  obtain ⟨ρ,hρ,floor⟩ := positive_floor_on_finset (fun x => width x/2) (fun x => half_pos (positive x)) centers
  let price : ℝ := max 1 (centers.sum fee)
  have fee_le (i : centers) : fee i.val ≤ price :=
    (show fee i.val ≤ centers.sum fee from Finset.single_le_sum (fun x _ => (hfee x).le) i.property).trans
      (le_max_right _ _)
  refine ⟨l,s,(fun x => ⟨hτ x,hsg x⟩),centers,(fun i => c i.val),(fun i => U i.val),ρ,price,hρ,
    zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro z
    obtain ⟨x,hx⟩ := mem_iUnion.mp (cover (mem_univ z))
    obtain ⟨hi,hz⟩ := mem_iUnion.mp hx
    exact ⟨⟨x,hi⟩,hz⟩
  · intro i
    let x := i.val
    have small : ρ ≤ width x/2 := floor x i.property
    have hρη : ρ ≤ η x := (small.trans (half_le_self (positive x).le)).trans (min_le_left _ _)
    refine ⟨opened _,center _,hρη.trans (hscale x),hconst _,hguard _,hsmooth _,?_⟩
    intro z hz p hp C hC D hD σ hσ a ha
    let y : RawW × (S × ℝ) := ((p,(C,D)),(σ,a))
    have hdist : dist y (nom z) ≤ ρ := by
      change max (max (dist p (z:A)) (max (dist C (C₀ z)) (dist D (D₀ z)))) (max (dist σ (τ z:S)) (dist a (sg z))) ≤ ρ
      have jetDist : dist D (D₀ z) ≤ ρ := by
        with_unfolding_all
          calc
            dist D (D₀ z) = ‖D-D₀ z‖ :=
              @dist_eq_norm (W →L[ℝ] S →L[ℝ] N) ContinuousLinearMap.toSeminormedAddCommGroup D (D₀ z)
            _ ≤ ρ := hD
      exact max_le (max_le hp (max_le (by simpa only [dist_eq_norm] using hC) jetDist))
        (max_le (by simpa only [dist_eq_norm] using hσ) (by simpa only [Real.dist_eq] using ha))
    have hz' : dist (nom z) (nom x) < width x/2 := Metric.mem_ball.mp hz
    have near : dist y (nom x) < width x :=
      (dist_triangle y (nom z) (nom x)).trans_lt (by linarith only [hdist,hz',small])
    have hcenter : nom x = (o x,(((s x).stress:S),(s x).sign)) := by simp only [nom,hτ,hsg]
    have signedInside : y ∈ Metric.ball (nom x) (η x) := Metric.mem_ball.mpr (near.trans_le (min_le_left _ _))
    have signed := (hwork x y (hcenter ▸ signedInside)).2
    have projected : dist y.1 (o x) ≤ dist y (nom x) := le_max_left _ _
    have rawInside : y.1 ∈ Metric.closedBall (o x) (rad x) :=
      Metric.mem_closedBall.mpr ((projected.trans near.le).trans (min_le_right _ _))
    obtain ⟨works,onto,bound⟩ := closed x y.1 rawInside
    refine ⟨works,(fun b hb hbρ t ht => hρη.trans_lt (signed b hb (hbρ.trans hρη) t ht)),onto,?_⟩
    intro scale hsize t ht radius hr
    exact (bound scale hsize t ht radius hr).trans
      (mul_le_mul_of_nonneg_left (fee_le i) (inv_nonneg.mpr (zero_le_one.trans hr)))

end PricedSignedCover

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_native_sampled_stress_window

#print axioms CriticalEmbedding.SignedPencils.P04.compact_native_sampled_stress_cover

#print axioms CriticalEmbedding.SignedPencils.P04.exists_smooth_native_sampled_stress_window
#print axioms CriticalEmbedding.SignedPencils.P04.compact_smooth_native_sampled_stress_cover
#print axioms CriticalEmbedding.SignedPencils.P04.PricedSmoothNativeSignedSamplingCover.toSmoothNativeSignedSamplingCover
#print axioms CriticalEmbedding.SignedPencils.P04.compact_priced_smooth_native_sampled_stress_cover
