import CriticalEmbedding.Convergence.PhysicalNormalMeanJets

/-! Price the placed material field directly through its metric row section.
The section and its frame are the same ones used in the material germ.
A norm cap on any right inverse suffices; no higher derivatives of the
chosen inverse are charged to the caller. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

set_option quotPrecheck false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

local notation "V" => CriticalEmbedding.E h
local notation "Y" => CriticalEmbedding.E (criticalDim n)

section FreshAggregateSection

/-- Compact graph, not a chosen field of inverses. Projection to the row
coordinate loses no point, including at the empty-dimensional edge. -/
theorem fresh_rows_section_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (J : ℕ) (B K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Pos) (Ω : Set X) (row : X → S →L[ℝ] V),
    IsOpen Ω → ContDiffOn ℝ ∞ row Ω → WeightedJetBound J d Ω row B →
    (∀ x ∈ Ω, ∃ R : V →L[ℝ] S,
      (row x).comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ K) →
    ForcingJet J d Ω Ω (fun x => metricRowRightInverse met (row x)) C := by
  classical
  let G := {p : (S →L[ℝ] V) × (V →L[ℝ] S) | p.1.comp p.2 = ContinuousLinearMap.id ℝ V}
  have closed : IsClosed G := by
    unfold G
    apply isClosed_eq _ continuous_const
    exact continuous_fst.clm_comp continuous_snd
  let T := Prod.fst '' ((Metric.closedBall (0 : S →L[ℝ] V) B ×ˢ
      Metric.closedBall (0 : V →L[ℝ] S) K) ∩ G)
  have compact : IsCompact T :=
    (((isCompact_closedBall (0 : S →L[ℝ] V) B).prod
      (isCompact_closedBall (0 : V →L[ℝ] S) K)).inter_right closed).image continuous_fst
  let sec : (S →L[ℝ] V) → (V →L[ℝ] S) := metricRowRightInverse met
  have smooth (A : S →L[ℝ] V) (ha : A ∈ T) : ContDiffAt ℝ ∞ sec A := by
    have onto : Surjective A := by
      obtain ⟨⟨R,U⟩,⟨_,hu⟩,hr⟩ := ha
      change R = A at hr
      change R.comp U = ContinuousLinearMap.id ℝ V at hu
      rw [hr] at hu
      intro x
      exact ⟨U x, congrArg (fun L : V →L[ℝ] V => L x) hu⟩
    have transposed : ContDiffAt ℝ ∞ (metricRowTranspose : (S →L[ℝ] V) → _) A :=
      contDiff_metricRowTranspose.contDiffAt
    have gram : ContDiffAt ℝ ∞ (metricRowGram met : (S →L[ℝ] V) → _) A := by
      change ContDiffAt ℝ ∞ (fun R : S →L[ℝ] V =>
        R.comp (met.symm.toContinuousLinearMap.comp (metricRowTranspose R))) A
      exact contDiffAt_id.clm_comp (contDiffAt_const.clm_comp transposed)
    have inv : ContDiffAt ℝ ∞ (fun R : S →L[ℝ] V => (metricRowGram met R).inverse) A :=
      ((metricRowGram_isInvertible met positive A onto).contDiffAt_map_inverse (n := ∞)).comp A gram
    change ContDiffAt ℝ ∞ (fun R : S →L[ℝ] V =>
      met.symm.toContinuousLinearMap.comp
        ((metricRowTranspose R).comp (metricRowGram met R).inverse)) A
    exact contDiffAt_const.clm_comp (transposed.clm_comp inv)
  have bound (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ R ∈ T, ‖iteratedFDeriv ℝ k sec R‖ ≤ A := by
    let jet := iteratedFDeriv ℝ k sec
    have reg : ContinuousOn jet T :=
      fun R hR => ((smooth R hR).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    have sc : ContinuousOn (fun R => ‖jet R‖) T := by
      with_unfolding_all
        exact ContinuousOn.norm (f := jet) (s := T) reg
    obtain ⟨c,lim⟩ := compact.bddAbove_image (f := fun R => ‖jet R‖) sc
    exact ⟨max 0 c,le_max_left _ _,fun R hR => (lim ⟨R,hR,rfl⟩).trans (le_max_right _ _)⟩
  choose a nn paid using bound
  let price := ∑ k ∈ Finset.range (J+1), a k
  have nonneg : 0 ≤ price := Finset.sum_nonneg (fun k _ => nn k)
  obtain ⟨C,hC,buy⟩ :=
    ForcingJet.exists_weighted_composition_price (n:=n) sec J price B nonneg
  refine ⟨C,hC,?_⟩
  intro d Ω row ho hr jets inverse
  have included (x) (hx : x ∈ Ω) : row x ∈ T := by
    obtain ⟨R,right,fee⟩ := inverse x hx
    refine ⟨(row x,R),⟨⟨?_,?_⟩,right⟩,rfl⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,pow_zero,one_mul,
        norm_iteratedFDeriv_zero] using jets.2 0 (Nat.zero_le J) x hx
    · simpa only [Metric.mem_closedBall,dist_zero_right] using fee
  apply buy d Ω Ω row ho Subset.rfl hr
  · exact fun x hx => ((smooth _ (included x hx)).comp x
      (hr.contDiffAt (ho.mem_nhds hx))).contDiffWithinAt
  · exact fun k _ hk => jets.2 k hk
  intro x hx
  exact ⟨smooth _ (included x hx),fun k hk => (paid k _ (included x hx)).trans
    (Finset.single_le_sum (fun m _ => nn m) (Finset.mem_range.mpr (by omega)))⟩

#print axioms fresh_rows_section_price

/-- The germ is evaluated in precisely the observer chart used in
the packet, with its original frame. The signed input is already scaled by
the native grade. No derivative of a local right-inverse choice is needed. -/
theorem fresh_germ_native_price
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
    (B K : ℝ) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (site : Site) (o : L) (N : NormalMeanChart S h site.G (site.chart o) site.slope)
      (P : QuarticMeanField n M) (j : ℕ) (d : Pos) (force : X → StrongDual ℝ S) (Q : ℝ),
      N.metric = (fun _ => met) →
      WeightedJetBound (J+1) d N.domain N.row B →
      WeightedJetBound (J+1) d N.domain N.frame 2 →
      (∀ x ∈ N.domain, ∃ R : V →L[ℝ] S,
        (N.row x).comp R = ContinuousLinearMap.id ℝ V ∧ ‖R‖ ≤ K) →
      ForcingJet (J+1) d N.domain N.domain (fun z => (d:ℝ)^j • force z) Q →
      (∀ z ∈ N.domain,
        P.field ∘ ((site.chart o).symm : X → M) =ᶠ[𝓝 z] fun y =>
          N.frame y ((InnerProductSpace.toDual ℝ V).symm
            ((-1/2:ℝ) • metricRowCoefficient (N.metric y) (N.row y) (force y)))) →
      (∀ z ∈ N.domain, ‖P.field ((site.chart o).symm z)‖ ≤ C*Q/(d:ℝ)^j) ∧
      ForcingJet J d N.domain N.domain
        (fderiv ℝ (P.field ∘ ((site.chart o).symm : X → M))) (C*Q/(d:ℝ)^(j+1)) := by
  obtain ⟨U,hU,sectionPrice⟩ :=
    fresh_rows_section_price (n:=n) (h:=h) met positive (J+1) B K
  let sharp : StrongDual ℝ V →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (2:ℝ)^(J+1)*2*(‖sharp‖*(|(-1/2:ℝ)| *((2:ℝ)^(J+1)*U)))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro site o N P j d force Q same rows fr ri paid germ
  have ho := N.openDomain
  have Uinv := sectionPrice d N.domain N.row ho N.rowSmooth rows ri
  have frame : ForcingJet (J+1) d N.domain N.domain N.frame 2 :=
    ⟨N.frameSmooth,N.frameSmooth.of_le (by simp),fr⟩
  have gain : 0 < (d:ℝ)^j := pow_pos d.property j
  have raw : ForcingJet (J+1) d N.domain N.domain force (Q/(d:ℝ)^j) := by
    have g := ForcingJet.scale ho Subset.rfl (((d:ℝ)^j)⁻¹) paid
    rw [abs_of_pos (inv_pos.mpr gain),mul_comm (((d:ℝ)^j)⁻¹) Q,← div_eq_mul_inv] at g
    apply ForcingJet.congr ho Subset.rfl g
    intro x _
    change force x = ((d:ℝ)^j)⁻¹ • ((d:ℝ)^j • force x)
    rw [smul_smul,inv_mul_cancel₀ gain.ne',one_smul]
  have c := ForcingJet.bilinear ho Subset.rfl (ContinuousLinearMap.compL ℝ V S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ V S ℝ) raw Uinv
  have half := ForcingJet.scale ho Subset.rfl (-1/2:ℝ) c
  have coeff := ForcingJet.linear ho Subset.rfl sharp half
  have value := ForcingJet.bilinear ho Subset.rfl (ContinuousLinearMap.id ℝ (V →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le frame coeff
  have unit : (2:ℝ)^(J+1)*2*(‖sharp‖*(|(-1/2:ℝ)| *((2:ℝ)^(J+1)*(Q/(d:ℝ)^j)*U))) =
      C*Q/(d:ℝ)^j := by dsimp only [C]; ring
  rw [unit] at value
  let f := P.field ∘ ((site.chart o).symm : X → M)
  have position : ForcingJet (J+1) d N.domain N.domain f (C*Q/(d:ℝ)^j) := by
    apply ForcingJet.congr ho Subset.rfl value
    intro z hz
    have g := (germ z hz).eq_of_nhds
    rw [same] at g
    exact g
  constructor
  · intro z hz
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,f,Function.comp_apply] using
      position.budget.2.2 0 (Nat.zero_le _) z hz
  apply ForcingJet.derivative ho position.smooth
    (div_nonneg (mul_nonneg hC paid.budget.2.1) (pow_nonneg d.property.le _))
  intro k hk z hz
  have p := position.budget.2.2 (k+1) (Nat.succ_le_succ hk) z hz
  rw [pow_succ] at p
  have cancel : C*Q/(d:ℝ)^(j+1) = (C*Q/(d:ℝ)^j)/(d:ℝ) := by
    rw [pow_succ]
    field_simp [d.property.ne']
  rw [cancel,le_div_iff₀ d.property,mul_right_comm]
  exact p

#print axioms fresh_germ_native_price

end FreshAggregateSection
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
