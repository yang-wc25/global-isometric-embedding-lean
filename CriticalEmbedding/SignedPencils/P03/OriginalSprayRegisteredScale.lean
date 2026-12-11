import CriticalEmbedding.SignedPencils.P03.OriginalSprayGraphBall

/-! # Registered signed groups from the original two normal-spray readings

Keep the first and second columns of the same global normal spray. The
primitive zero-scale measurements recover its first-column compression in
the actual held frame, while its second column is precisely the velocity.
This supplies the reference raw submersion before the scale is fixed.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule MeasureTheory Manifold GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Stress CriticalEmbedding.NewBatch01 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation CriticalEmbedding.Incidence
open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff MeasureTheory InnerProductSpace BigOperators

private theorem original_readout_compression {k : ℕ} {«ι» Z Y : Type*} [Fintype «ι»]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (J : Z →L[ℝ] (Fin k → ℝ)) (c : «ι» → Fin k → ℝ) (g : «ι» → Y) (row : «ι» → Z →L[ℝ] ℝ)
    (hr : ∀ i x, (row i) x=∑ h, J x h*c i h) :
    registeredColumnCompression J (fun h => ∑ i, c i h • g i) = ∑ i, (row i).smulRight (g i) := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  simp only [registeredColumnCompression,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Finset.smul_sum,smul_smul,hr,Finset.sum_smul]
  exact Finset.sum_comm

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

variable {«ι» E H M EY HY Y Mark : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    [NormedAddCommGroup Mark] [NormedSpace ℝ Mark] [FiniteDimensional ℝ Mark]

variable {n q m s v d p : ℕ} {S F V Reg Lab Donor Copy Z I : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype I]

local notation "Data" => RegisteredMaterialGroupData Reg Lab Donor Copy F V n q m s v d p
local notation "Idx" => Fin (Nat.choose (n+1) 2)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Raw" => RealChartSpace (finrank ℝ («ι» → Col N))

/-- Uniform original spray, comparison of its finite registered columns,
fixed physical scale, then a common original rotation. Only the input
coefficient tests identify the physical leading rows with the original
spray; no reference or perturbed graph derivative is an input. -/
theorem original_spray_elects_registered_groups {J b e l : ℕ}
    (c : ℝ) (hc : 0≤c) (hn : measuredSignedGroupThreshold c hc≤n) (hJ : (J : ℝ)≤c*Real.sqrt (n : ℝ))
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x)) (hπ : ContMDiff IY IM ∞ π)
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hnA : ∀ y i u, A i y u∈normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
      (hnA (slow z) i)).toLinearMap.range))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (B : Z →L[ℝ] V) (hB : Function.Surjective B)
    (coord : ∀ z, normalSpace (I := IM) f (π (slow z)) ≃L[ℝ] V)
    (row : Mark → «ι» → Z →L[ℝ] ℝ) (hdetect : ∀ z∈K, ∀ x : Z, (∀ i, row z i x=0) → x=0)
    (hZ : finrank ℝ Z=n+(n-1)) (hV : finrank ℝ V=n-1) (hdm : finrank ℝ Mark≤n+1+n/20) (hl : l≤n/20) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    ∃ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f (π y), ∃ ρ>0,
      let G := fun z : Raw × Mark => fun i k => (coord z.2)
        ⟨Ω (originalSprayRawDecode «ι» N z.1) (slow z.2) i (r z.2 i k),hΩ _ _ _ _⟩
      ∀ r₀ : ℝ, 0<r₀ → r₀≤ρ →
      ∀ (O : Set (ℝ × (Raw × Mark))), IsOpen O →
        (∀ u∈Metric.closedBall (0 : Raw) r₀, ∀ a∈K, ((0 : ℝ),(u,a))∈O) →
      ∀ (data : ℝ × (Raw × Mark) → Data) (vel : ℝ × (Raw × Mark) → «ι» → V), ContDiffOn ℝ ∞ vel O →
      ∀ (frame : ℝ × (Mark × («ι» → V)) → Z →L[ℝ] PencilStressCoordinates n)
        (read : ℝ → Mark × («ι» → V) → Cov →L[ℝ] (Fin n → ℝ))
        (β : ℝ → Mark × («ι» → V) → I → Cov) (mask : ℝ → Mark × («ι» → V) → I → ℝ)
        (U : Set (Mark × («ι» → V))), IsOpen U → (∀ w∈O, (w.2.2,vel w)∈U) →
        ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U) → (∀ t, ContDiffOn ℝ ∞ (read t) U) →
        (∀ t i, ContDiffOn ℝ ∞ (fun z => β t z i) U) → (∀ t i, ContDiffOn ℝ ∞ (fun z => mask t z i) U) →
        (∀ h : Idx, ContDiffOn ℝ ∞ (fun w => registeredPrimitiveResidual (data w) h) O) →
      ∀ coeff : Raw × Mark → «ι» → Idx → ℝ,
        (∀ z : Raw × Mark, (0,z)∈O →
          vel (0,z)=(fun i => G z i 1) ∧
          (∀ h, registeredPrimitiveResidual (data (0,z)) h = ∑ i, coeff z i h • G z i 0) ∧
          ∀ i x, row z.2 i x = ∑ h, (frame (0,z.2,fun i => G z i 1)) x h * coeff z i h) →
        (∀ u∈Metric.closedBall (0 : Raw) r₀, ∀ a∈K, (supportedKernelRightBlock
          (supportedRankKernelChartOperator B hB (∑ i, (row a i).smulRight (G (u,a) i 0)))).IsInvertible) →
      ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
        let good := fun u : Raw => ∀ a∈K,
          let w := (t,u,a)
          let z := (a,vel w)
          read t z=(terminalCovectorBasis (data w).primal).equivFun.toContinuousLinearEquiv.toContinuousLinearMap →
          (frame (t,z)).range=(data w).held.ker → Function.Injective (frame (t,z)) →
          RegisteredMaterialGroupConclusion (data w) j (β t z) (mask t z) J b e l
        (∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) r₀ → good u) ∧
        ∀ r'>0, ∀ prior : («ι» → Col N) → Prop, (∀ᵐ u : Raw, prior (originalSprayRawDecode «ι» N u)) →
          ∃ u ∈ Metric.ball (0 : Raw) (min r' r₀), prior (originalSprayRawDecode «ι» N u) ∧ good u := by
  classical
  intro Ω
  obtain ⟨hΩ,ρ,hρ,hgraph⟩ := original_spray_graph_closed_ball (V := V) K hK f π R χ A hf hinj hπ hR
    hRs hχ hA hnA henergy slow r hslow hr hlin hplateau hrank
  refine ⟨hΩ,ρ,hρ,?_⟩
  intro G r₀ hpos hsmall O hO hcore data vel hvel frame read β mask U hU himage hframe hread hβ hmask hcol coeff hzero hpiv
  let v₀ := fun z : Raw × Mark => fun i => G z i 1
  let J₀ := fun z : Raw × Mark => frame (0,z.2,v₀ z)
  let c₀ := fun z : Raw × Mark => fun h : Idx => ∑ i, coeff z i h • G z i 0
  let C₀ := fun z : Raw × Mark => ∑ i, (row z.2 i).smulRight (G z i 0)
  have hid (z : Raw × Mark) (hz : (0,z)∈O) : registeredColumnCompression (J₀ z) (c₀ z)=C₀ z :=
    original_readout_compression (J₀ z) (coeff z) (fun i => G z i 0) (row z.2) (hzero z hz).2.2
  have hbase (z : Raw × Mark) (hz : (0,z)∈O) : frame (0,z.2,vel (0,z))=J₀ z ∧
      vel (0,z)=v₀ z ∧ ∀ h, registeredPrimitiveResidual (data (0,z)) h=c₀ z h := by
    obtain ⟨hv,hc',_⟩ := hzero z hz
    exact ⟨congrArg (fun ξ => frame (0,z.2,ξ)) hv,hv,hc'⟩
  have hp (u : Raw) (hu : u∈Metric.closedBall (0 : Raw) r₀) (a : Mark) (ha : a∈K) :
      (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (registeredColumnCompression (J₀ (u,a)) (c₀ (u,a))))).IsInvertible := by
    rw [hid (u,a) (hcore u hu a ha)]
    exact hpiv u hu a ha
  have hs (u : Raw) (hu : u∈Metric.closedBall (0 : Raw) r₀) (a : Mark) (ha : a∈K) : Function.Surjective
      (fderiv ℝ (fun b => (supportedRankKernelGraph B hB (registeredColumnCompression (J₀ (b,a)) (c₀ (b,a))),v₀ (b,a))) u) := by
    have hnear : ∀ᶠ b in 𝓝 u, ((0 : ℝ),(b,a))∈O :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (hO.mem_nhds (hcore u hu a ha))
    have heq : (fun b => (supportedRankKernelGraph B hB (registeredColumnCompression (J₀ (b,a)) (c₀ (b,a))),v₀ (b,a))) =ᶠ[𝓝 u]
        (fun b => (supportedRankKernelGraph B hB (C₀ (b,a)),v₀ (b,a))) := by
      filter_upwards [hnear] with b hb
      rw [hid (b,a) hb]
    rw [heq.fderiv_eq]
    exact hgraph u (Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hu).trans hsmall)) a ha
      (coord a) Z (row a) (hdetect a ha) B hB (hpiv u hu a ha)
  let core := Metric.closedBall (0 : Raw) r₀ ×ˢ K
  have hcompact : IsCompact core := (isCompact_closedBall 0 r₀).prod hK
  let F₁ := fun w : ℝ × (Raw × Mark) => frame (w.1,w.2.2,vel w)
  have hF : ContDiffOn ℝ ∞ F₁ O := hframe.comp
    (contDiff_fst.contDiffOn.prodMk ((contDiff_snd.comp contDiff_snd).contDiffOn.prodMk hvel))
    (fun w hw => ⟨mem_univ _,himage w hw⟩)
  have sliced (t : ℝ) : ContDiffOn ℝ ∞ (fun z => frame (t,z)) U :=
    hframe.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨mem_univ _,hz⟩)
  obtain ⟨δ,hδ,η,hη,«D»,hD,hKD,hm⟩ := registered_primitive_kernel_graph_submersion B hB core hcompact O hO
    (fun z hz => hcore z.1 hz.1 z.2 hz.2) data F₁ vel hF hvel hcol J₀ c₀ v₀ hbase
    (fun z hz => hp z.1 hz.1 z.2 hz.2) (fun z hz => hs z.1 hz.1 z.2 hz.2)
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ good
  obtain ⟨hdom,hΨ,honto⟩ := hm t ht htδ
  have hall := ae_registered_material_group_patches (J := J) (b := b) (e := e) c hc hn hJ j B hB
    (fun z => data (t,z)) (fun z => frame (t,z)) (read t) (β t) (mask t) (fun z => vel (t,z))
    hZ hV hdm U hU (sliced t) (hread t) (hβ t) (hmask t) «D» hD hl (fun z hz => (hdom z hz).2)
    hΨ (fun z hz => (honto z hz).1)
  have hgood : ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) r₀ → good u := by
    filter_upwards [hall] with u hu
    intro hub a ha
    have had : (u,a)∈«D» := hKD ⟨hub,ha⟩
    exact hu a had (himage _ (hdom (u,a) had).1)
  refine ⟨hgood,?_⟩
  intro r' hr' prior hprior
  have hne : (Metric.ball (0 : Raw) (min r' r₀)).Nonempty :=
    ⟨0,Metric.mem_ball_self (lt_min hr' hpos)⟩
  obtain ⟨u,hu,hpu,hgu⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and hgood))
  exact ⟨u,hu,hpu,hgu (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hu).le.trans (min_le_right _ _)))⟩

/-- Simultaneously select the scale and the original rotation for a finite
cover by compact pivot charts. Each chart may use its own stress-fiber
coordinates. Its conditional full-measure property is only needed on its
own raw ball. Earlier full-measure requirements on the true spray persist. -/
theorem finite_registered_spray_chart_election {κ : Type*} [Fintype κ]
    (good : κ → ℝ → Raw → Prop)
    (h : ∀ i, ∃ r>0, ∃ δ>0, ∀ t : ℝ, 0<t → t<δ →
      ∀ᵐ u : Raw, u∈Metric.closedBall (0 : Raw) r → good i t u) :
    ∃ η>0, ∀ t : ℝ, 0<t → t<η → ∀ r'>0, ∀ prior : («ι» → Col N) → Prop,
      (∀ᵐ u : Raw, prior (originalSprayRawDecode «ι» N u)) →
      ∃ u∈Metric.ball (0 : Raw) (min r' η), prior (originalSprayRawDecode «ι» N u) ∧ ∀ i, good i t u := by
  classical
  choose r hr δ hδ he using h
  have hmin (T : Finset κ) : ∃ η>0, ∀ i∈T, η≤r i ∧ η≤δ i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨a,ha,haT⟩ := ih
      refine ⟨min a (min (r i) (δ i)),lt_min ha (lt_min (hr i) (hδ i)),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
      · exact ⟨(min_le_left _ _).trans (haT k hk).1,(min_le_left _ _).trans (haT k hk).2⟩
  obtain ⟨η,hη,hηi⟩ := hmin Finset.univ
  refine ⟨η,hη,?_⟩
  intro t ht htη r' hr' prior hprior
  have hall : ∀ᵐ u : Raw, ∀ i, u∈Metric.closedBall (0 : Raw) (r i) → good i t u :=
    ae_all_iff.mpr fun i => he i t ht (htη.trans_le (hηi i (Finset.mem_univ i)).2)
  have hne : (Metric.ball (0 : Raw) (min r' η)).Nonempty := ⟨0,Metric.mem_ball_self (lt_min hr' hη)⟩
  obtain ⟨u,hu,hpu,hgu⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_pos volume hne).ne' (ae_restrict_of_ae (hprior.and hall))
  refine ⟨u,hu,hpu,?_⟩
  intro i
  exact hgu i (Metric.mem_closedBall.mpr (((Metric.mem_ball.mp hu).le.trans (min_le_right _ _)).trans
    (hηi i (Finset.mem_univ i)).1))

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.original_spray_graph_closed_ball
#print axioms CriticalEmbedding.SignedPencils.P03.original_spray_elects_registered_groups
#print axioms CriticalEmbedding.SignedPencils.P03.finite_registered_spray_chart_election
