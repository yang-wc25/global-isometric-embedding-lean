import CriticalEmbedding.Coefficients.NativeFrozenMaterialRows

/-! Terminal derivatives at the installed smoothed comparison.  The source
and displacement use identical native charts and the same coupled pair.
The observation-set lower bound supplies the entire immersion neighborhood. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open scoped Classical ContDiff Topology BigOperators InnerProductSpace Manifold

/-- The constant change of target origin vanishes in each curvature jet.
This is a germ statement, so the two positions need only agree locally. -/
theorem added_profile_positive_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F G Z:X→Y) (v:Y) (a:ℝ) (k:ℕ) {atX:X}
    (f:ContDiffAt ℝ (k+2:ℕ) F atX) (z:ContDiffAt ℝ (k+2:ℕ) Z atX)
    (eqn:G =ᶠ[𝓝 atX] fun t=>F t+a • Z t-v) :
    iteratedFDeriv ℝ (k+2) G atX-iteratedFDeriv ℝ (k+2) F atX=
      a • iteratedFDeriv ℝ (k+2) Z atX := by
  have sm : ContDiffAt ℝ (k+2:ℕ) (F+a • Z) atX := f.add (z.const_smul a)
  have «near» : G=ᶠ[𝓝 atX] (F+a • Z)-fun _=>v :=eqn
  have scaled : ContDiffAt ℝ (k+2:ℕ) (a • Z) atX := z.const_smul a
  rw [(«near».iteratedFDeriv ℝ (k+2)).eq_of_nhds,
    iteratedFDeriv_sub_apply (f := F + a • Z) (g := fun _ : X => v) sm contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : k+2 ≠ 0) v, Pi.zero_apply, sub_zero,
    iteratedFDeriv_add_apply (f := F) (g := a • Z) f scaled,
    iteratedFDeriv_const_smul_apply (a := a) (f := Z) z]
  abel

/-- Differentiating the actual comparison after removing its scalar
multiplier leaves the smoothed displacement in the original native chart.
The equality holds for the entire ambient multilinear maps. -/
theorem normalized_comparison_displacement_jet {n₁ : ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u})
    (m:ℕ) (b μ:ℝ) (hb:0<b) (pos:0<μ) (F W:X→CriticalEmbedding.E (criticalDim n₁))
    (hF:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F)
    (hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W)
    (demand:SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X))
    (i:I) (y:CriticalEmbedding.E n₁) (seen:y∈A.observationSet c s i) (k:ℕ) :
    let U:=A.smoothMap c s m b W
    let e:=A.chart i
    let E₁:=A.nativeCharts c s i
    let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
    let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
    let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)=
      iteratedFDeriv ℝ (k+2) (U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)) y := by
  intro U e E₁ pair Fbar base now
  have hu:pair.1=U:=(A.smoothMap_eq_physical c s m hb W).symm
  let w:=U ∘ (E₁.symm:CriticalEmbedding.E n₁→X)
  let offset:=μ • U (e.symm (c i))
  have whole:now=fun z=>base z+μ • w z-offset :=by
    funext z
    change (s:ℝ)⁻¹ • ((F (e.symm (c i+(s:ℝ) • z))+((s:ℝ)*μ) • pair.1 (e.symm (c i+(s:ℝ) • z)))-
      (F (e.symm (c i))+((s:ℝ)*μ) • pair.1 (e.symm (c i))))=
      (s:ℝ)⁻¹ • (F (e.symm (c i+(s:ℝ) • z))-F (e.symm (c i)))+
        μ • U (e.symm (c i+(s:ℝ) • z))-μ • U (e.symm (c i))
    rw [hu]
    simp only [smul_add,smul_sub,smul_smul,←mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]
    abel
  have target:y∈E₁.target:=nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s seen
  have sw:ContDiffAt ℝ (k+2:ℕ) w y:=
    (((A.smoothMap_contMDiff c s m b hW).contMDiffAt.comp y
      (contMDiffAt_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
        target)).contDiffAt).of_le (by simp)
  have sr:ContDiffAt ℝ (k+2:ℕ) (nativeReferenceMap A c s F i) y:=
    (nativeReferenceMap_smooth A c s F hF i y seen).of_le (by simp)
  have center:base=fun z=>nativeReferenceMap A c s F i z-(s:ℝ)⁻¹ • F (e.symm (c i)):=by
    funext z
    exact smul_sub _ _ _
  have sb:ContDiffAt ℝ (k+2:ℕ) base y:=by
    rw [center]
    exact sr.sub contDiffAt_const
  have heq:=added_profile_positive_jet base now w offset μ k sb sw
    (Filter.Eventually.of_forall (fun z => congrFun whole z))
  rw [heq,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]

/-- A single atlas price for the normalized curvature change of the
actual smoothed pair. All its quantities are fixed before choosing a
radius, a multiplier, a reached position, a demand or a chart center. -/
theorem exists_normalized_comparison_displacement_price {n₁:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X] [Fintype I]
    (A:BufferedScalarAtlas I n₁ X) (m J:ℕ) :
    ∃ C>0,∀ (c:I→CriticalEmbedding.E n₁) (s:{u:ℝ // 0<u}), (s:ℝ)≤1 →
      ∀ b:ℝ,0<b → b≤1 → 2*b≤A.radius → ∀ μ:ℝ,0<μ →
      ∀ (F W:X→CriticalEmbedding.E (criticalDim n₁)),
      ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ F →
      ∀ hW:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n₁)) ∞ W,
      ∀ demand:SymmetricTensorSection (I:=𝓘(ℝ,CriticalEmbedding.E n₁)) (M:=X),
      ∀ i y,y∈A.observationSet c s i → ∀ k≤J,
      let e:=A.chart i
      let pair:=smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff W demand
      let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
      let base:=nativePosition (F ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      let now:=nativePosition (Fbar ∘ (e.symm:CriticalEmbedding.E n₁→X)) (c i) s
      b^(k-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y)‖ ≤
        C*‖A.lowPosition c s W hW‖ := by
  obtain ⟨C,hC,hi⟩:=exists_smoothed_displacement_first_array_gain A m (J+1)
  obtain ⟨baseBound,hC₀,lo⟩:=A.exists_lowPosition_smoothing_bound (F:=CriticalEmbedding.E (criticalDim n₁))
  refine ⟨max baseBound C,lt_of_lt_of_le hC₀ (le_max_left _ _),?_⟩
  intro c s small b hb unit room μ pos F W hF hW demand i y seen k hk e pair Fbar base now
  have exactJet : μ⁻¹ • (iteratedFDeriv ℝ (k+2) now y-iteratedFDeriv ℝ (k+2) base y) =
      iteratedFDeriv ℝ (k+2) (A.smoothMap c s m b W ∘ (A.nativeCharts c s i).symm) y :=
    normalized_comparison_displacement_jet A c s m b μ hb pos F W hF hW demand i y seen k
  rw [exactJet]
  by_cases zero:k=0
  · subst k
    simp only [Nat.zero_sub,pow_zero,one_mul,Nat.zero_add]
    have bound:=lo c s small m b hb room W hW
    exact ((A.lowPosition_norm_le_iff c s _ _ (mul_nonneg hC₀.le (norm_nonneg _))).mp bound i 2
      (by decide) y seen).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have bound:=hi c s small b hb unit room W hW (k+1) (by omega) (by omega) i y seen
    have sub:k+1-2=k-1:=by omega
    rw [sub] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,E n)

/-- The physical map used here comes from the same pair as the forcing.
No chart-level smoothness or immersion is required separately. -/
theorem comparison_native_immersion_window {Idx : Type*} [Fintype Idx]
    (A : BufferedScalarAtlas Idx n M) (c : Idx → E n) (s : TerminalMetricBudget.Scale)
    (m : ℕ) (β μ : ℝ) (F W : M → E (criticalDim n))
    (hF : ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (hW : ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W)
    (demand : SymmetricTensorSection (I := IM) (M := M)) (i : Idx)
    {K : Set (E n)} (seen : K ⊆ A.observationSet c s i) {a L : ℝ} (positive : 0 < a) :
    let pair := smoothedCorrectionPair m ((s:ℝ)*β) A.part A.chart A.cutoff W demand
    let installed := installedPosition F pair.1 ((s:ℝ)*μ)
    let fn := nativePosition (installed ∘ ((A.chart i).symm : E n → M)) (c i) s
    (∀ x ∈ K, fderiv ℝ fn x ∈ FirstJetClass.firstJets L a) →
    ∃ V : Set (E n), IsOpen V ∧ K ⊆ V ∧ ContDiffOn ℝ ∞ fn V ∧
      ∀ x ∈ V, Injective (fderiv ℝ fn x) := by
  intro pair installed fn lower
  let e := A.nativeCharts c s i
  have physical : ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ installed :=
    physicalComparison_contMDiff A s μ m β F W hF hW demand
  have chart : ContDiffOn ℝ ∞ (installed ∘ (e.symm : E n → M)) e.target :=
    (physical.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s))).contDiffOn
  have smooth : ContDiffOn ℝ ∞ fn e.target := by
    change ContDiffOn ℝ ∞ ((s:ℝ)⁻¹ • ((installed ∘ (e.symm : E n → M)) -
      fun _ => installed ((A.chart i).symm (c i)))) e.target
    exact (chart.sub contDiffOn_const).const_smul ((s:ℝ)⁻¹)
  let V := e.target ∩ (fderiv ℝ fn) ⁻¹' {d | Injective d}
  have openV : IsOpen V :=
    (smooth.fderiv_of_isOpen (m := 0) e.open_target (by simp)).continuousOn.isOpen_inter_preimage
      e.open_target ContinuousLinearMap.isOpen_injective
  refine ⟨V,openV,?_,smooth.mono inter_subset_left,fun _ hx => hx.2⟩
  exact fun x hx => ⟨nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (seen hx),
    UniformPolar.injective_of_lower (fderiv ℝ fn x) a positive (lower x hx).2⟩

/-- Combine the source and change at one order. The smoothing weight may
pay more than the final weight, including for the first positive jet. -/
private theorem comparison_weighted_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ t r A B : ℝ} {now prior : V} (pos : 0 < μ) (nonneg : 0 ≤ t) (unit : t ≤ 1)
    (fit : t ≤ r) (before : ‖μ⁻¹ • prior‖ ≤ A) (increment : r*‖μ⁻¹ • (now-prior)‖ ≤ B) :
    t*(μ⁻¹*‖now‖) ≤ A+B := by
  have exactScale : μ⁻¹*‖now‖ = ‖μ⁻¹ • now‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
  have split : ‖μ⁻¹ • now‖ ≤ ‖μ⁻¹ • prior‖ + ‖μ⁻¹ • (now-prior)‖ := by
    rw [smul_sub]
    calc
      _ = ‖μ⁻¹ • prior + (μ⁻¹ • now - μ⁻¹ • prior)‖ := by
        exact congrArg norm (by abel)
      _ ≤ _ := norm_add_le _ _
  rw [exactScale]
  apply (mul_le_mul_of_nonneg_left split nonneg).trans
  rw [mul_add]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) unit).trans before)
    ((mul_le_mul_of_nonneg_right fit (norm_nonneg _)).trans increment)

/-- Price each actual insertion at its operator norm. Keeping the domain
and range as normed spaces here isolates both levels of the Hessian. -/
private theorem comparison_column_price {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}
    (insert : Fin q → U →L[ℝ] V) (fee : ℝ) (nn : 0 ≤ fee) :
    ∃ price : ℝ, 0 < price ∧ (∑ i, ‖insert i‖ * fee) ≤ price := by
  have nnSum : 0 ≤ ∑ i, ‖insert i‖ * fee :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) nn
  exact ⟨1 + ∑ i, ‖insert i‖ * fee, add_pos_of_pos_of_nonneg zero_lt_one nnSum,
    le_add_of_nonneg_left zero_le_one⟩

/-- The early terminal bill and the low-position allowance fix one price for
the positive jets of the actual projected material row. The unrestricted
prefix Hessian enters only the later amplitude ceiling. Order one is
paid even at unit spatial scale. -/
theorem elected_original_frozen_positive_jet_prices_of_first_jets {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∃ maxAmplitude>0,
      ∀ (centers:Idx→E n) (s:TerminalMetricBudget.Scale) (small:(s:ℝ)≤1) (β μ:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius → 0<μ → μ≤maxAmplitude →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (K:Set (E n)) (v:TerminalMetricBudget.Scale),K⊆atlas.observationSet centers s i →
        (v:ℝ)≤1 → (J≤1 ∨ (v:ℝ)≤β) →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,∀ k≤J,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+1+(if k=0 then H else 1)) →
        ∀ U:E q₀→L[ℝ] E (criticalDim n),‖U‖≤columns →
          let ref:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
          let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ fn ref
            (fun _=>ContinuousLinearMap.id ℝ (E q₀))
          ∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤price := by
  classical
  obtain ⟨C,hC,comparison⟩:=exists_normalized_comparison_displacement_price atlas m₀ J
  obtain ⟨P,hP,projection⟩:=exists_scaled_normal_projection_jets n (criticalDim n) J a L positive
  let high:=bill+2+C*low
  have hiNN:0≤high:=by dsimp only [high];positivity
  -- Resolve the two Hessian levels separately, then fix both CLM endpoints.
  letI : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance
  obtain ⟨price,hprice,charged⟩ := comparison_column_price
    (U := E n →L[ℝ] E n →L[ℝ] ℝ) (V := S →L[ℝ] E q₀) (q := q₀)
    (materialRowInsertion (n₁ := n) (q₁ := q₀) (S := S) tensor)
    ((2:ℝ)^J*(columns*P)*max high 1) (by positivity)
  refine ⟨price,hprice,?_⟩
  intro H hH
  let hess:=bill+1+H+C*low
  have hzNN:0≤hess:=by dsimp only [hess];positivity
  let B:=max hess high*(1+hess)^J
  have hB:0≤B:=mul_nonneg (hzNN.trans (le_max_left _ _)) (pow_nonneg (by linarith) _)
  refine ⟨(1+B)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro centers s small β μ bp bu buffer pos cap F W hF hW reached demand i K v observed
    unit fit native pair Fbar e prior fn classAt source U bound ref row k hk kJ z hz
  let physical := smoothedCorrectionPair m₀ ((s:ℝ)*β) atlas.part atlas.chart atlas.cutoff W demand
  have nativeEq : pair = physical :=
    smoothedCorrectionPair_eq_physical atlas centers s m₀ bp W demand
  have inChart : ∃ Ω : Set (E n), IsOpen Ω ∧ K ⊆ Ω ∧ ContDiffOn ℝ ∞ fn Ω ∧
      ∀ x ∈ Ω, Injective (fderiv ℝ fn x) := by
    have domain := comparison_native_immersion_window atlas centers s m₀ β μ F W hF hW demand i
      observed (L := L) positive
    dsimp only [fn,Fbar] at classAt ⊢
    rw [nativeEq] at classAt ⊢
    exact domain classAt
  obtain ⟨Ω,op,inside,smooth,immersion⟩ := inChart
  have pay (l:ℕ) (ord:l≤J) (x:E n) (inK:x∈K) :
      β^(l-1)*‖μ⁻¹ • (iteratedFDeriv ℝ (l+2) fn x-iteratedFDeriv ℝ (l+2) prior x)‖≤C*low := by
    dsimp only [fn,Fbar]
    rw [nativeEq]
    exact (comparison centers s small β bp bu buffer μ pos F W hF hW demand i x (observed inK) l ord).trans
      (mul_le_mul_of_nonneg_left reached hC.le)
  have zero (x:E n) (inK:x∈K) : μ⁻¹*‖iteratedFDeriv ℝ 2 fn x‖≤hess := by
    have fromBase := source x inK 0 (Nat.zero_le _)
    have fromShift := pay 0 (Nat.zero_le _) x inK
    rw [if_pos (rfl : (0:ℕ) = 0)] at fromBase
    simp only [Nat.zero_sub,pow_zero] at fromShift
    simpa only [one_mul,hess] using
      comparison_weighted_sum (t := 1) (r := 1) pos zero_le_one le_rfl le_rfl fromBase fromShift
  have above (l:ℕ) (lp:0<l) (ord:l≤J) (x:E n) (inK:x∈K) :
      (v:ℝ)^l*(μ⁻¹*‖iteratedFDeriv ℝ (l+2) fn x‖)≤high := by
    have gain:(v:ℝ)^l≤β^(l-1):=by
      rcases fit with lowOrder | byWidth
      · have single:l=1:=by omega
        simpa only [single,Nat.sub_self,pow_zero,pow_one] using unit
      · exact (pow_le_pow_left₀ v.property.le byWidth l).trans
          (pow_le_pow_of_le_one bp.le bu (Nat.sub_le _ _))
    have fromBase := source x inK l ord
    rw [if_neg lp.ne',add_assoc bill,one_add_one_eq_two] at fromBase
    exact comparison_weighted_sum pos (pow_nonneg v.property.le _) (pow_le_one₀ v.property.le unit)
      gain fromBase (pay l ord x inK)
  have smallAmplitude:μ*(1+B)≤1:=(le_div_iff₀ (by linarith : 0<1+B)).mp (by simpa only [one_div] using cap)
  have scaled:(v:ℝ)*μ*max hess high*(1+hess)^J≤1:=by
    calc _ = (v:ℝ)*(μ*B):=by dsimp only [B];ring
         _ ≤ μ*B:=mul_le_of_le_one_left (mul_nonneg pos.le hB) unit
         _ ≤ 1:=by nlinarith only [smallAmplitude,pos]
  have covered:=projection v Ω K op inside fn smooth immersion classAt μ hess high pos hzNN hiNN scaled zero above
  have paid:=frozen_material_positive_jets tensor v op inside fn smooth μ hess high P pos hzNN hiNN
    covered zero above U columns bound k hk kJ z hz
  exact paid.trans charged

/-- The previous open-domain interface uses the same preselected price
and cap. Its extra evidence on the ambient open set is unnecessary. -/
theorem elected_original_frozen_positive_jet_prices {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∃ maxAmplitude>0,
      ∀ (centers:Idx→E n) (s:TerminalMetricBudget.Scale) (small:(s:ℝ)≤1) (β μ:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius → 0<μ → μ≤maxAmplitude →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (Ω K:Set (E n)) (v:TerminalMetricBudget.Scale),IsOpen Ω → K⊆Ω → K⊆atlas.observationSet centers s i →
        (v:ℝ)≤1 → (J≤1 ∨ (v:ℝ)≤β) →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        ContDiffOn ℝ ∞ fn Ω → (∀ x∈Ω,Injective (fderiv ℝ fn x)) →
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,∀ k≤J,‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+1+(if k=0 then H else 1)) →
        ∀ U:E q₀→L[ℝ] E (criticalDim n),‖U‖≤columns →
          let ref:=fun z=>(firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
          let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ fn ref
            (fun _=>ContinuousLinearMap.id ℝ (E q₀))
          ∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖iteratedFDeriv ℝ k row z‖≤price := by
  obtain ⟨price,positivePrice,select⟩ :=
    elected_original_frozen_positive_jet_prices_of_first_jets (q₀ := q₀)
      tensor atlas m₀ J a L bill low columns positive billNN lowNN columnsNN
  refine ⟨price,positivePrice,?_⟩
  intro H hH
  obtain ⟨cap,positiveCap,atCap⟩ := select H hH
  refine ⟨cap,positiveCap,?_⟩
  intro centers s small β μ bp bu buffer pos limited F W hF hW reached demand i Ω K v _ _ observed
    unit fit native pair Fbar e prior fn _ _ classAt source
  exact atCap centers s small β μ bp bu buffer pos limited F W hF hW reached demand i K v
    observed unit fit classAt source

#print axioms added_profile_positive_jet
#print axioms normalized_comparison_displacement_jet
#print axioms exists_normalized_comparison_displacement_price
#print axioms comparison_native_immersion_window
#print axioms elected_original_frozen_positive_jet_prices_of_first_jets
#print axioms elected_original_frozen_positive_jet_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
