import CriticalEmbedding.Coefficients.NativeTerminalComparisonJets

/-! Later finite orders use a spatial ceiling after the fixed multiplier.
The price precedes the Hessian and multiplier; the actual comparison,
reference and projected frozen columns remain the same. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.PolarGap
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Correction.Phase1
open scoped Classical ContDiff Topology BigOperators InnerProductSpace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,E n)

private theorem late_weighted_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ t r A B : ℝ} {now prior : V} (pos : 0 < μ) (nonneg : 0 ≤ t)
    (fit : t ≤ r) (before : t*‖μ⁻¹ • prior‖ ≤ A) (increment : r*‖μ⁻¹ • (now-prior)‖ ≤ B) :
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
  exact add_le_add before
    ((mul_le_mul_of_nonneg_right fit (norm_nonneg _)).trans increment)

/-- Price each actual insertion at its operator norm. Keeping the domain
and range as normed spaces here isolates both levels of the Hessian. -/
private theorem late_column_price {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}
    (insert : Fin q → U →L[ℝ] V) (fee : ℝ) (nn : 0 ≤ fee) :
    ∃ price : ℝ, 0 < price ∧ (∑ i, ‖insert i‖ * fee) ≤ price := by
  have nnSum : 0 ≤ ∑ i, ‖insert i‖ * fee :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) nn
  exact ⟨1 + ∑ i, ‖insert i‖ * fee, add_pos_of_pos_of_nonneg zero_lt_one nnSum,
    le_add_of_nonneg_left zero_le_one⟩

/-- One early price for every later finite order. The incoming Hessian
and already installed multiplier determine only a spatial ceiling.
The reference high jets are paid at this same spatial width. -/
theorem elected_late_frozen_positive_jet_prices {Idx S:Type*} [Fintype Idx]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {q₀:ℕ}
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n)) (atlas:BufferedScalarAtlas Idx n M)
    (m₀ J:ℕ) (a L bill low columns:ℝ) (positive:0<a)
    (billNN:0≤bill) (lowNN:0≤low) (columnsNN:0≤columns) :
    ∃ price>0,∀ H:ℝ,0≤H → ∀ μ:ℝ,0<μ → ∃ widthCap>0,widthCap≤1 ∧
      ∀ (centers:Idx→E n) (s:TerminalMetricBudget.Scale) (small:(s:ℝ)≤1) (β:ℝ),
      0<β → β≤1 → 2*β≤atlas.radius →
      ∀ (F W:M→E (criticalDim n)),ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F →
      ∀ hW:ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ W,‖atlas.lowPosition centers s W hW‖≤low →
      ∀ (demand:SymmetricTensorSection (I:=IM) (M:=M)) (i:Idx)
        (K:Set (E n)) (v:TerminalMetricBudget.Scale),K⊆atlas.observationSet centers s i →
        (v:ℝ)≤widthCap → (v:ℝ)≤β →
        let native:=TransferAtlas.ofBufferedScalarAtlas atlas centers s small
        let pair:=smoothedCorrectionPair m₀ β native.part native.chart native.cutoff W demand
        let Fbar:=installedPosition F pair.1 ((s:ℝ)*μ)
        let e:=atlas.chart i
        let prior:=nativePosition (F ∘ (e.symm:E n→M)) (centers i) s
        let fn:=nativePosition (Fbar ∘ (e.symm:E n→M)) (centers i) s
        (∀ x∈K,fderiv ℝ fn x∈FirstJetClass.firstJets L a) →
        (∀ z∈K,‖μ⁻¹ • iteratedFDeriv ℝ 2 prior z‖≤bill+1+H) →
        (∀ k,0<k → k≤J → ∀ z∈K,(v:ℝ)^k*‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖≤bill+2) →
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
  obtain ⟨price,hprice,charged⟩ := late_column_price
    (U := E n →L[ℝ] E n →L[ℝ] ℝ) (V := S →L[ℝ] E q₀) (q := q₀)
    (materialRowInsertion (n₁ := n) (q₁ := q₀) (S := S) tensor)
    ((2:ℝ)^J*(columns*P)*max high 1) (by positivity)
  refine ⟨price,hprice,?_⟩
  intro H hH μ pos
  let hess:=bill+1+H+C*low
  have hzNN:0≤hess:=by dsimp only [hess];positivity
  let B:=max hess high*(1+hess)^J
  have hB:0≤B:=mul_nonneg (hzNN.trans (le_max_left _ _)) (pow_nonneg (by linarith) _)
  have denom:0<1+μ*B:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg pos.le hB)
  refine ⟨min 1 (1+μ*B)⁻¹,lt_min zero_lt_one (inv_pos.mpr denom),min_le_left _ _,?_⟩
  intro centers s small β bp bu buffer F W hF hW reached demand i K v observed
    cap fit native pair Fbar e prior fn classAt sourceZero sourceHigh U bound ref row k hk kJ z hz
  have unit:(v:ℝ)≤1:=cap.trans (min_le_left _ _)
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
    have fromShift := pay 0 (Nat.zero_le _) x inK
    simp only [Nat.zero_sub,pow_zero,one_mul,Nat.zero_add] at fromShift
    have fromBase : (1:ℝ)*‖μ⁻¹ • iteratedFDeriv ℝ 2 prior x‖≤bill+1+H := by
      simpa only [one_mul] using sourceZero x inK
    simpa only [one_mul,hess,Nat.zero_add] using
      late_weighted_sum (t:=1) (r:=1) pos zero_le_one le_rfl fromBase fromShift
  have above (l:ℕ) (lp:0<l) (ord:l≤J) (x:E n) (inK:x∈K) :
      (v:ℝ)^l*(μ⁻¹*‖iteratedFDeriv ℝ (l+2) fn x‖)≤high := by
    have gain:(v:ℝ)^l≤β^(l-1):=
      (pow_le_pow_left₀ v.property.le fit l).trans
        (pow_le_pow_of_le_one bp.le bu (Nat.sub_le _ _))
    exact late_weighted_sum pos (pow_nonneg v.property.le _) gain
      (sourceHigh l lp ord x inK) (pay l ord x inK)
  have reduced:(v:ℝ)≤(1+μ*B)⁻¹:=cap.trans (min_le_right _ _)
  have booked:(v:ℝ)*(1+μ*B)≤1:=
    (le_div_iff₀ denom).mp (by simpa only [one_div] using reduced)
  have scaled:(v:ℝ)*μ*max hess high*(1+hess)^J≤1:=by
    calc _ = (v:ℝ)*(μ*B):=by dsimp only [B];ring
         _ ≤ 1:=by nlinarith only [booked,v.property]
  have covered:=projection v Ω K op inside fn smooth immersion classAt μ hess high pos hzNN hiNN scaled zero above
  have paid:=frozen_material_positive_jets tensor v op inside fn smooth μ hess high P pos hzNN hiNN
    covered zero above U columns bound k hk kJ z hz
  exact paid.trans charged

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
