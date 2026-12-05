import CriticalEmbedding.NewBatch06.PhysicalRootSpectrum
import CriticalEmbedding.NewBatch06.PhysicalRootSlice
import CriticalEmbedding.NewBatch06.PhysicalSpectralSmooth
import CriticalEmbedding.NewBatch06.PartialDerivativeFloor
import CriticalEmbedding.NewBatch06.InnerSpectralBracket
import CriticalEmbedding.NewBatch06.SpectralCenter

/-! # A common spectral bracket in a joint physical family

The index p varies while the time interval and the target stay fixed.
The rank-two compatibility root and the interpolating Hessian are chosen
once, before restricting the parameter neighborhood or the time bracket.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {P W ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Strict margins and a signed time derivative persist for the actual
spectral ratio on a common inner interval. Each nearby parameter has one
interior time giving the original quadratic target, with an inverse estimate. -/
theorem exists_uniform_continued_physical_ratio_bracket
    (X F : P × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (p₀ : P)
    (X₀ F₀ : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (q : ℚ) {l t₀ r μ : ℝ}
    (hlt : l < t₀) (htr : t₀ < r) (hμ : 0 < μ)
    (hX : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ (fun y => X y (b v)) z)
    (hF : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ (fun y => F y (b v)) z)
    (hmatch : ∀ᶠ s in 𝓝 t₀,
      physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
      physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁))
    (hzero : ∀ᶠ s in 𝓝 t₀, ∀ u : ℂ, physicalCompatibilityCurve
      (X₀ * realPairColumns a (c₀ + s • c₁)) (F₀ * realPairColumns a (c₀ + s • c₁)) u = 0 ↔
        u = 0)
    (hbase : (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
      (F₀ * realPairColumns a (c₀ + t₀ • c₁))).PosDef)
    (him : (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
      (F₀ * realPairColumns a (c₀ + t₀ • c₁)) 0 1).im ≠ 0)
    (hfloor : ∀ s ∈ Icc l r, μ ≤
      deriv (planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁) s)
    (hcenter : planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀)
      a c₀ c₁ t₀ = quadraticSurd q) :
    ∃ g : P × ℝ → ℂ, ∃ H : P × ℝ → Matrix ι ι ℂ, g (p₀, t₀) = 0 ∧
      (∀ᶠ w : (P × ℝ) × ℂ in 𝓝 ((p₀, t₀), 0), physicalCompatibilityCurve
        (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
          g w.1 = w.2) ∧
      let U := fun y => rightChartColumns (physicalRightColumns (X y) b) (g y)
      let V := fun y => rightChartColumns (physicalRightColumns (F y) b) (g y)
      let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
      let actual := fun y => spectralRatio (gramCross (Z y)) (gramDet (Z y))
      let plane := planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁
      (fun s => actual (p₀, s)) =ᶠ[𝓝 t₀] plane ∧ actual (p₀, t₀) = quadraticSurd q ∧
      ∃ L R η : ℝ, l < L ∧ L < t₀ ∧ t₀ < R ∧ R < r ∧ 0 < η ∧
        ∀ᶠ p in 𝓝 p₀, actual (p, L) + η < quadraticSurd q ∧
          quadraticSurd q + η < actual (p, R) ∧
          (∀ s ∈ Icc L R,
            let y := (p, s)
            let T := phaseRowGram (U y) (V y)
            let pos := spectralPlus (gramCross (Z y)) (gramDet (Z y))
            let neg := spectralMinus (gramCross (Z y)) (gramDet (Z y))
            μ / 2 < deriv (fun u => actual (p, u)) s ∧ ContDiffAt ℝ ∞ actual y ∧
              ContDiffAt ℝ ∞ g y ∧ ‖g y‖ < 1 ∧ ContDiffAt ℝ ∞ U y ∧ ContDiffAt ℝ ∞ V y ∧
              phaseCompatibilityMatrix (U y) (V y) = 0 ∧ ContDiffAt ℝ ∞ H y ∧
              (H y).transpose = H y ∧ H y * U y = V y ∧ (phaseImaginaryWeight (H y)).PosDef ∧
              LinearIndependent ℂ (U y).col ∧ T.PosDef ∧ twoColumnGram (Z y) = T ∧
              0 < T.det.re ∧ 0 < pos ∧ neg < 0 ∧
              (pos : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
              (neg : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
              pos / |neg| = spectralRatio (T 0 1).im T.det.re ∧ 0 < pos / |neg|) ∧
          ∃ u ∈ Ioo L R, actual (p, u) = quadraticSurd q ∧
            (∀ s ∈ Icc L R, actual (p, s) = quadraticSurd q ↔ s = u) ∧
            ∀ s ∈ Icc L R, |s - u| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2) := by
  let A (y : P × ℝ) := physicalRightColumns (X y) b
  let B (y : P × ℝ) := physicalRightColumns (F y) b
  let C (s : ℝ) := realPairColumns a (c₀ + s • c₁)
  let plane := planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁
  have hA₀ : A (p₀, t₀) = X₀ * C t₀ := hmatch.self_of_nhds.1
  have hB₀ : B (p₀, t₀) = F₀ * C t₀ := hmatch.self_of_nhds.2
  have hz : phaseCompatibilityMatrix (A (p₀, t₀)) (B (p₀, t₀)) 0 1 = 0 := by
    rw [hA₀, hB₀]
    simpa only [C, physicalCompatibilityCurve, rightChartColumns, zero_smul, add_zero,
      phaseCompatibilityMatrix] using ((hzero.self_of_nhds) 0).2 rfl
  have hT : (phaseRowGram (A (p₀, t₀)) (B (p₀, t₀))).PosDef := by
    rw [hA₀, hB₀]
    exact hbase
  have hI : (phaseRowGram (A (p₀, t₀)) (B (p₀, t₀)) 0 1).im ≠ 0 := by
    rw [hA₀, hB₀]
    exact him
  obtain ⟨g, H, hg₀, hwin, hgraph⟩ :=
    exists_nearby_physical_root_spectrum X F b (p₀, t₀) hX hF hz hI hT
  let U (y : P × ℝ) := rightChartColumns (A y) (g y)
  let V (y : P × ℝ) := rightChartColumns (B y) (g y)
  let Z (y : P × ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let actual (y : P × ℝ) := spectralRatio (gramCross (Z y)) (gramDet (Z y))
  have hphase : ∀ᶠ y in 𝓝 (p₀, t₀), (H y).transpose = H y ∧ H y * U y = V y ∧
      (phaseImaginaryWeight (H y)).PosSemidef := by
    filter_upwards [hwin] with y hw
    obtain ⟨_, _, _, _, _, _, hsym, heval, hpos, _⟩ := hw
    exact ⟨hsym, heval, hpos.posSemidef⟩
  have hc : ContinuousAt (fun s : ℝ => (p₀, s)) t₀ := continuousAt_const.prodMk continuousAt_id
  obtain ⟨heq, hder⟩ := continuedPhysicalRatio_baseSlice_germ
    (fun s => A (p₀, s)) (fun s => B (p₀, s)) (fun s => g (p₀, s)) (fun s => H (p₀, s))
    X₀ F₀ a c₀ c₁ t₀ hmatch (hzero.mono fun _ hs u hu => (hs u).mp hu)
    (hc.tendsto.eventually hphase)
  change (fun s => actual (p₀, s)) =ᶠ[𝓝 t₀] plane at heq
  change deriv (fun s => actual (p₀, s)) t₀ = deriv plane t₀ at hder
  have hμD : μ ≤ deriv (fun s => actual (p₀, s)) t₀ := by
    rw [hder]
    exact hfloor t₀ ⟨hlt.le, htr.le⟩
  have hsmooth : ∀ᶠ y in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ actual y := by
    filter_upwards [hwin, hphase.eventually_nhds] with y hw hp
    obtain ⟨_, _, hU, hV, _, _, _, _, _, _, _, _, hdet, _⟩ := hw
    exact (contDiffAt_physical_signed_spectrum_and_ratio U V H y hU hV hp hdet).2.2
  have hd := eventually_partial_deriv_gt_half actual p₀ t₀
    (hsmooth.self_of_nhds.of_le (by norm_num)) (hμ.trans_le hμD)
  have hhalf := div_le_div_of_nonneg_right hμD (by norm_num : (0 : ℝ) ≤ 2)
  have hnear := (hwin.and hsmooth).and (hd.mono fun _ hy => hhalf.trans_lt hy)
  rw [nhds_prod_eq] at hnear
  obtain ⟨Q, hQ, J, hJ, hrect⟩ := Filter.eventually_prod_iff.mp hnear
  obtain ⟨L, R, η, hlL, hLt, htR, hRr, hη, hlo, hhi, hinside⟩ :=
    exists_inner_closed_bracket_at_same_center hlt htr hμ hfloor (hJ.and heq)
  have hLR := hLt.trans htR
  have hL := hinside L (left_mem_Icc.mpr hLR.le)
  have hR := hinside R (right_mem_Icc.mpr hLR.le)
  have hLc : ContinuousAt (fun p => actual (p, L)) p₀ :=
    (hrect hQ.self_of_nhds hL.1).1.2.continuousAt.comp (f := fun p : P => (p, L))
      (continuousAt_id.prodMk continuousAt_const)
  have hRc : ContinuousAt (fun p => actual (p, R)) p₀ :=
    (hrect hQ.self_of_nhds hR.1).1.2.continuousAt.comp (f := fun p : P => (p, R))
      (continuousAt_id.prodMk continuousAt_const)
  have hlo₀ : actual (p₀, L) + η < quadraticSurd q := by
    calc
      actual (p₀, L) + η = plane L + η := congrArg (· + η) hL.2
      _ < plane t₀ := hlo
      _ = quadraticSurd q := hcenter
  have hhi₀ : quadraticSurd q + η < actual (p₀, R) := by
    calc
      quadraticSurd q + η = plane t₀ + η := congrArg (· + η) hcenter.symm
      _ < plane R := hhi
      _ = actual (p₀, R) := hR.2.symm
  have hleft : ∀ᶠ p in 𝓝 p₀, actual (p, L) + η < quadraticSurd q :=
    (hLc.add continuousAt_const).eventually (Iio_mem_nhds hlo₀)
  have hright : ∀ᶠ p in 𝓝 p₀, quadraticSurd q + η < actual (p, R) :=
    hRc.eventually (Ioi_mem_nhds hhi₀)
  refine ⟨g, H, hg₀, hgraph, heq, heq.eq_of_nhds.trans hcenter, L, R, η, hlL, hLt, htR,
    hRr, hη, ?_⟩
  filter_upwards [hQ, hleft, hright] with p hp hpl hpr
  have hds (s : ℝ) (hs : s ∈ Icc L R) : μ / 2 < deriv (fun u => actual (p, u)) s :=
    (hrect hp (hinside s hs).1).2
  refine ⟨hpl, hpr, ?_, exists_unique_interior_center_of_deriv_floor hLR (half_pos hμ)
    (fun s hs => (hds s hs).le) ((lt_add_of_pos_right _ hη).trans hpl)
    ((lt_add_of_pos_right _ hη).trans hpr)⟩
  intro s hs
  have hx := hrect hp (hinside s hs).1
  exact ⟨hx.2, hx.1.2, hx.1.1⟩

end CriticalEmbedding.NewBatch06
