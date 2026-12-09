import CriticalEmbedding.SignedPencils.P04.MovingAngularJetFloor
import CriticalEmbedding.NewBatch07.Sublevel.ContinuousParameterSublevel
import CriticalEmbedding.NewBatch01.ActualHosts.UnitJetMenu

/-! # Haar sublevel decay from the moving physical angular tests

The finite derivative inequalities already available on the compact shape
and angular guard take the place of analyticity on the perturbed fibers.
The local box and finite-cover estimates apply to the same physical label.
-/

noncomputable section
open Set Filter Module Topology MeasureTheory Measure GlobalEmbedding.Upgrade GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch07.Sublevel CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation
open scoped InnerProductSpace ContDiff

namespace CriticalEmbedding.SignedPencils.P04

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [Nontrivial Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Compact smooth families with finite nonzero angular derivatives already
have a common broad exponent. The family is smooth on
a neighborhood of the guarded points. -/
theorem uniform_sublevel_from_finite_angular_readings (μ : Measure Z) [IsAddHaarMeasure μ]
    (f : Y × Z → ℝ) (T : Set Y) (K : Set Z) (hT : IsCompact T) (hK : IsCompact K) (n : ℕ)
    (hs : ∀ y ∈ T, ∀ x ∈ K, ContDiffAt ℝ ∞ f (y,x))
    (read : ∀ y ∈ T, ∀ x ∈ K, ∃ a ≤ n, ∃ v : Z,
      iteratedFDeriv ℝ a (fun w => f (y,w)) x (fun _ => v) ≠ 0) :
    ∃ D ε : ℝ, ∃ A : ℕ, 0 < D ∧ 0 < ε ∧ 0 < A ∧
      ∀ y ∈ T, ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |f (y,x)| ≤ t} ≤ ENNReal.ofReal (D * t ^ ((A : ℝ)⁻¹)) := by
  let O := interior {w : Y × Z | ContDiffAt ℝ n f w}
  have hO : IsOpen O := isOpen_interior
  have hO' (y) (hy : y ∈ T) (x) (hx : x ∈ K) : (y,x) ∈ O := by
    have hfinite : ContDiffAt ℝ n f (y,x) := (hs y hy x hx).of_le (by simp)
    exact mem_interior_iff_mem_nhds.mpr (hfinite.eventually (by simp))
  have hreg : ContDiffOn ℝ n f O := fun z hz =>
    (show ContDiffAt ℝ n f z from interior_subset hz).contDiffWithinAt
  obtain ⟨g,heq,hmeas,hnear⟩ := exists_localized_measurable_family hO hreg.continuousOn
  have hbound := exists_uniform_sublevel_of_local_witnesses μ T K hT hK (fun p y => g (p,y)) (by
    intro p hp x hx
    obtain ⟨a,ha,e,hread⟩ := read p hp x hx
    have hfin : ContDiffOn ℝ a f O := hreg.of_le (by exact_mod_cast ha)
    have hOpx := hO' p hp x hx
    let cut := fun w : Z => (p,w)
    have hcut : ContDiff ℝ ∞ cut := contDiff_const.prodMk contDiff_id
    have hOc : IsOpen (cut ⁻¹' O) := hO.preimage hcut.continuous
    have hfx := hfin.comp (hcut.of_le (by simp)).contDiffOn (mapsTo_preimage cut O)
    let F := fun z : Y × Z => iteratedDeriv a (fun t : ℝ => f (z.1,z.2+t • e)) 0
    have hline : F (p,x) ≠ 0 := by
      have diag : F (p,x) = iteratedFDeriv ℝ a (fun w => f (p,w)) x (fun _ => e) := by
        simpa only [F,cut,Function.comp_def] using
          iteratedDeriv_affineLine_eq_diagonal_of_contDiffOn hOc hfx hOpx e
      exact diag.trans_ne hread
    have hFc : ContinuousOn F O := continuousOn_angular_iteratedDeriv_of_contDiffOn hO hfin e
    let c := |F (p,x)|/2
    have hc : 0 < c := half_pos (abs_pos.mpr hline)
    have hsmall : c < |F (p,x)| := half_lt_self (abs_pos.mpr hline)
    have hfloor := ((hFc.continuousAt (hO.mem_nhds hOpx)).abs.eventually (Ioi_mem_nhds hsmall)).and (hO.mem_nhds hOpx)
    have hfloorg : ∀ᶠ z in 𝓝 (p,x), c ≤ |iteratedDeriv a (fun t : ℝ => g (z.1,z.2+t • e)) 0| := by
      filter_upwards [hfloor] with z hz
      have ht : Tendsto (fun t : ℝ => z.2+t • e) (𝓝 0) (𝓝 z.2) := by
        have h : ContinuousAt (fun t : ℝ => z.2+t • e) 0 := by fun_prop
        simpa using h.tendsto
      have same : iteratedDeriv a (fun t : ℝ => g (z.1,z.2+t • e)) 0 =
          iteratedDeriv a (fun t : ℝ => f (z.1,z.2+t • e)) 0 := by
        simpa only [Function.comp_def] using
          Filter.EventuallyEq.iteratedDeriv_eq a ((hnear z.1 z.2 hz.2).comp_tendsto ht)
      rw [same]
      exact hz.1.le
    by_cases haz : a = 0
    · have hval : {w : Y × Z | c ≤ |g w|} ∈ 𝓝 (p,x) := by
        change ∀ᶠ w : Y × Z in 𝓝 (p,x), c ≤ |g w|
        simpa [haz] using hfloorg
      obtain ⟨V,hV,S,hS,hrec⟩ := mem_nhds_prod_iff.mp hval
      exact ⟨V,S,0,c,0,hV,hS,hc,le_rfl,fun _ q hq w hw => hrec ⟨hq,hw⟩,
        fun h => (Nat.lt_irrefl _ h).elim⟩
    · have he : e ≠ 0 := by
        rintro rfl
        apply hline
        simp [F,iteratedDeriv_const,haz]
      have hsmooth : ∀ᶠ z in 𝓝 (p,x), ContDiffAt ℝ a (fun w => g (z.1,w)) z.2 := by
        filter_upwards [hO.mem_nhds hOpx] with z hz
        have hf := (hfin.contDiffAt (hO.mem_nhds hz)).comp z.2 (contDiffAt_const.prodMk contDiffAt_id)
        exact hf.congr_of_eventuallyEq (hnear z.1 z.2 hz)
      obtain ⟨V,S,D,hV,hS,_,hD,hw⟩ := exists_parametric_local_sublevel_estimate_on μ T (fun q _ => hmeas q)
        he (Nat.pos_of_ne_zero haz) hc hsmooth hfloorg
      exact ⟨V,S,a,c,D,hV,hS,hc,hD,fun h => (haz h).elim,fun _ => hw⟩)
  obtain ⟨D,ε,A,hD,hε,hA,hb⟩ := hbound
  refine ⟨D,ε,A,hD,hε,hA,?_⟩
  intro p hp t ht hs
  apply (measure_mono ?_).trans (hb p hp t ht hs)
  rintro x ⟨hx,hx'⟩
  exact ⟨hx,by rw [heq (hO' p hp x hx)]; exact hx'⟩

/-- Apply the estimate to the compact sphere of coefficients in the fixed
homogeneous coordinates of the ambient projective chart. -/
theorem uniform_homogeneous_sublevel_from_angular_readings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Z) [IsAddHaarMeasure μ] (ψ : Y × Z → E) (T : Set Y) (K : Set Z)
    (hT : IsCompact T) (hK : IsCompact K) (n : ℕ)
    (hs : ∀ y ∈ T, ∀ x ∈ K, ContDiffAt ℝ ∞ ψ (y,x))
    (read : ∀ y ∈ T, ∀ Q : QuadraticForm ℝ (ℝ × E), homogeneousCoefficientNorm Q = 1 →
      ∀ x ∈ K, ∃ a ≤ n, ∃ v : Z, iteratedFDeriv ℝ a (fun w => Q (1,ψ (y,w))) x (fun _ => v) ≠ 0) :
    ∃ D ε : ℝ, ∃ A : ℕ, 0 < D ∧ 0 < ε ∧ 0 < A ∧
      ∀ y ∈ T, ∀ Q : QuadraticForm ℝ (ℝ × E), homogeneousCoefficientNorm Q = 1 → ∀ t : ℝ, 0 < t → t < ε →
        μ {x ∈ K | |Q (1,ψ (y,x))| ≤ t} ≤ ENNReal.ofReal (D * t ^ ((A : ℝ)⁻¹)) := by
  let m := finrank ℝ (ℝ × E)
  let χ := homogeneousCoordinateEquiv E
  let Coeff := ((Fin m × Fin m) → ℝ) →L[ℝ] ℝ
  let v := fun w : Y × Z => χ (1,ψ w)
  let f := fun w : (Coeff × Y) × Z => w.1.1 (fun ij => v (w.1.2,w.2) ij.1 * v (w.1.2,w.2) ij.2)
  let G := quadraticCoefficientSphere m ×ˢ T
  have hG : IsCompact G := (isCompact_quadraticCoefficientSphere m).prod hT
  have hval (q : QuadraticForm ℝ (Fin m → ℝ)) (p : Y) (w : Z) :
      f ((quadraticCoefficientFunctional q,p),w) = q (χ (1,ψ (p,w))) :=
    quadraticCoefficientFunctional_apply_outer _ _
  have hf : ∀ p ∈ G, ∀ x ∈ K, ContDiffAt ℝ ∞ f (p,x) := by
    intro p hp x hx
    have hψ := (hs p.2 hp.2 x hx).comp (p,x) ((contDiff_snd.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
    have hv : ContDiffAt ℝ ∞ (fun w : (Coeff × Y) × Z => v (w.1.2,w.2)) (p,x) :=
      χ.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk hψ)
    have hfeat := contDiffAt_pi.mpr (fun ij : Fin m × Fin m =>
      (contDiffAt_pi.mp hv ij.1).mul (contDiffAt_pi.mp hv ij.2))
    exact ((contDiff_fst.comp contDiff_fst).contDiffAt).clm_apply hfeat
  obtain ⟨D,ε,A,hD,hε,hA,hb⟩ := uniform_sublevel_from_finite_angular_readings μ f G K hG hK n hf (by
    rintro ⟨ℓ,p⟩ ⟨⟨hℓ,q,rfl⟩,hp⟩ x hx
    let Q := q.comp χ.toLinearEquiv.toLinearMap
    have hQ : homogeneousCoefficientNorm Q = 1 := by
      have he : Q.comp χ.symm.toLinearEquiv.toLinearMap = q := by ext w; simp [Q]
      change ‖quadraticCoefficientFunctional (Q.comp χ.symm.toLinearEquiv.toLinearMap)‖ = 1
      rw [he]
      have hnorm : ‖quadraticCoefficientLinearMap m q‖ = 1 := by simpa using hℓ
      rw [show quadraticCoefficientLinearMap m q = quadraticCoefficientFunctional q from rfl] at hnorm
      exact hnorm
    obtain ⟨a,ha,e,hv⟩ := read p hp Q hQ x hx
    have he (w : Z) : f ((quadraticCoefficientLinearMap m q,p),w) = Q (1,ψ (p,w)) :=
      hval q p w
    exact ⟨a,ha,e,by simpa only [he] using hv⟩)
  refine ⟨D,ε,A,hD,hε,hA,?_⟩
  intro p hp Q hQ t ht hsmall
  let q := Q.comp χ.symm.toLinearEquiv.toLinearMap
  have hqnorm : ‖quadraticCoefficientFunctional q‖ = 1 := by
    simpa only [q,χ,m,homogeneousCoefficientNorm] using hQ
  have hmem : (quadraticCoefficientFunctional q,p) ∈ G := ⟨⟨by simpa using hqnorm,⟨q,rfl⟩⟩,hp⟩
  have he (w : Z) : f ((quadraticCoefficientFunctional q,p),w) = Q (1,ψ (p,w)) := by
    rw [hval]
    exact congrArg Q (χ.symm_apply_apply _)
  simpa only [he] using hb _ hmem t ht hsmall

variable {V S N P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Quantitative physical conclusion on one fixed closed angular ball and
one positive closed ball of full shapes. The measure is any Haar measure
in those ordinary angular coordinates. -/
def MovingOrdinarySublevelOn (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (ψ : (S →L[ℝ] N) × Z → P) (z : Z) (ρ δ : ℝ) : Prop :=
      finrank ℝ Z + 5 = finrank ℝ V ∧ ψ (C₀,z) = p₀ ∧ 0 < ρ ∧ 0 < δ ∧
      (∀ C ∈ Metric.closedBall C₀ ρ, Function.Surjective C ∧ rankQKernelGraph C₀ C σ ∈ C.ker ∧
        ∀ x ∈ Metric.closedBall z δ,
          let ξ := chart (1,ψ (C,x))
          finrank ℝ (mixedStressPencil j C ξ).ker = 2 ∧
          0 < sign * mixedStressCovector j ξ ξ (rankQKernelGraph C₀ C σ)) ∧
      ∀ μ : Measure Z, IsAddHaarMeasure μ →
        ∃ D ε : ℝ, ∃ A : ℕ, 0 < D ∧ 0 < ε ∧ 0 < A ∧
          ∀ C ∈ Metric.closedBall C₀ ρ, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
            homogeneousCoefficientNorm (Q.comp chart.toLinearMap) = 1 → ∀ t : ℝ, 0 < t → t < ε →
            μ {x ∈ Metric.closedBall z δ | |Q (chart (1,ψ (C,x)))| ≤ t} ≤ ENNReal.ofReal (D*t^((A:ℝ)⁻¹))

def MovingOrdinarySublevel (r : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P) : Prop :=
  ∃ d : ℕ,
    let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
    ∃ ψ : (S →L[ℝ] N) × Z → P, ∃ z : Z, ∃ ρ δ : ℝ,
      MovingOrdinarySublevelOn j C₀ chart σ sign p₀ ψ z ρ δ

theorem moving_ordinary_sublevel_on_of_quadratic_floor_on {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P) (d : ℕ)
    (ψ : (S →L[ℝ] N) × (RectPivotData (r-2) 2 2 × (Fin d → ℝ)) → P)
    (z : RectPivotData (r-2) 2 2 × (Fin d → ℝ)) (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r-2) 2 2 × (Fin d → ℝ))))
    (n : ℕ) (c : ℝ) (host : MovingOrdinaryQuadraticFloorOn j C₀ chart σ sign p₀ ψ z δ s n c) :
    ∃ ρ : ℝ, MovingOrdinarySublevelOn j C₀ chart σ sign p₀ ψ z ρ δ := by
  obtain ⟨hdim,hcenter,hδ,hc,h⟩ := host
  let Z := RectPivotData (r-2) 2 2 × (Fin d → ℝ)
  letI : Nontrivial Z := ordinary_pivot_model_nontrivial hr
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp h
  have hmem (C) (hC : C ∈ Metric.closedBall C₀ (ρ/2)) : C ∈ Metric.ball C₀ ρ :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hC).trans_lt (half_lt_self hρ))
  refine ⟨ρ/2,hdim,hcenter,half_pos hρ,hδ,?_,?_⟩
  · intro C hC
    obtain ⟨hon,hker,hnode,_⟩ := hball (hmem C hC)
    exact ⟨hon,hker,fun x hx => (hnode x hx).2⟩
  · intro μ hμ
    letI : IsAddHaarMeasure μ := hμ
    obtain ⟨D,ε,A,hD,hε,hA,hb⟩ := uniform_homogeneous_sublevel_from_angular_readings μ ψ
      (Metric.closedBall C₀ (ρ/2)) (Metric.closedBall z δ) (isCompact_closedBall _ _) (isCompact_closedBall _ _) n
      (fun C hC x hx => ((hball (hmem C hC)).2.2.1 x hx).1) (by
        intro C hC Q hQ x hx
        let q := Q.comp chart.symm.toLinearMap
        have he : q.comp chart.toLinearMap = Q := by ext v; simp [q]
        obtain ⟨k,hk,hle,hk'⟩ := (hball (hmem C hC)).2.2.2 q (by simpa only [he] using hQ) x hx
        have hid (w : Z) : q (chart (1,ψ (C,w))) = Q (1,ψ (C,w)) := congrArg Q (chart.symm_apply_apply _)
        exact ⟨k.1,hle,k.2,abs_pos.mp (hc.trans (by simpa only [hid] using hk'))⟩)
    exact ⟨D,ε,A,hD,hε,hA,fun C hC Q hQ => hb C hC (Q.comp chart.toLinearMap) hQ⟩

theorem moving_ordinary_sublevel_of_quadratic_floor {r : ℕ} (hr : 4 ≤ r) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C₀ : S →L[ℝ] N) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (p₀ : P)
    (host : MovingOrdinaryQuadraticFloor r j C₀ chart σ sign p₀) :
    MovingOrdinarySublevel r j C₀ chart σ sign p₀ := by
  obtain ⟨d,ψ,z,δ,s,n,c,h⟩ := host
  obtain ⟨ρ,hρ⟩ := moving_ordinary_sublevel_on_of_quadratic_floor_on hr j C₀ chart σ sign p₀ d ψ z δ s n c h
  exact ⟨d,ψ,z,ρ,δ,hρ⟩

variable {K ι κ : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The same marked ordinary point carries the spectral derivative and
Gaussian, and is the center of the moving all-quadratics host. -/
theorem exists_ambient_spectral_direction_with_moving_sublevel {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (chart : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (slice : K →L[ℝ] P) (σ : C.ker) (sign : ℝ)
    (hsign : 0 < sign * mixedStressPencil j C (chart (1,0)) (chart (1,0)) σ)
    (hcor : finrank ℝ (mixedStressPencil j C (chart (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (chart (1,0)))).comp
      ((mixedStressRieszPencil j C).comp (affineAngularSlice chart slice))))
    (b₁ b₂ : (mixedStressRieszPencil j C (chart (1,0))).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C (chart (1,0))).rangeᗮ)
    (hgood :
      let u := chart (1,0)
      let red := (mixedStressRieszPencil j C u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC e u b₁ row
      let B := materialShapeTables j metric C dC e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h)) : 
    ∃ path : ℝ → K, ∃ t₀ : ℝ,
      AmbientSpectralDirectionOn r j metric C dC e chart slice σ sign path t₀ ∧
      MovingOrdinarySublevel r j C chart σ sign (slice (path t₀)) := by
  obtain ⟨p,t,h,host⟩ := exists_ambient_spectral_direction_with_moving_quadratic_floor hr j metric hm e
    C dC hC hdim chart slice σ sign hsign hcor hn b₁ b₂ target hgood
  exact ⟨p,t,h,moving_ordinary_sublevel_of_quadratic_floor hr j C chart σ sign (slice (p t)) host⟩

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.uniform_sublevel_from_finite_angular_readings
#print axioms CriticalEmbedding.SignedPencils.P04.exists_ambient_spectral_direction_with_moving_sublevel
