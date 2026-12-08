import CriticalEmbedding.SignedPencils.P04.JointShapeSchurOpening
import CriticalEmbedding.SignedPencils.P04.PhysicalShapePhaseWindow

/-! # One ordinary crossing and one spectral time for a varying full shape jet

The shape, its material derivative, the nonzero Schur opening and the time
vary in a single chart. A fixed opening and one ball of shape jets share
both spectral endpoints, the same strict time derivative, and the same
quadratic target. The finite Gaussian inverse uses the Hessian and columns
at the hitting time of that jet.
-/

noncomputable section
open Set Filter Module Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Correction.Phase1
open scoped InnerProductSpace ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.SignedPencils.P04

variable {V S N P ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The same real-parameter branch carries the ordinary equations and
the open phase conditions throughout a compact time bracket. -/
def FullShapeSpectralWindow (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis ι ℝ V) (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (b : Fin 2 → StrongDual ℝ V) (δ : ℝ)
    (guard : Set (StrongDual ℝ V) := Set.univ) : Prop :=
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let Y := (J × ℝ) × ℝ
  ∃ p : Y → P, ∃ r : Y → Fin 2 → StrongDual ℝ V, ∃ Q : Y → Fin 2 → S,
    ∃ g : Y → ℂ, ∃ H : Y → Matrix ι ι ℂ, ∃ τ : J × ℝ → ℝ, ∃ q : ℚ,
    ∃ L R η ρ μ k : ℝ,
    let ξ := fun z => u + D (p z)
    let tab := fun z : Y => fun ν => fullShapeJetTable j metric e z.1.1 (ξ z) (r z ν) (Q z)
    let U := fun z => rightChartColumns (openedRightTable (fun ν => (tab z ν).1)) (g z)
    let T := fun z => rightChartColumns (openedRightTable (fun ν => (tab z ν).2)) (g z)
    let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
    let ratio := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
    (∀ t, ξ (((C₀,d₀),0),t) = u ∧ r (((C₀,d₀),0),t) = b) ∧
    0 < L ∧ L < R ∧ R < δ ∧ 0 < η ∧ 0 < ρ ∧ 0 < μ ∧ 0 < k ∧
    ∀ jet : J, dist jet (C₀,d₀) ≤ ρ → ∀ s : ℝ, 0 < s → s ≤ ρ →
      let y := (jet,s)
      let stress := rankQKernelGraph C₀ jet.1 σ
      Function.Surjective jet.1 ∧ (rankQKernelGraph C₀ jet.1).range = jet.1.ker ∧ stress ∈ jet.1.ker ∧
      ContDiffAt ℝ ∞ τ y ∧ ratio (y,L) + η < quadraticSurd q ∧ quadraticSurd q + η < ratio (y,R) ∧
      (∀ t ∈ Icc L R,
        let z := (y,t)
        let d : ℂ := ((-4 * (phaseRowGram (U z) (T z) 0 1).im : ℝ) : ℂ)
        ContDiffAt ℝ ∞ ξ z ∧ (∀ i, ContDiffAt ℝ ∞ (fun w => r w i) z) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun w => Q w i) z) ∧
        finrank ℝ (mixedStressPencil j jet.1 (ξ z)).ker = 2 ∧
        0 < sign * mixedStressCovector j (ξ z) (ξ z) stress ∧
        (∀ i, mixedStressPencil j jet.1 (ξ z) (r z i) = 0) ∧
        (∀ i, Q z i ∈ jet.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0) ∧
        ContDiffAt ℝ ∞ g z ∧ ‖g z‖ < 1 ∧ phaseCompatibilityMatrix (U z) (T z) = 0 ∧
        HasDerivAt (physicalCompatibilityCurve (U z) (T z)) d 0 ∧ d ≠ 0 ∧
        ContDiffAt ℝ ∞ H z ∧ (H z).transpose = H z ∧ H z * U z = T z ∧
        (phaseImaginaryWeight (H z)).PosDef ∧ (phaseRowGram (U z) (T z)).PosDef ∧
        ContDiffAt ℝ ∞ ratio z ∧ μ < deriv (fun t => ratio (y,t)) t ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j jet.1 (ξ z))).comp
          ((mixedStressRieszPencil j jet.1).comp D)) ∧
        Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j jet.1 (ξ z))).comp
          (mixedStressRieszPencil j jet.1)) ∧ ξ z ∈ guard) ∧
      τ y ∈ Ioo L R ∧ ratio (y,τ y) = quadraticSurd q ∧
      (∀ t ∈ Icc L R, ratio (y,t) = quadraticSurd q ↔ t = τ y) ∧
      (∀ t ∈ Icc L R, |t-τ y| ≤ |ratio (y,t)-quadraticSurd q| / μ) ∧
      (∀ n m : ℕ, k / ((n : ℝ)+1)^2 ≤ |((n : ℝ)+1) * spectralPlus (gramCross (Z (y,τ y))) (gramDet (Z (y,τ y))) +
        ((m : ℝ)+1) * spectralMinus (gramCross (Z (y,τ y))) (gramDet (Z (y,τ y)))|) ∧
      OpenedScalarCorrection e (ξ (y,τ y)) (H (y,τ y)) (U (y,τ y)) (T (y,τ y))

section MatrixWindow

variable {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [AddCommGroup W] [Module ℝ W]

private def windowColumns (X : A × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (g : A × ℝ → ℂ) (z : A × ℝ) :=
  rightChartColumns (physicalRightColumns (X z) b) (g z)

private def windowZ (H : A × ℝ → Matrix ι ι ℂ)
    (U : A × ℝ → Matrix ι (Fin 2) ℂ) (z : A × ℝ) :=
  sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)

private def windowRatio (H : A × ℝ → Matrix ι ι ℂ)
    (U : A × ℝ → Matrix ι (Fin 2) ℂ) (z : A × ℝ) :=
  spectralRatio (gramCross (windowZ H U z)) (gramDet (windowZ H U z))

private structure WindowReading (g : A × ℝ → ℂ) (H : A × ℝ → Matrix ι ι ℂ)
    (U T : A × ℝ → Matrix ι (Fin 2) ℂ) (μ : ℝ) (p : A) (t : ℝ) : Prop where
  slope : μ < deriv (fun s => windowRatio H U (p,s)) t
  ratioSmooth : ContDiffAt ℝ ∞ (windowRatio H U) (p,t)
  gSmooth : ContDiffAt ℝ ∞ g (p,t)
  gSize : ‖g (p,t)‖ < 1
  uSmooth : ContDiffAt ℝ ∞ U (p,t)
  tSmooth : ContDiffAt ℝ ∞ T (p,t)
  compatible : phaseCompatibilityMatrix (U (p,t)) (T (p,t)) = 0
  hSmooth : ContDiffAt ℝ ∞ H (p,t)
  symmetric : (H (p,t)).transpose = H (p,t)
  equation : H (p,t) * U (p,t) = T (p,t)
  positive : (phaseImaginaryWeight (H (p,t))).PosDef
  gramPositive : (phaseRowGram (U (p,t)) (T (p,t))).PosDef
  gramEq : twoColumnGram (windowZ H U (p,t)) = phaseRowGram (U (p,t)) (T (p,t))

private structure WindowSlice (g : A × ℝ → ℂ) (H : A × ℝ → Matrix ι ι ℂ)
    (U T : A × ℝ → Matrix ι (Fin 2) ℂ) (τ : A → ℝ)
    (q : ℚ) (L R μ k : ℝ) (p : A) : Prop where
  timeSmooth : ContDiffAt ℝ ∞ τ p
  point : ∀ t ∈ Icc L R, WindowReading g H U T μ p t
  inside : τ p ∈ Ioo L R
  hit : windowRatio H U (p,τ p) = quadraticSurd q
  uniqueTime : ∀ t ∈ Icc L R, windowRatio H U (p,t) = quadraticSurd q ↔ t = τ p
  inverseTime : ∀ t ∈ Icc L R, |t-τ p| ≤ |windowRatio H U (p,t)-quadraticSurd q| / μ
  divisor : ∀ n m : ℕ, k / ((n : ℝ)+1)^2 ≤
    |((n : ℝ)+1) * spectralPlus (gramCross (windowZ H U (p,τ p))) (gramDet (windowZ H U (p,τ p))) +
      ((m : ℝ)+1) * spectralMinus (gramCross (windowZ H U (p,τ p))) (gramDet (windowZ H U (p,τ p)))|

private def CoarseMatrixWindow (X F : A × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (o : A) (cap : ℝ) : Prop :=
  ∃ g : A × ℝ → ℂ, ∃ H : A × ℝ → Matrix ι ι ℂ, ∃ τ : A → ℝ,
    ∃ q : ℚ, ∃ L t R μ k ρ : ℝ,
      let U := windowColumns X b g
      let T := windowColumns F b g
      0 < L ∧ L < t ∧ t < R ∧ R < cap ∧ 0 < μ ∧ 0 < k ∧ 0 < ρ ∧
      τ o = t ∧ windowRatio H U (o,t) = quadraticSurd q ∧
      (phaseRowGram (U (o,t)) (T (o,t)) 0 1).im ≠ 0 ∧
      ∀ p : A, dist p o ≤ ρ → WindowSlice g H U T τ q L R μ k p

private def InnerMatrixWindow (X F : A × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ)
    (b : Fin 2 → W) (o : A) (cap : ℝ) : Prop :=
  ∃ g : A × ℝ → ℂ, ∃ H : A × ℝ → Matrix ι ι ℂ, ∃ τ : A → ℝ,
    ∃ q : ℚ, ∃ L R η μ k ρ : ℝ,
      let U := windowColumns X b g
      let T := windowColumns F b g
      0 < L ∧ L < R ∧ R < cap ∧ 0 < η ∧ 0 < μ ∧ 0 < k ∧ 0 < ρ ∧
      ∀ p : A, dist p o ≤ ρ →
        WindowSlice g H U T τ q L R μ k p ∧
        windowRatio H U (p,L)+η < quadraticSurd q ∧
        quadraticSurd q+η < windowRatio H U (p,R) ∧
        ∀ t ∈ Icc L R, (phaseRowGram (U (p,t)) (T (p,t)) 0 1).im ≠ 0

private theorem coarse_matrix_of_spectral_center [CompleteSpace A]
    (X F : A × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (p₀ : A)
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
      a c₀ c₁ t₀ = quadraticSurd q)
    (cap : ℝ) (hl : 0 < l) (hr : r < cap) : CoarseMatrixWindow X F b p₀ cap := by
  classical
  obtain ⟨g,H,hg₀,_,_,hvalue,L,R,η,c,M,ρ,ε,τ,hlL,hLt,htR,hRr,_,hc,_,hρ,hε,_,hτ,hwin⟩ :=
    exists_uniform_physical_shifted_divisor_reserve X F b p₀ X₀ F₀ a c₀ c₁ q hlt htr hμ
      hX hF hmatch hzero hbase him hfloor hcenter
  have him' : (phaseRowGram (windowColumns X b g (p₀,t₀))
      (windowColumns F b g (p₀,t₀)) 0 1).im ≠ 0 := by
    simpa only [windowColumns,hg₀,rightChartColumns,zero_smul,add_zero,
      hmatch.self_of_nhds.1,hmatch.self_of_nhds.2] using him
  refine ⟨g,H,τ,q,L,t₀,R,μ/2,c*ε,ρ,hl.trans hlL,hLt,htR,hRr.trans hr,
    half_pos hμ,mul_pos hc hε,hρ,hτ,hvalue,him',?_⟩
  intro p hp
  obtain ⟨smooth,_,_,point,inside,hit,uniqueTime,inverseTime,divisor⟩ := hwin p hp
  refine ⟨smooth,?_,inside,hit,uniqueTime,inverseTime,fun n m => (divisor n m).1⟩
  intro t ht
  obtain ⟨hslope,hratio,hg,hsize,hU,hT,hcompat,hH,hHt,hXF,hpos,_,hGram,hEq,_⟩ :=
    (point t ht).1
  exact ⟨hslope,hratio,hg,hsize,hU,hT,hcompat,hH,hHt,hXF,hpos,hGram,hEq⟩

private theorem coarse_matrix_of_crossing [CompleteSpace A]
    (X F : A × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (p₀ : A)
    (X₀ F₀ : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : 0 < physicalRealForm X₀ F₀ a a)
    (hc : 0 < physicalRealForm X₀ F₀ c₀ c₀)
    (hac : physicalRealForm X₀ F₀ a c₀ = 0)
    (hread : ∀ s : ℝ,
      physicalCompatibilityRealForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
      physicalCompatibilityImagForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
      physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s)
    (hX : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun y => X y (b v)) z)
    (hF : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun y => F y (b v)) z)
    (hmatch : ∀ᶠ s in 𝓝 (0 : ℝ),
      physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
      physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁)) :
    CoarseMatrixWindow X F b p₀ δ := by
  obtain ⟨q,l,t,r,μ,hl,hlt,htr,hr,hμ,hXt,hFt,hmt,hzero,hbase,him,hfloor,hcenter⟩ :=
    exists_spectral_inputs_of_physical_crossing X F b p₀ X₀ F₀ a c₀ c₁ δ hδ
      ha hc hac hread hX hF hmatch
  exact coarse_matrix_of_spectral_center X F b p₀ X₀ F₀ a c₀ c₁ q hlt htr hμ
    hXt hFt hmt hzero hbase him hfloor hcenter δ hl hr

private theorem inner_matrix_of_coarse
    (X F : A × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (o : A) (cap : ℝ)
    (coarse : CoarseMatrixWindow X F b o cap) : InnerMatrixWindow X F b o cap := by
  classical
  obtain ⟨g,H,τ,q,L₀,t₀,R₀,μ,k,ρ₀,hl,hLt,htR,hr,hμ,hk,hρ₀,hτ₀,hvalue,hIm₀,hwin⟩ := coarse
  let U := windowColumns X b g
  let T := windowColumns F b g
  let ratio := windowRatio H U
  have base : WindowSlice g H U T τ q L₀ R₀ μ k o := hwin o ((dist_self o).le.trans hρ₀.le)
  have hw := base.point t₀ ⟨hLt.le,htR.le⟩
  have hpair : Continuous (fun v : Matrix ι (Fin 2) ℂ × Matrix ι (Fin 2) ℂ =>
      (phaseRowGram v.1 v.2 0 1).im) := by
    simp only [phaseRowGram,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    fun_prop
  have hops : ∀ᶠ z in 𝓝 (o,t₀), (phaseRowGram (U z) (T z) 0 1).im ≠ 0 :=
    (hpair.continuousAt.comp (hw.uSmooth.continuousAt.prodMk hw.tSmooth.continuousAt)).eventually_ne hIm₀
  rw [nhds_prod_eq] at hops
  obtain ⟨host,hhost,I,hI,hrect⟩ := Filter.eventually_prod_iff.mp hops
  have hds : ∀ t ∈ Icc L₀ R₀, μ ≤ deriv (fun t => ratio (o,t)) t :=
    fun t ht => (base.point t ht).slope.le
  obtain ⟨L,R,η,hL₀,hLt',htR',hR₀,hη,hlo,hhi,hinside⟩ :=
    exists_inner_closed_bracket_at_same_center hLt htR hμ hds hI
  have hLR := hLt'.trans htR'
  have hsub {t : ℝ} (ht : t ∈ Icc L R) : t ∈ Icc L₀ R₀ :=
    ⟨hL₀.le.trans ht.1,ht.2.trans hR₀.le⟩
  have hLs : ContinuousAt (fun y : A => ratio (y,L)) o :=
    (base.point L (hsub (left_mem_Icc.mpr hLR.le))).ratioSmooth.continuousAt.comp
      (f := fun y : A => (y,L)) (continuousAt_id.prodMk continuousAt_const)
  have hRs : ContinuousAt (fun y : A => ratio (y,R)) o :=
    (base.point R (hsub (right_mem_Icc.mpr hLR.le))).ratioSmooth.continuousAt.comp
      (f := fun y : A => (y,R)) (continuousAt_id.prodMk continuousAt_const)
  have hleft : ∀ᶠ y in 𝓝 o, ratio (y,L)+η < quadraticSurd q :=
    (hLs.add continuousAt_const).eventually (Iio_mem_nhds (hlo.trans_eq hvalue))
  have hright : ∀ᶠ y in 𝓝 o, quadraticSurd q+η < ratio (y,R) :=
    hRs.eventually (Ioi_mem_nhds ((congrArg (fun z : ℝ => z+η) hvalue).symm.trans_lt hhi))
  have hτnear : ∀ᶠ y in 𝓝 o, τ y ∈ Ioo L R :=
    base.timeSmooth.continuousAt.eventually (Ioo_mem_nhds (hτ₀.symm ▸ hLt') (hτ₀.symm ▸ htR'))
  let win : Set A := {y | host y ∧ ratio (y,L)+η < quadraticSurd q ∧
    quadraticSurd q+η < ratio (y,R) ∧ τ y ∈ Ioo L R}
  have nwin : win ∈ 𝓝 o := hhost.and (hleft.and (hright.and hτnear))
  obtain ⟨ε,hε,hsmall⟩ := (Metric.mem_nhds_iff (α := A) (x := o) (s := win)).mp nwin
  let ρ := min ρ₀ ε / 2
  have hm := lt_min hρ₀ hε
  have hlt : ρ < min ρ₀ ε := half_lt_self hm
  refine ⟨g,H,τ,q,L,R,η,μ,k,ρ,hl.trans hL₀,hLR,hR₀.trans hr,hη,hμ,hk,half_pos hm,?_⟩
  intro y hy
  obtain ⟨hyW,hyL,hyR,hyτ⟩ := hsmall
    (Metric.mem_ball.mpr (hy.trans_lt (hlt.trans_le (min_le_right _ _))))
  have slice := hwin y (hy.trans (hlt.le.trans (min_le_left _ _)))
  exact ⟨⟨slice.timeSmooth,fun t ht => slice.point t (hsub ht),hyτ,slice.hit,
    fun t ht => slice.uniqueTime t (hsub ht),fun t ht => slice.inverseTime t (hsub ht),slice.divisor⟩,
    hyL,hyR,fun t ht => hrect hyW (hinside t ht)⟩

end MatrixWindow

private theorem window_scalar_correction (e : Basis ι ℝ V) (ξ : StrongDual ℝ V)
    (H : Matrix ι ι ℂ) (U T : Matrix ι (Fin 2) ℂ) (q : ℚ)
    (hsym : H.transpose = H) (hXF : H * U = T) (hpos : (phaseImaginaryWeight H).PosDef)
    (hG : (twoColumnGram (sqrtWeightedColumns (phaseImaginaryWeight H) U)).PosDef)
    (hhit : let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
      spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q) :
    OpenedScalarCorrection e ξ H U T := by
  let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
  have hirr : Irrational (spectralPlus (gramCross Z) (gramDet Z) /
      |spectralMinus (gramCross Z) (gramDet Z)|) := by
    have value : spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q := hhit
    change Irrational (spectralRatio (gramCross Z) (gramDet Z))
    rw [value]
    exact quadraticSurd_irrational q
  let grad := ξ.comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hsm,hgrad,hess,hdec,_⟩ := materialScalarPhase_jet_and_decay grad H hsym hpos
  refine ⟨hsym,hXF,hpos,hsm,hgrad,hess,hdec,?_⟩
  intro n m hm g₁ g₂ hd
  exact (whitened_gaussian_curl_solution Z hG hirr n m hm g₁ g₂ hd).2

private abbrev WindowJet (V S N : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup N] [NormedSpace ℝ N] :=
  (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)

private structure OpeningReadings (j : S ≃ₗ[ℝ] SymmetricSquare V) (C₀ : S →L[ℝ] N)
    (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (guard : Set (StrongDual ℝ V))
    (ξ : (WindowJet V S N × ℝ) × ℝ → StrongDual ℝ V)
    (r : (WindowJet V S N × ℝ) × ℝ → Fin 2 → StrongDual ℝ V)
    (Q : (WindowJet V S N × ℝ) × ℝ → Fin 2 → S) (z : (WindowJet V S N × ℝ) × ℝ) : Prop where
  onto : Function.Surjective z.1.1.1
  graph : (rankQKernelGraph C₀ z.1.1.1).range = z.1.1.1.ker
  stress : rankQKernelGraph C₀ z.1.1.1 σ ∈ z.1.1.1.ker
  angleSmooth : ContDiffAt ℝ ∞ ξ z
  rightSmooth : ∀ i, ContDiffAt ℝ ∞ (fun w => r w i) z
  leftSmooth : ∀ i, ContDiffAt ℝ ∞ (fun w => Q w i) z
  corank : z.1.2 ≠ 0 → finrank ℝ (mixedStressPencil j z.1.1.1 (ξ z)).ker = 2
  signed : 0 < sign * mixedStressCovector j (ξ z) (ξ z) (rankQKernelGraph C₀ z.1.1.1 σ)
  rightNull : ∀ i, mixedStressPencil j z.1.1.1 (ξ z) (r z i) = 0
  leftNull : ∀ i, Q z i ∈ z.1.1.1.ker ∧ ∀ β, mixedStressCovector j (ξ z) β (Q z i) = 0
  restricted : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1.1 (ξ z))).comp
    ((mixedStressRieszPencil j z.1.1.1).comp D))
  full : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j z.1.1.1 (ξ z))).comp
    (mixedStressRieszPencil j z.1.1.1))
  guarded : ξ z ∈ guard

private theorem assemble_shape_spectral_window (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (u : StrongDual ℝ V)
    (D : P →L[ℝ] StrongDual ℝ V) (σ : C₀.ker) (sign : ℝ) (b : Fin 2 → StrongDual ℝ V)
    (δ E : ℝ) (hE : 0 < E) (guard : Set (StrongDual ℝ V))
    (p : (WindowJet V S N × ℝ) × ℝ → P)
    (r : (WindowJet V S N × ℝ) × ℝ → Fin 2 → StrongDual ℝ V)
    (Q : (WindowJet V S N × ℝ) × ℝ → Fin 2 → S)
    (center : ∀ t : ℝ, u + D (p (((C₀,d₀),0),t)) = u ∧ r (((C₀,d₀),0),t) = b)
    (geometry : ∀ z ∈ Metric.ball (((C₀,d₀),(0:ℝ)),(0:ℝ)) E,
      OpeningReadings j C₀ D σ sign guard (fun w => u+D (p w)) r Q z)
    (spectral :
      let tab := fun z : (WindowJet V S N × ℝ) × ℝ => fun ν =>
        fullShapeJetTable j metric e z.1.1 (u+D (p z)) (r z ν) (Q z)
      let X := fun z => Fintype.linearCombination ℝ (fun ν => (tab z ν).1)
      let F := fun z => Fintype.linearCombination ℝ (fun ν => (tab z ν).2)
      InnerMatrixWindow X F (fun ν : Fin 2 => Pi.single ν (1:ℝ)) ((C₀,d₀),0) (min δ E)) :
    FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign b δ guard := by
  classical
  let o : WindowJet V S N × ℝ := ((C₀,d₀),0)
  obtain ⟨g,H,τ,q,L,R,η,μ,k,ρ₀,hL,hLR,hcap,hη,hμ,hk,hρ₀,window⟩ := spectral
  let ρ := min E ρ₀
  have hρ : 0 < ρ := lt_min hE hρ₀
  refine ⟨p,r,Q,g,H,τ,q,L,R,η,ρ/2,μ,k,center,hL,hLR,
    hcap.trans_le (min_le_left _ _),hη,half_pos hρ,hμ,hk,?_⟩
  intro jet hjet s hs hsr
  let y := (jet,s)
  have hyd : dist y o ≤ ρ/2 := by
    simpa only [y,o,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs] using max_le hjet hsr
  have hyd' : dist y o < ρ := hyd.trans_lt (half_lt_self hρ)
  obtain ⟨slice,hyl,hyr,hIm⟩ := window y (hyd'.le.trans (min_le_right _ _))
  have hgeo (t : ℝ) (ht : t ∈ Icc L R) := by
    have htpos := hL.trans_le ht.1
    have htE : t < E := (ht.2.trans_lt hcap).trans_le (min_le_right _ _)
    have hz : (y,t) ∈ Metric.ball (o,0) E := by
      simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos htpos] using
        max_lt (hyd'.trans_le (min_le_left _ _)) htE
    exact geometry (y,t) hz
  have start := hgeo L (left_mem_Icc.mpr hLR.le)
  refine ⟨start.onto,start.graph,start.stress,slice.timeSmooth,hyl,hyr,?_,slice.inside,slice.hit,
    slice.uniqueTime,slice.inverseTime,slice.divisor,?_⟩
  · intro t ht
    have geom := hgeo t ht
    have read := slice.point t ht
    obtain ⟨hroot,hrootne⟩ := simple_root_at_recentered_columns _ _ read.compatible (hIm t ht)
    exact ⟨geom.angleSmooth,geom.rightSmooth,geom.leftSmooth,geom.corank hs.ne',geom.signed,
      geom.rightNull,geom.leftNull,read.gSmooth,read.gSize,read.compatible,hroot,hrootne,
      read.hSmooth,read.symmetric,read.equation,read.positive,read.gramPositive,read.ratioSmooth,
      read.slope,geom.restricted,geom.full,geom.guarded⟩
  · have read := slice.point (τ y) ⟨slice.inside.1.le,slice.inside.2.le⟩
    exact window_scalar_correction e (u+D (p (y,τ y))) _ _ _ q read.symmetric read.equation
      read.positive (read.gramEq.symm ▸ read.gramPositive) slice.hit

/-- The crossing on the complete reference jet generates the joint spectral
branch under changes of both entries of that jet. -/
theorem exists_full_shape_spectral_time_of_crossing_in (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ) (a c₀ c₁ : κ → ℝ)
    (hcross :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
      let X := columnsOfRealImag (ref 0).1 (ref 1).1
      let F := columnsOfRealImag (ref 0).2 (ref 1).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
        ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
          physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t)
    {δ : ℝ} (hδ : 0 < δ) (guard : Set (StrongDual ℝ V)) (hguard : guard ∈ 𝓝 u) :
    FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign (fun i => (b i : StrongDual ℝ V)) δ guard := by
  classical
  let J := (S →L[ℝ] N) × (V →L[ℝ] S →L[ℝ] N)
  let Y := (J × ℝ) × ℝ
  let o : J × ℝ := ((C₀,d₀),0)
  let G := ((S →L[ℝ] N) × ℝ) × ℝ
  let cut : Y → G := fun z => ((z.1.1.1,z.1.2),z.2)
  have hcut : ContDiff ℝ ∞ cut := (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk
    (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
  let row := fun v : κ → ℝ => (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
  let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
  let X₀ := columnsOfRealImag (ref 0).1 (ref 1).1
  let F₀ := columnsOfRealImag (ref 0).2 (ref 1).2
  let S₀ := physicalRealForm X₀ F₀
  obtain ⟨ha,hc,hac,hread⟩ := hcross
  have hlin : LinearIndependent ℝ ![a,c₀] := by
    apply linearIndependent_fin2.mpr
    change c₀ ≠ 0 ∧ ∀ k : ℝ, k • c₀ ≠ a
    constructor
    · intro hz
      have h' : 0 < S₀ c₀ c₀ := hc
      simp [hz] at h'
    · intro k hk
      have he : S₀ (k • c₀) c₀ = 0 := by rw [hk]; exact hac
      have hk' : k = 0 := (mul_eq_zero.mp (by simpa using he : k * S₀ c₀ c₀ = 0)).resolve_right hc.ne'
      have h₀ : a = 0 := by simpa [hk'] using hk.symm
      have h' : 0 < S₀ a a := ha
      simp [h₀] at h'
  have opening := exists_full_shape_opening_geometry j C₀ hC hdim u D σ sign hsign hn
    b hb target a c₀ c₁ hlin
  let p : G → P := opening.choose
  have openingR := opening.choose_spec
  let r : G → Fin 2 → StrongDual ℝ V := openingR.choose
  have openingQ := openingR.choose_spec
  let Q : G → Fin 2 → S := openingQ.choose
  have openingData := openingQ.choose_spec
  have hcenter := openingData.1
  have hQcenter := openingData.2.1
  have hgeom := openingData.2.2
  let ξ := fun z : Y => u + D (p (cut z))
  let tab := fun z : Y => fun ν => fullShapeJetTable j metric e z.1.1 (ξ z) (r (cut z) ν) (Q (cut z))
  let X := fun z : Y => Fintype.linearCombination ℝ (fun ν => (tab z ν).1)
  let F := fun z : Y => Fintype.linearCombination ℝ (fun ν => (tab z ν).2)
  let b' (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
  have hx (z : Y) (ν : Fin 2) : X z (b' ν) = (tab z ν).1 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hf (z : Y) (ν : Fin 2) : F z (b' ν) = (tab z ν).2 :=
    (Fintype.linearCombination_apply_single ℝ _ ν 1).trans (one_smul ℝ _)
  have hg := (hcut.continuous.continuousAt (x := (o,0))).tendsto.eventually hgeom
  have hguard' : ∀ᶠ z in 𝓝 (o,0), ξ z ∈ guard := by
    have hcont : ContinuousAt ξ (o,0) :=
      (hg.self_of_nhds.2.1.comp (f:=cut) (g:=fun z : G => u+D (p z))
        (o,0) hcut.contDiffAt).continuousAt
    have hbase : ξ (o,0) = u := (hcenter 0).1
    have guardAt : guard ∈ 𝓝 (ξ (o,0)) := by rw [hbase]; exact hguard
    exact hcont.eventually guardAt
  obtain ⟨E,hE,hball⟩ := Metric.mem_nhds_iff.mp (hg.and hguard')
  have htab (ν : Fin 2) := hg.mono fun z hz => fullShapeJetTable_smooth j metric hm e
    (fun z : Y => z.1.1.1) (fun z : Y => z.1.1.2) ξ (fun z => r (cut z) ν) (Q ∘ cut) z hz.1
    ((contDiff_fst.comp contDiff_fst).comp contDiff_fst).contDiffAt
    ((contDiff_snd.comp contDiff_fst).comp contDiff_fst).contDiffAt
    (hz.2.1.comp z hcut.contDiffAt) ((hz.2.2.1 ν).comp z hcut.contDiffAt)
    (fun i => (hz.2.2.2.1 i).comp z hcut.contDiffAt)
  have hX (ν : Fin 2) : ∀ᶠ z in 𝓝 (o,0), ContDiffAt ℝ ∞ (fun y => X y (b' ν)) z := by
    rw [show (fun y => X y (b' ν)) = (fun y => (tab y ν).1) from funext fun y => hx y ν]
    exact (htab ν).mono fun _ hz => hz.1
  have hF (ν : Fin 2) : ∀ᶠ z in 𝓝 (o,0), ContDiffAt ℝ ∞ (fun y => F y (b' ν)) z := by
    rw [show (fun y => F y (b' ν)) = (fun y => (tab y ν).2) from funext fun y => hf y ν]
    exact (htab ν).mono fun _ hz => hz.2
  let left := fun t : ℝ => ![row a,row (c₀+t • c₁)]
  have hcentral := fixedMaterial_central_readings_eq_reference_pair j metric C₀ d₀ e target red u
    (fun ν => (b ν : StrongDual ℝ V)) a c₀ c₁ 0 (fun t => ξ (o,t)) (fun t => r (cut (o,t))) left
    (.of_forall fun t => ⟨(hcenter t).1,(hcenter t).2,rfl⟩)
  have hmatch : ∀ᶠ t : ℝ in 𝓝 0, physicalRightColumns (X (o,t)) b' = X₀ * realPairColumns a (c₀+t • c₁) ∧
      physicalRightColumns (F (o,t)) b' = F₀ * realPairColumns a (c₀+t • c₁) := by
    filter_upwards [hcentral] with t ht
    unfold physicalRightColumns
    rw [hx,hx,hf,hf]
    have hq : Q (cut (o,t)) = fun i => ((InnerProductSpace.toDual ℝ C₀.ker).symm (left t i) : S) :=
      funext (hQcenter t)
    simpa only [tab,fullShapeJetTable,fullShapeJetTableFor,hq,o,X₀,F₀,ref,materialShapeTables] using ht
  have coarse := coarse_matrix_of_crossing X F b' o X₀ F₀ a c₀ c₁ (min δ E) (lt_min hδ hE)
    ha hc hac hread hX hF hmatch
  refine assemble_shape_spectral_window j metric e C₀ d₀ u D σ sign _ δ E hE guard
    (p ∘ cut) (r ∘ cut) (Q ∘ cut) hcenter ?_ (inner_matrix_of_coarse X F b' o (min δ E) coarse)
  intro z hz
  have readings := hball hz
  obtain ⟨sur,angle,right,left,graph,stress,signed,rightNull,leftNull,corank,restricted,full⟩ :=
    readings.1
  exact ⟨sur,graph,stress,angle.comp z hcut.contDiffAt,
    fun i => (right i).comp z hcut.contDiffAt,fun i => (left i).comp z hcut.contDiffAt,
    corank,signed,rightNull,leftNull,restricted,full,readings.2⟩

/-- The unrestricted angular neighborhood specialization. -/
theorem exists_full_shape_spectral_time_of_crossing (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C₀ u).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ) (a c₀ c₁ : κ → ℝ)
    (hcross :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let ref := fun ν => materialShapeTables j metric C₀ d₀ e u (b ν) (fun k => (target.coord k).toContinuousLinearMap.comp red)
      let X := columnsOfRealImag (ref 0).1 (ref 1).1
      let F := columnsOfRealImag (ref 0).2 (ref 1).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
        ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
          physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t)
    {δ : ℝ} (hδ : 0 < δ) :
    FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign (fun i => (b i : StrongDual ℝ V)) δ := by
  exact exists_full_shape_spectral_time_of_crossing_in j metric hm e C₀ d₀ hC hdim u D σ sign hsign hn
    b hb target a c₀ c₁ hcross hδ Set.univ Filter.univ_mem

/-- Elect the reference crossing from its rank-nine minor and three actual
independent readings, then use the single full-jet spectral continuation. -/
theorem exists_full_shape_spectral_time_of_rank_and_readings_in (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ u).ker) (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h))
    {δ : ℝ} (hδ : 0 < δ) (guard : Set (StrongDual ℝ V)) (hguard : guard ∈ 𝓝 u) :
    ∃ d : (mixedStressRieszPencil j C₀ u).ker, (d = b₂ ∨ d = -b₂) ∧
      FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ guard := by
  let K := (mixedStressRieszPencil j C₀ u).ker
  let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
  let row := fun k => (target.coord k).toContinuousLinearMap.comp red
  let A := (materialShapeTableMap j metric C₀ d₀ e u row).comp K.subtype
  let read := fun b : K => materialShapeTables j metric C₀ d₀ e u b row
  obtain ⟨d,hd,hpair,a,c₀,c₁,hcross⟩ := materialShapeTables_crossing_certificate A read (fun _ => rfl) b₁ b₂ hgood
  have hp : (fun ν => (![b₁,d] ν : StrongDual ℝ V)) = ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] := by
    funext ν
    fin_cases ν <;> rfl
  refine ⟨d,hd,?_⟩
  rw [← hp]
  exact exists_full_shape_spectral_time_of_crossing_in j metric hm e C₀ d₀ hC hdim u D σ sign hsign hn
    ![b₁,d] hpair target a c₀ c₁ hcross hδ guard hguard

/-- The unrestricted form of the elected window. -/
theorem exists_full_shape_spectral_time_of_rank_and_readings (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S, q ≠ 0 → 0 < metric q q) (e : Basis ι ℝ V)
    (C₀ : S →L[ℝ] N) (d₀ : V →L[ℝ] S →L[ℝ] N) (hC : Function.Surjective C₀)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (u : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V)
    (σ : C₀.ker) (sign : ℝ) (hsign : 0 < sign * mixedStressPencil j C₀ u u σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₀ u)).comp
      ((mixedStressRieszPencil j C₀).comp D)))
    (b₁ b₂ : (mixedStressRieszPencil j C₀ u).ker) (target : Basis κ ℝ (mixedStressRieszPencil j C₀ u).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C₀ u).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C₀ d₀ e u b₁ row
      let B := materialShapeTables j metric C₀ d₀ e u b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ h : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i h))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : (mixedStressRieszPencil j C₀ u).ker, (d = b₂ ∨ d = -b₂) ∧
      FullShapeSpectralWindow j metric e C₀ d₀ u D σ sign ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ := by
  exact exists_full_shape_spectral_time_of_rank_and_readings_in j metric hm e C₀ d₀ hC hdim u D σ sign hsign hn
    b₁ b₂ target hgood hδ Set.univ Filter.univ_mem

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_full_shape_spectral_time_of_crossing
#print axioms CriticalEmbedding.SignedPencils.P04.exists_full_shape_spectral_time_of_rank_and_readings

