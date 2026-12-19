import CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain

/-!
# Zero-`Coefficients/` Universal Transport Primary Core (`Neon2TransportPrimaryCore`)

Provides the Stage-A universal `GrowingPrimaryMenu` and pointwise Schwartz-attenuated primary
velocity machinery completely WITHOUT importing any `Coefficients/` modules (~2 min GHA build):

1. **Section 1 — Stage-A Universal `GrowingPrimaryMenu` (`MarkParam`, `compactMarkBox`, `univGrowingMenu`)**:
   - Encodes every `PolynomialMark J n (criticalDim n)` isometrically into the pure Euclidean product
     space `MarkParam J n` (ZERO CLM `TopologicalSpace` diamonds, automatic `ProperSpace`).
   - Proves `isCompact_compactMarkBox` and `markParamToPolynomialMark_smooth`, yielding ONE pure
     Stage-A `univGrowingMenu : GrowingPrimaryMenu J (MarkParam J n) n` whose `.material` agrees
     **identically** with any late-room `A.material` whenever `A.mark p = markParamToPolynomialMark m`!
   - Supplies Stage-A `univGrowingMenu_attenuated_profile_jet (N P_mom : ℕ)` from
     `growingPrimary_position_moments` at moments `0` and `P_mom`: uniform `(1 + ‖y‖) ^ (-P_mom)`
     attenuated `ForcingJet (N + 1) oneWidth univ {y}` for every `m ∈ compactMarkBox` and `ρ ∈ [0, 1]`.

2. **Section 2 — Pointwise Attenuated Native & Observed Velocity Tables**:
   - `univGrowingMenu_attenuated_native_velocity`: applies `sampled_gaussian_native_velocity` at
     singleton `Z = {x}` using `univGrowingMenu_attenuated_profile_jet`, outputting pointwise
     `(1 + dist x center / d) ^ (-P_mom)`-attenuated `fullIntegerVelocityOperators` jets.
   - `primary_attenuated_observed_velocity_of_native_jets`: exact attenuated upgrade of
     `primary_observed_velocity_of_native_jets` for injective single-letter primary labels
     (`Sum.inl` for Band 0, `Sum.inr` for Band 1) via `single_letter_attenuated_sum_le`:
     delivers `FullVelocityJetTable` paid by `count.times ⟨chart * unitCost, loss⟩` AND
     chart-invariant `(keyAttenWeight ...)^P_mom * ∑ ... ≤ 1 * rate.value` (ZERO `h^(-2*n*β)`
     overlap blowup — matching `Neon2LetterAttenuation.LetterAttenuatedVelocityWindow` verbatim!).

3. **Section 3 — `globalNativeTaylorMark` Universal-Box Membership**:
   - `globalNativeTaylorMark_mem_compactMarkBox`: certifies that any `globalNativeTaylorMark`
     built from `(H, ξ)` in `compactHessXi n M_H c_pd M_ξ` and Stage-A bounded `nativeTaylorCoefficient`
     lies inside `compactMarkBox`, eliminating late-room `IsCompact` dependencies cleanly!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Function Filter Metric MeasureTheory MvPolynomial Matrix Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal Manifold ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2TransportPrimaryCore

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev tpcMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tpcMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tpcMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] tpcMapNorm tpcMapSeminorm tpcMapSpace

private abbrev tpcMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tpcMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := tpcMapNorm A B
  infer_instance

attribute [local instance 2300] tpcMapOpNorm tpcMapTopology

local notation "Pos" => {r : ℝ // 0 < r}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Key" => (ℕ ⊕ ℕ)

/-! ## Section 1: Stage-A Universal `GrowingPrimaryMenu` -/

section UniversalGrowingMenu

variable {n : ℕ} {J : Type*} [Fintype J]

/-- Pure Euclidean coordinate space encoding every `PolynomialMark J n (criticalDim n)` with
automatic `ProperSpace` and zero CLM topology diamonds. -/
abbrev MarkParam (J : Type*) (n : ℕ) :=
  (ℝ × ℝ × E n) ×
  (EuclideanSpace ℝ (Fin n × Fin n) × EuclideanSpace ℝ (Fin n × Fin n)) ×
  ((J → E (criticalDim n)) × (J → E (criticalDim n)))

/-- Continuous linear map converting an `n × n` real matrix coordinate vector to a continuous
bilinear form `E n →L[ℝ] E n →L[ℝ] ℝ`. -/
def matToBilin (n : ℕ) : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  let toForm (M : EuclideanSpace ℝ (Fin n × Fin n)) : E n →L[ℝ] E n →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u =>
          LinearMap.toContinuousLinearMap
            { toFun := fun v => ∑ i : Fin n, ∑ j : Fin n, M (i, j) * u i * v j
              map_add' := fun v₁ v₂ => by
                simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c v => by
                simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
        map_add' := fun u₁ u₂ => by
          apply ContinuousLinearMap.ext; intro v
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            _root_.add_apply, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          apply ContinuousLinearMap.ext; intro v
          simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            _root_.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  LinearMap.toContinuousLinearMap
    { toFun := toForm
      map_add' := fun M₁ M₂ => by
        apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
        simp only [toForm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          _root_.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
        simp only [toForm, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          _root_.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }

@[simp] theorem matToBilin_apply (M : EuclideanSpace ℝ (Fin n × Fin n)) (u v : E n) :
    matToBilin n M u v = ∑ i : Fin n, ∑ j : Fin n, M (i, j) * u i * v j := rfl

/-- Coordinate extraction inverse to `matToBilin`. -/
def bilinToMat (B : E n →L[ℝ] E n →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n × Fin n) :=
  WithLp.toLp 2 (fun q : Fin n × Fin n =>
    B (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2))

theorem matToBilin_bilinToMat (B : E n →L[ℝ] E n →L[ℝ] ℝ) :
    matToBilin n (bilinToMat B) = B := by
  apply ContinuousLinearMap.ext; intro u
  apply ContinuousLinearMap.ext; intro v
  rw [matToBilin_apply]
  have hu : u = ∑ i : Fin n, u i • EuclideanSpace.basisFun (Fin n) ℝ i := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.basisFun (Fin n) ℝ j := by
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_rhs => rw [hu, hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bilinToMat, WithLp.ofLp_toLp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem norm_bilinToMat_le (B : E n →L[ℝ] E n →L[ℝ] ℝ) :
    ‖bilinToMat B‖ ≤ (n : ℝ) * ‖B‖ := by
  have hSq : ‖bilinToMat B‖ ^ 2 ≤ ((n : ℝ) * ‖B‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hEach (q : Fin n × Fin n) : ‖bilinToMat B q‖ ^ 2 ≤ ‖B‖ ^ 2 := by
      have h1 : ‖B (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)‖ ≤ ‖B‖ := by
        have hb1 : ‖EuclideanSpace.basisFun (Fin n) ℝ q.1‖ = 1 :=
          (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one q.1
        have hb2 : ‖EuclideanSpace.basisFun (Fin n) ℝ q.2‖ = 1 :=
          (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one q.2
        calc
          ‖B (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)‖
              ≤ ‖B (EuclideanSpace.basisFun (Fin n) ℝ q.1)‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ q.2‖ :=
                ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ q.1‖) * ‖EuclideanSpace.basisFun (Fin n) ℝ q.2‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖B‖ := by rw [hb1, hb2]; ring
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc
      ∑ q : Fin n × Fin n, ‖bilinToMat B q‖ ^ 2
          ≤ ∑ _q : Fin n × Fin n, ‖B‖ ^ 2 := Finset.sum_le_sum fun q _ => hEach q
      _ = ((n : ℝ) * ‖B‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  nlinarith [norm_nonneg (bilinToMat B), mul_nonneg (Nat.cast_nonneg n) (norm_nonneg B)]

/-- Decode `MarkParam J n` into `PolynomialMark J n (criticalDim n)`. -/
def markParamToPolynomialMark (p : MarkParam J n) : PolynomialMark J n (criticalDim n) where
  width := p.1.1
  weight := p.1.2.1
  frequency := InnerProductSpace.toDual ℝ (E n) p.1.2.2
  damping := matToBilin n p.2.1.1
  chirp := matToBilin n p.2.1.2
  realCoeff := p.2.2.1
  imagCoeff := p.2.2.2

/-- Encode any `PolynomialMark J n (criticalDim n)` into `MarkParam J n`. -/
def polynomialMarkToParam (m : PolynomialMark J n (criticalDim n)) : MarkParam J n :=
  ((m.width, m.weight, (InnerProductSpace.toDual ℝ (E n)).symm m.frequency),
   (bilinToMat m.damping, bilinToMat m.chirp),
   (m.realCoeff, m.imagCoeff))

omit [Fintype J] in
theorem markParamToPolynomialMark_polynomialMarkToParam (m : PolynomialMark J n (criticalDim n)) :
    markParamToPolynomialMark (polynomialMarkToParam m) = m := by
  cases m
  simp only [markParamToPolynomialMark, polynomialMarkToParam, LinearIsometryEquiv.apply_symm_apply,
    matToBilin_bilinToMat]

theorem markParamToPolynomialMark_smooth :
    PolynomialMarkSmooth (markParamToPolynomialMark (J := J) (n := n)) := by
  let M := EuclideanSpace ℝ (Fin n × Fin n)
  let C := (J → E (criticalDim n)) × (J → E (criticalDim n))
  let pMid : MarkParam J n →L[ℝ] M × M :=
    (ContinuousLinearMap.fst ℝ (M × M) C).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ × E n) ((M × M) × C))
  let fDamp : MarkParam J n →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) :=
    (matToBilin n).comp ((ContinuousLinearMap.fst ℝ M M).comp pMid)
  let fChirp : MarkParam J n →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) :=
    (matToBilin n).comp ((ContinuousLinearMap.snd ℝ M M).comp pMid)
  exact
    { width := contDiff_fst.comp contDiff_fst
      weight := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
      frequency := (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearMap.contDiff.comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
      damping := fDamp.contDiff
      chirp := fChirp.contDiff
      realCoeff := fun j => ((ContinuousLinearMap.proj j : (J → E (criticalDim n)) →L[ℝ] E (criticalDim n)).contDiff).comp
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
      imagCoeff := fun j => ((ContinuousLinearMap.proj j : (J → E (criticalDim n)) →L[ℝ] E (criticalDim n)).contDiff).comp
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) }

/-- Pure Stage-A compact parameter box in `MarkParam J n`. -/
def compactMarkBox (J : Type*) [Fintype J] (n : ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) : Set (MarkParam J n) :=
  (closedBall (0 : ℝ) M_w ×ˢ (closedBall (0 : ℝ) M_wt ×ˢ closedBall (0 : E n) M_ξ)) ×ˢ
  ((closedBall (0 : EuclideanSpace ℝ (Fin n × Fin n)) M_d ∩
      {M | ∀ y : E n, c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y}) ×ˢ
    closedBall (0 : EuclideanSpace ℝ (Fin n × Fin n)) M_ch) ×ˢ
  (closedBall (0 : J → E (criticalDim n)) M_c ×ˢ closedBall (0 : J → E (criticalDim n)) M_c)

theorem isCompact_compactMarkBox (J : Type*) [Fintype J] (n : ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) :
    IsCompact (compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c) := by
  have hClosedCoerc :
      IsClosed {M : EuclideanSpace ℝ (Fin n × Fin n) | ∀ y : E n, c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y} := by
    have hEq : {M : EuclideanSpace ℝ (Fin n × Fin n) | ∀ y : E n, c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y} =
        ⋂ y : E n, {M | c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y} := by
      ext M; simp
    rw [hEq]
    refine isClosed_iInter fun y => isClosed_le continuous_const ?_
    have hCont : Continuous (fun M : EuclideanSpace ℝ (Fin n × Fin n) =>
        ∑ i : Fin n, ∑ j : Fin n, M (i, j) * y i * y j) := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact (((EuclideanSpace.proj (i, j)).continuous).mul continuous_const).mul continuous_const
    exact hCont
  have hCompDamp : IsCompact
      (closedBall (0 : EuclideanSpace ℝ (Fin n × Fin n)) M_d ∩
        {M | ∀ y : E n, c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y}) :=
    (isCompact_closedBall _ _).inter_right hClosedCoerc
  exact ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
    ((hCompDamp.prod (isCompact_closedBall _ _)).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

/-- **Pure Stage-A Universal `GrowingPrimaryMenu`** over `compactMarkBox`:
its `.positionPrice`, `.cutoffPrice`, and `growingPrimary_position_moments` depend ONLY on Stage-A
constants, with ZERO late-room `IsCompact` dependence! -/
def univGrowingMenu (J : Type*) [Fintype J] (n : ℕ)
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) :
    GrowingPrimaryMenu J (MarkParam J n) n where
  mark := markParamToPolynomialMark
  smoothMark := markParamToPolynomialMark_smooth
  cutoff := χ
  compactCutoff := compactχ
  smoothCutoff := smoothχ
  coordinate := coord
  grade := grade
  powers := powers
  parameters := compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c
  compactParameters := isCompact_compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c
  dampingFloor := c_pd
  positive := hc_pd
  coercive := fun _p hp y => hp.2.1.1.2 y

/-- Exact material equality: `univGrowingMenu.material` at `polynomialMarkToParam (A.mark p)` is
**literally equal** to `A.material` at `p`! -/
theorem univGrowingMenu_material_eq {P M «ι» : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [Fintype «ι»]
    (A : GrowingPrimaryMenu J P n)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (site : MixedPhysicalSite Key «ι» n M) (s : «ι») (p : P) (center : E n) (d ρ : Pos)
    (target : primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) center d ⊆
      site.window s) :
    (univGrowingMenu J n A.cutoff A.compactCutoff A.smoothCutoff A.coordinate A.grade A.powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).material site s (polynomialMarkToParam (A.mark p))
      center d ρ target window =
    A.material site s p center d ρ target window := by
  dsimp only [GrowingPrimaryMenu.material, univGrowingMenu]
  rw [markParamToPolynomialMark_polynomialMarkToParam]

/-- **Stage-A Pointwise Attenuated `ForcingJet` for `univGrowingMenu`**:
Combines `growingPrimary_position_moments` at moments `0` and `P_mom` on `univGrowingMenu`,
delivering ONE pure Stage-A constant `C_att > 0` such that for ALL `m ∈ compactMarkBox`,
`ρ ∈ [0, 1]`, `cut im : Bool`, and `y : E n`:
`ForcingJet (N + 1) oneWidth univ {y} (growingPrimaryProfile ...) (C_att / (1 + ‖y‖) ^ P_mom)`. -/
theorem univGrowingMenu_attenuated_profile_jet
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) (N P_mom : ℕ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    ∃ C_att : ℝ, 0 < C_att ∧
      ∀ (cut im : Bool) (ρ : ℝ), ρ ∈ Icc (0 : ℝ) 1 →
      ∀ (m : MarkParam J n), m ∈ U.parameters →
      ∀ y : E n,
        ForcingJet (N + 1) oneWidth univ {y}
          (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ)
          (C_att / (1 + ‖y‖) ^ P_mom) := by
  intro U
  obtain ⟨C₀, hC₀, hMom0⟩ := growingPrimary_position_moments U.mark U.smoothMark χ compactχ smoothχ
    coord grade powers U.parameters U.compactParameters c_pd hc_pd U.coercive (N + 1) 0
  obtain ⟨C_P, hCP, hMomP⟩ := growingPrimary_position_moments U.mark U.smoothMark χ compactχ smoothχ
    coord grade powers U.parameters U.compactParameters c_pd hc_pd U.coercive (N + 1) P_mom
  let C_att : ℝ := (2 : ℝ) ^ P_mom * (C₀ + C_P)
  have hCattPos : 0 < C_att := by dsimp only [C_att]; positivity
  refine ⟨C_att, hCattPos, fun cut im ρ hρ m hm y => ?_⟩
  have hSm : ContDiff ℝ ∞ (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) :=
    growingPrimaryProfile_smooth _ _ smoothχ _ _ _ _ _ _
  have hDenPos : 0 < (1 + ‖y‖) ^ P_mom := pow_pos (by positivity) P_mom
  refine ⟨hSm.contDiffOn, hSm.contDiffOn.of_le (by simp),
    div_nonneg hCattPos.le hDenPos.le, fun k hk x hx => ?_⟩
  rcases mem_singleton_iff.mp hx with rfl
  change (1 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖ ≤
    C_att / (1 + ‖x‖) ^ P_mom
  rw [one_pow, one_mul, le_div_iff₀ hDenPos, mul_comm]
  have hExp1 : Real.exp (-(c_pd / 4) * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have h0 : ‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖ ≤ C₀ := by
    have := hMom0 cut im ρ hρ m hm x k hk
    rw [pow_zero, one_mul] at this
    exact this.trans (mul_le_of_le_one_right hC₀.le hExp1)
  have hP : ‖x‖ ^ P_mom *
      ‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖ ≤ C_P :=
    (hMomP cut im ρ hρ m hm x k hk).trans (mul_le_of_le_one_right hCP.le hExp1)
  have h1p : (1 + ‖x‖) ^ P_mom ≤ (2 : ℝ) ^ P_mom * (1 + ‖x‖ ^ P_mom) := by
    by_cases hy : ‖x‖ ≤ 1
    · calc
        (1 + ‖x‖) ^ P_mom ≤ (2 : ℝ) ^ P_mom := pow_le_pow_left₀ (by positivity) (by linarith) P_mom
        _ = (2 : ℝ) ^ P_mom * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ P_mom * (1 + ‖x‖ ^ P_mom) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) P_mom)) (by positivity)
    · push Not at hy
      calc
        (1 + ‖x‖) ^ P_mom ≤ (2 * ‖x‖) ^ P_mom := pow_le_pow_left₀ (by positivity) (by linarith) P_mom
        _ = (2 : ℝ) ^ P_mom * ‖x‖ ^ P_mom := mul_pow 2 ‖x‖ P_mom
        _ ≤ (2 : ℝ) ^ P_mom * (1 + ‖x‖ ^ P_mom) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  calc
    (1 + ‖x‖) ^ P_mom * ‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖
        ≤ ((2 : ℝ) ^ P_mom * (1 + ‖x‖ ^ P_mom)) *
            ‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖ :=
          mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
    _ = (2 : ℝ) ^ P_mom * (‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖ +
          ‖x‖ ^ P_mom * ‖iteratedFDeriv ℝ k (growingPrimaryProfile (U.mark m) χ coord grade powers cut im ρ) x‖) := by ring
    _ ≤ (2 : ℝ) ^ P_mom * (C₀ + C_P) := mul_le_mul_of_nonneg_left (add_le_add h0 hP) (by positivity)

end UniversalGrowingMenu

/-! ## Section 2: Pointwise Attenuated Native & Observed Velocity Tables -/

section AttenuatedVelocityTables

variable {n : ℕ} {M «ι» : Type*} [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- **Pointwise Attenuated Native Velocity for `univGrowingMenu`**:
Feeds `univGrowingMenu_attenuated_profile_jet` straight into `sampled_gaussian_native_velocity` at
singleton `Z = {x}` for ANY single-letter key `key : Key` (`Sum.inl` OR `Sum.inr`), producing
exact `(1 + dist x center / d) ^ (-P_mom)`-attenuated `fullIntegerVelocityOperators` jets! -/
theorem univGrowingMenu_attenuated_native_velocity {J : Type*} [Fintype J]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) (N P_mom : ℕ) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    ∃ C_att : ℝ, 0 < C_att ∧
      ∀ (site : MixedPhysicalSite Key «ι» n M) (s : «ι») (m : MarkParam J n), m ∈ U.parameters →
      ∀ (center : X) (d ρ_cut : Pos), (d : ℝ) ≤ 1 → (ρ_cut : ℝ) ≤ 1 →
      ∀ (target : primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) center d ⊆ (site.chart s).target)
        (window : (site.chart s).symm '' primaryCutoffBody (fun y => χ ((ρ_cut : ℝ) • y)) center d ⊆ site.window s),
      let B := U.material site s m center d ρ_cut target window
      ∀ (W : QuarticWeight n M) (i : Fin W.count) (key : Key) (tab : WeightCarrierTable W)
        (φ : Key → X → ℝ) («λ₀» : Key → ℝ),
        tab.phase i = materialIntegerPhase (Finsupp.single key 1) φ «λ₀» →
        ContMDiff IM IY ∞ (W.imagField i) →
        «λ₀» key = (d : ℝ) ^ 2 →
        EqOn (φ key) (GaussianPrimary.phase (U.mark m).frequency center) B.extension.buffer →
      ∀ (ρ_mass : ℝ),
        EqOn (W.realField i ∘ (B.chart.symm : X → M)) (ρ_mass • (B.onManifold B.nativeReal ∘ (B.chart.symm : X → M)))
          B.extension.buffer →
        EqOn (W.imagField i ∘ (B.chart.symm : X → M)) (ρ_mass • (B.onManifold B.nativeImag ∘ (B.chart.symm : X → M)))
          B.extension.buffer →
      ∀ x ∈ B.body,
        let fee := |ρ_mass| * (C_att / (1 + dist x center / (d : ℝ)) ^ P_mom) * (1 + (2 : ℝ) ^ N * ‖(U.mark m).frequency‖)
        ForcingJet N d B.extension.buffer {x} (fun y => (fullIntegerVelocityOperators tab B.chart y (some i)).1) fee ∧
        ForcingJet N d B.extension.buffer {x} (fun y => (fullIntegerVelocityOperators tab B.chart y (some i)).2) fee := by
  intro U
  obtain ⟨C_att, hCpos, hProf⟩ := univGrowingMenu_attenuated_profile_jet χ compactχ smoothχ
    coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd N P_mom
  refine ⟨C_att, hCpos, ?_⟩
  intro site s m hm center d ρ_cut hd1 hρ1 target window B W i key tab φ «λ₀»
    hPhase hImag hWave hLetter ρ_mass hRe hIm x hx
  have hFields := growingPrimary_material_fields (U.mark m) χ compactχ smoothχ coord grade powers
    site s center d ρ_cut target window
  have hOffZ : GaussianPrimary.offset center (d : ℝ) '' {x} = {GaussianPrimary.offset center (d : ℝ) x} :=
    Set.image_singleton
  have hNormOff : ‖GaussianPrimary.offset center (d : ℝ) x‖ = dist x center / (d : ℝ) := by
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hRealP : ForcingJet (N + 1) oneWidth univ (GaussianPrimary.offset center (d : ℝ) '' {x})
      (fun y => GaussianPrimary.envelope y • B.realShape y) (C_att / (1 + dist x center / (d : ℝ)) ^ P_mom) := by
    rw [hOffZ, ← hNormOff, show B.realShape = _ from hFields.1]
    exact hProf true false (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm (GaussianPrimary.offset center (d : ℝ) x)
  have hImagP : ForcingJet (N + 1) oneWidth univ (GaussianPrimary.offset center (d : ℝ) '' {x})
      (fun y => GaussianPrimary.envelope y • B.imagShape y) (C_att / (1 + dist x center / (d : ℝ)) ^ P_mom) := by
    rw [hOffZ, ← hNormOff, show B.imagShape = _ from hFields.2]
    exact hProf true true (ρ_cut : ℝ) ⟨ρ_cut.property.le, hρ1⟩ m hm (GaussianPrimary.offset center (d : ℝ) x)
  have hRePos : EqOn (W.realField i ∘ (B.chart.symm : X → M))
      (ρ_mass • GaussianPrimary.realPosition (U.mark m).frequency B.realShape B.imagShape center (d : ℝ))
      B.extension.buffer := by
    intro y hy
    have h1 := hRe hy
    have h2 : B.onManifold B.nativeReal (B.chart.symm y) = B.nativeReal y :=
      (B.real_spec.2.2 y (B.extension.domainIn hy)).eq_of_nhds
    change W.realField i (B.chart.symm y) = ρ_mass • B.nativeReal y
    rw [← h2]; exact h1
  have hImPos : EqOn (W.imagField i ∘ (B.chart.symm : X → M))
      (ρ_mass • GaussianPrimary.imagPosition (U.mark m).frequency B.realShape B.imagShape center (d : ℝ))
      B.extension.buffer := by
    intro y hy
    have h1 := hIm hy
    have h2 : B.onManifold B.nativeImag (B.chart.symm y) = B.nativeImag y :=
      (B.imag_spec.2.2 y (B.extension.domainIn hy)).eq_of_nhds
    change W.imagField i (B.chart.symm y) = ρ_mass • B.nativeImag y
    rw [← h2]; exact h1
  exact sampled_gaussian_native_velocity i key tab φ «λ₀» hPhase B.chart
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart s) (site.center s) site.scale)
    hImag N d hd1 hWave B.extension.buffer univ {x} B.extension.openBuffer isOpen_univ
    (singleton_subset_iff.mpr (B.extension.bodyIn hx)) B.extension.domainIn
    center (U.mark m).frequency B.realShape B.imagShape ρ_mass
    (C_att / (1 + dist x center / (d : ℝ)) ^ P_mom)
    (fun _ _ => mem_univ _) hLetter hRePos hImPos hRealP hImagP

/-- **Pointwise Attenuated Observed Velocity Table for Injective Single-Letter Primaries**:
Exact attenuated upgrade of `primary_observed_velocity_of_native_jets`:
produces `(O, fees)` satisfying `FullVelocityJetTable`, total fee paid by
`count.times ⟨chart * unitCost, loss⟩`, AND for EVERY `key : Key`, the exact chart-invariant
`P_mom`-attenuated sum over `key ∈ (W.label a).support` is bounded by
`((chart * unitCost : ℝ≥0) : ℝ) * h ^ (-(loss : ℝ) * τ)` — ZERO `h ^ (-2*n*β)` overlap blowup! -/
theorem primary_attenuated_observed_velocity_of_native_jets
    (site : MixedPhysicalSite Key «ι» n M) (phase : Key → M → ℝ) («λ₀» : Key → ℝ)
    (W : MixedPhysicalWeight Key n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase «λ₀») W) (meanZero : W.weight.mean = 0)
    (keyOf : Fin W.weight.count → Key) (hInj : Function.Injective keyOf)
    (hLab : ∀ i, W.label i = Finsupp.single (keyOf i) 1)
    (keyOwner : Key → «ι») (keyCenter : Key → X) (keyScale : Key → Pos)
    (hOwn : ∀ i, keyOwner (keyOf i) = cover.source i)
    (inWindow : ∀ i, ((site.withMaterialPhases phase «λ₀»).chart (cover.source i)).symm '' cover.body i ⊆
      site.window (cover.source i))
    (N P_mom : ℕ) (v : Pos) (vSmall : (v : ℝ) ≤ 1) (τ : ℝ)
    (count : ForcingSeedRate) (unitCost chart loss : ℝ≥0)
    (countBound : cover.countRate ≤ count.coefficient) (lossBound : (cover.loss : ℝ) ≤ (count.loss : ℝ) * τ)
    (chartBound : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N ≤ chart)
    (native : ∀ i : Fin W.weight.count, ∀ p ∈ cover.body i,
      let Lₚ := site.withMaterialPhases phase «λ₀»
      let e := Lₚ.chart (cover.source i)
      let T := WeightCarrierTable.integer W.weight W.label (Lₚ.phase (cover.source i)) (Lₚ.wavelength (cover.source i))
      let c := site.amplitude ^ (-(loss : ℝ) * τ) * (unitCost : ℝ) /
        (1 + dist p (keyCenter (keyOf i)) / (keyScale (keyOf i) : ℝ)) ^ P_mom
      ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ O ⊆ e.target ∧
        ForcingJet N v O {p} (fun y => (fullIntegerVelocityOperators T e y (some i)).1) c ∧
        ForcingJet N v O {p} (fun y => (fullIntegerVelocityOperators T e y (some i)).2) c)
    (b : «ι») (z : X) (hz : z ∈ (site.withMaterialPhases phase «λ₀»).obs b) :
    let Lₚ := site.withMaterialPhases phase «λ₀»
    ∃ (O : Set X) (fees : Option (Fin W.weight.count) → ℝ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ (Lₚ.chart b).target ∧
      FullVelocityJetTable
        (WeightCarrierTable.integer W.weight W.label (Lₚ.phase b) (Lₚ.wavelength b))
        (Lₚ.chart b) N v O {z} fees ∧
      (count.times ⟨chart * unitCost, loss⟩).Pays Lₚ.amplitude Lₚ.δ τ 0 (∑ a, fees a) ∧
      ∀ key : Key,
        (if (Lₚ.chart b).symm z ∈ (Lₚ.chart (keyOwner key)).source then
          1 + dist (Lₚ.chart (keyOwner key) ((Lₚ.chart b).symm z)) (keyCenter key) / (keyScale key : ℝ)
        else 1) ^ P_mom *
        (∑ a ∈ Finset.univ.filter (fun a : Fin W.weight.count => key ∈ (W.label a).support),
          fees (some a)) ≤
          ((chart * unitCost : ℝ≥0) : ℝ) * site.amplitude ^ (-(loss : ℝ) * τ) := by
  classical
  intro Lₚ
  let tab := fun o => WeightCarrierTable.integer W.weight W.label (Lₚ.phase o) (Lₚ.wavelength o)
  let h := site.amplitude
  let active := activeIntegerPacketModes Lₚ.chart cover.source cover.body b z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
  let baseC : ℝ := h ^ (-(loss : ℝ) * τ) * (unitCost : ℝ)
  have hBaseNN : 0 ≤ baseC := mul_nonneg (Real.rpow_nonneg site.positive.le _) unitCost.property
  let oneFee : ℝ := (chart : ℝ) * baseC
  have hOneFeeNN : 0 ≤ oneFee := mul_nonneg chart.property hBaseNN
  let weightOf (key : Key) : ℝ :=
    if (Lₚ.chart b).symm z ∈ (Lₚ.chart (keyOwner key)).source then
      1 + dist (Lₚ.chart (keyOwner key) ((Lₚ.chart b).symm z)) (keyCenter key) / (keyScale key : ℝ)
    else 1
  have hWeightGe1 (key : Key) : 1 ≤ weightOf key := by
    dsimp only [weightOf]
    split_ifs
    · exact le_add_of_nonneg_right (div_nonneg dist_nonneg (keyScale key).property.le)
    · exact le_rfl
  have hWeightPos (key : Key) : 0 < weightOf key := zero_lt_one.trans_le (hWeightGe1 key)
  let modeFee (i : Fin W.weight.count) : ℝ := oneFee / (weightOf (keyOf i)) ^ P_mom
  have hModeFeeLe (i : Fin W.weight.count) : modeFee i ≤ oneFee :=
    div_le_self hOneFeeNN (one_le_pow₀ (hWeightGe1 (keyOf i)))
  let list : Option (Fin W.weight.count) → ℝ := Option.elim' 0 (fun i => if i ∈ active then modeFee i else 0)
  have pos := site.positive
  have hδ : 0 < Lₚ.δ := Real.rpow_pos_of_pos pos _
  have target : z ∈ (Lₚ.chart b).target :=
    nativeOuterCutoff_support_in_chart (Lₚ.atlas.supportCutoff b) _ _ hz
  have observed (i : Fin W.weight.count) (hi : i ∈ active) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet N v O {z} (fun y => (fullIntegerVelocityOperators (tab b) (Lₚ.chart b) y (some i)).1) (modeFee i) ∧
        ForcingJet N v O {z} (fun y => (fullIntegerVelocityOperators (tab b) (Lₚ.chart b) y (some i)).2) (modeFee i) := by
    let e := Lₚ.chart (cover.source i)
    obtain ⟨p, hp, eqp⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨O_loc, opLoc, hpLoc, inChart, jr, ji⟩ := native i p hp
    have htarget : p ∈ e.target := inChart hpLoc
    have hit : (Lₚ.chart b).symm z ∈ e.source := eqp ▸ e.map_target htarget
    have atP : e ((Lₚ.chart b).symm z) = p := by rw [← eqp]; exact e.right_inv htarget
    have physical := inWindow i ⟨p, hp, eqp⟩
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
    have hWval : weightOf (keyOf i) = 1 + dist p (keyCenter (keyOf i)) / (keyScale (keyOf i) : ℝ) := by
      dsimp only [weightOf]
      rw [hOwn i]
      dsimp only [e] at hit atP
      simp only [hit, ↓reduceIte]
      rw [atP]
    let cLoc : ℝ := baseC / (1 + dist p (keyCenter (keyOf i)) / (keyScale (keyOf i) : ℝ)) ^ P_mom
    obtain ⟨O, op, mem, re, im⟩ := returnedVelocity_at_observer W site phase «λ₀» (cover.source i) b (some i)
      N v vSmall O_loc {p} opLoc z target hit T (by exact_mod_cast tr.1)
      (by change e ((Lₚ.chart b).symm z) ∈ O_loc; rw [atP]; exact hpLoc)
      (by change e ((Lₚ.chart b).symm z) ∈ ({p} : Set X); rw [atP]; exact mem_singleton p)
      (fun j j1 jN => tr.2 site.center site.scale site.smallScale _ _ z hz physical j j1 (by omega))
      cLoc ⟨jr, ji⟩
    have payment : (returnedVelocityChartPrice T N : ℝ) * cLoc ≤ modeFee i := by
      have hC : (returnedVelocityChartPrice T N : ℝ) ≤ (chart : ℝ) := by exact_mod_cast chartBound
      have hMul : (returnedVelocityChartPrice T N : ℝ) * cLoc ≤ (chart : ℝ) * cLoc :=
        mul_le_mul_of_nonneg_right hC jr.budget.2.1
      have hEq : (chart : ℝ) * cLoc = modeFee i := by
        dsimp only [modeFee, oneFee, cLoc]; rw [hWval, mul_div_assoc]
      exact hMul.trans_eq hEq
    exact ⟨O, op, mem, re.increase payment, im.increase payment⟩
  have off (i : Fin W.weight.count) (outside : i ∉ active) :
      (Lₚ.chart b).symm z ∉ tsupport (W.weight.realField i) ∪ tsupport (W.weight.imagField i) := by
    intro hmem
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmem.elim (fun h => cover.realBody i h) (fun h => cover.imagBody i h)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab b) (Lₚ.chart b)
    (nativeChart_mem_maximalAtlas (Lₚ.atlas.smoothChart b) _ _) N v (Lₚ.chart b).target {z}
    (Lₚ.chart b).open_target (Set.singleton_subset_iff.2 target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      rw [meanZero]
      change (v : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun _ : X => (0 : Y)) y‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : Y), Pi.zero_apply, norm_zero, mul_zero])
  obtain ⟨O, op, mem, ins, paid⟩ := exists_singleton_fullVelocityJetTable (tab b) (Lₚ.chart b) z target
    N v (Lₚ.chart b).target (Lₚ.chart b).open_target target active modeFee 0 off mean observed
  refine ⟨O, list, op, mem, ins, paid, ?_, ?_⟩
  · have countPaid : count.Pays h Lₚ.δ τ 0 (active.card : ℝ) := by
      refine ⟨Nat.cast_nonneg _, (cover.count b z hz).trans ?_⟩
      have hm := mul_le_mul (by exact_mod_cast countBound : (cover.countRate : ℝ) ≤ count.coefficient)
        (Real.rpow_le_rpow_of_exponent_ge pos site.small (by linarith only [lossBound] :
          -(count.loss : ℝ) * τ ≤ -(cover.loss : ℝ))) (Real.rpow_nonneg pos.le _) count.coefficient.2
      change (cover.countRate : ℝ) * Lₚ.amplitude ^ (-(cover.loss : ℝ)) ≤
        (count.coefficient : ℝ) * h ^ (-(count.loss : ℝ) * τ) at hm
      simpa [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, neg_zero] using hm
    let word : ForcingSeedRate := ⟨chart * unitCost, loss⟩
    have single : word.Pays h Lₚ.δ τ 0 oneFee := by
      refine ⟨hOneFeeNN, ?_⟩
      dsimp [word, oneFee, baseC, ForcingSeedRate.value]
      push_cast
      simp only [mul_zero, zero_div, Real.rpow_zero, mul_one]
      exact le_of_eq (by ring)
    have totLe : (∑ i, list i) ≤ (active.card : ℝ) * oneFee := by
      rw [Fintype.sum_option]
      have eq : (∑ i, list (some i)) = ∑ i ∈ active, modeFee i := by
        calc
          ∑ i, list (some i) = ∑ i ∈ active, list (some i) :=
            (Finset.sum_subset (Finset.subset_univ active) (fun i _ hi => by simp [list, hi])).symm
          _ = ∑ i ∈ active, modeFee i := Finset.sum_congr rfl fun i hi => by simp [list, hi]
      change 0 + ∑ i, list (some i) ≤ _
      rw [zero_add, eq]
      calc
        ∑ i ∈ active, modeFee i ≤ ∑ _i ∈ active, oneFee := Finset.sum_le_sum fun i _ => hModeFeeLe i
        _ = (active.card : ℝ) * oneFee := by simp [nsmul_eq_mul]
    have totNN : 0 ≤ ∑ i, list i := by
      rw [Fintype.sum_option]
      refine add_nonneg le_rfl (Finset.sum_nonneg fun i _ => ?_)
      dsimp only [list, Option.elim']
      split_ifs
      · exact div_nonneg hOneFeeNN (pow_nonneg (hWeightPos _).le _)
      · exact le_rfl
    exact (countPaid.mul pos hδ single).down totNN totLe
  · intro key
    have hBoundEq : ((chart * unitCost : ℝ≥0) : ℝ) * site.amplitude ^ (-(loss : ℝ) * τ) = oneFee := by
      dsimp only [oneFee, baseC]; push_cast; ring
    rw [hBoundEq]
    refine single_letter_attenuated_sum_le keyOf hInj W.label hLab key (weightOf key ^ P_mom)
      oneFee hOneFeeNN (fun a => list (some a)) ?_
    intro a ha
    have hKeyEq : key = keyOf a := by
      rw [hLab a] at ha
      simpa [Finsupp.support_single] using ha
    dsimp only [list, Option.elim']
    split_ifs
    · dsimp only [modeFee]
      rw [hKeyEq, mul_div_cancel₀ _ (pow_pos (hWeightPos (keyOf a)) P_mom).ne']
    · rw [mul_zero]; exact hOneFeeNN

end AttenuatedVelocityTables

/-! ## Section 3: `globalNativeTaylorMark` Universal-Box Membership -/

section UniversalMarkMembership

variable {n : ℕ} {J P : Type*} [Fintype J]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Every `globalNativeTaylorMark` evaluated at `(h, p)` with `p ∈ K`, `|h| ≤ 1`, `|buf p| ≤ 1`,
`|weight p| ≤ M_wt`, `(H p, ξ p) ∈ compactHessXi n M_H c_pd M_ξ`, and Stage-A coefficient cap
`M_coeff` lies inside the pure Stage-A `compactMarkBox`! -/
theorem globalNativeTaylorMark_mem_compactMarkBox
    (q dDeg : ℕ) {K Ω : Set P} (T : NativeMaterialBuffer K Ω)
    (rows : J → Fin (criticalDim n) → P × E n → MvPolynomial (Fin n) ℂ)
    (z : P → E n) (grade : J → ℕ)
    (buf weight : P → ℝ) (ξ : P → StrongDual ℝ (E n)) (H : P → Matrix (Fin n) (Fin n) ℂ)
    (M_wt M_H c_pd M_ξ M_coeff : ℝ)
    (_hMwt : 0 ≤ M_wt) (hMH : 0 ≤ M_H) (_hMξ : 0 ≤ M_ξ) (hMc : 0 ≤ M_coeff)
    (h : ℝ) (hh : |h| ≤ 1) (p : P) (hp : p ∈ K)
    (hBuf : |buf p| ≤ 1) (hWt : |weight p| ≤ M_wt) (hSymm : (H p).transpose = H p)
    (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ)
    (hCoeff : ∀ u : NativeFrozenSlot J n dDeg q, ∀ a : Fin (criticalDim n),
      ‖nativeTaylorCoefficient q dDeg rows z p u a‖ ≤ M_coeff) :
    let m := globalNativeTaylorMark q dDeg T rows z grade buf weight ξ H (h, p)
    polynomialMarkToParam m ∈
      compactMarkBox (Fin (Fintype.card (NativeFrozenSlot J n dDeg q))) n
        1 M_wt M_ξ M_H c_pd M_H (Real.sqrt (criticalDim n : ℝ) * M_coeff) := by
  intro m
  have hpBody : p ∈ T.body := T.includes hp
  have hExt (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) :
      T.extend f p = f p := (T.extend_germ f hpBody).self_of_nhds
  have hWidth : ‖m.width‖ ≤ 1 := by
    change ‖h * T.extend buf p‖ ≤ 1
    rw [hExt ℝ buf, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hh hBuf (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hWeight : ‖m.weight‖ ≤ M_wt := by
    change ‖T.extend weight p‖ ≤ M_wt
    rw [hExt ℝ weight, Real.norm_eq_abs]
    exact hWt
  have hFreq : ‖(InnerProductSpace.toDual ℝ (E n)).symm m.frequency‖ ≤ M_ξ := by
    rw [LinearIsometryEquiv.norm_map]
    change ‖T.extend ξ p‖ ≤ M_ξ
    rw [hExt (StrongDual ℝ (E n)) ξ]
    exact hHX.2.1
  have hCoord (i j : Fin n) (read : ℂ →L[ℝ] ℝ) :
      materialHessianPart H read p
        (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) =
        read (H p i j) := by
    unfold materialHessianPart markHessianForm
    change read (materialPhaseBilinear (H p)
      (WithLp.equiv 2 (Fin n → ℝ) (EuclideanSpace.basisFun (Fin n) ℝ i))
      (WithLp.equiv 2 (Fin n → ℝ) (EuclideanSpace.basisFun (Fin n) ℝ j))) = read (H p i j)
    congr 1
    rw [materialPhaseBilinear_apply]
    simp only [Matrix.mulVec, dotProduct, WithLp.equiv_apply, EuclideanSpace.basisFun_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro i' _ hi'; simp [hi']
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hHnorm : ‖WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2)‖ ≤ M_H := hHX.1
  have hDampNorm : ‖bilinToMat m.damping‖ ≤ M_H := by
    have hSq : ‖bilinToMat m.damping‖ ^ 2 ≤ M_H ^ 2 := by
      have hHsq : ‖WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2)‖ ^ 2 ≤ M_H ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hHnorm 2
      rw [EuclideanSpace.norm_sq_eq] at hHsq ⊢
      refine (Finset.sum_le_sum fun q _ => ?_).trans hHsq
      change ‖T.extend (materialHessianPart H Complex.imCLM) p
        (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)‖ ^ 2 ≤
        ‖H p q.1 q.2‖ ^ 2
      rw [hExt _ (materialHessianPart H Complex.imCLM), hCoord q.1 q.2 Complex.imCLM]
      exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_im_le_norm (H p q.1 q.2)) 2
    nlinarith [norm_nonneg (bilinToMat m.damping), hMH]
  have hChirpNorm : ‖bilinToMat m.chirp‖ ≤ M_H := by
    have hSq : ‖bilinToMat m.chirp‖ ^ 2 ≤ M_H ^ 2 := by
      have hHsq : ‖WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2)‖ ^ 2 ≤ M_H ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hHnorm 2
      rw [EuclideanSpace.norm_sq_eq] at hHsq ⊢
      refine (Finset.sum_le_sum fun q _ => ?_).trans hHsq
      change ‖T.extend (materialHessianPart H Complex.reCLM) p
        (EuclideanSpace.basisFun (Fin n) ℝ q.1) (EuclideanSpace.basisFun (Fin n) ℝ q.2)‖ ^ 2 ≤
        ‖H p q.1 q.2‖ ^ 2
      rw [hExt _ (materialHessianPart H Complex.reCLM), hCoord q.1 q.2 Complex.reCLM]
      exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (H p q.1 q.2)) 2
    nlinarith [norm_nonneg (bilinToMat m.chirp), hMH]
  have hDampCoerc (y : E n) : c_pd * ‖y‖ ^ 2 ≤ matToBilin n (bilinToMat m.damping) y y := by
    rw [matToBilin_bilinToMat]
    change c_pd * ‖y‖ ^ 2 ≤ T.extend (materialHessianPart H Complex.imCLM) p y y
    rw [hExt _ (materialHessianPart H Complex.imCLM)]
    let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i : Fin n => (y i : ℂ))
    have huNorm : ‖u‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u, Complex.norm_real]
    have hLow := hHX.2.2 u
    rw [huNorm, hessVecToSymMatrix_of_symm (H p) hSymm] at hLow
    have hEq : materialHessianPart H Complex.imCLM p y y =
        (star (fun i => u i) ⬝ᵥ phaseImaginaryWeight (H p) *ᵥ (fun i => u i)).re := by
      change (materialPhaseBilinear (H p) (WithLp.equiv 2 (Fin n → ℝ) y) (WithLp.equiv 2 (Fin n → ℝ) y)).im = _
      rw [materialPhaseBilinear_apply]
      simp only [Matrix.mulVec, dotProduct, phaseImaginaryWeight, u, WithLp.equiv_apply,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum,
        Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero, sub_zero, zero_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hEq]
    exact hLow
  have hCoeffPart (im : Bool) :
      ‖if im then m.imagCoeff else m.realCoeff‖ ≤ Real.sqrt (criticalDim n : ℝ) * M_coeff := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro u
    let v := (Fintype.equivFin (NativeFrozenSlot J n dDeg q)).symm u
    have hPow1 : |h ^ (grade v.1.1)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg h) hh
    have hRead (a : Fin (criticalDim n)) :
        ‖channelRead im (nativeTaylorCoefficient q dDeg rows z p v a)‖ ≤ M_coeff := by
      cases im
      · exact (Complex.abs_re_le_norm _).trans (hCoeff v a)
      · exact (Complex.abs_im_le_norm _).trans (hCoeff v a)
    have hVecSq : ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
        channelRead im (nativeTaylorCoefficient q dDeg rows z p v a))‖ ^ 2 ≤
        (Real.sqrt (criticalDim n : ℝ) * M_coeff) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc
        ∑ a : Fin (criticalDim n), ‖channelRead im (nativeTaylorCoefficient q dDeg rows z p v a)‖ ^ 2
            ≤ ∑ _a : Fin (criticalDim n), M_coeff ^ 2 :=
              Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hRead a) 2
        _ = (criticalDim n : ℝ) * M_coeff ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVec : ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
        channelRead im (nativeTaylorCoefficient q dDeg rows z p v a))‖ ≤
        Real.sqrt (criticalDim n : ℝ) * M_coeff := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
        channelRead im (nativeTaylorCoefficient q dDeg rows z p v a))),
        mul_nonneg (Real.sqrt_nonneg (criticalDim n : ℝ)) hMc]
    cases im <;>
    · change ‖h ^ (grade v.1.1) • T.extend (fun m' => (WithLp.toLp 2
        (fun a : Fin (criticalDim n) => channelRead _ (nativeTaylorCoefficient q dDeg rows z m' v a)) :
          E (criticalDim n))) p‖ ≤ _
      rw [hExt (E (criticalDim n)), norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hPow1 hVec (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨⟨by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right] using hWidth,
    by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right] using hWeight,
    by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right] using hFreq⟩,
    ⟨⟨by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right] using hDampNorm, hDampCoerc⟩,
     by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right] using hChirpNorm⟩,
    ⟨by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right, Bool.false_eq_true, ↓reduceIte] using hCoeffPart false,
     by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right, ↓reduceIte] using hCoeffPart true⟩⟩

end UniversalMarkMembership

#print axioms matToBilin_bilinToMat
#print axioms norm_bilinToMat_le
#print axioms markParamToPolynomialMark_polynomialMarkToParam
#print axioms isCompact_compactMarkBox
#print axioms univGrowingMenu_material_eq
#print axioms univGrowingMenu_attenuated_profile_jet
#print axioms univGrowingMenu_attenuated_native_velocity
#print axioms primary_attenuated_observed_velocity_of_native_jets
#print axioms globalNativeTaylorMark_mem_compactMarkBox

end CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
