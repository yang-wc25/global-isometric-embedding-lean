import CriticalEmbedding.SignedPencils.P04.OpenedPhysicalCrossing
import CriticalEmbedding.SignedPencils.P04.LocalPositivePhysicalPhase
import CriticalEmbedding.NewBatch06.FixedMaterialDivisorReserve

/-! # The genuine opened mixed-stress pencil in the physical spectral window

The actual mixed-stress pencil supplies the angular label, its two kernel
covectors and its two Riesz left readings. Its central line recovers the
coordinate stress rows in the fixed material crossing with no change to
the shape operator or its material derivative.
-/

noncomputable section
open Filter Topology Set Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Correction.Phase1
open scoped Topology ContDiff InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise BigOperators

namespace CriticalEmbedding.SignedPencils.P04

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Coordinates of a nominated left row, realized as a stress vector in
the true reference cokernel with its physical Euclidean inner product. -/
def materialStressCoordinates {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (e : Basis κ ℝ W) : (κ → ℝ) ≃ₗ[ℝ] W :=
  (e.dualBasis.equivFun.symm.trans LinearMap.toContinuousLinearMap).trans
    (InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toLinearEquiv

theorem materialStressCoordinates_as_row
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (L : Submodule ℝ H) (e : Basis κ ℝ L) (a : κ → ℝ) :
    InnerProductSpace.toDual ℝ H (materialStressCoordinates e a : H) =
      (e.dualBasis.equivFun.symm a).toContinuousLinearMap.comp L.orthogonalProjectionOnto := by
  ext v
  change ⟪(materialStressCoordinates e a : H),v⟫_ℝ =
    (e.dualBasis.equivFun.symm a).toContinuousLinearMap (L.orthogonalProjectionOnto v)
  rw [← L.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact InnerProductSpace.toDual_symm_apply

variable {V S N P ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Fintype ι] [DecidableEq ι]

/-- Construct the joint fields and their exact central restrictions required
by the fixed-material spectral germ, retaining the actual corank, sign and
two-sided null equations as conclusions at the very same labels. -/
theorem exists_signed_opened_material_frames (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : S →L[ℝ] N) (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (ξ₀ : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C ξ₀).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C ξ₀).rangeᗮ)
    (a c₀ c₁ : κ → ℝ) (hc : LinearIndependent ℝ ![a,c₀]) :
    ∃ ψ : ℝ × ℝ → P, ∃ r : ℝ × ℝ → Fin 2 → StrongDual ℝ V,
      ∃ left : ℝ × ℝ → Fin 2 → StrongDual ℝ C.ker,
      let B := mixedStressRieszPencil j C ξ₀
      let θ := fun z => ξ₀ + D (ψ z)
      let row := fun z : κ → ℝ => (target.dualBasis.equivFun.symm z).toContinuousLinearMap.comp
        B.rangeᗮ.orthogonalProjectionOnto
      (∀ t, θ (0,t) = ξ₀ ∧ r (0,t) = fun ν => (b ν : StrongDual ℝ V)) ∧
      (∀ t, left (0,t) = ![row a,row (c₀+t • c₁)]) ∧
      ∀ᶠ z in 𝓝 ((0,0):ℝ × ℝ), ContDiffAt ℝ ∞ θ z ∧
        (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧ (∀ h, ContDiffAt ℝ ∞ (fun y => left y h) z) ∧
        0 < s * mixedStressPencil j C (θ z) (θ z) σ ∧
        (∀ ν, mixedStressPencil j C (θ z) (r z ν) = 0) ∧
        (∀ h w, left z h (mixedStressRieszPencil j C (θ z) w) = 0) ∧
        (z.1 ≠ 0 → finrank ℝ (mixedStressPencil j C (θ z)).ker = 2) := by
  let B := mixedStressRieszPencil j C ξ₀
  let T := (mixedStressRieszPencil j C).comp D
  let e := materialStressCoordinates target
  have hdual : finrank ℝ (StrongDual ℝ V) = finrank ℝ V := by
    let f : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
    exact f.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have him : finrank ℝ C.range = finrank ℝ N := by
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC,finrank_top]
  have hnul := C.toLinearMap.finrank_range_add_finrank_ker
  have hbnull := B.toLinearMap.finrank_range_add_finrank_ker
  have hbo := B.range.finrank_add_finrank_orthogonal
  have heq : finrank ℝ B.ker = finrank ℝ B.rangeᗮ := by
    change finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S at hnul
    change finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ (StrongDual ℝ V) at hbnull
    omega
  have hlin : LinearIndependent ℝ ![e a,e c₀] := by
    have h := hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have hvec : e ∘ ![a,c₀] = ![e a,e c₀] := by funext i; fin_cases i <;> rfl
    simpa only [LinearEquiv.coe_toLinearMap,hvec] using h
  obtain ⟨ψ,r,ℓ,hψ,hℓ,hnear⟩ := exists_opened_physical_crossing_frames B T hn heq b hb
    (e a) (e c₀) (e c₁) hlin
  let ξ (z : ℝ × ℝ) := ξ₀ + D (ψ z)
  let left := fun z i => InnerProductSpace.toDual ℝ C.ker (ℓ z i)
  have hang (z : ℝ × ℝ) : mixedStressRieszPencil j C (ξ z) = B + T (ψ z) :=
    map_add (mixedStressRieszPencil j C) ξ₀ (D (ψ z))
  have hcenter (t : ℝ) : ξ (0,t) = ξ₀ := by simp [ξ,(hψ t).1]
  have hξ₀ : ContinuousAt ξ ((0,0):ℝ × ℝ) :=
    continuousAt_const.add (D.continuous.continuousAt.comp hnear.self_of_nhds.1.continuousAt)
  have hs : Continuous (fun u => s * mixedStressPencil j C u u σ) :=
    continuous_const.mul (((mixedStressAngularPencil j C).continuous.clm_apply continuous_id).clm_apply continuous_const)
  have hsg : ∀ᶠ z in 𝓝 ((0,0):ℝ × ℝ), 0 < s * mixedStressPencil j C (ξ z) (ξ z) σ := by
    exact (hs.continuousAt.comp hξ₀).eventually (Ioi_mem_nhds
      (show 0 < s * mixedStressPencil j C (ξ (0,0)) (ξ (0,0)) σ by rw [hcenter]; exact hsign))
  refine ⟨ψ,r,left,fun t => ⟨hcenter t,(hψ t).2⟩,?_,?_⟩
  · intro t
    funext i
    fin_cases i
    · change InnerProductSpace.toDual ℝ C.ker (ℓ (0,t) 0) = _
      rw [hℓ]
      exact materialStressCoordinates_as_row B.rangeᗮ target a
    · change InnerProductSpace.toDual ℝ C.ker (ℓ (0,t) 1) = _
      rw [hℓ]
      simpa [e] using materialStressCoordinates_as_row B.rangeᗮ target (c₀+t • c₁)
  · filter_upwards [hnear,hsg] with z hz hpos
    obtain ⟨hψz,hr,hleft,_,hrker,hlker,hcorank⟩ := hz
    refine ⟨contDiffAt_const.add (D.contDiff.contDiffAt.comp z hψz),hr,fun i =>
      (InnerProductSpace.toDual ℝ C.ker).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z (hleft i),hpos,?_,?_,?_⟩
    · intro ν
      change r z ν ∈ (mixedStressPencil j C (ξ z)).ker
      rw [← mixedStressRieszPencil_ker,hang]
      exact hrker ν
    · intro i w
      change ⟪ℓ z i,mixedStressRieszPencil j C (ξ z) w⟫_ℝ = 0
      rw [hang]
      exact hlker i w
    · intro hnz
      rw [← mixedStressRieszPencil_ker,hang]
      exact hcorank hnz


/-- Read the finite real tables of the fixed shape and its one material
derivative, in the original material basis. -/
def materialShapeTables {I : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ β : StrongDual ℝ V)
    (rows : I → StrongDual ℝ C.ker) : Matrix ι I ℝ × Matrix ι I ℝ :=
  let Q := fun k => ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)
  (fun i k => e.coord i (contractionKernelCovectorOperator j.toLinearMap β (Q k)),
   fun i k => metricRowCoefficient metric C (mixedStressCovector j ξ β) (dC (e i) (Q k)))

/-- The same normalized real/imaginary right basis as the fixed-material
window, before its continued compatibility root is substituted. -/
def openedRightTable (f : Fin 2 → Matrix ι (Fin 2) ℝ) : Matrix ι (Fin 2) ℂ :=
  physicalRightColumns (Fintype.linearCombination ℝ f) (fun ν => Pi.single ν 1)

/-- Scalar phase and Hermite correction at the actual opened hitting point.
The angle determines the linear scalar term via the material basis, and the
continued Hessian determines both the second derivative and the inverse. -/
def OpenedScalarCorrection (e : Basis ι ℝ V) (ξ : StrongDual ℝ V)
    (H : Matrix ι ι ℂ) (U F : Matrix ι (Fin 2) ℂ) : Prop :=
  let ξ' := ξ.comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let φ := materialScalarPhase ξ' H
  let Z := sqrtWeightedColumns (phaseImaginaryWeight H) U
  let K := twoColumnOperator_isHermitian Z
  let A : Matrix ι ι ℂ := K.eigenvectorUnitary
  let rows := Aᴴ * Z
  let eigen := fun i => (K.eigenvalues i : ℂ)
  H.transpose = H ∧ H * U = F ∧ (phaseImaginaryWeight H).PosDef ∧
    ContDiff ℝ ∞ φ ∧ fderiv ℝ φ 0 = Complex.ofRealCLM.comp ξ' ∧
    (∀ x, fderiv ℝ (fderiv ℝ φ) x = materialPhaseBilinear H) ∧
    (∀ x, x ≠ 0 → 0 < (φ x).im) ∧
    ∀ (D : ℕ) (m : ℝ), 0 < m → ∀ g₁ g₂ : MvPolynomial ι ℂ,
      ∀ hd : gaussianPolynomialDerivative m (rows.col 0) g₂ - gaussianPolynomialDerivative m (rows.col 1) g₁ ∈
        MvPolynomial.restrictTotalDegree ι ℂ D,
      let Y := (finiteDiagonalCurlInverse D m eigen ⟨_,hd⟩).val
      gaussianPolynomialDerivative m (rows.col 0) (g₂ + gaussianPolynomialAdjoint m (rows.col 1) Y) =
        gaussianPolynomialDerivative m (rows.col 1) (g₁ + gaussianPolynomialAdjoint m (rows.col 0) Y)

/-- A nonzero ordinary opening with its own continued root, phase and
correction, based on the named right pair at the original angular label. -/
def SignedOpenedPhysicalPhaseAt (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (ξ₀ : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C.ker) (s : ℝ)
    (b₀ : Fin 2 → StrongDual ℝ V) (δ : ℝ) : Prop :=
    ∃ ψ : ℝ × ℝ → P, ∃ r : ℝ × ℝ → Fin 2 → StrongDual ℝ V,
      ∃ left : ℝ × ℝ → Fin 2 → StrongDual ℝ C.ker, ∃ g : ℝ × ℝ → ℂ, ∃ H : ℝ × ℝ → Matrix ι ι ℂ,
      ∃ p t : ℝ, ∃ q : ℚ,
      let ξ := fun z => ξ₀ + D (ψ z)
      let tab := fun z ν => materialShapeTables j metric C dC e (ξ z) (r z ν) (left z)
      let X := fun z => openedRightTable (fun ν => (tab z ν).1)
      let F := fun z => openedRightTable (fun ν => (tab z ν).2)
      let U := fun z => rightChartColumns (X z) (g z)
      let T := fun z => rightChartColumns (F z) (g z)
      let Z := fun z => sqrtWeightedColumns (phaseImaginaryWeight (H z)) (U z)
      let ratio := fun z => spectralRatio (gramCross (Z z)) (gramDet (Z z))
      let z := (p,t)
      (∀ u, ξ (0,u) = ξ₀ ∧ r (0,u) = b₀) ∧
      0 < p ∧ 0 < t ∧ t < δ ∧ finrank ℝ (mixedStressPencil j C (ξ z)).ker = 2 ∧
        0 < s * mixedStressPencil j C (ξ z) (ξ z) σ ∧
        (∀ ν, mixedStressPencil j C (ξ z) (r z ν) = 0) ∧
        (∀ h w, left z h (mixedStressRieszPencil j C (ξ z) w) = 0) ∧
        ‖g z‖ < 1 ∧ phaseCompatibilityMatrix (U z) (T z) = 0 ∧
        (phaseRowGram (U z) (T z)).PosDef ∧ ContDiffAt ℝ ∞ H z ∧
        0 < deriv (fun u => ratio (p,u)) t ∧ ratio z = quadraticSurd q ∧
        OpenedScalarCorrection e (ξ z) (H z) (U z) (T z)

/-- Start at a signed high-node crossing of the material tables. In every
angular-time budget the lifted *ordinary* pencil meets its physical quadratic
irrational at positive opening. The continued root, its spectral derivative,
the scalar phase and its finite Gaussian correction all refer to those same
opened position and covector columns. -/
theorem exists_signed_opened_phase_and_correction (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (ξ₀ : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp D)))
    (b : Fin 2 → (mixedStressRieszPencil j C ξ₀).ker) (hb : LinearIndependent ℝ b)
    (target : Basis κ ℝ (mixedStressRieszPencil j C ξ₀).rangeᗮ)
    (a c₀ c₁ : κ → ℝ)
    (hcross :
      let red := (mixedStressRieszPencil j C ξ₀).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let ref := fun ν => materialShapeTables j metric C dC e ξ₀ (b ν) row
      let X := columnsOfRealImag (ref 0).1 (ref 1).1
      let F := columnsOfRealImag (ref 0).2 (ref 1).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
        ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
          physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t)
    {δ : ℝ} (hδ : 0 < δ) :
    SignedOpenedPhysicalPhaseAt j metric C dC e ξ₀ D σ s (fun ν => (b ν : StrongDual ℝ V)) δ := by
  classical
  let red := (mixedStressRieszPencil j C ξ₀).rangeᗮ.orthogonalProjectionOnto
  let row := fun k => (target.coord k).toContinuousLinearMap.comp red
  let ref := fun ν => materialShapeTables j metric C dC e ξ₀ (b ν) row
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
  obtain ⟨ψ,r,left,hcenter,hleft,hgeom⟩ := exists_signed_opened_material_frames
    j C hC hdim ξ₀ D σ s hsign hn b hb target a c₀ c₁ hlin
  let ξ := fun z => ξ₀ + D (ψ z)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hgeom
  let δ' := min δ ε
  have hδ' : 0 < δ' := lt_min hδ hε
  have hjoint : ∀ᶠ z in 𝓝 ((0,0):ℝ × ℝ), ContDiffAt ℝ ∞ ξ z ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧ ∀ i, ContDiffAt ℝ ∞ (fun y => left y i) z :=
    hgeom.mono fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.1⟩
  have hcentral : ∀ᶠ t in 𝓝 (0:ℝ), ξ (0,t) = ξ₀ ∧
      r (0,t) = (fun ν => (b ν : StrongDual ℝ V)) ∧ left (0,t) =
      ![(target.dualBasis.equivFun.symm a).toContinuousLinearMap.comp red,
        (target.dualBasis.equivFun.symm (c₀ + t • c₁)).toContinuousLinearMap.comp red] :=
    .of_forall fun t => ⟨(hcenter t).1,(hcenter t).2,hleft t⟩
  obtain ⟨q,l,t₀,rmax,μ,hl,hlt,htr,hrδ,hμ,g,H,_,_,_,_,L,R,η,c,M,ρ,ε',τ,
      hlL,hLt,htR,hRr,_,_,_,hρ,_,_,_,hwin⟩ :=
    exists_fixedMaterial_physical_shifted_divisor_reserve j metric C dC e target red ξ₀
      (fun ν => (b ν : StrongDual ℝ V)) a c₀ c₁ (0:ℝ) δ' hδ' ξ r left hjoint hcentral ⟨ha,hc,hac,hread⟩
  let p := min ε ρ / 2
  have hp : 0 < p := half_pos (lt_min hε hρ)
  have hpε : p < ε := (half_lt_self (lt_min hε hρ)).trans_le (min_le_left _ _)
  have hpρ : dist p (0:ℝ) ≤ ρ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
    exact (half_le_self (lt_min hε hρ).le).trans (min_le_right _ _)
  obtain ⟨_,_,_,hwindow,ht,hhit,_,_,_⟩ := hwin p hpρ
  have htpos := hl.trans (hlL.trans ht.1)
  have htδ := (ht.2.trans (hRr.trans hrδ)).trans_le (min_le_left δ ε)
  have htε := (ht.2.trans (hRr.trans hrδ)).trans_le (min_le_right δ ε)
  have hz : (p,τ p) ∈ Metric.ball ((0,0):ℝ × ℝ) ε := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos htpos] using
      (max_lt hpε htε)
  obtain ⟨_,_,_,hsg,hkr,hkl,hcorank⟩ := hball hz
  obtain ⟨hphys,_,_,_,_⟩ := hwindow (τ p) ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hder,_,_,hg,_,_,hΩ,hH,hs,hXF,hpos,_,hT,hG,_,_,_,_,_,_,_⟩ := hphys
  let z := (p,τ p)
  let tab := fun z ν => materialShapeTables j metric C dC e (ξ z) (r z ν) (left z)
  let U := rightChartColumns (openedRightTable (fun ν => (tab z ν).1)) (g z)
  let F := rightChartColumns (openedRightTable (fun ν => (tab z ν).2)) (g z)
  let Z := sqrtWeightedColumns (phaseImaginaryWeight (H z)) U
  have hzG : (twoColumnGram Z).PosDef := by
    rw [show twoColumnGram Z = phaseRowGram U F from hG]
    exact hT
  have hratio : spectralRatio (gramCross Z) (gramDet Z) = quadraticSurd q := hhit
  have hirr : Irrational (spectralPlus (gramCross Z) (gramDet Z) / |spectralMinus (gramCross Z) (gramDet Z)|) := by
    change Irrational (spectralRatio (gramCross Z) (gramDet Z))
    rw [hratio]
    exact quadraticSurd_irrational q
  let ξ' := (ξ z).comp e.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hsm,hgrad,hess,hdec,_⟩ := materialScalarPhase_jet_and_decay ξ' (H z) hs hpos
  refine ⟨ψ,r,left,g,H,p,τ p,q,hcenter,hp,htpos,htδ,hcorank hp.ne',hsg,hkr,hkl,hg,hΩ,hT,hH,
    (half_pos hμ).trans hder,hhit,hs,hXF,hpos,hsm,hgrad,hess,hdec,?_⟩
  intro n m hm g₁ g₂ hd
  exact (whitened_gaussian_curl_solution Z hzG hirr n m hm g₁ g₂ hd).2


/-- The two material tables are linear in the original right covector,
including the full metric row right inverse applied to the shape derivative. -/
def materialShapeTableMap {I : Type*} (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N)
    (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V) (ξ : StrongDual ℝ V)
    (rows : I → StrongDual ℝ C.ker) : StrongDual ℝ V →ₗ[ℝ] Matrix ι I ℝ × Matrix ι I ℝ where
  toFun β := materialShapeTables j metric C dC e ξ β rows
  map_add' β γ := by
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q := fun k => ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)
    let R := metricRowRightInverse metric C
    apply Prod.ext <;> apply Matrix.ext <;> intro i k
    · change e.coord i (A (β+γ) (Q k)) = e.coord i (A β (Q k)) + e.coord i (A γ (Q k))
      simp
    · change ξ (A (β+γ) (R (dC (e i) (Q k)))) = ξ (A β (R (dC (e i) (Q k)))) + ξ (A γ (R (dC (e i) (Q k))))
      simp
  map_smul' t β := by
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q := fun k => ((InnerProductSpace.toDual ℝ C.ker).symm (rows k) : S)
    let R := metricRowRightInverse metric C
    apply Prod.ext <;> apply Matrix.ext <;> intro i k
    · change e.coord i (A (t • β) (Q k)) = t • e.coord i (A β (Q k))
      simp
    · change ξ (A (t • β) (R (dC (e i) (Q k)))) = t • ξ (A β (R (dC (e i) (Q k))))
      simp

/-- Right sign election written directly on the two material tables. The
four pointwise evaluations are rewritten before the rank and independence
tests are passed to the physical crossing theorem. -/
theorem materialShapeTables_crossing_certificate {K : Type*} [AddCommGroup K] [Module ℝ K]
    (A : K →ₗ[ℝ] Matrix ι κ ℝ × Matrix ι κ ℝ)
    (read : K → Matrix ι κ ℝ × Matrix ι κ ℝ) (he : ∀ v, A v = read v) (b₁ b₂ : K)
    (hgood :
      let X := columnsOfRealImag (read b₁).1 (read b₂).1
      let F := columnsOfRealImag (read b₁).2 (read b₂).2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧ ∃ g : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i g)) :
    ∃ d : K, (d = b₂ ∨ d = -b₂) ∧ LinearIndependent ℝ ![b₁,d] ∧ ∃ a c₀ c₁ : κ → ℝ,
      let X := columnsOfRealImag (read b₁).1 (read d).1
      let F := columnsOfRealImag (read b₁).2 (read d).2
      0 < physicalRealForm X F a a ∧ 0 < physicalRealForm X F c₀ c₀ ∧ physicalRealForm X F a c₀ = 0 ∧
      ∀ t : ℝ, physicalCompatibilityRealForm X F a (c₀ + t • c₁) = 0 ∧
        physicalCompatibilityImagForm X F a (c₀ + t • c₁) = 0 ∧ physicalImagForm X F a (c₀ + t • c₁) = t := by
  let X := (LinearMap.fst ℝ (Matrix ι κ ℝ) (Matrix ι κ ℝ)).comp A
  let F := (LinearMap.snd ℝ (Matrix ι κ ℝ) (Matrix ι κ ℝ)).comp A
  have hX (v : K) : X v = (read v).1 := congrArg Prod.fst (he v)
  have hF (v : K) : F v = (read v).2 := congrArg Prod.snd (he v)
  have hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂)) (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank := by
    rw [hX,hX,hF,hF]
    exact hgood.1
  have hread : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms
      (columnsOfRealImag (X b₁) (X b₂)) (columnsOfRealImag (F b₁) (F b₂)) i g) := by
    rw [hX,hX,hF,hF]
    exact hgood.2
  obtain ⟨d,hd,hpair,a,c₀,c₁,_,h⟩ := exists_physical_right_crossing_certificate X F b₁ b₂ hrank hread
  exact ⟨d,hd,hpair,a,c₀,c₁,by simpa only [hX,hF] using h⟩

/-- The two open high-node tests now suffice: the right sign and positive
crossing frame are elected before the actual opening. None of the
crossing frame, simple root, Gaussian, or Hessian is an input. -/
theorem exists_opened_material_phase_of_rank_and_readings (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (C : S →L[ℝ] N) (dC : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (hC : Function.Surjective C) (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V)
    (ξ₀ : StrongDual ℝ V) (D : P →L[ℝ] StrongDual ℝ V) (σ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ σ)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp D)))
    (b₁ b₂ : (mixedStressRieszPencil j C ξ₀).ker)
    (target : Basis κ ℝ (mixedStressRieszPencil j C ξ₀).rangeᗮ)
    (hgood :
      let red := (mixedStressRieszPencil j C ξ₀).rangeᗮ.orthogonalProjectionOnto
      let row := fun k => (target.coord k).toContinuousLinearMap.comp red
      let A := materialShapeTables j metric C dC e ξ₀ b₁ row
      let B := materialShapeTables j metric C dC e ξ₀ b₂ row
      let X := columnsOfRealImag A.1 B.1
      let F := columnsOfRealImag A.2 B.2
      9 ≤ ((phaseRowGram X F).map Complex.re).rank ∧
        ∃ g : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i g))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : (mixedStressRieszPencil j C ξ₀).ker, (d = b₂ ∨ d = -b₂) ∧
      SignedOpenedPhysicalPhaseAt j metric C dC e ξ₀ D σ s ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] δ := by
  let K := (mixedStressRieszPencil j C ξ₀).ker
  let red := (mixedStressRieszPencil j C ξ₀).rangeᗮ.orthogonalProjectionOnto
  let row := fun k => (target.coord k).toContinuousLinearMap.comp red
  let A := (materialShapeTableMap j metric C dC e ξ₀ row).comp K.subtype
  let read := fun b : K => materialShapeTables j metric C dC e ξ₀ b row
  obtain ⟨d,hd,hpair,a,c₀,c₁,hcross⟩ := materialShapeTables_crossing_certificate A read (fun _ => rfl) b₁ b₂ hgood
  refine ⟨d,hd,?_⟩
  have hout := exists_signed_opened_phase_and_correction j metric C dC e hC hdim ξ₀ D σ s hsign hn
    ![b₁,d] hpair target a c₀ c₁ hcross hδ
  have hp : (fun ν => (![b₁,d] ν : StrongDual ℝ V)) = ![(b₁ : StrongDual ℝ V),(d : StrongDual ℝ V)] := by
    funext ν
    fin_cases ν <;> rfl
  simpa only [hp] using hout

end CriticalEmbedding.SignedPencils.P04

#print axioms CriticalEmbedding.SignedPencils.P04.exists_signed_opened_material_frames
#print axioms CriticalEmbedding.SignedPencils.P04.exists_signed_opened_phase_and_correction
#print axioms CriticalEmbedding.SignedPencils.P04.exists_opened_material_phase_of_rank_and_readings
