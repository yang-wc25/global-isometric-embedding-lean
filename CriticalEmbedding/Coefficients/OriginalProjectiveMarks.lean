import CriticalEmbedding.Coefficients.OriginalMixedEquations

/-! Marking an actual projective left line and a tangent direction loses
one dimension at each normalization. Radial changes in the left velocity
preserve the derivative precisely at an original first root. -/
noncomputable section
open Set Bundle Function Filter Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type*} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)


local notation "root" => originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c
local notation "direction" => originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c
local notation "output" => originalFourierResidual (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin) D raw z sf ds x

private theorem originalValue_differentiable (a : HostCoeffs) (u : Pol) (v «ω» : Ang) (q : ℝ → Old x)
    (hq : DifferentiableAt ℝ q 0) :
    let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
    DifferentiableAt ℝ (fun t : ℝ => output B (AngleLift (v+t•«ω»)) (q t)+
      angularPolynomialValue c u (AngleLift (v+t•«ω»)) (q t)) 0 := by
  intro B
  let p (t : ℝ) := v+t•«ω»
  have hp : ContDiff ℝ ∞ p := by dsimp [p]; fun_prop
  have poly : DifferentiableAt ℝ (fun t : ℝ => angularPolynomialValue c u (AngleLift (p t)) (q t)) 0 := by
    simp only [angularPolynomialValue, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    apply DifferentiableAt.fun_sum
    intro j _
    exact (((realPolynomial_lift_smooth (c j)).comp hp).differentiable (by simp) 0).smul ((u j).differentiableAt.comp 0 hq)
  apply DifferentiableAt.add _ poly
  simp only [originalFourierResidual,LinearMap.sum_apply,LinearMap.smulRight_apply]
  apply DifferentiableAt.fun_sum
  intro i _
  let R : Old x →L[ℝ] ℝ := originalMaskedOptional (I := I₀) D raw z sf ds x i
  have row : DifferentiableAt ℝ (fun t : ℝ => R (q t)) 0 := R.differentiableAt.comp 0 hq
  have mode : ContDiff ℝ ∞ (fun t : ℝ => B i (integerEnergyValue z.oldRows (AngleLift (p t)) i)) :=
    (B i).toContinuousLinearMap.contDiff.comp ((integerEnergyValue_lift_smooth z.oldRows i).comp hp)
  exact row.smul (mode.differentiable (by simp) 0)

theorem originalRoot_rescale {v : Ang} {l : Nrm x} {a : HostCoeffs} {u : Pol} {t : ℝ} (ht : t≠0) :
    root v (t•l) u a ↔ root v l u a := by
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  let V (Q : Old x) : Nrm x := output B (AngleLift v) Q + angularPolynomialValue c u (AngleLift v) Q
  have scaled (Q : Old x) : inner ℝ (t•l) (V Q)=t*inner ℝ l (V Q) := real_inner_smul_left l (V Q) t
  constructor
  · intro h Q hQ
    have hz : t*inner ℝ l (V Q)=0 := (scaled Q).symm.trans (h Q hQ)
    exact (mul_eq_zero.mp hz).resolve_left ht
  · intro h Q hQ
    exact (scaled Q).trans ((congrArg (fun z : ℝ => t*z) (h Q hQ)).trans (mul_zero t))

theorem originalDirection_scale_left {v «ω» : Ang} {l dl : Nrm x} {a : HostCoeffs} {u : Pol} (r : ℝ)
    (h : direction v «ω» l dl u a) : direction v «ω» (r•l) (r•dl) u a := by
  intro q hq live
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  let V (t : ℝ) : Nrm x := output B (AngleLift (v+t•«ω»)) (q t)+angularPolynomialValue c u (AngleLift (v+t•«ω»)) (q t)
  have zero : HasDerivAt (fun t : ℝ => inner ℝ (l+t•dl) (V t)) 0 0 := h q hq live
  have scaled (t : ℝ) : inner ℝ (r•l+t•(r•dl)) (V t)=r*inner ℝ (l+t•dl) (V t) := by
    rw [show r•l+t•(r•dl)=r•(l+t•dl) by rw [smul_add,smul_comm t r]]
    exact real_inner_smul_left (l+t•dl) (V t) r
  change HasDerivAt (fun t : ℝ => inner ℝ (r•l+t•(r•dl)) (V t)) 0 0
  simpa only [scaled,mul_zero] using zero.const_mul r

theorem originalDirection_scale_velocity {v «ω» : Ang} {l dl : Nrm x} {a : HostCoeffs} {u : Pol}
    (r : ℝ) (hr : r≠0) (h : direction v «ω» l dl u a) : direction v (r•«ω») l (r•dl) u a := by
  intro q hq live
  let p₀ (t : ℝ) := r⁻¹*t
  let p₁ (t : ℝ) := r*t
  have zp : p₀ 0=0 := mul_zero _
  have zq : p₁ 0=0 := mul_zero _
  have scaleD (s₀ : ℝ) : HasDerivAt (fun t : ℝ => s₀*t) s₀ 0 := by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : ℝ) = s₀*t-s₀*0-(t-0)*s₀
    ring
  have dp : HasDerivAt p₀ r⁻¹ 0 := scaleD _
  have dq : HasDerivAt p₁ r 0 := scaleD _
  have hq' : DifferentiableAt ℝ (q ∘ p₀) 0 := (show DifferentiableAt ℝ q (p₀ 0) by rw [zp]; exact hq).comp 0 dp.differentiableAt
  have old : ∀ᶠ t in 𝓝 (0:ℝ),(q ∘ p₀) t∈K (AngleLift (v+t•«ω»)) := by
    have near : Tendsto p₀ (𝓝 0) (𝓝 0) := by simpa only [zp] using dp.continuousAt.tendsto
    filter_upwards [near live] with t ht
    change q (p₀ t) ∈ K (AngleLift (v + (p₀ t) • (r • «ω»))) at ht
    have scaleEq : p₀ t * r = t := by dsimp only [p₀]; field_simp [hr] <;> ring
    have vecEq : p₀ t • (r • «ω») = t • «ω» := by rw [smul_smul,scaleEq]
    exact (congrArg (fun w : Ang => q (p₀ t) ∈ K (AngleLift (v+w))) vecEq).mp ht
  have zero := h (q ∘ p₀) hq' old
  have obs := zero.comp_of_eq (0 : ℝ) dq zq.symm
  convert obs using 1
  · funext t
    dsimp only [Function.comp_def,p₀,p₁]
    rw [show r⁻¹*(r*t)=t by field_simp [hr]]
    simp only [smul_smul,mul_comm t r]
  · simp

/-- At a first root the radial part of the left velocity cancels against
the vanishing original equation. This uses differentiability of the true
two-frequency sum and the same enlarged polynomial on a moving stress. -/
theorem originalDirection_add_radial {v «ω» : Ang} {l dl : Nrm x} {a : HostCoeffs} {u : Pol}
    (r : ℝ) (hit : root v l u a) (h : direction v «ω» l dl u a) : direction v «ω» l (dl+r•l) u a := by
  intro q hq live
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  let V (t : ℝ) := output B (AngleLift (v+t•«ω»)) (q t)+angularPolynomialValue c u (AngleLift (v+t•«ω»)) (q t)
  have dv : DifferentiableAt ℝ V 0 := originalValue_differentiable (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (f := f) D raw z sf ds x c a u v «ω» q hq
  let H t := inner ℝ l (V t)
  have dH : DifferentiableAt ℝ H 0 := (differentiableAt_const l).inner ℝ dv
  have angle0 : v + (0:ℝ) • «ω» = v := by rw [zero_smul,add_zero]
  have q0 : q 0∈K (AngleLift v) :=
    (congrArg (fun w : Ang => q 0∈K (AngleLift w)) angle0).mp live.self_of_nhds
  have z₀ : H 0=0 := by simpa only [H,V,B,angle0,zero_smul,add_zero] using! (hit (q 0) q0)
  have extra : HasDerivAt (fun t : ℝ => (t*r)*H t) 0 0 := by
    simpa only [id_eq,z₀,zero_mul,mul_zero,add_zero,zero_add,one_mul] using! (((hasDerivAt_id (0:ℝ)).mul_const r).mul dH.hasDerivAt)
  have sum := (h q hq live).add extra
  convert sum using 1
  · funext t
    change inner ℝ (l+t•(dl+r•l)) (V t)=inner ℝ (l+t•dl) (V t)+(t*r)*H t
    rw [smul_add,← add_assoc,inner_add_left,smul_smul,real_inner_smul_left]
  · simp

/-- A zero angular velocity supplies a second genuine annihilating line at
the same angle if its left part is nonradial. -/
theorem originalDirection_pure_left {v : Ang} {l dl : Nrm x} {a : HostCoeffs} {u : Pol}
    (dir : direction v 0 l dl u a) : root v dl u a := by
  intro Q hQ
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  let V := output B (AngleLift v) Q+angularPolynomialValue c u (AngleLift v) Q
  have angleFixed (t : ℝ) : v+t • (0:Ang)=v := by rw [smul_zero,add_zero]
  have live : ∀ᶠ t in 𝓝 (0:ℝ),Q∈K (AngleLift (v+t•(0:Ang))) :=
    Filter.Eventually.of_forall fun t =>
      (congrArg (fun w : Ang => Q∈K (AngleLift w)) (angleFixed t)).mpr hQ
  have zero := dir (fun _ => Q) (differentiableAt_const Q) live
  have dl' : HasDerivAt (fun t : ℝ => l+t•dl) dl 0 := by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : Nrm x) = (l+t•dl) - (l+(0:ℝ)•dl) - (t-0)•dl
    simp
  have hd := dl'.inner ℝ (hasDerivAt_const (0:ℝ) V)
  have he : HasDerivAt (fun t : ℝ => inner ℝ (l+t•dl) V) 0 0 := by simpa only [V,B,angleFixed,smul_zero,add_zero] using! zero
  simpa only [V,B,zero_smul,add_zero,inner_zero_right,zero_add] using! (hd.unique he)

section Pivot

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {h : ℕ}

def projectiveLeftChart (b : Module.Basis (Fin h) ℝ V) (j : Fin h) (u : PencilWitnessCoordinates j) : V :=
  b.equivFun.symm (normalizedPencilCoefficients j u)

def projectiveLeftVelocity (b : Module.Basis (Fin h) ℝ V) (j : Fin h) (u : PencilWitnessCoordinates j) : V :=
  b.equivFun.symm (fun i => if hi : i=j then 0 else u ⟨i,hi⟩)

theorem projectiveLeftChart_smooth (b : Module.Basis (Fin h) ℝ V) (j : Fin h) :
    ContDiff ℝ ∞ (projectiveLeftChart b j) :=
  b.equivFun.symm.toLinearMap.toContinuousLinearMap.contDiff.comp (contDiff_normalizedPencilCoefficients j)

theorem projectiveLeftVelocity_smooth (b : Module.Basis (Fin h) ℝ V) (j : Fin h) :
    ContDiff ℝ ∞ (projectiveLeftVelocity b j) := by
  let coords (u : PencilWitnessCoordinates j) (k : Fin h) : ℝ := if eq : k=j then 0 else u ⟨k,eq⟩
  have smooth : ContDiff ℝ ∞ coords := by
    apply contDiff_pi.mpr
    intro k
    by_cases eq : k=j
    · simpa only [coords,dif_pos eq] using (contDiff_const : ContDiff ℝ ∞ (fun _ : PencilWitnessCoordinates j => (0 : ℝ)))
    · simp only [coords,dif_neg eq]
      exact contDiff_apply ℝ (fun _ : {i : Fin h // i ≠ j} => ℝ) ⟨k,eq⟩
  exact b.equivFun.symm.toLinearMap.toContinuousLinearMap.contDiff.comp smooth

theorem projectiveLeftChart_coeff (b : Module.Basis (Fin h) ℝ V) (j : Fin h) (u : PencilWitnessCoordinates j) :
    b.equivFun (projectiveLeftChart b j u) j=1 := by
  rw [projectiveLeftChart,b.equivFun.apply_symm_apply,normalizedPencilCoefficients,dif_pos (rfl : j = j)]

theorem projectiveLeftVelocity_coeff (b : Module.Basis (Fin h) ℝ V) (j : Fin h) (u : PencilWitnessCoordinates j) :
    b.equivFun (projectiveLeftVelocity b j u) j=0 := by
  rw [projectiveLeftVelocity,b.equivFun.apply_symm_apply,dif_pos (rfl : j = j)]

theorem exists_projectiveLeftChart (b : Module.Basis (Fin h) ℝ V) {l : V} (hl : l≠0) :
    ∃ (j : Fin h) (u : PencilWitnessCoordinates j) (c : ℝ),c≠0 ∧ projectiveLeftChart b j u=c•l := by
  have live : ∃ j,b.equivFun l j≠0 := by
    by_contra! hz
    exact hl (b.equivFun.injective (by funext i; simpa using hz i))
  obtain ⟨j,hj⟩ := live
  let c := (b.equivFun l j)⁻¹
  let t := b.equivFun (c•l)
  have hon : t j=1 := by
    change b.equivFun (c • l) j = 1
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact inv_mul_cancel₀ hj
  exact ⟨j,fun i => t i,c,inv_ne_zero hj,
    (congrArg b.equivFun.symm (normalizedPencilCoefficients_represents j t hon)).trans (b.equivFun.symm_apply_apply _)⟩

theorem exists_projectiveLeftVelocity (b : Module.Basis (Fin h) ℝ V) (j : Fin h) (u : PencilWitnessCoordinates j) (dl : V) :
    ∃ (v : PencilWitnessCoordinates j) (c : ℝ),projectiveLeftVelocity b j v=dl+c•projectiveLeftChart b j u := by
  let c := -b.equivFun dl j
  let v := dl+c•projectiveLeftChart b j u
  have hz : b.equivFun v j=0 := by
    change b.equivFun (dl + c • projectiveLeftChart b j u) j = 0
    rw [map_add,Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul,projectiveLeftChart_coeff,mul_one]
    exact add_neg_cancel _
  refine ⟨fun i => b.equivFun v i,c,?_⟩
  apply b.equivFun.injective
  funext i
  by_cases hi : i=j
  · subst i
    rw [projectiveLeftVelocity_coeff]
    exact hz.symm
  · change b.equivFun (projectiveLeftVelocity b j (fun r => b.equivFun v r)) i = b.equivFun v i
    simp only [projectiveLeftVelocity,b.equivFun.apply_symm_apply,dif_neg hi]

end Pivot

/-- An arbitrary nonzero angular velocity and left representative are
carried into pivot coordinates for both the projective mark and its
projective tangent. The selected polynomial and the original fiber
remain fixed while all three harmless changes of representatives occur. -/
theorem originalDirection_projective_chart {h : ℕ} (basis : Module.Basis (Fin h) ℝ (Nrm x))
    {v «ω» : Ang} {l dl : Nrm x} {a : HostCoeffs} {u : Pol} (hl : l≠0) (hω : «ω»≠0)
    (hit : root v l u a) (sing : direction v «ω» l dl u a) :
    ∃ (j : Fin h) (k : Fin (n/20)) (L dL : PencilWitnessCoordinates j) («ω'» : PencilWitnessCoordinates k)
      (leftScale speedScale : ℝ),leftScale≠0 ∧ speedScale≠0 ∧ projectiveLeftChart basis j L=leftScale•l ∧
      normalizedPencilCoefficients k «ω'»=speedScale•«ω» ∧ root v (projectiveLeftChart basis j L) u a ∧
      direction v (normalizedPencilCoefficients k «ω'») (projectiveLeftChart basis j L) (projectiveLeftVelocity basis j dL) u a := by
  obtain ⟨j,L,scale,hc,hL⟩ := exists_projectiveLeftChart basis hl
  have live : ∃ k,«ω» k≠0 := by by_contra! h; exact hω (funext h)
  obtain ⟨k,hk⟩ := live
  let e := («ω» k)⁻¹
  let «ω'» := e•«ω»
  have he : e≠0 := inv_ne_zero hk
  have «ω₀» : «ω'» k=1 := by simp [«ω'»,e,hk]
  have wEq := normalizedPencilCoefficients_represents k «ω'» «ω₀»
  have center : root v (scale•l) u a := (originalRoot_rescale (n := n) (M := M) (pos := pos)
    (Nmin := Nmin) (code := code) (f := f) D raw z m ρ sf θ d ds δ C ε x s c hc).mpr hit
  have atLeft : direction v «ω» (scale•l) (scale•dl) u a := originalDirection_scale_left
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) (f := f)
    D raw z m ρ sf θ d ds δ C ε x s c scale sing
  have atSpeed : direction v (e•«ω») (scale•l) (e•(scale•dl)) u a := originalDirection_scale_velocity
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) (f := f)
    D raw z m ρ sf θ d ds δ C ε x s c e he atLeft
  rw [← hL] at center atSpeed
  obtain ⟨dL,α,dEq⟩ := exists_projectiveLeftVelocity basis j L (e•(scale•dl))
  refine ⟨j,k,L,dL,fun i => «ω'» i,scale,e,hc,he,hL,wEq,center,?_⟩
  rw [wEq,dEq]
  exact originalDirection_add_radial (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    (f := f) D raw z m ρ sf θ d ds δ C ε x s c α center atSpeed

/-- The three charts pay respectively 2m, 2p+h−1 and 2m−1 marking
coordinates. The products may include an arbitrary polynomial space U. -/
theorem original_exceptional_mark_dimensions {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {p h : ℕ} (j j' : Fin h) (k : Fin p) :
    let m := p+(h-1)
    Module.finrank ℝ (U × (((Fin p → ℝ) × PencilWitnessCoordinates j) × ((Fin p → ℝ) × PencilWitnessCoordinates j')))=
      Module.finrank ℝ U+2*m ∧
    Module.finrank ℝ (U × (((Fin p → ℝ) × (Fin p → ℝ)) × PencilWitnessCoordinates j))=Module.finrank ℝ U+2*p+(h-1) ∧
    Module.finrank ℝ (U × (((Fin p → ℝ) × PencilWitnessCoordinates j) × (PencilWitnessCoordinates k × PencilWitnessCoordinates j)))+1=
      Module.finrank ℝ U+2*m := by
  intro m
  simp only [Module.finrank_prod,Module.finrank_fin_fun,pencilWitnessCoordinates_finrank]
  have hp := k.isLt
  dsimp only [m]
  omega

#print axioms originalDirection_projective_chart
#print axioms originalDirection_pure_left
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

