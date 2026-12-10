import CriticalEmbedding.Coefficients.OriginalNominatedEquations
import CriticalEmbedding.Coefficients.RootDirectionFrames

/-! Mixed root directions with arbitrary fixed sphere coefficients and the
actual added trigonometric polynomial. The held stress curve is allowed
to vary throughout the original moving kernel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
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
local notation "Row" => frameOptionalRow (I := I₀) (M := M) (n := n) D raw z sf ds b x
local notation "Read" => originalNominatedRead (n := n) (M := M) (f := f) (lo := lo) (hi := hi) D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset (n := n) (M := M) (f := f) (lo := lo) (hi := hi) x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

def originalMixedRead (fr : Fr) (v «ω» : Ang) (l dl : Nrm x) :
    HostCoeffs →L[ℝ] FC :=
  let y : Host := yAt v
  columnMixedRead z.oldRows (fun i => (Row fr i y).toLinearMap)
    (fun i => (fderiv ℝ (Row fr i) y (0,«ω»,0)).toLinearMap) l dl (AngleLift v) «ω»

def originalMixedOffset (fr : Fr) (v «ω» : Ang) (l dl : Nrm x) (u : Pol) : FC :=
  fderiv ℝ (fun a : FullMark => Offset fr a.1.1 a.1.2 a.2) ((v,l),u) ((«ω»,dl),0)

/-- The nonsimple direction tests differentiable curves of the original
stress tensor in the kernel at the actual lifted angles. -/
def originalNominatedDirection (v «ω» : Ang) (l dl : Nrm x) (u : Pol) (a : HostCoeffs) : Prop :=
  ∀ q : ℝ → Old x,DifferentiableAt ℝ q 0 →
    (∀ᶠ t in 𝓝 (0:ℝ),q t∈K (AngleLift (v+t•«ω»))) →
    HasDerivAt (fun t : ℝ => inner ℝ (l+t•dl)
      (originalFourierResidual (I := I₀) (n := n) (M := M) D raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (a i))
        (AngleLift (v+t•«ω»)) (q t)+angularPolynomialValue c u (AngleLift (v+t•«ω»)) (q t))) 0 0

private theorem mixedCoefficient_ray (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (B : OldLine n → FourEnergy →ₗ[ℝ] Nrm x) (row : ℝ → OldLine n → Module.Dual ℝ FC)
    (dr : OldLine n → Module.Dual ℝ FC) (l dl : Nrm x) (v «ω» : Ang)
    (hr : ∀ i w,HasDerivAt (fun t => row t i w) (dr i w) 0) :
    HasDerivAt (fun t : ℝ => columnFirstRead (row t) (l+t•dl) (integerEnergyValue A (AngleLift (v+t•«ω»)))
        (fun i => fourEnergyColumns (B i)))
      (columnMixedRead A (row 0) dr l dl (AngleLift v) «ω» (fun i => fourEnergyColumns (B i))) 0 := by
  have lift (t : ℝ) : AngleLift (v+t•«ω»)=torusLine (AngleLift v) «ω» t := funext fun j => Real.Angle.coe_add _ _
  have hl : HasDerivAt (fun t : ℝ => l+t•dl) dl 0 := by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : Nrm x) = (l+t•dl) - (l+(0:ℝ)•dl) - (t-0)•dl
    simp
  apply hasDerivAt_pi.mpr
  intro k
  let w := (Pi.single k 1 : FC)
  have hb (i : OldLine n) :
      HasDerivAt (fun t : ℝ => B i (integerEnergyValue A (AngleLift (v+t•«ω»)) i))
        (B i (integerEnergyVelocity A (AngleLift v) «ω» i)) 0 := by
    have straight := (B i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (integerEnergyValue_hasDerivAt A (AngleLift v) «ω» i)
    apply straight.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun t =>
      congrArg (fun α => B i (integerEnergyValue A α i)) (lift t)
  simp only [columnMixedRead,ContinuousLinearMap.add_apply,Pi.add_apply,columnFirstRead_eval,
    energyColumnOperator_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply ((hr i w).mul (hl.inner ℝ (hb i))).congr_deriv
  simp only [zero_smul,add_zero,torusLine_zero,w]
  ring

private theorem originalOffset_mark_smooth (fr : Fr) (U : Set Host) (hfr : ∀ k,ContDiffOn ℝ ∞ (fr k) U) :
    let m (p : FullMark) := yAt p.1.1
    ContDiffOn ℝ ∞ (fun p : FullMark => Offset fr p.1.1 p.1.2 p.2) (m ⁻¹' U) := by
  intro m
  have hm : ContDiff ℝ ∞ m := contDiff_const.prodMk ((contDiff_fst.comp contDiff_fst).prodMk contDiff_const)
  exact originalNominatedOffset_smooth (n := n) (M := M) (f := f) (X := FullMark)
    x s c b (m ⁻¹' U) (fun p : FullMark => p.1.1) (fun p : FullMark => p.1.2) (fun p : FullMark => p.2) fr
    (contDiff_fst.comp contDiff_fst).contDiffOn (contDiff_snd.comp contDiff_fst).contDiffOn contDiff_snd.contDiffOn
    (fun k => (hfr k).comp hm.contDiffOn (mapsTo_preimage _ _))

set_option maxHeartbeats 2000000 in
/-- The derivative in one actual material frame contains the polynomial
angle derivative and its action on the moving frame and moving left line.
The polynomial parameter itself is frozen in this mark derivative. -/
theorem original_frame_mixed_ray (fr : Fr) (U : Set Host) (hU : IsOpen U) (sm : ∀ k,ContDiffOn ℝ ∞ (fr k) U)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (v «ω» : Ang) (l dl : Nrm x) (mem : yAt v∈U)
    (a : HostCoeffs) (u : Pol) :
    HasDerivAt (fun t : ℝ => Read fr (v+t•«ω») (l+t•dl) a+Offset fr (v+t•«ω») (l+t•dl) u)
      (originalMixedRead D raw z sf ds x s b fr v «ω» l dl a+originalMixedOffset x s c b fr v «ω» l dl u) 0 := by
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  have hB : (fun i => fourEnergyColumns (B i))=a := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply (a i)
  let y : Host := yAt v
  let line (t : ℝ) : Host := kernelFrameAngleLine y «ω» t
  have hlift (t : ℝ) : line t=yAt (v+t•«ω») := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [line,kernelFrameAngleLine,y]
  let row (t : ℝ) (i : OldLine n) : Module.Dual ℝ FC := (Row fr i (line t)).toLinearMap
  let drow (i : OldLine n) : Module.Dual ℝ FC := (fderiv ℝ (Row fr i) y (0,«ω»,0)).toLinearMap
  have obs := mixedCoefficient_ray (n := n) (M := M) (f := f) x z.oldRows B row drow l dl v «ω»
    (kernelFrameAngleLine_optional_derivative hU y mem «ω» (Row fr) sr)
  have read : HasDerivAt (fun t : ℝ => Read fr (v+t•«ω») (l+t•dl) a)
      (originalMixedRead D raw z sf ds x s b fr v «ω» l dl a) 0 := by
    simpa only [originalNominatedRead,originalMixedRead,row,drow,hlift,zero_smul,add_zero,y,hB] using obs
  let mark (m : FullMark) := yAt m.1.1
  have hm : ContDiff ℝ ∞ mark := contDiff_const.prodMk ((contDiff_fst.comp contDiff_fst).prodMk contDiff_const)
  have openM : IsOpen (mark ⁻¹' U) := hU.preimage hm.continuous
  have smooth := originalOffset_mark_smooth (f := f) x s c b fr U sm
  let σ (t : ℝ) : FullMark := ((v+t•«ω»,l+t•dl),u)
  have ray_of_residual {Z : Type _} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
      [ContinuousSMul ℝ Z] (γ : ℝ → Z) (w : Z)
      (h : ∀ t : ℝ, (0 : Z) = γ t - γ 0 - (t-0) • w) : HasDerivAt γ w 0 := by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    exact (Asymptotics.IsLittleOTVS.zero (𝕜 := ℝ) (E := Z)
      (fun t : ℝ => t-0) (𝓝 (0 : ℝ))).congr_left h
  have offsetDeriv := ((smooth.contDiffAt (openM.mem_nhds (show ((v,l),u)∈mark ⁻¹' U from mem))).differentiableAt (by simp)).hasFDerivAt
  have d0 : σ 0=((v,l),u) := by simp [σ]
  have at0 : HasFDerivAt (fun p : FullMark => Offset fr p.1.1 p.1.2 p.2)
      (fderiv ℝ (fun p : FullMark => Offset fr p.1.1 p.1.2 p.2) ((v,l),u)) (σ 0) := by rw [d0]; exact offsetDeriv
  have composed := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FullMark) (E := FC)
    (l := fun p : FullMark => Offset fr p.1.1 p.1.2 p.2)
    (f := σ) (f' := (((«ω»,dl),0) : FullMark)) (0 : ℝ) at0 (by
      apply ray_of_residual
      intro t
      change (0 : FullMark) = σ t - σ 0 - (t-0) • (((«ω»,dl),0) : FullMark)
      apply Prod.ext
      · apply Prod.ext
        · change (0 : Ang) = (v+t•«ω») - (v+(0:ℝ)•«ω») - (t-0)•«ω»
          simp
        · change (0 : Nrm x) = (l+t•dl) - (l+(0:ℝ)•dl) - (t-0)•dl
          simp
      · apply funext
        intro j
        apply ContinuousLinearMap.ext
        intro Q
        change (0 : Nrm x) = u j Q-u j Q-(t-0)•(0 : Nrm x)
        rw [sub_self,smul_zero,sub_self])
  exact read.add (by simpa only [Function.comp_def,σ,originalMixedOffset] using composed)

/-- At an original first root, vanishing of the full mixed equation is
equivalent to vanishing along all differentiable original held stresses.
The reverse implication differentiates their coordinates in the nominated
frame, whose coefficient-velocity terms vanish by the first equation. -/
theorem originalNominatedDirection_iff (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (sm : ∀ k,ContDiffOn ℝ ∞ (fr k) U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧ Submodule.span ℝ (range fun i => fr i y)=
      (nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U) (v «ω» : Ang) (l dl : Nrm x) (mem : yAt v∈U)
    (a : HostCoeffs) (u : Pol) (root : originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c v l u a) :
    originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c v «ω» l dl u a ↔
      originalMixedRead D raw z sf ds x s b fr v «ω» l dl a+originalMixedOffset x s c b fr v «ω» l dl u=0 := by
  let p (t : ℝ) := v+t•«ω»
  let l' (t : ℝ) := l+t•dl
  let path (t : ℝ) : Host := yAt (p t)
  let e : Y₀ ≃L[ℝ] Old x := originalStressFrame (I := I₀) b x x (mem_extChartAt_source (I := I₀) x)
  let H : Host → Y₀ →L[ℝ] EuclideanSpace ℝ (Fin (D.beforePulse+1)) :=
    nativeIntegerHeldChart (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε
  have h0 : path 0=yAt v := by simp [path,p]
  have mem0 : path 0∈U := h0.symm ▸ mem
  have dp : DifferentiableAt ℝ path 0 := by dsimp [path,p]; fun_prop
  have nh : ∀ᶠ t in 𝓝 (0:ℝ),path t∈U := dp.continuousAt (hU.mem_nhds mem0)
  have kernel_iff (t : ℝ) (Q : Y₀) :
      Q ∈ (H (path t)).toLinearMap.ker ↔ e Q ∈ K (AngleLift (p t)) := by
    have entry (j : Fin (D.beforePulse+1)) :
        H (path t) Q j = Hold (x,AngleLift (p t),s) (e Q) j :=
      nativeIntegerHeldChart_original (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) b x D raw z m ρ θ d ds δ C ε hf hsol x
        (mem_extChartAt_source (I := I₀) x) (p t) s Q j
    constructor
    · intro h
      change H (path t) Q = 0 at h
      change Hold (x,AngleLift (p t),s) (e Q) = 0
      funext j
      simpa only [h, PiLp.zero_apply, Pi.zero_apply] using (entry j).symm
    · intro h
      change Hold (x,AngleLift (p t),s) (e Q) = 0 at h
      change H (path t) Q = 0
      apply PiLp.ext
      intro j
      simpa only [h, Pi.zero_apply, PiLp.zero_apply] using entry j
  let B i := (energyColumnEquiv (V := Nrm x)).symm (a i)
  have hB : (fun i => fourEnergyColumns (B i))=a := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply (a i)
  let Φ (t : ℝ) : Old x →ₗ[ℝ] ℝ := ((innerSL ℝ (l' t)).toLinearMap.comp
    (originalFourierResidual (I := I₀) (n := n) (M := M) D raw z sf ds x B (AngleLift (p t))+(angularPolynomialValue c u (AngleLift (p t))).toLinearMap))
  let S (t : ℝ) : FC := Read fr (p t) (l' t) a+Offset fr (p t) (l' t) u
  have heq t k : S t k=Φ t (e (fr k (path t))) := by
    have h := originalNominated_entry D raw z sf ds x s c b hf fr (p t) (l' t) B u k
    rw [hB] at h
    exact h
  have ray := original_frame_mixed_ray D raw z sf ds x s c b fr U hU sm sr v «ω» l dl mem a u
  constructor
  · intro dir
    funext k
    let Q (t : ℝ) : Old x := e (fr k (path t))
    have dQ : DifferentiableAt ℝ Q 0 := by
      have sm' : DifferentiableAt ℝ (fr k) (path 0) := ((sm k).contDiffAt (hU.mem_nhds mem0)).differentiableAt (by simp)
      exact e.differentiableAt.comp 0 (sm'.comp 0 dp)
    have live : ∀ᶠ t in 𝓝 (0:ℝ),Q t∈K (AngleLift (p t)) := by
      filter_upwards [nh] with t ht
      apply (kernel_iff t (fr k (path t))).mp
      rw [← (ker (path t) ht).2]
      exact Submodule.subset_span (mem_range_self k)
    have zero := dir Q dQ live
    exact (hasDerivAt_pi.mp ray k).unique (zero.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => heq t k))
  · intro zero Q dQ live
    have van : S 0=0 := by
      have firstEq := root_frame_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr v l u a (ker _ mem).2
      simpa only [S,p,l',zero_smul,add_zero] using firstEq.mpr root
    have hcol : HasDerivAt S 0 0 := zero ▸ ray
    let q (t : ℝ) : Y₀ := e.symm (Q t)
    have dq : DifferentiableAt ℝ q 0 := e.symm.differentiableAt.comp 0 dQ
    have member : ∀ᶠ t in 𝓝 (0:ℝ),q t∈Submodule.span ℝ (range fun k => fr k (path t)) := by
      filter_upwards [nh,live] with t ht hq
      rw [(ker _ ht).2]
      apply (kernel_iff t (e.symm (Q t))).mpr
      simpa only [e.apply_symm_apply] using hq
    obtain ⟨m,dm,synth⟩ := differentiable_frame_curve_coordinates fr hU sm (fun y hy => (ker y hy).1)
      path dp mem0 q dq member
    have hterm (k : Fin (2*n-1)) := (hasDerivAt_pi.mp dm.hasDerivAt k).mul (hasDerivAt_pi.mp hcol k)
    have sum : HasDerivAt (fun t => ∑ k,m t k*S t k) 0 0 := by
      simpa only [Pi.mul_apply,van,Pi.zero_apply,mul_zero,add_zero,Finset.sum_const_zero] using!
        HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    apply sum.congr_of_eventuallyEq
    filter_upwards [synth] with t ht
    change Φ t (Q t)=∑ k,m t k*S t k
    have esum : (∑ k,m t k • e (fr k (path t)))=Q t := by
      simpa only [map_sum,map_smul,q,e.apply_symm_apply] using congrArg e ht
    rw [← esum,map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul,heq t k] <;> rfl

/-- The offset derivative is smooth in the polynomial variable and in the
mark direction. The derivative of the coefficient part uses the original
moving rows at that mark. -/
theorem originalMixed_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (fr : Fr) (U : Set Host) (hU : IsOpen U) (sm : ∀ k,ContDiffOn ℝ ∞ (fr k) U) (sr : ∀ i,ContDiffOn ℝ ∞ (Row fr i) U)
    (D₀ : Set Z) (v «ω» : Z → Ang) (l dl : Z → Nrm x) (u : Z → Pol) (a : Z → HostCoeffs)
    (hv : ContDiffOn ℝ ∞ v D₀) (hω : ContDiffOn ℝ ∞ «ω» D₀) (hl : ContDiffOn ℝ ∞ l D₀) (hd : ContDiffOn ℝ ∞ dl D₀)
    (hu : ContDiffOn ℝ ∞ u D₀) (ha : ContDiffOn ℝ ∞ a D₀) (hm : ∀ t∈D₀,yAt (v t)∈U) :
    ContDiffOn ℝ ∞ (fun t => originalMixedRead D raw z sf ds x s b fr (v t) («ω» t) (l t) (dl t) (a t)+
      originalMixedOffset x s c b fr (v t) («ω» t) (l t) (dl t) (u t)) D₀ := by
  let y t := yAt (v t)
  let V t : Host := (0,«ω» t,0)
  have smoothY : ContDiffOn ℝ ∞ y D₀ := contDiffOn_const.prodMk (hv.prodMk contDiffOn_const)
  have smoothV : ContDiffOn ℝ ∞ V D₀ := contDiffOn_const.prodMk (hω.prodMk contDiffOn_const)
  have hrow i := (sr i).comp smoothY hm
  have hdr i := (((sr i).fderiv_of_isOpen (m := ∞) hU (by simp)).comp smoothY hm).clm_apply smoothV
  have hval i := (integerEnergyValue_lift_smooth z.oldRows i).comp_contDiffOn hv
  have hvel i := (integerEnergyVelocity_lift_smooth z.oldRows i).comp_contDiffOn (hv.prodMk hω)
  have hr₀ := smooth_columnFirstRead a _ l _ ha hdr hl hval
  have hr₁ := smooth_columnFirstRead a _ dl _ ha hrow hd hval
  have hr₂ := smooth_columnFirstRead a _ l _ ha hrow hl hvel
  let mk (t : FullMark) := yAt t.1.1
  have hmk : ContDiff ℝ ∞ mk := contDiff_const.prodMk ((contDiff_fst.comp contDiff_fst).prodMk contDiff_const)
  have hOff := originalOffset_mark_smooth (f := f) x s c b fr U sm
  have dOff := hOff.fderiv_of_isOpen (m := ∞) (hU.preimage hmk.continuous) (by simp)
  exact ((hr₀.add hr₁).add hr₂).add ((dOff.comp ((hv.prodMk hl).prodMk hu) hm).clm_apply ((hω.prodMk hd).prodMk contDiffOn_const))

section OriginalCover

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

set_option maxHeartbeats 2000000 in
include metric in
/-- A nonzero angular tangent costs a full second system while the first
root stays fixed. The countable image cover lies in the original first
incidence even where the discarded mark-direction components change. -/
theorem original_mixed_root_charts (hn : 100≤n) (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i)) (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (v «ω» : X → Ang) (l dl : X → Nrm x) (u : X → Pol) (hv : ContDiff ℝ ∞ v) (hω : ContDiff ℝ ∞ «ω»)
    (hl : ContDiff ℝ ∞ l) (hdl : ContDiff ℝ ∞ dl) (hu : ContDiff ℝ ∞ u) :
    let root := originalNominatedRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
    let direction := originalNominatedDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c
    let P : Set (HostCoeffs × X) := {a | (∀ i,‖a.1 i‖^2=(R i)^2) ∧
      (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.1 i)).range) ∧ l a.2≠0 ∧ «ω» a.2≠0 ∧
      root (v a.2) (l a.2) (u a.2) a.1 ∧ direction (v a.2) («ω» a.2) (l a.2) (dl a.2) (u a.2) a.1}
    ∃ (t : Set P),t.Countable ∧ ∃ (dim : t → ℕ) (W : ∀ i,Set (Fin (dim i) → ℝ)) (g : ∀ i,(Fin (dim i) → ℝ) → HostCoeffs × X),
      (∀ i,dim i+Fintype.card (OldLine n)+2*(2*n-1)=Module.finrank ℝ HostCoeffs+Module.finrank ℝ X ∧ IsOpen (W i) ∧
        ContDiffOn ℝ ∞ (g i) (W i) ∧ ∀ t∈g i '' W i,(∀ j,‖t.1 j‖^2=(R j)^2) ∧ root (v t.2) (l t.2) (u t.2) t.1) ∧
      P⊆⋃ i,g i '' W i := by
  intro root direction P
  let mark (a : HostCoeffs × X) := yAt (v a.2)
  have mSm : ContDiff ℝ ∞ mark := contDiff_const.prodMk ((hv.comp contDiff_snd).prodMk contDiff_const)
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,Fintype.card_sum,Fintype.card_fin]
    omega
  have chart (a : P) : ∃ U : Set (HostCoeffs × X),IsOpen U ∧ a.val∈U ∧ ∃ (dim : ℕ) (W : Set (Fin dim → ℝ))
      (g : (Fin dim → ℝ) → HostCoeffs × X),
      dim+Fintype.card (OldLine n)+2*(2*n-1)=Module.finrank ℝ HostCoeffs+Module.finrank ℝ X ∧ IsOpen W ∧ ContDiffOn ℝ ∞ g W ∧
      (∀ t∈g '' W,(∀ j,‖t.1 j‖^2=(R j)^2) ∧ root (v t.2) (l t.2) (u t.2) t.1) ∧ P∩U⊆g '' W := by
    let a₀ := a.val
    obtain ⟨en,rank,hlive,moving,first,dir₀⟩ := a.property
    let B i := (energyColumnEquiv (V := Nrm x)).symm (a₀.1 i)
    have coeff : (fun i => fourEnergyColumns (B i))=a₀.1 := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply (a₀.1 i)
    obtain ⟨U,o,inU,_,fr,sm,ker,rd,_,sp,var,_,small⟩ := frames x x (mem_extChartAt_source (I := I₀) x) (v a₀.2) s
    let O := mark ⁻¹' U
    have op : IsOpen O := o.preimage mSm.continuous
    let F (t : X) : HostCoeffs →L[ℝ] FC := Read fr (v t) (l t)
    let G (t : X) : HostCoeffs →L[ℝ] FC := originalMixedRead D raw z sf ds x s b fr (v t) («ω» t) (l t) (dl t)
    let off (t : X) : FC := Offset fr (v t) (l t) (u t)
    let add (t : X) : FC := originalMixedOffset x s c b fr (v t) («ω» t) (l t) (dl t) (u t)
    have hF : ContDiffOn ℝ ∞ (fun t : HostCoeffs × X => F t.2 t.1+off t.2) O :=
      (originalNominatedRead_smooth D raw z sf ds x s b O _ _ fr _ (hv.comp contDiff_snd).contDiffOn
        (hl.comp contDiff_snd).contDiffOn contDiff_fst.contDiffOn (fun i => (rd i).comp mSm.contDiffOn (mapsTo_preimage _ _))).add
      (originalNominatedOffset_smooth x s c b O _ _ _ fr (hv.comp contDiff_snd).contDiffOn
        (hl.comp contDiff_snd).contDiffOn (hu.comp contDiff_snd).contDiffOn (fun i => (sm i).comp mSm.contDiffOn (mapsTo_preimage _ _)))
    have hG : ContDiffOn ℝ ∞ (fun t : HostCoeffs × X => G t.2 t.1+add t.2) O :=
      originalMixed_smooth D raw z sf ds x s c b fr U o sm rd O _ _ _ _ _ _ (hv.comp contDiff_snd).contDiffOn
        (hω.comp contDiff_snd).contDiffOn (hl.comp contDiff_snd).contDiffOn (hdl.comp contDiff_snd).contDiffOn
        (hu.comp contDiff_snd).contDiffOn contDiff_fst.contDiffOn (fun _ h => h)
    have frameEq (t : HostCoeffs × X) (ht : t∈O) : F t.2 t.1+off t.2=0 ↔ root (v t.2) (l t.2) (u t.2) t.1 :=
      root_frame_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr
        (v t.2) (l t.2) (u t.2) t.1 (ker _ ht).2
    have mixedEq (t : HostCoeffs × X) (ht : t∈O) (hr : root (v t.2) (l t.2) (u t.2) t.1) :=
      originalNominatedDirection_iff (n := n) (M := M) (pos := pos) (Nmin := Nmin)
        (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c b hf hsol fr U o sm ker rd
        (v t.2) («ω» t.2) (l t.2) (dl t.2) ht t.1 (u t.2) hr
    have inO : a₀∈O := inU
    let row (i : OldLine n) : Module.Dual ℝ FC := (Row fr i (mark a₀)).toLinearMap
    let dr (i : OldLine n) : Module.Dual ℝ FC := (fderiv ℝ (Row fr i) (mark a₀) (0,«ω» a₀.2,0)).toLinearMap
    have det (w : FC) (hw : ∀ i,row i w=0) : w=0 :=
      detect_of_span row Finset.univ (sp Finset.univ count) w (fun i => hw i.val)
    have facts := nominated_physical_chart_ranks (n := n) (V := Nrm x) (w := 2*n-1)
      z.oldRows z.primeTests B rank row row det det
      (2*(n/20)+9) (fun t ht => small t ht) (AngleLift (v a₀.2)) (AngleLift (v a₀.2)) (l a₀.2) hlive
    have full := facts.2.2.2 («ω» a₀.2) (var («ω» a₀.2) moving) dr (dl a₀.2)
    obtain ⟨dim,U',W,g,fee,op',inside,subset,hW,hg,contains,image⟩ := nominated_second_local_chart R hR F G off add O op hF hG
      B a₀.2 (by rw [coeff]; exact inO) (fun i => by simpa only [congrFun coeff i] using en i)
      (by rw [coeff]; exact (frameEq a₀ inO).mpr first)
      (by rw [coeff]; exact (mixedEq a₀ inO first).mp dir₀) facts.1
    let A := sphereSectionDerivative B (F a₀.2)
    let S := (sphereSectionDerivative B (G a₀.2)).domRestrict A.ker
    change Module.finrank ℝ S.range=2*n-1 at full
    change dim+Fintype.card (OldLine n)+(2*n-1)+Module.finrank ℝ S.range=_ at fee
    refine ⟨U',op',by rw [coeff] at inside; exact inside,dim,W,g,
      by simpa only [full,two_mul,Nat.add_assoc] using fee,hW,hg,?_,?_⟩
    · intro t ht
      obtain ⟨inD,energy,zero⟩ := image t ht
      exact ⟨energy,(frameEq t inD).mp zero⟩
    · rintro t ⟨good,ht⟩
      obtain ⟨energy,_,_,_,zero,dir⟩ := good
      have mem := subset ht
      apply contains
      refine ⟨ht,Prod.ext ?_ (Prod.ext ((frameEq t mem).mpr zero) ((mixedEq t mem zero).mp dir))⟩
      ext i
      change inner ℝ (t.1 i) (t.1 i)-(R i)^2=0
      rw [real_inner_self_eq_norm_sq,energy i,sub_self]
  choose U hU ha dim W g paid hW hg hroot inside using chart
  have covers : P⊆⋃ i : P,U i := fun _ h => mem_iUnion.mpr ⟨⟨_,h⟩,ha ⟨_,h⟩⟩
  let euclid : (HostCoeffs × X) ≃L[ℝ] (Fin (Module.finrank ℝ (HostCoeffs × X)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  letI : SecondCountableTopology (HostCoeffs × X) := euclid.toHomeomorph.secondCountableTopology
  obtain ⟨t,ht,cover⟩ := (HereditarilyLindelofSpace.isLindelof P).elim_countable_subcover U hU covers
  refine ⟨t,ht,fun i => dim i.val,fun i => W i.val,fun i => g i.val,fun i => ⟨paid _,hW _,hg _,hroot _⟩,?_⟩
  intro y hy
  obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp (cover hy)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,inside i ⟨hy,mem⟩⟩

end OriginalCover

#print axioms original_mixed_root_charts
#print axioms originalNominatedDirection_iff
#print axioms original_frame_mixed_ray
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

