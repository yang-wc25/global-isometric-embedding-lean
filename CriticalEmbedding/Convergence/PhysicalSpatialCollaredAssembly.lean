import CriticalEmbedding.Convergence.PhysicalSpatialLetterGeometry
import CriticalEmbedding.Convergence.PhysicalSpatialPrimaryBudgets
import CriticalEmbedding.Convergence.PhysicalSpatialParameterElection
import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge
import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices
import CriticalEmbedding.Endpoint.CubicPrimaryMean
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Endpoint.NativeMeanColumnMaterial

/-! Reconstruction and the three mixed stages use one spatial law, one
list of angular marks, and one collared scalar register. Local phase
agreement on the physical Gaussian supports supplies the primary
velocity. The same register is differentiated at receiver centers for
the selected mixed words. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Key" => (ℕ ⊕ ℕ)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- An already paid finite jet on the observations extends to a genuine open
neighborhood after any positive increase in its price. The function and scale
are unchanged, and the new price holds at every point of that neighborhood. -/
theorem ForcingJet.exists_open_neighborhood {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {ell : {t : ℝ // 0 < t}} {U Z : Set (E n)}
    {f : E n → V} {C ε : ℝ} (openU : IsOpen U) (inside : Z ⊆ U)
    (paid : ForcingJet N ell U Z f C) (slack : 0 < ε) :
    ∃ O : Set (E n), IsOpen O ∧ Z ⊆ O ∧ O ⊆ U ∧
      ForcingJet N ell O O f (C+ε) := by
  let «D» : Set (E n) := {x | x ∈ U ∧ ∀ k : Fin (N+1),
    (ell : ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f x‖ < C+ε}
  have seen : Z ⊆ interior «D» := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have all : ∀ᶠ y in 𝓝 x, ∀ k : Fin (N+1),
        (ell : ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f y‖ < C+ε := by
      apply Filter.eventually_all.mpr
      intro k
      have reg : ContDiffAt ℝ ∞ f x :=
        paid.smooth.contDiffAt (openU.mem_nhds (inside hx))
      have cont : ContinuousAt
          (fun y ↦ (ell : ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f y‖) x :=
        continuousAt_const.mul (reg.continuousAt_iteratedFDeriv (by simp)).norm
      have bound : (ell : ℝ)^k.val * ‖iteratedFDeriv ℝ k.val f x‖ < C+ε :=
        (paid.budget.2.2 k.val (Nat.le_of_lt_succ k.isLt) x hx).trans_lt
          (lt_add_of_pos_right C slack)
      exact cont.eventually (Iio_mem_nhds bound)
    filter_upwards [openU.mem_nhds (inside hx),all] with y hy price
    exact ⟨hy,price⟩
  have within : interior «D» ⊆ U := fun x hx ↦ (interior_subset hx).1
  refine ⟨interior «D»,isOpen_interior,seen,within,
    paid.smooth.mono within,paid.budget.1.mono within,
    add_nonneg paid.budget.2.1 slack.le,?_⟩
  intro k hk x hx
  exact ((interior_subset hx).2 (⟨k,Nat.lt_succ_of_le hk⟩ : Fin (N+1))).le

/-- Extra Taylor powers bought before choosing an amplitude or a reached
buffer. The finer of the two physical bands fixes the reserve. -/
def spatialTaylorSquareReserve {n r : ℕ} (sampling : PhysicalFeedbackParameters n r) : ℕ :=
  ⌈(blockExponent r + 2*sampling.β) / physicalFeedbackMargin r⌉₊

theorem spatialTaylorSquareReserve_spec {n r : ℕ} (sampling : PhysicalFeedbackParameters n r) :
    blockExponent r + 2*sampling.β ≤ physicalFeedbackMargin r * (spatialTaylorSquareReserve sampling : ℝ) := by
  rw [mul_comm (physicalFeedbackMargin r) (spatialTaylorSquareReserve sampling : ℝ)]
  exact (div_le_iff₀ (physicalFeedbackMargin_pos r)).mp (Nat.le_ceil _)

/-- Increase the Taylor degree in the existing four-order purchase. The
original old and fine estimates and all three other orders are retained. -/
theorem exists_spatialCollared_taylor_orders {n r : ℕ} (sampling : PhysicalFeedbackParameters n r)
    (steps minimum : ℕ) (g₀ : ℝ) (hg₀ : 0 < g₀) (oldGoal fineGoal tailGoal : ℝ) :
    ∃ Q angle space tail : ℕ, minimum ≤ Q ∧ steps + spatialTaylorSquareReserve sampling ≤ Q+1 ∧
      oldGoal < ((Q+1 : ℕ) : ℝ)*g₀ ∧ fineGoal < ((Q+1 : ℕ) : ℝ)*sampling.β ∧
      max oldGoal fineGoal < ((angle+1 : ℕ) : ℝ)*sampling.β ∧
      max oldGoal fineGoal < (space : ℝ)*sampling.β ∧ tailGoal < (tail : ℝ)*sampling.β := by
  obtain ⟨q,angle,space,tail,old,fine,angular,spatial,decay⟩ :=
    exists_late_sampling_orders sampling g₀ hg₀ oldGoal fineGoal tailGoal
  let Q := max q (max minimum (steps + spatialTaylorSquareReserve sampling))
  have oldDegree : q ≤ Q := le_max_left _ _
  have requested : minimum ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have extra : steps + spatialTaylorSquareReserve sampling ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  have raised : ((q+1 : ℕ) : ℝ) ≤ ((Q+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ oldDegree
  exact ⟨Q,angle,space,tail,requested,by omega,
    old.trans_le (mul_le_mul_of_nonneg_right raised hg₀.le),
    fine.trans_le (mul_le_mul_of_nonneg_right raised sampling.beta_pos.le),angular,spatial,decay⟩

/-- On either actual band the standard state's radius-to-buffer ratio
provides the missing square of the spatial radius in the Taylor remainder. -/
theorem PhysicalIterationStandard.spatialCollared_taylor_square {M «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace X M] [IsManifold IM ∞ M] [Fintype «ι»]
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : Pos} {hs : (s : ℝ) ≤ 1} {B : ℕ → TransferBlock}
    {g : ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)}
    {F : M → Y} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard A c s hs B g F σ r p) (exp : (B r).ε = blockExponent r/2048)
    (sampling : PhysicalFeedbackParameters n r) (steps Q : ℕ)
    (order : steps + spatialTaylorSquareReserve sampling ≤ Q+1)
    {x : ℝ} (band : x = blockExponent r ∨ x = blockExponent r + 2*sampling.β) :
    let h := p.amplitude
    let d := Real.sqrt (h^x)
    let b := p.width*h^(B r).ε
    let θ := d/b
    θ^(Q+1) ≤ θ^steps*d^2 ∧ d^2*θ^(Q+1) ≤ d^4*θ^steps := by
  intro h d b θ
  have lower : blockExponent r ≤ x := by
    rcases band with e | e <;> rw [e] <;> linarith only [sampling.beta_pos]
  have upper : x ≤ blockExponent r + 2*sampling.β := by
    rcases band with e | e <;> rw [e] <;> linarith only [sampling.beta_pos]
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have nonnegative : 0 ≤ θ := div_nonneg (Real.sqrt_nonneg _) hb.le
  have ratio : θ ≤ h^(physicalFeedbackMargin r) := (std.spatialPrimary_ratio exp lower).1
  have small : θ ≤ 1 := ratio.trans (Real.rpow_le_one p.positive.le p.small.le (physicalFeedbackMargin_pos r).le)
  let N := spatialTaylorSquareReserve sampling
  have wave : d^2 = h^x := Real.sq_sqrt (Real.rpow_nonneg p.positive.le _)
  have paid : θ^N ≤ d^2 := calc
    _ ≤ (h^(physicalFeedbackMargin r))^N := pow_le_pow_left₀ nonnegative ratio N
    _ = h^(physicalFeedbackMargin r*(N:ℝ)) := (Real.rpow_mul_natCast p.positive.le _ _).symm
    _ ≤ h^x := Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (upper.trans (spatialTaylorSquareReserve_spec sampling))
    _ = d^2 := wave.symm
  have gain : θ^(Q+1) ≤ θ^steps*d^2 := calc
    _ ≤ θ^(steps+N) := pow_le_pow_of_le_one nonnegative small order
    _ = θ^steps*θ^N := pow_add θ steps N
    _ ≤ θ^steps*d^2 := mul_le_mul_of_nonneg_left paid (pow_nonneg nonnegative _)
  refine ⟨gain,?_⟩
  calc
    _ ≤ d^2*(θ^steps*d^2) := mul_le_mul_of_nonneg_left gain (sq_nonneg d)
    _ = d^4*θ^steps := by ring

/-- The physical Taylor degree fixed before the mark at stage `r`. -/
def spatialCollaredNativeTaylorOrder (n r m : ℕ) : ℕ :=
  m+2*nativeGridFeedbackDepth n r+2

theorem spatialCollaredNativeTaylorOrder_spec {n r : ℕ}
    (sampling : PhysicalFeedbackParameters n r) (m : ℕ) :
    let d := nativeGridFeedbackDepth n r
    let Q := spatialCollaredNativeTaylorOrder n r m
    m+1 ≤ Q ∧ d+2 ≤ Q ∧ d+1+spatialTaylorSquareReserve sampling ≤ Q+1 ∧
      Q+1 ≤ quarticFeedbackOrder m d := by
  intro d Q
  have fine := sampling.fine_width
  have bounded : blockExponent r+2*sampling.β ≤ 2 := by linarith only [fine,blockExponent_le r]
  have bought : 4 < ((d+1:ℕ):ℝ)*physicalFeedbackMargin r :=
    (nativeGridFeedbackDepth_spec n r).1
  have reserve : spatialTaylorSquareReserve sampling ≤ d+1 := by
    unfold spatialTaylorSquareReserve
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (physicalFeedbackMargin_pos r)).mpr
    linarith only [bounded,bought]
  change m+1 ≤ m+2*d+2 ∧ d+2 ≤ m+2*d+2 ∧ d+1+spatialTaylorSquareReserve sampling ≤ m+2*d+2+1 ∧
    m+2*d+2+1 ≤ m+5+3*d
  omega

#print axioms spatialTaylorSquareReserve_spec
#print axioms spatialCollaredNativeTaylorOrder_spec
#print axioms exists_spatialCollared_taylor_orders
#print axioms PhysicalIterationStandard.spatialCollared_taylor_square

set_option autoImplicit false in
open scoped Matrix ComplexOrder in
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial
  Installation.NativeAccelerationJets in
/-- Buy the carrier for the finite Taylor mark at the stage degree before
choosing its center, slope or either physical width. Both readouts of the
actual material use the same mark and the original stage row geometry. -/
theorem PhysicalIterationStandard.spatialCollared_nativeTaylor_material_jets
    {n : ℕ} {M Z S τ «ι» : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [Fintype «ι»] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype τ] {r m k : ℕ} (sampling : PhysicalFeedbackParameters n r)
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (K Ω : Set Z) (ck : IsCompact K) (ko : K ⊆ Ω) (opΩ : IsOpen Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (CriticalEmbedding.E n))
    (sH : ∀ i l, ContDiffOn ℝ ∞ (fun p ↦ H p i l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p ∈ K, (H p).transpose = H p) (pd : ∀ p ∈ K, (phaseImaginaryWeight (H p)).PosDef)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» : ℕ)
    (χ : (CriticalEmbedding.E n) → ℝ) (compact : HasCompactSupport χ) (smooth : ContDiff ℝ ∞ χ)
    (z : Z → (CriticalEmbedding.E n)) (buf weight : Z → ℝ) (sz : ContDiffOn ℝ ∞ z Ω)
    (sb : ContDiffOn ℝ ∞ buf Ω) (sw : ContDiffOn ℝ ∞ weight Ω) :
    ∃ A₀ : (Fin n → Fin (n*(«D»+1)+1)) → ℝ, (∀ t, 0 ≤ A₀ t) ∧
    ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι»),
    let μ := site.slope
    let materialMap := site.«G» ∘ ((site.chart i).symm : (CriticalEmbedding.E n) → M)
    0 < μ → ∀ (frame : (CriticalEmbedding.E n) → CriticalEmbedding.E k →L[ℝ] (CriticalEmbedding.E (criticalDim n))) (strength : (CriticalEmbedding.E n) → CriticalEmbedding.E k →L[ℝ] CriticalEmbedding.E k) (O : Set (CriticalEmbedding.E n)),
    IsOpen O → MapsTo z Ω O →
    let rows := fun (u : Fin fs.length × Fin 3) (a : Fin (criticalDim n)) ↦ markedReceiverRow basis j μ materialMap frame strength H ξ (fs.get u.1) «D» a u.2
    let grade := fun u : Fin fs.length × Fin 3 ↦ positiveGrade fs u.1
    let shift := fun u : Fin fs.length × Fin 3 ↦ u.2.val
    (∀ u a, SmoothCoefficientsOn (Ω ×ˢ O) (rows u a)) →
    ∃ (T : NativeMaterialBuffer K Ω)
      (A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot (Fin fs.length × Fin 3) n (n*(«D»+1)) (spatialCollaredNativeTaylorOrder n r m)))) (ℝ × Z) n),
      A.mark=globalNativeTaylorMark (spatialCollaredNativeTaylorOrder n r m) (n*(«D»+1)) T rows z grade buf weight ξ H ∧ A.parameters=Icc (0:ℝ) 1 ×ˢ K ∧
      A.cutoff=χ ∧ A.coordinate=frozenCoordinate ∧ A.grade=nativeSlotGrade (n:=n) (n*(«D»+1)) (spatialCollaredNativeTaylorOrder n r m) shift ∧
      A.powers=nativeSlotPowers (J:=(Fin fs.length × Fin 3)) (n*(«D»+1)) (spatialCollaredNativeTaylorOrder n r m) ∧
    ∀ (blocks : ℕ → TransferBlock)
      (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
      (Fstar : M → (CriticalEmbedding.E (criticalDim n))) (σ : ℝ) (state : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks g Fstar σ r state →
      (blocks r).ε = blockExponent r/2048 → ∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*sampling.β →
      let b : {s : ℝ // 0 < s} := ⟨state.width*state.amplitude^(blocks r).ε,mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive (blocks r).ε)⟩
      let d : {s : ℝ // 0 < s} := ⟨Real.sqrt (state.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive x)⟩
      ∀ (p : Z) (hp : p ∈ K), buf p = (b:ℝ) → ∀ (ρ v : {s : ℝ // 0 < s}),
      (ρ:ℝ) ≤ 1 → (v:ℝ) ≤ (d:ℝ)^2 →
      ∀ (Z₀ Zg : Set (CriticalEmbedding.E n)) (cG G₀ R₀ R_B F₀ E₀ : ℝ), Z₀ ⊆ O → Zg ⊆ O →
      PhysicalSourceRowGeometry j μ materialMap frame strength O Zg b b (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)) cG G₀ R₀ R_B F₀ E₀ →
      ∀ (vs : List (Fin n → MvPolynomial (Fin n) ℂ)), fs.map (fun f ↦ f p) = normalizeHistory (buf p:ℂ) vs →
      (∀ u : Fin vs.length, ∀ a, (vs.get u a).totalDegree ≤ «D») →
      let h := (d:ℝ)/buf p
      let coefficient := fun (u : (Fin fs.length × Fin 3)) (t : (Fin n → Fin (n*(«D»+1)+1))) (a : Fin (criticalDim n)) (y : (CriticalEmbedding.E n)) ↦ (rows u a (p,y)).coeff (boundedMomentExponent (n*(«D»+1)) t)
      let row := fun (u : (Fin fs.length × Fin 3)) (t : (Fin n → Fin (n*(«D»+1)+1))) (ri : Bool) (y : (CriticalEmbedding.E n)) ↦ (WithLp.toLp 2 (fun a ↦ primaryQuadrature ri (coefficient u t a y)) : (CriticalEmbedding.E (criticalDim n)))
      ∀ target : primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y ↦ A.cutoff ((ρ:ℝ) • y)) (z p) d ⊆ site.window i,
      let B := (A.material site i (h,p) (z p) d ρ target window).spatialSite
      let off := primaryOffset (z p) d
      let V := fun (im : Bool) ↦ reconstructedPosition j μ materialMap (covectorChannel im
        (pulledPrimary (H p) (symm p hp) (pd p hp) (ξ p) (z p) d vs)) frame strength
      let err := fun (im : Bool) ↦ (if im then B.localImag else B.localReal) - (fun y ↦ A.cutoff ((ρ:ℝ) • off y) • V im y)
      ∀ (W : (Fin fs.length × Fin 3) → (Fin n → Fin (n*(«D»+1)+1)) → ℝ) (P : ℝ), (∀ u t, 0 ≤ W u t) → 0 ≤ P →
      (∀ y ∈ Z₀, (ρ:ℝ) • off y ∈ tsupport A.cutoff → segment ℝ (z p) y ⊆ Zg ∧
        (∀ t ∈ segment ℝ (z p) y, ∀ l ≤ (spatialCollaredNativeTaylorOrder n r m), (b:ℝ)^l*‖iteratedFDeriv ℝ l (μ⁻¹ • ShapeResponse.rawHessian materialMap) t‖ ≤ P) ∧
        ∀ u t ri, WeightedJetBound ((spatialCollaredNativeTaylorOrder n r m)+1) b (segment ℝ (z p) y) (row u t ri) (W u t)) →
      let mass := fun u : (Fin fs.length × Fin 3) ↦ (d:ℝ)^2*(h^grade u*(d:ℝ)^shift u)
      let price := (∑ u : (Fin fs.length × Fin 3), ∑ t : (Fin n → Fin (n*(«D»+1)+1)), 2*mass u*((2:ℝ)^(m+1)*A₀ t*W u t))*(h^((nativeGridFeedbackDepth n r)+1)*(d:ℝ)^2)
      ∀ im : Bool, ForcingJet (m+1) v O Z₀ (err im) price ∧
        ForcingJet (m+1) v O Z₀ (primaryLowered materialMap (err im)) (μ*((2^((spatialCollaredNativeTaylorOrder n r m)+1)+2^(spatialCollaredNativeTaylorOrder n r m))*P*price)) := by
  classical
  let depth := nativeGridFeedbackDepth n r
  let Q := spatialCollaredNativeTaylorOrder n r m
  let U := Fin fs.length × Fin 3
  let cap := n*(«D»+1)
  let Bx := Fin n → Fin (cap+1)
  have orders := spatialCollaredNativeTaylorOrder_spec sampling m
  let purchase (t : Bx) := exists_primaryTaylor_cut_carrier_moment K ck H ξ
    (fun i l ↦ (sH i l).continuousOn.mono ko) (sξ.continuousOn.mono ko) symm pd
    χ compact smooth (fun a ↦ (t a).val) (m+1) (Q+2)
  let A₀ : Bx → ℝ := fun t => (purchase t).choose
  have hA (t : Bx) : 0 ≤ A₀ t := (purchase t).choose_spec.1
  have carrierBound (t : Bx) := (purchase t).choose_spec.2
  apply Exists.intro A₀
  apply And.intro hA
  intro site i μ materialMap hm frame strength O op fits rows grade shift joint
  obtain ⟨T,A,mEq,params,cut,coord,gEq,pEq⟩ := exists_globalNativeTaylorMenu
    Q cap K Ω O ck ko opΩ op rows joint z sz fits grade shift buf weight ξ H sb sw sξ sH symm pd χ smooth compact
  apply Exists.intro T
  apply Exists.intro A
  apply And.intro mEq
  apply And.intro params
  apply And.intro cut
  apply And.intro coord
  apply And.intro gEq
  apply And.intro pEq
  intro blocks g Fstar σ state std exp x band b d p hp wb ρ v ρ1 fast Z₀ Zg
    cG G₀ R₀ R_B F₀ E₀ inside within geo vs same degree h coefficient row target window
    B off V err W P hW hP live mass price im
  have regular (u : U) (t : Bx) (a : Fin (criticalDim n)) : ContDiffOn ℝ ∞ (coefficient u t a) O :=
    (joint u a (boundedMomentExponent cap t)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy ↦ ⟨ko hp,hy⟩)
  have two : (0:ℝ) ≤ 2 := by norm_num
  have expo : blockExponent r ≤ x := band.elim (fun hx => hx.ge)
    (fun hx => (le_add_of_nonneg_right (mul_nonneg two sampling.beta_pos.le)).trans_eq hx.symm)
  have db : (d:ℝ) ≤ b := (div_le_one b.property).mp
    ((std.spatialPrimary_ratio exp expo).1.trans
      (Real.rpow_le_one state.positive.le state.small.le (physicalFeedbackMargin_pos r).le))
  have b1 : (b:ℝ) ≤ 1 := (mul_le_of_le_one_left
    (Real.rpow_nonneg state.positive.le _) state.width_le_one).trans
    (Real.rpow_le_one state.positive.le state.small.le (blocks r).ε_pos.le)
  have small := db.trans b1
  have vd : (v:ℝ) ≤ d := fast.trans ((pow_two (d:ℝ)).le.trans
    (mul_le_of_le_one_right d.property.le small))
  have rowGeo := geo.lower orders.2.2.2
  have carrier (t : Bx) (y : (CriticalEmbedding.E n)) (_ : y ∈ Z₀) :
      ForcingJet (m+1) v univ {y}
        (fun x => primaryCarrier (H p) (ξ p) (z p) d x *
          primaryTaylor_cutMonomial A.cutoff (fun a => (t a).val) ((ρ:ℝ),off x))
        (A₀ t/(1+‖off y‖)^(Q+2)) := by
    rw [cut]
    exact carrierBound t p hp (z p) y d v small fast (ρ:ℝ) ⟨ρ.property.le,ρ1⟩
  have paid := nativeTaylor_material_error_jets basis j μ hm materialMap frame strength H ξ fs «D» Q T z buf weight
    p hp (symm p hp) (pd p hp) b d ρ v wb db b1 vd vs same degree site i (m+1) orders.1 O Z₀ op inside
    (fits (ko hp)) rowGeo.smooth rowGeo.immersion rowGeo.normal regular A mEq coord gEq pEq target window
    A₀ W P hA hW hP carrier
    (fun y hy active ↦ ⟨(live y hy active).1.trans within,(live y hy active).2⟩) im
  have ratio : h^(Q+1) ≤ h^(depth+1)*(d:ℝ)^2 := by
    dsimp only [h]; rw [wb]
    exact (std.spatialCollared_taylor_square exp sampling (depth+1) Q orders.2.2.1 band).1
  let sum := ∑ u : U, ∑ t : Bx, 2*mass u*((2:ℝ)^(m+1)*A₀ t*W u t)
  have hsum : 0 ≤ sum := by
    have bp : 0 ≤ buf p := b.property.le.trans_eq wb.symm
    have h0 : 0 ≤ h := div_nonneg d.property.le bp
    have hm₀ (u : U) : 0 ≤ mass u := mul_nonneg (sq_nonneg _)
      (mul_nonneg (pow_nonneg h0 _) (pow_nonneg d.property.le _))
    exact Finset.sum_nonneg (fun u _ ↦ Finset.sum_nonneg (fun t _ ↦
      mul_nonneg (mul_nonneg two (hm₀ u)) (mul_nonneg (mul_nonneg (pow_nonneg two _) (hA t)) (hW u t))))
  have grow : sum*h^(Q+1) ≤ price := mul_le_mul_of_nonneg_left ratio hsum
  exact ⟨paid.1.increase grow,paid.2.increase
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left grow (mul_nonneg (add_nonneg (pow_nonneg two _) (pow_nonneg two _)) hP)) hm.le)⟩

#print axioms PhysicalIterationStandard.spatialCollared_nativeTaylor_material_jets

section InstalledCollaredTaylor

open scoped Matrix ComplexOrder
open CriticalEmbedding.Phase1 PrimaryGaussianTransport SignedPencils.P04 NewBatch06 Matrix MvPolynomial
  Installation.NativeAccelerationJets Installation.FiniteStageMetricBudget Installation.TerminalMetricBudget
  TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget Installation.FirstJetClass
  Installation.PolarGap GlobalEmbedding.NormalPolar

variable {M Z S τ «ι» I Labels Ord Res Ax Mode Site Reg Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [Fintype «ι»] [Fintype I] [Fintype Labels] [Fintype Reg] [Fintype Donor] [Fintype Copy]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]
  {Wf : (CriticalEmbedding.E n) → Type*} [∀ x, NormedAddCommGroup (Wf x)] [∀ x, InnerProductSpace ℝ (Wf x)] [∀ x, CompleteSpace (Wf x)]

/-- The two Taylor projection estimates on the attained state, with the
original material window, transported frame and chart of the selected label. -/
abbrev InstalledCollaredTaylorProjectionRows {q r : ℕ}
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (sampling : PhysicalFeedbackParameters n r) (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K Ω : Set Z) (ko : K ⊆ Ω) (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X)
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) («D» : ℕ)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (pd : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (material : LastWaveMaterialMenu I n (criticalDim n) q)
    (T₁ : Labels → TerminalFourierData Reg Res Mode X Wf) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (mat : ∀ l, FourPartEntryMaterial (W:=Wf) (T₁ l) (base l))
    (history : Labels → HistoryPrices) (sh : Labels → ShapePrices) (bg : Labels → TerminalBackground Ord X)
    (rFinal : ℝ) (l : Labels) (J grade m₀ m : ℕ) (L γ radius added : ℝ)
    (blocks : PhysicalTransferBlocks atlas) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0<ρ) (hi : ∀ k,0 < initial k)
    (ret : ℕ → ℕ) (C a err oldWidth : ℝ) (fee : Labels → ℝ≥0) (c : «ι» → X) (s : Pos) (hs : (s:ℝ)≤1)
    (F : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ)
    (entrance : QuarticSourceEntrance atlas blocks.block initial ρ hρ hi ret g (F (m₀+1)) (a*rFinal) L γ c s hs) : Prop :=
  let depth := nativeGridFeedbackDepth n r
  let Q := spatialCollaredNativeTaylorOrder n r m
  let μ := a*rFinal
  ∃ cap : ℕ → ℝ, cap 0 = physicalInitialAmplitude atlas blocks.block initial ρ hρ ∧ (∀ r,0<cap r) ∧
  ∀ (i : «ι») (y₀ : X) (w : AppliedLastWaveform (W:=Wf) (Donor:=Donor) (Copy:=Copy) (T₁ l)
    ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
    (history l) (sh l) J q m₀ C a (fee l) err oldWidth F debit sl (atlas.chart i) (c i) y₀ s),
  AppliedLastMaterialGerms material w → ∀ τ₀ : ℝ, (s:ℝ)=τ₀*oldWidth →
  ∀ state : PhysicalIterationState (n:=n) (M:=M), (blocks.block r).grade=grade →
  (blocks.block (r+1)).grade=m → ret r=depth → state.amplitude≤cap r →
  ∀ std : PhysicalIterationStandard atlas c s hs blocks.block g (F (m₀+1)) ((s:ℝ)*μ) r state,
  (blocks.block r).ε=blockExponent r/2048 → ‖state.low atlas c s‖≤min ρ radius →
  let b : Pos := ⟨state.width*state.amplitude^(blocks.block r).ε,
    mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)⟩
  2*(b:ℝ)≤atlas.radius → ∀ (windows : FeedbackMaterialWindows atlas Key)
    (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
  let shift := fun x => lastWaveOffset w.window.center (c i) s+x
  MapsTo shift O w.window.observations →
  let hm : 0<μ := lt_of_lt_of_eq w.shape.valid.μ_pos w.geometry.amplitude
  let h1 : μ≤1 := le_trans (le_of_eq w.geometry.amplitude.symm) w.shape.valid.μ_le
  let sf := entrance.reference_regular.2
  let site := reachedMixedPhysicalSite atlas blocks c s hs g (F (m₀+1)) sf μ hm h1 r sampling state windows
  let «G» := site.«G» ∘ ((site.chart i).symm : X → M)
  let frame := carrierTransportedFrame (nativeReferenceMap atlas c s (F (m₀+1)) i) «G»
    (terminalCarrierFrame w.window w.frame ∘ shift)
  let str := terminalHeldStrength w.frame w.window.C ∘ shift
  ∀ (T : NativeMaterialBuffer K Ω) (z : Z → X) (buf weight : Z → ℝ) (p : Z) (hp : p∈K),
  z p∈O → buf p=(b:ℝ) → ∀ exponent : ℝ, exponent=blockExponent r ∨ exponent=blockExponent r+2*sampling.β →
  let d : Pos := ⟨Real.sqrt (state.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
  let h := (d:ℝ)/buf p
  let obs : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let gain := (d:ℝ)^2*h^(depth+1)
  ∀ (cut : Pos), (cut:ℝ)≤1 → ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
  fs.map (fun f => f p)=normalizeHistory (buf p:ℂ) vs → (∀ u : Fin vs.length,∀ a,(vs.get u a).totalDegree≤«D») →
  let U := Fin fs.length × Fin 3
  let capD := n*(«D»+1)
  let rows := fun (u : Fin fs.length × Fin 3) a => markedReceiverRow basis j μ «G» frame str H ξ (fs.get u.1) «D» a u.2
  let grade₁ := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
  let shift₁ := fun u : Fin fs.length × Fin 3 => u.2.val
  ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n capD Q))) (ℝ×Z) n,
  A.mark=globalNativeTaylorMark Q capD T rows z grade₁ buf weight ξ H → A.cutoff=χ → A.coordinate=frozenCoordinate →
  A.grade=nativeSlotGrade (n:=n) capD Q shift₁ → A.powers=nativeSlotPowers (J:=U) capD Q →
  ∀ target : primaryCutoffBody (fun y => A.cutoff ((cut:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
  ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut:ℝ) • y)) (z p) d ⊆ site.window i,
  let B := (A.material site i (h,p) (z p) d cut target window).spatialSite
  let outer := fun x => A.cutoff ((cut:ℝ) • primaryOffset (z p) d x) • reconstructedPosition j μ «G»
    (covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)) frame str x
  ∀ x∈O, ((cut:ℝ) • primaryOffset (z p) d x∈tsupport A.cutoff → segment ℝ (z p) x⊆O) → ∀ u v : X,
  let receipt := fun (node : FixedGaussianSite n M) (cost : ℝ) => ∃ V : Set X, IsOpen V ∧ x∈V ∧
    ForcingJet m obs V {x} (node.sourceProjection site.reference site.σ u v) (gain*(cost*‖u‖*‖v‖))
  let result := fun (cost : ℝ) => ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆B.chart.target ∧
    ForcingJet m obs V {x} (B.sourceProjection site.reference site.σ u v) (gain*(cost*‖u‖*‖v‖))
  (∀ (Tnode : FixedGaussianSite n M), Tnode.chart=B.chart → ∀ ann previous : ℝ,
    ForcingJet m obs O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-Tnode.localReal) y u v)
      (gain*(ann*‖u‖*‖v‖)) → receipt Tnode previous → result (previous+ann+added)) ∧
  ((∀ y : X, ‖y‖<1 → χ y=1) → (cut:ℝ)=state.amplitude^sampling.β → ∀ η : X → ℝ,
    ∀ forward : PositiveForwardMaterial site i j μ «G» frame str (H p) (symm p (ko hp)) (pd p (ko hp))
      (ξ p) vs χ η cut (z p) d,
    (∀ previous : ℝ, receipt forward.placed.spatialSite previous → result (previous+added)) ∧
    (∀ previous : ℝ,
      let cov := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)
      let θ := observationCut χ (z p) d cut
      let V₀ := reconstructedPosition j μ «G» cov frame str
      (∃ U : Set X, IsOpen U ∧ x∈U ∧ ForcingJet m obs U {x}
        (fun y => θ y*(μ⁻¹*incrementsCoordinateMetricVariation «G» V₀ y u v)+
          2*cutoffStress j θ cov y (j.symm (symmetricSquareProduct X u v))) (gain*(previous*‖u‖*‖v‖))) →
      result (previous+added)))

private theorem collared_jet_restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} {b : Pos} {O U Z : Set X} {f : X → V} {C : ℝ} (sub : U ⊆ O)
    (paid : ForcingJet m b O Z f C) : ForcingJet m b U Z f C :=
  ⟨paid.smooth.mono sub,paid.budget.1.mono sub,paid.budget.2⟩

private theorem collared_jet_at_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m Q : ℕ} {b obs : Pos} {O : Set X} {x : X} {f : X → V} {C : ℝ}
    (head : m ≤ Q) (small : (obs:ℝ) ≤ b) (mem : x ∈ O)
    (paid : ForcingJet Q b O O f C) : ForcingJet m obs O {x} f C := by
  simpa only [max_eq_left ((div_le_one b.property).mpr small),one_pow,one_mul] using
    paid.change_width (v:=obs) (U':=O) (Z':={x}) head Subset.rfl (singleton_subset_iff.mpr mem)

/-- A fixed source chart suffices for both projections. The second alternative
uses the joint strain identity before restricting to the common open set. -/
private theorem collared_fixed_node_projections {q m Q steps : ℕ}
    (B : FixedGaussianSite n M) (F : M → Y) (sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (s : Pos) (μ : ℝ) (hm : 0 < μ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (frame : X → E q →L[ℝ] Y) (str : X → E q →L[ℝ] E q)
    (outer : X → Y) (O : Set X) (op : IsOpen O) (fit : O ⊆ B.chart.target)
    (x u v : X) (hx : x ∈ O) (b obs : Pos) (db : (B.width:ℝ) ≤ b)
    (b1 : (b:ℝ) ≤ 1) (fast : (obs:ℝ) ≤ (B.width:ℝ)^2) (head : m ≤ Q+1)
    (h : ℝ) (heq : h = (B.width:ℝ)/b) (reserve : h^(Q+1) ≤ h^steps*(B.width:ℝ)^2)
    (F₁ H₀ S₀ cutCost : ℝ) (h₁ : 0 ≤ F₁) (hH : 0 ≤ H₀) (hS : 0 ≤ S₀) (cutNN : 0 ≤ cutCost)
    {α cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let «G» := (s:ℝ)⁻¹ • (F ∘ (B.chart.symm : X → M))
    let ell : Pos := ⟨(B.width:ℝ)^2,pow_pos B.width.property _⟩
    let gain := (B.width:ℝ)^2*h^steps
    let price := F₁*((B.width:ℝ)^2*h^(Q+1))
    let frozenCost := (2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H₀*F₁
    let annularCost := (2:ℝ)^(2*m+1)*H₀*S₀*cutCost
    let added := frozenCost+annularCost
    PhysicalShapeRowSource μ α «G» frame str O →
    PhysicalSourceRowGeometry j μ «G» frame str O O b b (Q+1) cG G₀ R₀ R_B F₀ E₀ →
    ForcingJet (Q+1) b O O (μ⁻¹ • ShapeResponse.rawHessian «G») H₀ →
    ForcingJet (Q+1) b O O (normalSynthesisMap j μ «G» frame str) S₀ →
    ForcingJet (m+1) ell O {x} (B.localReal-outer) price →
    ForcingJet (m+1) ell O {x} (primaryLowered «G» (B.localReal-outer))
      (μ*((2^(Q+1)+2^Q)*H₀*price)) →
    let receipt := fun (node : FixedGaussianSite n M) (cost : ℝ) => ∃ V : Set X, IsOpen V ∧ x∈V ∧
      ForcingJet m obs V {x} (node.sourceProjection F ((s:ℝ)*μ) u v) (gain*(cost*‖u‖*‖v‖))
    let result := fun (cost : ℝ) => ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆B.chart.target ∧
      ForcingJet m obs V {x} (B.sourceProjection F ((s:ℝ)*μ) u v) (gain*(cost*‖u‖*‖v‖))
    (∀ node : FixedGaussianSite n M, node.chart=B.chart → ∀ ann previous : ℝ,
      ForcingJet m obs O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-node.localReal) y u v)
        (gain*(ann*‖u‖*‖v‖)) → receipt node previous → result (previous+ann+added)) ∧
    (∀ (node : FixedGaussianSite n M), node.chart=B.chart → ∀ (θ : X → ℝ) (cov : X → X),
      ContDiffOn ℝ ∞ θ O → ContDiffOn ℝ ∞ cov O →
      outer = (fun y => θ y • reconstructedPosition j μ «G» cov frame str y) →
      node.localReal = reconstructedPosition j μ «G» (fun y => θ y • cov y) frame str →
      ForcingJet m obs O {x} (cutoffStress j θ cov) (cutCost*gain) →
      (∀ previous : ℝ, receipt node previous → result (previous+added)) ∧
      (∀ previous : ℝ,
        let V₀ := reconstructedPosition j μ «G» cov frame str
        (∃ U : Set X, IsOpen U ∧ x∈U ∧ ForcingJet m obs U {x}
          (fun y => θ y*(μ⁻¹*incrementsCoordinateMetricVariation «G» V₀ y u v)+
            2*cutoffStress j θ cov y (j.symm (symmetricSquareProduct X u v))) (gain*(previous*‖u‖*‖v‖))) →
        result (previous+added))) := by
  subst h
  intro «G» ell gain price frozenCost annularCost added shape geo hessian synthesis pos lower receipt result
  have small : (obs:ℝ) ≤ b := fast.trans (le_trans (by
    rw [pow_two]
    exact mul_le_of_le_one_right B.width.property.le (db.trans b1)) db)
  have hlocal := collared_jet_at_point head small hx hessian
  have nonneg : 0 ≤ gain := mul_nonneg (sq_nonneg _)
    (pow_nonneg (div_nonneg B.width.property.le b.property.le) _)
  have extra (t : ℝ) : gain*((t+frozenCost)*‖u‖*‖v‖) ≤ gain*((t+added)*‖u‖*‖v‖) := by
    have annNN : 0 ≤ annularCost := by dsimp only [annularCost]; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl t) (le_add_of_nonneg_right annNN)) (norm_nonneg u)) (norm_nonneg v)) nonneg
  have project (node : FixedGaussianSite n M) (chart : node.chart=B.chart) (ann previous : ℝ)
      (paid : ForcingJet m obs O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-node.localReal) y u v)
        (gain*(ann*‖u‖*‖v‖))) (before : receipt node previous) : result (previous+ann+frozenCost) :=
    fixedGaussian_sourceProjection_at_square_reserve B node chart F sf s μ hm outer x u v m Q steps
      b obs db b1 fast O op hx fit F₁ H₀ ann previous h₁ hH reserve pos lower hlocal paid before
  constructor
  · intro node chart ann previous paid before
    obtain ⟨V,opened,mem,sub,jet⟩ := project node chart ann previous paid before
    exact ⟨V,opened,mem,sub,jet.increase (extra _)⟩
  intro node chart θ cov smoothθ smoothCov outerEq placed stress
  have syn := collared_jet_at_point head small hx synthesis
  have ann := fixedGaussian_annular_strain_from_synthesis j μ «G» frame str θ cov node O {x} op
    (singleton_subset_iff.mpr hx) geo.smooth geo.normal smoothθ smoothCov
    (fun y _ => congrFun placed y) m obs H₀ S₀ (cutCost*gain) u v hlocal syn stress
  constructor
  · intro previous before
    have priced : ForcingJet m obs O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-node.localReal) y u v)
        (gain*(annularCost*‖u‖*‖v‖)) := by
      rw [outerEq]
      exact ann.increase (le_of_eq (by dsimp only [annularCost]; ring))
    rw [show previous+added=previous+annularCost+frozenCost by dsimp only [added]; ring]
    exact project node chart annularCost previous priced before
  · intro previous V₀ purchased
    obtain ⟨V,openV,atV,table⟩ := purchased
    have inside : ({x}:Set X) ⊆ O∩V := singleton_subset_iff.mpr ⟨hx,atV⟩
    have fitNode : O ⊆ node.chart.target := by rw [chart]; exact fit
    have eqn := fixedGaussian_joint_cutoff_projection node F sf s μ hm j frame str α O op fitNode θ cov
      smoothθ smoothCov geo.frameSmooth geo.strengthSmooth
    dsimp only at eqn
    have normRef : (s:ℝ)⁻¹ • (F ∘ (node.chart.symm : X → M))=«G» := by rw [chart] <;> rfl
    rw [normRef] at eqn
    have joint : ForcingJet m obs (O∩V) {x} (fun y => node.sourceProjection F ((s:ℝ)*μ) u v y+
        μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-node.localReal) y u v) (gain*(previous*‖u‖*‖v‖)) := by
      apply ForcingJet.congr (op.inter openV) inside (collared_jet_restrict inter_subset_right table)
      intro y hy
      rw [outerEq]
      exact eqn shape geo.immersion geo.normal placed y hy.1 u v
    have finite := fixedGaussian_sourceProjection_at_joint_square_reserve B node chart F sf s μ hm
      outer x u v m Q steps b obs db b1 fast (O∩V) (op.inter openV) ⟨hx,atV⟩ (inter_subset_left.trans fit)
      F₁ H₀ previous h₁ hH reserve (collared_jet_restrict inter_subset_left pos)
      (collared_jet_restrict inter_subset_left lower) (collared_jet_restrict inter_subset_left hlocal) joint
    exact ⟨O∩V,op.inter openV,⟨hx,atV⟩,inter_subset_left.trans fit,finite.increase (extra _)⟩

/-- Purchase the material price for arbitrary fixed charts and rows. The
two scalar inequalities are the only use of the physical width schedule. -/
private theorem collared_chart_taylor_price {q m r : ℕ}
    (sampling : PhysicalFeedbackParameters n r) (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K Ω : Set Z) (ck : IsCompact K) (ko : K⊆Ω) (opΩ : IsOpen Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X) (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ))
    («D» : ℕ) (sH : ∀ i l, ContDiffOn ℝ ∞ (fun p => H p i l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs, SmoothColumnOn Ω f) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) (χ : X → ℝ) (compact : HasCompactSupport χ)
    (smoothχ : ContDiff ℝ ∞ χ) (L γ H₀ R₀ R_B F₀ E₀ : ℝ) (hg : 0 < γ)
    (hH : 0 ≤ H₀) (hR : 0 ≤ R₀) (hB : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
  let depth := nativeGridFeedbackDepth n r
  let Q := spatialCollaredNativeTaylorOrder n r m
  ∃ added : ℝ, 0 ≤ added ∧
  ∀ (site : MixedPhysicalSite Key «ι» n M) (i : «ι»),
  let μ := site.slope
  let «G» := site.«G» ∘ ((site.chart i).symm : X → M)
  0 < μ → site.exponent = blockExponent r+2*sampling.β →
  ∀ (b : Pos) (O : Set X) (frame : X → E q →L[ℝ] Y) (str : X → E q →L[ℝ] E q)
    (α : ℝ), (b:ℝ) ≤ 1 → IsOpen O → O ⊆ (site.chart i).target →
  PhysicalShapeRowSource μ α «G» frame str O →
  PhysicalSourceRowGeometry j μ «G» frame str O O b b (Q+1) (γ^2) (max L 1) R₀ R_B F₀ E₀ →
  ForcingJet (Q+1) b O O (μ⁻¹ • ShapeResponse.rawHessian «G») H₀ →
  (∀ e : ℝ, e=blockExponent r ∨ e=blockExponent r+2*sampling.β →
    let d := Real.sqrt (site.amplitude^e)
    d ≤ b ∧ (d/b)^(Q+1) ≤ (d/b)^(depth+1)*d^2) →
  ∀ (T : NativeMaterialBuffer K Ω) (z : Z → X) (buf weight : Z → ℝ) (p : Z) (hp : p∈K),
  z p∈O → buf p=(b:ℝ) → ∀ exponent : ℝ, exponent=blockExponent r ∨ exponent=blockExponent r+2*sampling.β →
  let d : Pos := ⟨Real.sqrt (site.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let h := (d:ℝ)/buf p
  let obs : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let gain := (d:ℝ)^2*h^(depth+1)
  ∀ (cut : Pos), (cut:ℝ)≤1 → ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
  fs.map (fun f => f p)=normalizeHistory (buf p:ℂ) vs → (∀ u : Fin vs.length,∀ a,(vs.get u a).totalDegree≤«D») →
  let U := Fin fs.length × Fin 3
  let capD := n*(«D»+1)
  let rows := fun (u : Fin fs.length × Fin 3) a => markedReceiverRow basis j μ «G» frame str H ξ (fs.get u.1) «D» a u.2
  let grade₁ := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
  let shift₁ := fun u : Fin fs.length × Fin 3 => u.2.val
  ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n capD Q))) (ℝ×Z) n,
  A.mark=globalNativeTaylorMark Q capD T rows z grade₁ buf weight ξ H → A.cutoff=χ → A.coordinate=frozenCoordinate →
  A.grade=nativeSlotGrade (n:=n) capD Q shift₁ → A.powers=nativeSlotPowers (J:=U) capD Q →
  ∀ target : primaryCutoffBody (fun y => A.cutoff ((cut:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
  ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut:ℝ) • y)) (z p) d ⊆ site.window i,
  let B := (A.material site i (h,p) (z p) d cut target window).spatialSite
  let outer := fun x => A.cutoff ((cut:ℝ) • primaryOffset (z p) d x) • reconstructedPosition j μ «G»
    (covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)) frame str x
  ∀ x∈O, ((cut:ℝ) • primaryOffset (z p) d x∈tsupport A.cutoff → segment ℝ (z p) x⊆O) → ∀ u v : X,
  let receipt := fun (node : FixedGaussianSite n M) (cost : ℝ) => ∃ V : Set X, IsOpen V ∧ x∈V ∧
    ForcingJet m obs V {x} (node.sourceProjection site.reference site.σ u v) (gain*(cost*‖u‖*‖v‖))
  let result := fun (cost : ℝ) => ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆B.chart.target ∧
    ForcingJet m obs V {x} (B.sourceProjection site.reference site.σ u v) (gain*(cost*‖u‖*‖v‖))
  (∀ (Tnode : FixedGaussianSite n M), Tnode.chart=B.chart → ∀ ann previous : ℝ,
    ForcingJet m obs O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-Tnode.localReal) y u v)
      (gain*(ann*‖u‖*‖v‖)) → receipt Tnode previous → result (previous+ann+added)) ∧
  ((∀ y : X, ‖y‖<1 → χ y=1) → (cut:ℝ)=site.amplitude^sampling.β → ∀ η : X → ℝ,
    ∀ forward : PositiveForwardMaterial site i j μ «G» frame str (H p) (symm p (ko hp)) (pd p (ko hp))
      (ξ p) vs χ η cut (z p) d,
    (∀ previous : ℝ, receipt forward.placed.spatialSite previous → result (previous+added)) ∧
    (∀ previous : ℝ,
      let cov := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)
      let θ := observationCut χ (z p) d cut
      let V₀ := reconstructedPosition j μ «G» cov frame str
      (∃ U : Set X, IsOpen U ∧ x∈U ∧ ForcingJet m obs U {x}
        (fun y => θ y*(μ⁻¹*incrementsCoordinateMetricVariation «G» V₀ y u v)+
          2*cutoffStress j θ cov y (j.symm (symmetricSquareProduct X u v))) (gain*(previous*‖u‖*‖v‖))) →
      result (previous+added))) := by
  classical
  intro depth Q
  have orders := spatialCollaredNativeTaylorOrder_spec sampling m
  obtain ⟨S₀,hS,payS⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet_of_divided_hessian
    (k:=q) j (Q+1) H₀ R₀ R_B F₀ E₀ hH hR hB hF hE
  obtain ⟨F₁,h₁,pay⟩ := exists_nativeTaylor_material_lowered_price (k:=q) (M:=M) («ι»:=«ι»)
    basis j «D» Q (m+1) orders.1 K Ω ck opΩ ko H ξ fs sH sξ sc symm pd χ compact smoothχ
    (γ^2) (max L 1) H₀ S₀ (sq_pos_of_pos hg) (zero_le_one.trans (le_max_right _ _)) hH hS
  obtain ⟨Ncut,tailOrder⟩ := exists_fixedGaussian_cutoff_order (blockExponent r) sampling.β sampling.β sampling.beta_pos (depth+1)
  let plateau := ∀ y : X, ‖y‖<1 → χ y=1
  let cutPurchase := exists_compact_native_cut_stress_price j m Ncut «D» K Ω ck ko H ξ fs sH sξ sc symm pd χ compact smoothχ
  let cutCost := if h : plateau then (cutPurchase h).choose else 0
  have cutNN : 0≤cutCost := by
    by_cases h : plateau
    · simpa only [cutCost,dif_pos h] using (cutPurchase h).choose_spec.1
    · simp [cutCost,h]
  let frozenCost := (2*(2^(Q+1)+2^Q)+(2:ℝ)^(m+1))*H₀*F₁
  let annularCost := (2:ℝ)^(2*m+1)*H₀*S₀*cutCost
  let added := frozenCost+annularCost
  refine ⟨added,by dsimp only [added,frozenCost,annularCost]; positivity,?_⟩
  intro site i μ «G» hm expEq b O frame str α b1 op fit shape geo hessian widths
    T z buf weight p hp center wb exponent band d h obs gain cut cut1 vs same degree
    U capD rows grade₁ shift₁ A mark cutEq coord gradeEq powerEq target window B outer x hx travel u v receipt result
  have synthesis := payS b b1 μ (γ^2) (max L 1) «G» frame str O O op Subset.rfl geo (by
    intro y hy
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.smul_apply] using
      hessian.budget.2.2 0 (Nat.zero_le _) y hy)
  have h1 : μ ≤ 1 := (le_abs_self μ).trans site.slope_le
  obtain ⟨dbuf,reserve⟩ := widths exponent band
  have upper : exponent ≤ blockExponent r+2*sampling.β := by
    rcases band with e|e <;> rw [e] <;> linarith only [sampling.beta_pos]
  let ell : Pos := ⟨(d:ℝ)^2,pow_pos d.property _⟩
  have position := pay b μ hm h1 «G» frame str O O op Subset.rfl R₀ R_B F₀ E₀ geo hessian synthesis
    T z buf weight p hp center d cut ell wb dbuf b1 le_rfl cut1 vs same degree site i {x}
    (singleton_subset_iff.mpr hx) A mark cutEq coord gradeEq powerEq target window
    (fun y hy active => by rcases mem_singleton_iff.mp hy with rfl; exact travel active) false
  have fast : (obs:ℝ) ≤ (d:ℝ)^2 := by
    change site.amplitude^site.exponent ≤ (Real.sqrt (site.amplitude^exponent))^2
    rw [expEq,Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small upper
  have head : m ≤ Q+1 := ((Nat.le_succ m).trans orders.1).trans (Nat.le_succ Q)
  have ratio : h = (d:ℝ)/b := by dsimp only [h]; rw [wb]
  have paid := collared_fixed_node_projections (m:=m) (Q:=Q) (steps:=depth+1)
    B site.reference site.smooth site.scale μ hm j frame str outer O op fit x u v hx b obs dbuf b1 fast head
    h ratio (by rw [ratio]; exact reserve) F₁ H₀ S₀ cutCost h₁ hH hS cutNN
    shape geo hessian synthesis position.1 position.2
  refine ⟨paid.1,?_⟩
  intro one radial η forward
  let node := forward.placed.spatialSite
  let cov := covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)
  let θ := observationCut χ (z p) d cut
  have chart : node.chart=B.chart := congrArg site.chart forward.source
  have sameB : fs.map (fun f => f p)=normalizeHistory ((b:ℝ):ℂ) vs := by simpa only [wb] using same
  have cash := (cutPurchase one).choose_spec.2 p hp (z p) x obs d b (dbuf.trans b1) dbuf fast cut
    ⟨cut.property.le,cut1⟩ vs sameB degree
  have tail : (cut:ℝ)^(Ncut+1) ≤ h^(depth+1) := by
    rw [radial,ratio]
    exact tailOrder site.positive site.small upper b.property b1
  have stress : ForcingJet m obs O {x} (cutoffStress j θ cov) (cutCost*gain) := by
    apply (collared_jet_restrict (subset_univ O) cash).increase
    dsimp only [gain,cutCost]
    rw [dif_pos (show plateau from one)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail (sq_nonneg _)) (cutPurchase one).choose_spec.1
  exact paid.2 node chart θ cov (observationCut_smooth χ smoothχ (z p) d cut).contDiffOn
    (covectorChannel_smooth false _ (pulledPrimary_smooth (H p) (symm p (ko hp)) (pd p (ko hp))
      (ξ p) (z p) d vs)).contDiffOn (by dsimp only [outer]; rw [cutEq] <;> rfl) forward.realField stress

private theorem collared_chart_hessian {N : ℕ} {b : Pos} {μ P : ℝ}
    {«G» measured : X → Y} {O U : Set X} (op : IsOpen O) (observed : O ⊆ U)
    (smooth : ContDiffOn ℝ ∞ «G» O) (same : «G» = measured)
    (raw : ∀ y ∈ U, ∀ k ≤ N, (b:ℝ)^k*‖iteratedFDeriv ℝ k (μ⁻¹ • ShapeResponse.rawHessian measured) y‖ ≤ P) :
    ForcingJet N b O O (μ⁻¹ • ShapeResponse.rawHessian «G») (max 0 P) := by
  subst measured
  have dg := smooth.fderiv_of_isOpen op (m:=∞) (by simp)
  have hess : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian «G») O :=
    dg.fderiv_of_isOpen op (m:=∞) (by simp)
  have rr : ContDiffOn ℝ ∞ (μ⁻¹ • ShapeResponse.rawHessian «G») O :=
    hess.const_smul (μ⁻¹)
  refine ⟨rr,rr.of_le (by simp),le_max_left _ _,?_⟩
  exact fun k hk y hy => (raw y (observed hy) k hk).trans (le_max_right _ _)

/-- Project the actual Taylor node of an attained installation. The same last
wave supplies the transported frame, the same installed reference supplies the
slope table, and the native and physical smoothing pairs agree. -/
theorem exists_installed_collared_nativeTaylor_projections {q m r d₀ : ℕ}
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (sampling : PhysicalFeedbackParameters n r) (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K Ω : Set Z) (ck : IsCompact K) (ko : K⊆Ω) (opΩ : IsOpen Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X) (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ))
    («D» : ℕ) (sH : ∀ i l, ContDiffOn ℝ ∞ (fun p => H p i l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs, SmoothColumnOn Ω f) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) (χ : X → ℝ) (compact : HasCompactSupport χ)
    (smoothχ : ContDiff ℝ ∞ χ) (material : LastWaveMaterialMenu I n (criticalDim n) q)
    (T₁ : Labels → TerminalFourierData Reg Res Mode X Wf) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (mat : ∀ l, FourPartEntryMaterial (W:=Wf) (T₁ l) (base l))
    (history : Labels → HistoryPrices) (sh : Labels → ShapePrices) (bg : Labels → TerminalBackground Ord X)
    (rFinal : ℝ) (l : Labels) (J grade m₀ : ℕ) (L γ P : ℝ) (hg : 0<γ)
    (purchased : quarticFeedbackOrder m (nativeGridFeedbackDepth n r) ≤ J) :
    let depth := nativeGridFeedbackDepth n r
    let Q := spatialCollaredNativeTaylorOrder n r m
    ∃ μCap radius added : ℝ, 0<μCap ∧ 0<radius ∧ 0≤added ∧
    ∀ (blocks : PhysicalTransferBlocks atlas) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0<ρ) (hi : ∀ k,0 < initial k)
      (ret : ℕ → ℕ) (aux : Reference.Draft.Metric n M) (R : Y →L[ℝ] E d₀)
      (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ) (fee : Labels → ℝ≥0)
      (c : «ι» → X) (s : Pos) (hs : (s:ℝ)≤1) (F V : ℕ → M → Y)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W:=Wf) (T:=T₁) (base:=base) (S:=mat) (Donor:=Donor) (Copy:=Copy)
        atlas blocks.block initial ρ hρ hi g aux R cb db J q m₀ C δ shapeTol gainPrice gainTol history sh bg
        rFinal a err oldWidth fee c s hs F V debit sl →
      let μ := a*rFinal
      ∀ entrance : QuarticSourceEntrance atlas blocks.block initial ρ hρ hi ret g (F (m₀+1)) μ L γ c s hs,
      shapeTol ≤ material.conorm/2 → μ≤μCap →
      TerminalReferenceSlopeJets atlas c s (F (m₀+1)) μ (Q+2) P →
      InstalledCollaredTaylorProjectionRows (Donor:=Donor) (Copy:=Copy) atlas g sampling basis j K Ω ko H ξ
        fs «D» symm pd χ material T₁ base mat history sh bg rFinal l J grade m₀ m L γ radius added
        blocks initial ρ hρ hi ret C a err oldWidth fee c s hs F debit sl entrance := by
  classical
  intro depth Q
  let N := quarticFeedbackOrder m depth
  have orders := spatialCollaredNativeTaylorOrder_spec sampling m
  have hN : 1≤N := by dsimp [N,quarticFeedbackOrder]; omega
  obtain ⟨μCap,rG,R₀,F₀,E₀,hcap,rg,_,hR,hF,hE,installed⟩ := exists_uniformLastWave_sourceRowGeometry_with_shape
    (W:=Wf) (Donor:=Donor) (Copy:=Copy) (d:=d₀) T₁ base mat atlas g material J N grade m₀ hN purchased L γ hg history sh bg rFinal l
  obtain ⟨rH,Hu,rh,_,payH⟩ := exists_smoothed_terminal_slope_hessian_jets atlas grade (Q+1) 1 zero_lt_one
  let H₀ := max 0 (P+Hu)
  have hB : 0 ≤ physicalShapeRieszPrice j/(material.conorm/4) :=
    div_nonneg (physicalShapeRieszPrice_pos j).le (div_nonneg material.conorm_pos.le (by norm_num))
  obtain ⟨added,ha,project⟩ := collared_chart_taylor_price (q:=q) (m:=m) (M:=M) («ι»:=«ι»)
    sampling basis j K Ω ck ko opΩ H ξ fs «D» sH sξ sc symm pd χ compact smoothχ
    L γ H₀ R₀ (physicalShapeRieszPrice j/(material.conorm/4)) F₀ E₀ hg (le_max_left _ _) hR hB hF hE
  refine ⟨μCap,min rG rH,added,hcap,lt_min rg rh,ha,?_⟩
  intro blocks initial ρ hρ hi ret aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs
    F V debit sl run μ entrance room μsmall slope
  obtain ⟨cap,zero,positive,charts⟩ := installed blocks.block initial ρ hρ hi ret aux R cb db C δ shapeTol
    gainPrice gainTol a err oldWidth fee c s hs F V debit sl run entrance room μsmall
  refine ⟨cap,zero,positive,?_⟩
  intro i y₀ w raw τ₀ scale state gr next retEq bounded std exp low b buffer windows O op observed shift covered hm h1
    sf site «G» frame str
  have old := (charts i y₀ w raw τ₀ scale).2.2.2.2.2
  have nEq : N=quarticFeedbackOrder (blocks.block (r+1)).grade (ret r) := by rw [next,retEq] <;> rfl
  have within := low.trans (min_le_right ..)
  obtain ⟨nativeShape,row⟩ := old r state gr nEq bounded std
    (le_min (low.trans (min_le_left ..)) (within.trans (min_le_left ..))) buffer b b le_rfl le_rfl O O
      op Subset.rfl observed covered j
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition (F (m₀+1)) state.position σ) σ state.amplitude
  let Fbar := physicalSourceComparison atlas s (blocks.block r) g (F (m₀+1)) μ state
  have actual : «G»=nativeReferenceMap atlas c s Fbar i :=
    (physicalMixedSite_sourceComparison atlas windows.geometry c s hs (blocks.block r) g (F (m₀+1)) sf
      μ hm h1 r sampling.β sampling.beta_pos.le sampling.fine_width state windows.phase windows.wavelength).2 i
  have shape : PhysicalShapeRowSource μ (material.conorm/4) «G» frame str O := by
    dsimp only [frame,str]
    rw [actual]
    exact nativeShape
  have geo : PhysicalSourceRowGeometry j μ «G» frame str O O b b (Q+1) (γ^2) (max L 1) R₀
      (physicalShapeRieszPrice j/(material.conorm/4)) F₀ E₀ := by
    dsimp only [frame,str]
    rw [actual]
    exact row.lower orders.2.2.2
  have b1 : (b:ℝ)≤1 := (mul_le_of_le_one_left (Real.rpow_nonneg state.positive.le _) state.width_le_one).trans
    (Real.rpow_le_one state.positive.le state.small.le (blocks.block r).ε_pos.le)
  have smallH : ‖state.low atlas c s‖ ≤ rH := within.trans (min_le_right ..)
  have rawH := payH c s hs μ b hm b.property b1 buffer (F (m₀+1)) state.position sf state.smooth smallH P slope demand i
  have exactG : «G»=nativeReferenceMap atlas c s (installedPosition (F (m₀+1))
      (smoothedCorrectionPair grade ((s:ℝ)*(b:ℝ)) atlas.part atlas.chart atlas.cutoff state.position demand).1 σ) i := by
    rw [←gr]
    exact actual
  have hessian := collared_chart_hessian (b:=b) (μ:=μ) (N:=Q+1) (P:=P+Hu)
    op observed geo.smooth exactG rawH
  have fit : O ⊆ (site.chart i).target := fun t ht =>
    nativeOuterCutoff_support_in_chart (atlas.supportCutoff i) (c i) s (observed ht)
  refine project site i hm rfl b O frame str (material.conorm/4) b1 op fit shape geo hessian ?_
  intro e band d
  have lower : blockExponent r ≤ e := by
    rcases band with eq|eq <;> rw [eq] <;> linarith only [sampling.beta_pos]
  exact ⟨(div_le_one b.property).mp ((std.spatialPrimary_ratio exp lower).1.trans
    (Real.rpow_le_one state.positive.le state.small.le (physicalFeedbackMargin_pos r).le)),
    (std.spatialCollared_taylor_square exp sampling (depth+1) Q orders.2.2.1 band).1⟩

/-- The single-projection interface keeps its original inputs and reads the
already paid forward comparison at the selected node. -/
theorem exists_installed_collared_nativeTaylor_projection {q m r d₀ : ℕ}
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (sampling : PhysicalFeedbackParameters n r) (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K Ω : Set Z) (ck : IsCompact K) (ko : K⊆Ω) (opΩ : IsOpen Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X) (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ))
    («D» : ℕ) (sH : ∀ i l, ContDiffOn ℝ ∞ (fun p => H p i l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs, SmoothColumnOn Ω f) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) (χ : X → ℝ) (compact : HasCompactSupport χ)
    (smoothχ : ContDiff ℝ ∞ χ) (material : LastWaveMaterialMenu I n (criticalDim n) q)
    (T₁ : Labels → TerminalFourierData Reg Res Mode X Wf) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (mat : ∀ l, FourPartEntryMaterial (W:=Wf) (T₁ l) (base l))
    (history : Labels → HistoryPrices) (sh : Labels → ShapePrices) (bg : Labels → TerminalBackground Ord X)
    (rFinal : ℝ) (l : Labels) (J grade m₀ : ℕ) (L γ P : ℝ) (hg : 0<γ)
    (purchased : quarticFeedbackOrder m (nativeGridFeedbackDepth n r) ≤ J) :
    let depth := nativeGridFeedbackDepth n r
    let Q := spatialCollaredNativeTaylorOrder n r m
    ∃ μCap radius added : ℝ, 0<μCap ∧ 0<radius ∧ 0≤added ∧
    ∀ (blocks : PhysicalTransferBlocks atlas) (initial : ℕ → ℝ) (ρ : ℝ) (hρ : 0<ρ) (hi : ∀ k,0 < initial k)
      (ret : ℕ → ℕ) (aux : Reference.Draft.Metric n M) (R : Y →L[ℝ] E d₀)
      (cb db C δ shapeTol gainPrice gainTol a err oldWidth : ℝ) (fee : Labels → ℝ≥0)
      (c : «ι» → X) (s : Pos) (hs : (s:ℝ)≤1) (F V : ℕ → M → Y)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (sl : ℕ → ℝ),
      UniformInstalledWaveform (W:=Wf) (T:=T₁) (base:=base) (S:=mat) (Donor:=Donor) (Copy:=Copy)
        atlas blocks.block initial ρ hρ hi g aux R cb db J q m₀ C δ shapeTol gainPrice gainTol history sh bg
        rFinal a err oldWidth fee c s hs F V debit sl →
      let μ := a*rFinal
      ∀ entrance : QuarticSourceEntrance atlas blocks.block initial ρ hρ hi ret g (F (m₀+1)) μ L γ c s hs,
      shapeTol ≤ material.conorm/2 → μ≤μCap →
      TerminalReferenceSlopeJets atlas c s (F (m₀+1)) μ (Q+2) P →
      ∃ cap : ℕ → ℝ, cap 0 = physicalInitialAmplitude atlas blocks.block initial ρ hρ ∧ (∀ r,0<cap r) ∧
      ∀ (i : «ι») (y₀ : X) (w : AppliedLastWaveform (W:=Wf) (Donor:=Donor) (Copy:=Copy) (T₁ l)
        ((bg l).install (base l) rFinal) (terminalMaterialWithBackground (mat l) (bg l) rFinal)
        (history l) (sh l) J q m₀ C a (fee l) err oldWidth F debit sl (atlas.chart i) (c i) y₀ s),
      AppliedLastMaterialGerms material w → ∀ τ₀ : ℝ, (s:ℝ)=τ₀*oldWidth →
      ∀ state : PhysicalIterationState (n:=n) (M:=M), (blocks.block r).grade=grade →
      (blocks.block (r+1)).grade=m → ret r=depth → state.amplitude≤cap r →
      ∀ std : PhysicalIterationStandard atlas c s hs blocks.block g (F (m₀+1)) ((s:ℝ)*μ) r state,
      (blocks.block r).ε=blockExponent r/2048 → ‖state.low atlas c s‖≤min ρ radius →
      let b : Pos := ⟨state.width*state.amplitude^(blocks.block r).ε,
        mul_pos state.width_pos (Real.rpow_pos_of_pos state.positive _)⟩
      2*(b:ℝ)≤atlas.radius → ∀ (windows : FeedbackMaterialWindows atlas Key)
        (O : Set X), IsOpen O → O⊆atlas.observationSet c s i →
      let shift := fun x => lastWaveOffset w.window.center (c i) s+x
      MapsTo shift O w.window.observations →
      let hm : 0<μ := lt_of_lt_of_eq w.shape.valid.μ_pos w.geometry.amplitude
      let h1 : μ≤1 := le_trans (le_of_eq w.geometry.amplitude.symm) w.shape.valid.μ_le
      let sf := entrance.reference_regular.2
      let site := reachedMixedPhysicalSite atlas blocks c s hs g (F (m₀+1)) sf μ hm h1 r sampling state windows
      let «G» := site.«G» ∘ ((site.chart i).symm : X → M)
      let frame := carrierTransportedFrame (nativeReferenceMap atlas c s (F (m₀+1)) i) «G»
        (terminalCarrierFrame w.window w.frame ∘ shift)
      let str := terminalHeldStrength w.frame w.window.C ∘ shift
      ∀ (T : NativeMaterialBuffer K Ω) (z : Z → X) (buf weight : Z → ℝ) (p : Z) (hp : p∈K),
      z p∈O → buf p=(b:ℝ) → ∀ exponent : ℝ, exponent=blockExponent r ∨ exponent=blockExponent r+2*sampling.β →
      let d : Pos := ⟨Real.sqrt (state.amplitude^exponent),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      let h := (d:ℝ)/buf p
      let obs : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
      let gain := (d:ℝ)^2*h^(depth+1)
      ∀ (cut : Pos), (cut:ℝ)≤1 → ∀ vs : List (Fin n → MvPolynomial (Fin n) ℂ),
      fs.map (fun f => f p)=normalizeHistory (buf p:ℂ) vs → (∀ u : Fin vs.length,∀ a,(vs.get u a).totalDegree≤«D») →
      let U := Fin fs.length × Fin 3
      let capD := n*(«D»+1)
      let rows := fun (u : Fin fs.length × Fin 3) a => markedReceiverRow basis j μ «G» frame str H ξ (fs.get u.1) «D» a u.2
      let grade₁ := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
      let shift₁ := fun u : Fin fs.length × Fin 3 => u.2.val
      ∀ A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot U n capD Q))) (ℝ×Z) n,
      A.mark=globalNativeTaylorMark Q capD T rows z grade₁ buf weight ξ H → A.cutoff=χ → A.coordinate=frozenCoordinate →
      A.grade=nativeSlotGrade (n:=n) capD Q shift₁ → A.powers=nativeSlotPowers (J:=U) capD Q →
      ∀ target : primaryCutoffBody (fun y => A.cutoff ((cut:ℝ) • y)) (z p) d ⊆ (site.chart i).target,
      ∀ window : (site.chart i).symm '' primaryCutoffBody (fun y => A.cutoff ((cut:ℝ) • y)) (z p) d ⊆ site.window i,
      let B := (A.material site i (h,p) (z p) d cut target window).spatialSite
      let outer := fun x => A.cutoff ((cut:ℝ) • primaryOffset (z p) d x) • reconstructedPosition j μ «G»
        (covectorChannel false (pulledPrimary (H p) (symm p (ko hp)) (pd p (ko hp)) (ξ p) (z p) d vs)) frame str x
      ∀ (Tnode : FixedGaussianSite n M), Tnode.chart=B.chart → ∀ x∈O,
      ((cut:ℝ) • primaryOffset (z p) d x∈tsupport A.cutoff → segment ℝ (z p) x⊆O) →
      ∀ (u v : X) (ann previous : ℝ),
      ForcingJet m obs O {x} (fun y => μ⁻¹*incrementsCoordinateMetricVariation «G» (outer-Tnode.localReal) y u v)
        (gain*(ann*‖u‖*‖v‖)) →
      (∃ V : Set X, IsOpen V ∧ x∈V ∧ ForcingJet m obs V {x} (Tnode.sourceProjection site.reference site.σ u v)
        (gain*(previous*‖u‖*‖v‖))) →
      ∃ V : Set X, IsOpen V ∧ x∈V ∧ V⊆B.chart.target ∧ ForcingJet m obs V {x}
        (B.sourceProjection site.reference site.σ u v) (gain*((previous+ann+added)*‖u‖*‖v‖)) := by
  intro depth Q
  obtain ⟨μCap,radius,added,hcap,rad,hadded,purchase⟩ := exists_installed_collared_nativeTaylor_projections
    (Wf:=Wf) (Donor:=Donor) (Copy:=Copy) (d₀:=d₀) atlas g sampling basis j K Ω ck ko opΩ H ξ fs «D» sH sξ sc symm pd
    χ compact smoothχ material T₁ base mat history sh bg rFinal l J grade m₀ L γ P hg purchased
  refine ⟨μCap,radius,added,hcap,rad,hadded,?_⟩
  intro blocks initial ρ hρ hi ret aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth fee c s hs F V debit sl run μ
    entrance room small slope
  obtain ⟨cap,atZero,pos,sites⟩ := purchase blocks initial ρ hρ hi ret aux R cb db C δ shapeTol gainPrice gainTol a err oldWidth
    fee c s hs F V debit sl run entrance room small slope
  refine ⟨cap,atZero,pos,?_⟩
  intro i y₀ w raw τ₀ scale state gr next retEq bounded std exp low b buffer windows O op observed shift covered hm h1 sf site «G» frame
    str T z buf weight p hp center wb exponent band d h obs gain cut cut1 vs same degree U capD rows grade₁ shift₁ A mark cutEq
    coord gradeEq powerEq target window B outer node chart x hx travel u v ann previous paid before
  exact (sites i y₀ w raw τ₀ scale state gr next retEq bounded std exp low buffer windows O op observed covered
    T z buf weight p hp center wb exponent band cut cut1 vs same degree A mark cutEq coord gradeEq powerEq target window
    x hx travel u v).1 node chart ann previous paid before

private theorem collared_finite_positive_floor {L : Type*} [Fintype L] (cost : L → ℝ) (pos : ∀ l, 0 < cost l) :
    ∃ floor : ℝ, 0 < floor ∧ ∀ l, floor ≤ cost l := by
  classical
  let fees := insert (1:ℝ) (Finset.univ.image cost)
  have one : (1:ℝ) ∈ fees := Finset.mem_insert_self _ _
  let nonempty : fees.Nonempty := ⟨1,one⟩
  refine ⟨fees.min' nonempty,?_,?_⟩
  · have entry := Finset.min'_mem fees nonempty
    rcases Finset.mem_insert.mp entry with eq | inherited
    · rw [eq]
      exact zero_lt_one
    · obtain ⟨l,_,eq⟩ := Finset.mem_image.mp inherited
      exact eq ▸ pos l
  · intro l
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cost (Finset.mem_univ l)))

variable {Harm Channel Leaves Pulses : Type*} [Fintype Leaves] [Fintype Pulses]

@[reducible] private local instance (priority := 2500) collaredRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Fix the menus before the tolerance, and price every label before choosing the
common amplitude. The native comparison at the first block supplies both Taylor
projections for whichever terminal waveform was applied at the observation. -/
theorem exists_late_first_collared_nativeTaylor_projections {q d₀ : ℕ}
    (atlas : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |atlas.cutoff i w| ≤ 1) (g aux : Reference.Draft.Metric n M)
    (sampling : PhysicalFeedbackParameters n 0) (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (K Ω : Set Z) (ck : IsCompact K) (ko : K⊆Ω) (opΩ : IsOpen Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ X) (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ))
    («D» : ℕ) (sH : ∀ i l, ContDiffOn ℝ ∞ (fun p => H p i l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (sc : ∀ f∈fs, SmoothColumnOn Ω f) (symm : ∀ p∈Ω,(H p).transpose=H p)
    (pd : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef) (χ : X → ℝ) (compact : HasCompactSupport χ)
    (smoothχ : ContDiff ℝ ∞ χ) (material : Labels → LastWaveMaterialMenu I n (criticalDim n) q)
    (T₁ : Labels → TerminalFourierData Reg Res Mode X Wf) (base : Labels → SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (mat : ∀ l, FourPartEntryMaterial (W:=Wf) (T₁ l) (base l)) :
    ∃ shapeTol : ℝ, 0 < shapeTol ∧ (∀ l, shapeTol ≤ (material l).conorm/2) ∧
    ∃ L γ lowCap : ℝ, 0 < L ∧ 0 < γ ∧ 0 < lowCap ∧ lowCap ≤ 1 ∧
    ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ lowCap → ∀ (first : TransferBlock) (nextGrade : ℕ),
    let returns := nativeGridFeedbackDepth n
    let N := quarticFeedbackOrder nextGrade (returns 0)
    ∃ firstCap : ℝ, 0 < firstCap ∧ ∀ (initial : ℕ → ℝ) (hi : ∀ r, 0 < initial r), initial 0 ≤ firstCap →
    ∀ B : PhysicalTransferBlocks atlas, B.block 0 = first → (B.block 1).grade = nextGrade →
    (∀ r, (B.block r).grade ≤ (B.block (r+1)).grade) →
    (∀ r, CorrectionSourceObservation atlas (B.block r) ((B.block (r+1)).grade+3+(2+3*returns r))) →
    let b := B.block
    let cap := finiteExitCap atlas B initial ρ hρ
    let capPos := fun r ↦ (finiteExitCap_spec atlas B (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl initial hi ρ hρ r).1
    let h := installedQuarticAmplitude atlas B initial ρ hρ
    let J := N+1
    ∀ (R : Y →L[ℝ] E d₀) (cb db : ℝ), 0 < cb → 0 < db → ∀ (m : ℕ) (gainPrice gainTol : ℝ), 0 < gainTol →
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨aux.toRiemannianMetric⟩
    let dist := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ C : ℝ, 1 ≤ C ∧ gainPrice/C ≤ gainTol ∧
    ∀ (hist : Labels → HistoryPrices) (shapeHist : Labels → ShapePrices), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (pulse : Pulses → FinitePulseMaterial n) (other : ℝ), ∃ stagePrice : ℝ, 0 < stagePrice ∧ other ≤ stagePrice ∧
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ δ ∧
    let d := (h/4)/(((m : ℝ)+1)*(max 1 stagePrice)^m*(1+2*(m : ℝ)))
    ∃ t : Fin m → ℝ, (∀ i, 0 < t i ∧ t i ≤ 1 ∧ t i ≤ d*(tailRatio τ t i)^2) ∧
    let rFinal := totalRatio τ t
    0 < rFinal ∧ ∀ (p : Labels → TerminalBackground Ord X) (anchorFee : Labels → ℝ≥0)
      (strong : Leaves → StrongPositionMaterial n Harm Channel),
    ∃ jetPrice : ℝ, 0 ≤ jetPrice ∧ ∃ μCap : ℝ, 0 < μCap ∧
    ∃ radius added : Labels → ℝ, (∀ l, 0 < radius l ∧ 0 ≤ added l) ∧ ∃ a₀ : ℝ, 0 < a₀ ∧
    let a := min a₀ (μCap/rFinal)
    0 < a ∧ a*rFinal ≤ μCap ∧ ∀ r₀ : Pos, (r₀ : ℝ) ≤ 1 →
    ∃ (width : Fin m → Pos) (s : Pos) (hs : (s : ℝ) ≤ 1),
      (∀ i, (width i : ℝ) = (r₀ : ℝ)*prefixRatio t i) ∧ (s : ℝ) = (r₀ : ℝ)*rFinal ∧
      ∀ (hn : 7 ≤ n) (g' : Reference.Draft.Metric n M) (b₀ : M → E (2*n+1)) (δgraph : ℝ)
        (f fRef u : M → E (2*n-1)) (debit : CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
        (Cs sprayAmplitude ηs : ℝ),
      PhysicalSpraySource hn g g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs →
      RealizedSprayNativeClass atlas g' debit fRef u (initialCriticalGraph hn δgraph u b₀) (a*rFinal) h (J+1) s →
      ∀ (c : «ι» → X) (F posField : ℕ → M → Y) (debitField : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
        (slope : ℕ → ℝ) (e : ℕ → ℝ≥0),
        F 0 = initialCriticalGraph hn δgraph u b₀ → (∀ i < m+1, slope i = a*fullTerminalRatio τ t i) →
        (∀ i < m+1, F (i+1) = F i + ((s : ℝ)*slope i) • posField i) →
        (∀ i < m+1, ContMDiff IM 𝓘(ℝ,Y) ∞ (posField i)) →
        (∀ i < m+1, CriticalEmbedding.Phase1.IsSmoothSymmetricTensor (debitField i)) →
        (∀ x v w, (∑ i ∈ Finset.range (m+1), debitField i x v w) = debit x v w) →
        Reference.Draft.heightMargins (R ∘ F 0) dist cb db →
        (e 0 : ℝ) ≤ d*rFinal^2 → (∀ i : Fin m, (e (i.val+1) : ℝ) ≤ stagePrice*((e i.val : ℝ)+t i+slope i.val)) →
        (∀ i : Fin m, ∀ j, ∀ z ∈ atlas.observationSet c s j,
          (∃ (l : Pulses) (oldWidth : Pos), (oldWidth : ℝ) = (r₀ : ℝ)*stagePrecedingRatio t i ∧
            Nonempty (FinitePulseChart (pulse l) J F debitField slope i.val (atlas.chart j) (c j) s (width i) oldWidth z
              (a/(r₀ : ℝ)) (e i.val))) ∨
          Nonempty (NativeStageMetricWindow (b 0).grade F debitField slope i.val (atlas.chart j) (c j) s (width i) z
            (other*((e i.val : ℝ)+t i+slope i.val))) ∧
          StrongPositionObservation strong J (F i.val) (F (i.val+1)) (slope i.val) (atlas.chart j) (c j) s z) →
        (∀ j, ∀ z ∈ atlas.observationSet c s j, ∃ l, Nonempty
          (AppliedLastWaveform (Donor:=Donor) (Copy:=Copy) (T₁ l) ((p l).install (base l) rFinal)
            (terminalMaterialWithBackground (mat l) (p l) rFinal) (hist l) (shapeHist l)
            J q m C a (anchorFee l) (e m) ((r₀ : ℝ)*(∏ i, t i)) F debitField slope (atlas.chart j) (c j) z s)) →
        (UniformInstalledWaveform (Donor:=Donor) (Copy:=Copy) (W:=Wf) (T:=T₁) (base:=base) (S:=mat)
          atlas b cap ρ hρ capPos g aux R cb db J q m C δ shapeTol gainPrice gainTol
          hist shapeHist p rFinal a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee c s hs F posField debitField slope ∧
          PerformedWaveformSource atlas F posField (m+1) J s (a*rFinal) h) ∧
        TerminalReferenceSlopeJets atlas c s (F (m+1)) (a*rFinal) J jetPrice ∧
        ∃ entrance : QuarticSourceEntrance atlas b cap ρ hρ capPos returns g (F (m+1)) (a*rFinal) L γ c s hs,
          ∀ l : Labels, InstalledCollaredTaylorProjectionRows (Donor:=Donor) (Copy:=Copy) atlas g sampling basis j
            K Ω ko H ξ fs «D» symm pd χ (material l) T₁ base mat hist shapeHist p rFinal l J (b 0).grade m nextGrade
            L γ (radius l) (added l) B cap ρ hρ capPos returns C a (e m) ((r₀ : ℝ)*(∏ i, t i)) anchorFee
            c s hs F debitField slope entrance := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨aux.toRiemannianMetric⟩
  obtain ⟨shapeTol,hShape,room⟩ := collared_finite_positive_floor (fun l ↦ (material l).conorm/2)
    (fun l ↦ half_pos (material l).conorm_pos)
  obtain ⟨L,γ,lowCap,hL,hγ,hLow,unitLow,pay⟩ := exists_late_quartic_source_with_slope_jets
    (Donor:=Donor) (Copy:=Copy) (Harm:=Harm) (Channel:=Channel) (Leaves:=Leaves) (Pulses:=Pulses)
    (q:=q) (d:=d₀) T₁ base mat atlas hA g aux
  refine ⟨shapeTol,hShape,room,L,γ,lowCap,hL,hγ,hLow,unitLow,?_⟩
  intro ρ hρ allowed first nextGrade returns N
  obtain ⟨firstCap,positiveFirst,quote⟩ := pay ρ hρ allowed first nextGrade returns
  refine ⟨firstCap,positiveFirst,?_⟩
  intro initial hi smallFirst B initialBlock nextBlock grow obs b cap capPos h J R cb db hcb hdb m gainPrice gainTol hGain
  obtain ⟨C,hC,gain,historyQuote⟩ := quote initial hi smallFirst B initialBlock nextBlock grow obs
    R cb db hcb hdb m shapeTol gainPrice gainTol hShape hGain
  refine ⟨C,hC,gain,?_⟩
  intro hist shapeHist
  obtain ⟨δ,hδ,unitδ,stages⟩ := historyQuote hist shapeHist
  refine ⟨δ,hδ,unitδ,?_⟩
  intro pulse other
  obtain ⟨stagePrice,hStage,above,τ₀,hτ,hOne,hSmall,t,ratios,hFinal,materials⟩ := stages pulse other
  refine ⟨stagePrice,hStage,above,τ₀,hτ,hOne,hSmall,?_⟩
  intro epsilon
  refine ⟨t,ratios,?_⟩
  intro rFinal
  refine ⟨hFinal,?_⟩
  intro p fee strong
  obtain ⟨jetPrice,hPrice,a₀,ha₀,uses⟩ := materials p fee strong
  have purchased : quarticFeedbackOrder nextGrade (nativeGridFeedbackDepth n 0) ≤ J := Nat.le_succ _
  choose limit radius added posLimit posRadius addedNonneg run using fun l : Labels ↦
    exists_installed_collared_nativeTaylor_projections (Donor:=Donor) (Copy:=Copy) (m:=nextGrade) (d₀:=d₀)
      atlas g sampling basis j K Ω ck ko opΩ H ξ fs «D» sH sξ sc symm pd χ compact smoothχ (material l)
      T₁ base mat hist shapeHist p rFinal l J (b 0).grade m L γ jetPrice hγ purchased
  obtain ⟨μCap,positive,small⟩ := collared_finite_positive_floor limit posLimit
  refine ⟨jetPrice,hPrice,μCap,positive,radius,added,(fun l ↦ ⟨posRadius l,addedNonneg l⟩),a₀,ha₀,?_⟩
  intro a
  have ha : 0 < a := lt_min ha₀ (div_pos positive hFinal)
  have charge : a*rFinal ≤ μCap := (le_div_iff₀ hFinal).mp (min_le_right _ _)
  refine ⟨ha,charge,?_⟩
  intro r₀ unit
  obtain ⟨width,s,hs,widths,lastWidth,install⟩ := uses a ha (min_le_left _ _) r₀ unit
  refine ⟨width,s,hs,widths,lastWidth,?_⟩
  intro hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native c F V debitField slope e
    start strengths step smooth tensors split height e₀ recur earlier last
  obtain ⟨performed,slopeJets,entrance⟩ := install hn g' b₀ δgraph f fRef u debit Cs sprayAmplitude ηs spray native
    c F V debitField slope e start strengths step smooth tensors split height e₀ recur earlier last
  refine ⟨performed,slopeJets,entrance,?_⟩
  intro l
  have depth : spatialCollaredNativeTaylorOrder n 0 nextGrade + 2 ≤ J :=
    Nat.succ_le_succ (spatialCollaredNativeTaylorOrder_spec sampling nextGrade).2.2.2
  exact run l B cap ρ hρ capPos returns aux R cb db C δ shapeTol gainPrice gainTol a (e m)
    ((r₀:ℝ)*(∏ i, t i)) fee c s hs F V debitField slope performed.1 entrance (room l) (charge.trans (small l))
    (fun i z hz k hk upper ↦ slopeJets i z hz k hk (upper.trans depth))

#print axioms exists_late_first_collared_nativeTaylor_projections

end InstalledCollaredTaylor

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
@[reducible] private local instance spatialCollaredChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance spatialCollaredChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

private local instance spatialCollaredFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ)) (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

section GrowingLattice
variable {«ι» S F M : Type*} {q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,(E n)) ∞ M] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite Key «ι» n M
local notation "Fields" => MixedPhysicalWeight Key n M
variable {C Tag Θ V₁ I₁ Param : Type*} {N : ℕ} [Fintype C] [Fintype Tag] [Fintype I₁]
  [MeasurableSpace Θ] [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup Param] [NormedSpace ℝ Param] [FiniteDimensional ℝ Param]
  {μ : C → Measure Θ} {φ : C → Θ → V₁}
variable (R : ∀ c, PositiveMomentRule (μ c) (φ c) N)
local notation "index₁" => spatialPrimaryIndex C N
local notation "K₁" => Fintype.card (C × Fin N)

variable (A : GrowingPrimaryMenu I₁ Param n) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (ν δ : ℝ)
local notation "ρ₁" => (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : Pos)
local notation "space₁" => (fun _ : C ↦ site.amplitude^((n:ℝ)*δ))
local notation "χ₁" => (fun y : X ↦ A.cutoff (site.amplitude^ν • y))
variable (source : C → «ι») (center : C → (E n)) (radius : C → {t : ℝ // 0 < t}) (param : C → Θ → Param)
local notation "body₁" => (fun c : C ↦ primaryCutoffBody χ₁ (center c) (radius c))
variable (target : ∀ c, (fun c : C ↦ primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c)) c ⊆ (site.chart (source c)).target)
  (window : ∀ c, (site.chart (source c)).symm '' (fun c : C ↦ primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c)) c ⊆ site.window (source c))
local notation "D₁" => (fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) ρ₁ (target c) (window c))
variable (intensity : C → Θ → ℝ) (other : (ℕ ⊕ ℕ) → M → ℝ) (oldWave : (ℕ ⊕ ℕ) → ℝ)
local notation "G₁" => (fun c : C ↦ (FixedGaussianMaterial.family (D₁ c)).reweight (intensity c))
local notation "cells₁" => fixedLabelCells K₁
local notation "law₁" => spatialPrimaryLaw R space₁
local notation "rawField₁" => spatialPrimaryRaw R G₁
local notation "width₁" => (fun (c : C) (_ : Fin N) ↦ (radius c:ℝ)^2)
local notation "chosenWave₁" => (fun i : Fin K₁ ↦ width₁ (index₁ i).1 (index₁ i).2)
local notation "node₁" => (fun i : Fin K₁ ↦ (R (index₁ i).1).node (index₁ i).2)
local notation "letters₁" => spatialPrimaryRegister (fun i : Fin K₁ ↦ (D₁ (index₁ i).1 (node₁ i)).extension.phase) other
local notation "waves₁" => spatialPrimaryRegister chosenWave₁ oldWave
local notation "L₁" => site.withMaterialPhases letters₁ waves₁
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (u : Module.Basis (Fin n) ℝ F)
  (r m : ℕ) (inverse : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
  (haloPrice overlapLoss atom freq : ℝ≥0)
local notation "d₁" => nativeGridFeedbackDepth n r
local notation "count₁" => primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss
local notation "win₁" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₁" => cost.withSpatialGaussian site.atlas win₁ r m count₁ atom (A.positionPrice (quarticFeedbackOrder m d₁+1)) freq
local notation "rates₁" => (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i))
local notation "P₁" => pricedGridParameters (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁
local notation "τ₁" => (⟨(P₁).β+(P₁).η,add_nonneg (P₁).beta_pos.le (P₁).eta_pos.le⟩ : ℝ≥0)
variable {K₀ E₀ : ℝ} (primary : SampledPrimaryCosts (fixedLabelCells (Fintype.card (C × Fin N))) (spatialPrimaryLaw R (fun _ : C ↦ site.amplitude^((n:ℝ)*δ))) id (spatialPrimaryRaw R (fun c : C ↦ (FixedGaussianMaterial.family ((fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : {t : ℝ // 0 < t}) (target c) (window c)) c)).reweight (intensity c))) (fun i : Fin (Fintype.card (C × Fin N)) ↦ (radius (spatialPrimaryIndex C N i).1 : ℝ)^2) (site.withMaterialPhases (spatialPrimaryRegister (fun i : Fin (Fintype.card (C × Fin N)) ↦ ((fun (c : C) (θ : Θ) ↦ A.material site (source c) (param c θ) (center c) (radius c) (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : {t : ℝ // 0 < t}) (target c) (window c)) (spatialPrimaryIndex C N i).1 ((fun i : Fin (Fintype.card (C × Fin N)) ↦ (R (spatialPrimaryIndex C N i).1).node (spatialPrimaryIndex C N i).2) i)).extension.phase) other) (spatialPrimaryRegister (fun i : Fin (Fintype.card (C × Fin N)) ↦ (radius (spatialPrimaryIndex C N i).1 : ℝ)^2) oldWave)) m (nativeGridFeedbackDepth n r) K₀ E₀)
variable (tag : C → Tag) (owner : Tag → «ι») (owners : ∀ c, source c = owner (tag c))
  (gridOrigin : Tag → (E n)) (mesh : Tag → {t : ℝ // 0 < t}) (latticeIndex : C → Fin n → ℤ)
  (unique : Injective fun c ↦ (tag c,latticeIndex c))
  (halo : ∀ c, ∀ y ∈ (fun c : C ↦ primaryCutoffBody (fun y : E n ↦ A.cutoff (site.amplitude^ν • y)) (center c) (radius c)) c, ∀ i, |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) i| ≤
    (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*((⟨((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).β+((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).η,add_nonneg ((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).beta_pos.le ((pricedGridParameters (κ := (ℕ ⊕ ℕ)) (q := q) j β u site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (fun i : Fin 3 ↦ MaterialGridKernelCosts.rates u (inverse i)) (cost.withSpatialGaussian site.atlas (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas) r m (primaryGridCountRate n (Fintype.card (Tag × Fin N)) haloPrice overlapLoss) atom (A.positionPrice (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)+1)) freq))).eta_pos.le⟩ : ℝ≥0):ℝ))))

local notation "cover₁" => spatialGrowingPrimaryCover (q := q) R A site ν δ source center radius param target window
  intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo

variable (P : MaterialPhaseCollar site.atlas site.window)
local notation "nodes₁" => spatialMaterialSlot site D₁ R
local notation "phases₁" => spatialPrimaryRegister (fun a ↦ (nodes₁ a).collaredPhase P) other
local notation "Lᴾ" => site.withMaterialPhases phases₁ waves₁
local notation "paid₁" => spatialCollaredGaussianCosts site D₁ R P other oldWave space₁ intensity primary
local notation "Uᴾ" => ((paid₁).components cells₁ law₁ id rawField₁ chosenWave₁).selected
local notation "coverᴾ" => spatialCollaredGaussianCover site D₁ R P other oldWave space₁ intensity primary cover₁

local notation "ord" => quarticFeedbackSourceOrder m d₁
local notation "maxOrder" => quarticFeedbackOrder m d₁
local notation "buf" => (fun i : Fin 3 ↦ (rates₁ i).buffered)
local notation "Q₁" => (raw₁).physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "stageRates" => prepaidGridRates (κ := Key) («ι» := «ι») (q := q) (M := M) j β u r m d₁ buf Q₁
  (nativeGridCountRate «ι» n) P₁
local notation "book" => prepaidGridBook (κ := Key) («ι» := «ι») (q := q) (M := M) j β u m d₁ buf Q₁ (nativeGridCountRate «ι» n)
variable (kernels : Fin 3 → MaterialGridKernelCosts) (det : Fin 3 → ℝ≥0)
local notation "common" => commonMaterialSpectralFraction (fun i ↦ (kernels i).spectralFraction j β u (inverse i))
local notation "spectral" => (⟨min 1 (common:ℝ),lt_min zero_lt_one (common).2⟩ : Pos)
local notation "dPrice" => commonMaterialDeterminantPrice (raw₁).determinant
local notation "phaseFrac" => (⟨min (spectral:ℝ) ((P.radius:ℝ)/2),lt_min (spectral).2 (half_pos P.radius.2)⟩ : Pos)
local notation "fraction" => materialGridFraction n ⟨site.atlas.radius,site.atlas.radius_pos⟩ phaseFrac dPrice
local notation "cap" => pricedGridAmplitudeCap (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁ fraction
local notation "Δ" => (fun i : Fin 3 ↦ materialCenterReserve site.amplitude (P₁).detLoss (det i))
variable {blocks : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {Fstar : M → (CriticalEmbedding.E (criticalDim n))} {σ : ℝ} {p : PhysicalIterationState (n := n) (M := M)}

section Mesh
/-- The one chosen mesh pays all three spectral gaps and both
collars. Both physical input widths fit every determinant reserve
before the center spectra or any word has been chosen. -/
theorem PhysicalIterationStandard.exists_collared_spatial_mesh
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap) :
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (blocks r).ε (P₁).detLoss fraction ∧
      (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ site.atlas.radius ∧ 2*materialGridRadius n b ≤ P.radius ∧
      (∀ y, y = blockExponent r ∨ y = blockExponent r+2*(P₁).β → Real.sqrt (site.amplitude^y) ≤ b) ∧
      ∀ i : Fin 3, Δ i ≤ 1 ∧ site.amplitude^(P₁).detLoss ≤ ((raw₁).det i:ℝ)*Δ i ∧
        (b:ℝ) ≤ Δ i ∧ materialGridRadius n b ≤ ((kernels i).spectralFraction j β u (inverse i):ℝ)*Δ i := by
  have den i : ((raw₁).det i:ℝ) ≤ dPrice := le_commonMaterialDeterminantPrice (raw₁).determinant i
  have paid i : 1 ≤ (det i:ℝ) := by exact_mod_cast one i
  have dp : 1 ≤ (dPrice:ℝ) := by linarith only [paid 0,charged 0,den 0]
  have entry := (pricedGridAmplitudeCap_spec (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁ fraction).2.2.1
  obtain ⟨b,beq,bs,atlas,collar,fit,span⟩ := std.collared_grid_spacing P P₁ exp spectral dPrice dp
    (by rw [← same]; exact small.trans entry)
  refine ⟨b,by rw [same]; exact beq,bs,atlas,collar,fun y hy ↦ by rw [same]; exact fit y hy,?_⟩
  intro i
  have he : 0 ≤ (P₁).detLoss := add_nonneg (P₁).eta_pos.le (mul_nonneg (by positivity) (P₁).beta_pos.le)
  have hd := materialCenterReserve_spec site.positive site.small he (paid i)
  have frozen : site.amplitude^(P₁).detLoss ≤ ((raw₁).det i:ℝ)*Δ i :=
    hd.2.2.1.le.trans (mul_le_mul_of_nonneg_right (charged i) hd.1.le)
  have grid := span (Δ i) (by rw [← same]; exact frozen.trans (mul_le_mul_of_nonneg_right (den i) hd.1.le))
  have b0 : (b:ℝ) ≤ materialGridRadius n b := by
    apply le_mul_of_one_le_left b.2.le
    linarith only [Real.sqrt_nonneg (n:ℝ)]
  have frac : (spectral:ℝ) ≤ (kernels i).spectralFraction j β u (inverse i) :=
    (min_le_right _ _).trans (commonMaterialSpectralFraction_le _ i)
  exact ⟨hd.2.1,frozen,b0.trans (grid.trans (mul_le_of_le_one_left hd.1.le (min_le_left _ _))),
    grid.trans (mul_le_mul_of_nonneg_right frac hd.1.le)⟩

end Mesh

open Coefficients Coefficients.Continuation Incidence CriticalEmbedding.Phase1
variable {T : Type*} [AddCommGroup T] [Module ℝ T]
variable (H₀ : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
  (Q₀ : PencilStressCoordinates n →ₗ[ℝ] T)
local notation "Row" => Key →₀ ℤ
local notation "fast" => (fun l : Row ↦ materialFastestExponent l waves₁ site.amplitude (blockExponent r) (P₁).β)
variable (o : «ι» → (CriticalEmbedding.E n)) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
local notation "Cuts" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "ball₀" => (fun c : Cuts ↦ closedBall (nativeGridCenter (o c.val.1) b c.val.2) (materialGridRadius n b))
local notation "body" => (fun c : Cuts ↦ physicalGridSourceBody site.atlas site.center site.scale o b c.val.1 c.val.2)
local notation "pal" => (fun c : Cuts ↦ fourierCellPrimaryPalette Lᴾ Uᴾ coverᴾ c.val.1
  (nativeGridPaletteWindow Lᴾ o b c.val.1 c.val.2))
local notation "selected" => (fun (V Z : Fields) (i : Fin 3) (c : Cuts) ↦ selectedReturnWordSet (pal c) (i.val+2)
  (body c) ((Lᴾ).forcing Uᴾ V Z i c.val.1))
variable (i : Fin 3) (c : (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (l : (ℕ ⊕ ℕ) →₀ ℤ)
local notation "z₀" => nativeGridCenter (o c.val.1) b c.val.2
local notation "map₀" => (site.«G» ∘ ((site.chart c.val.1).symm : X → M))
local notation "dG" => spatialGaussianReceiverReading site D₁ R c.val.1 z₀

/-- The measured center tensor and original frame geometry for one
surviving label. The phase gradients in the determinant are the
original Gaussian source covectors transported to the receiver. -/
structure CollaredSpatialPencil where
  domain : Set X
  openDomain : IsOpen domain
  ball : ball₀ c ⊆ domain
  chart : domain ⊆ (site.chart c.val.1).target
  frame : X → E q →L[ℝ] Y
  strength : X → E q →L[ℝ] E q
  coordinates : (physicalMaterialShapeRow j site.slope map₀ frame strength z₀).ker ≃ₗᵢ[ℝ] F
  rows : InstalledPencilRows j (physicalMaterialShapeRow j site.slope map₀ frame strength z₀) β H₀ Q₀
  oscillation : ∀ y ∈ ball₀ c, (∑ k : Fin q, ‖iteratedFDeriv ℝ 1 (CriticalEmbedding.NewBatch09.normalizedNormalShapeRow site.slope map₀
    (physicalShapeColumns frame strength k)) y‖) ≤ (kernels i).rowSlope
  determinant : site.amplitude^(P₁).η ≤ (det i:ℝ)*|(materialCenterCoefficientMatrix j β u
    (physicalMaterialShapeRow j site.slope map₀ frame strength z₀) coordinates rows
    (materialSignedReading l (site.amplitude^(blockExponent r)) waves₁ dG)).det|
  geometry : PhysicalSourceRowGeometry j site.slope map₀ frame strength domain (ball₀ c)
    (Real.sqrt (site.amplitude^(fast l))) (Δ i/2) (ord i) (inverse i).immersion (inverse i).position
    (2*((inverse i).shapeJet:ℝ)) (inverse i).rightInverse (inverse i).frame (inverse i).strength

local notation "pencil" => CollaredSpatialPencil (q := q) (Tag := Tag) R A site ν source center radius param target window oldWave
  j β u r m inverse cost haloPrice overlapLoss atom freq kernels det H₀ Q₀ o b box
local notation "centers" => (fun (V Z : Fields) (s : Fin 3) ↦
  ∀ (cell : Cuts) (word : ↥(selected V Z s cell)), ball₀ cell ⊆ site.obs cell.val.1 → Nonempty (pencil s cell word))
/-- The surviving original center observations on a specified grid. -/
abbrev CollaredSpatialObservations (V Z : Fields) (s : Fin 3) := centers V Z s

local notation "mean" => MaterialGridMeanData (q := q) j β u site phases₁ waves₁ r m rates₁ raw₁ Uᴾ
local notation "data" => CommonGridMaterialData (q := q) j β u inverse kernels raw₁ site phases₁ waves₁ r m o b box Uᴾ coverᴾ
local notation "stage" => (fun (s : Fin 3) (V Z : Fields) ↦ MixedStageInput (Cut := Cuts) (q := q) j β u Lᴾ
  (buf s) (stageRates s) (quarticFeedbackBase m d₁ s) d₁ Uᴾ V Z s coverᴾ)
local notation "receipt" => MaterialGridReturn j β u site phases₁ waves₁ r m rates₁ raw₁ box Uᴾ coverᴾ

/-- At the first return the broad target reads the original positive
angular rule with its physical spatial weight on every chart. -/
theorem collared_first_formalMean (a : «ι») (z v w : X) :
    (mixedChartLift Lᴾ Uᴾ Uᴾ Uᴾ (0 : Fin 3)).formalMean a ((Lᴾ).chart a) v w z =
      quarticPacketComponent ((Lᴾ).chart a) v w (Lᴾ).demand.val z -
        (∑ c, space₁ c • (∑ h, (R c).weight h •
          (G₁ c).chartMean ((Lᴾ).chart a) ((R c).node h) z)) v w := by
  exact congrArg
    (fun t : ℝ ↦ quarticPacketComponent ((Lᴾ).chart a) v w (Lᴾ).demand.val z - t)
    (spatialPrimary_registered_zero R space₁ (fun _ ↦ Real.rpow_nonneg site.positive.le _) G₁ width₁
      ((Lᴾ).phase a) ((Lᴾ).wavelength a) ((Lᴾ).chart a) z v w)

/-- Only reached prefixes of the quartic ask for new primitive
evidence. No geometry is requested for an unselected character.
The two returns passed to the last stage are the actual positions. -/
structure CollaredSpatialStageSources where
  first : centers Uᴾ Uᴾ 0
  meanFirst : mean Uᴾ Uᴾ 0
  second : ∀ s : stage 0 Uᴾ Uᴾ, receipt s → centers (s.output j β u) Uᴾ 1
  meanSecond : ∀ s : stage 0 Uᴾ Uᴾ, receipt s → Nonempty (mean (s.output j β u) Uᴾ 1) :=
    fun s _ ↦ ⟨actualSecondReturn_cubicMeanData j β u site phases₁ waves₁ r m rates₁ raw₁
      (buf 0) (stageRates 0) (quarticFeedbackBase m d₁ 0) d₁ Uᴾ Uᴾ coverᴾ rfl s⟩
  third : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
    centers (s.output j β u) (t.output j β u) 2
  meanThird : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
    Nonempty (mean (s.output j β u) (t.output j β u) 2)

/-- The third weight is constructed with the empty cubic mean. The
fourth source reads that chosen return and its zero-mean equation. -/
structure CollaredSpatialSelectedSources where
  first : centers Uᴾ Uᴾ 0
  meanFirst : mean Uᴾ Uᴾ 0
  second : ∀ s : stage 0 Uᴾ Uᴾ, receipt s → centers (s.output j β u) Uᴾ 1
  fourth : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
    (t.output j β u).weight.mean = 0 →
    centers (s.output j β u) (t.output j β u) 2 ∧ Nonempty (mean (s.output j β u) (t.output j β u) 2)

local notation "src" => CollaredSpatialStageSources (q := q) R A site ν δ source center radius param target window
  intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo
  P kernels det H₀ Q₀ o b box

local notation "selectedSrc" => CollaredSpatialSelectedSources (q := q) R A site ν δ source center radius param target window
  intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo
  P kernels det H₀ Q₀ o b box

def CollaredSpatialStageSources.selectedInputs («D» : src) : selectedSrc where
  first := «D».first
  meanFirst := «D».meanFirst
  second := «D».second
  fourth := fun s t hs ht _ ↦ ⟨«D».third s t hs ht,«D».meanThird s t hs ht⟩

local notation "fourthSample" => (fun (V Z : Fields) ↦
      let H := mixedFourthZeroTensor Lᴾ Uᴾ V Z
      let grade := quarticFeedbackBase m d₁ 2
      ∃ (count : ℕ) (means : Fin count → QuarticMeanField n M) (value : «ι» → X → ℝ)
        (error : «ι» → X → ℕ → ℝ),
        (∀ a z, z ∈ (Lᴾ).obs a →
          meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘ (((Lᴾ).chart a).symm : X → M))
            z grade (Lᴾ).δ ≤ value a z) ∧
        (∀ a z, z ∈ (Lᴾ).obs a → (Real.sqrt site.amplitude)^4 * value a z ≤
          ((raw₁).meanMovement 2 : ℝ) * (site.amplitude^(((3:ℝ)+1)/2-1/40)*(Lᴾ).δ^(-3*(3:ℝ)/2))) ∧
        (∀ a z, z ∈ (Lᴾ).obs a → ∀ k ≤ grade, (Real.sqrt site.amplitude)^4 * error a z k ≤
          ((raw₁).meanError 2 : ℝ)*site.amplitude^(2+1/8:ℝ)) ∧
        ∀ a z, z ∈ (Lᴾ).obs a → ∀ k ≤ grade, ∀ v w : X,
          ∃ (O : Set X) (read : Fin count → X → X → X → ℝ), IsOpen O ∧ z ∈ O ∧
            (∀ l, NormalMeanReading (Lᴾ).«G» ((Lᴾ).chart a) (Lᴾ).slope (means l) O (read l)) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              chartBilinCoefficient ((Lᴾ).chart a) H.val v w y - ∑ l,read l v w y)
              z k (Lᴾ).δ (error a z k * (‖v‖*‖w‖))))

/-- A finite sampling of the actual fourth tensor supplies the mean
book at that pair of returned fields. -/
private theorem collaredFourthMean_of_tensor_sampling (V Z : Fields) (sample : fourthSample V Z) :
    Nonempty (mean V Z 2) := by
  obtain ⟨count,means,value,error,movement,position,comparison,sampled⟩ := sample
  refine ⟨⟨count,means,value,error,movement,?_,position,comparison,?_⟩⟩
  · intro a z hz k hk v w
    obtain ⟨O,read,openO,here,normal,err⟩ := sampled a z hz k hk v w
    let H := mixedFourthZeroTensor Lᴾ Uᴾ V Z
    let continuum := chartBilinCoefficient ((Lᴾ).chart a) H.val v w
    let rem := fun y ↦ (mixedChartLift Lᴾ Uᴾ V Z 2).formalMean
      a ((Lᴾ).chart a) v w y - continuum y
    have eq : EqOn rem (0 : X → ℝ) ((Lᴾ).chart a).target := fun y hy ↦
      sub_eq_zero.mpr (mixed_fourth_zero_tensor_mean site phases₁ waves₁ Uᴾ
        V Z a y v w hy).symm
    have target : z ∈ ((Lᴾ).chart a).target :=
      nativeOuterCutoff_support_in_chart ((Lᴾ).atlas.supportCutoff a) ((Lᴾ).center a) (Lᴾ).scale hz
    refine ⟨O,read,continuum,0,error a z k * (‖v‖*‖w‖),openO,here,
      fun l _ ↦ normal l,(zero_add _).le,?_,err⟩
    refine ⟨⟨((Lᴾ).chart a).target,((Lᴾ).chart a).open_target,target,?_,?_⟩⟩
    · exact (show ContDiffOn ℝ k (0 : X → ℝ) ((Lᴾ).chart a).target from contDiffOn_const).congr eq z target
    · rw [eq.iteratedFDerivWithin (𝕜 := ℝ) k target,iteratedFDerivWithin_zero,Pi.zero_apply,norm_zero,mul_zero]
  · intro l hl
    have bad := congrArg Fin.val hl
    change l.val = 2 at bad
    have bound := l.isLt
    omega

/-- For the fourth weight the continuum is the zero Fourier coefficient of the
two actual returns and the primary. Sampling this tensor supplies the full
mean remainder on the same chart. -/
def CollaredSpatialStageSources.of_fourth_tensor_sampling
    (first : centers Uᴾ Uᴾ 0) (meanFirst : mean Uᴾ Uᴾ 0)
    (second : ∀ s : stage 0 Uᴾ Uᴾ, receipt s → centers (s.output j β u) Uᴾ 1)
    (third : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
      centers (s.output j β u) (t.output j β u) 2)
    (sample : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
      fourthSample (s.output j β u) (t.output j β u)) : src where
  first := first
  meanFirst := meanFirst
  second := second
  third := third
  meanThird := by
    intro s t hs ht
    apply collaredFourthMean_of_tensor_sampling
    exact sample s t hs ht

/-- Sample the actual fourth tensor after the cubic constructor has
identified the selected third weight's mean. The center tests and
the finite tensor samples are read with that same equation. -/
def CollaredSpatialSelectedSources.of_fourth_tensor_sampling
    (first : centers Uᴾ Uᴾ 0) (meanFirst : mean Uᴾ Uᴾ 0)
    (second : ∀ s : stage 0 Uᴾ Uᴾ, receipt s → centers (s.output j β u) Uᴾ 1)
    (fourth : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
      (t.output j β u).weight.mean = 0 →
      centers (s.output j β u) (t.output j β u) 2 ∧ fourthSample (s.output j β u) (t.output j β u)) :
    selectedSrc where
  first := first
  meanFirst := meanFirst
  second := second
  fourth := by
    intro s t hs ht zero
    obtain ⟨observations,sampled⟩ := fourth s t hs ht zero
    refine ⟨observations,?_⟩
    apply collaredFourthMean_of_tensor_sampling
    exact sampled

/-- Supply the fourth sampler with the normalized tensor from the actual
first two returns.  In particular, the third weight contributes no mean. -/
def CollaredSpatialSelectedSources.of_normalized_fourth
    (small : site.amplitude ≤ cap) (width : site.exponent = blockExponent r+2*(P₁).β)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (first : centers Uᴾ Uᴾ 0) (meanFirst : mean Uᴾ Uᴾ 0)
    (second : ∀ s : stage 0 Uᴾ Uᴾ, receipt s → centers (s.output j β u) Uᴾ 1)
    (fourth : ∀ (s : stage 0 Uᴾ Uᴾ) (t : stage 1 (s.output j β u) Uᴾ), receipt s → receipt t →
      (t.output j β u).weight.mean = 0 →
      let V := s.output j β u
      let Z := t.output j β u
      let T := mixedFourthZeroTensor Lᴾ Uᴾ V Z
      let A₀ := (site.amplitude^(blockExponent r))^(-3:ℝ)*site.amplitude^(-(blockExponent r/32))
      let v : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r)),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      let rate := quarticGramSeedRate (ord 2) ((book).2 0) ((book).2 1) ((book).2 2) 2
      (∀ a z, z ∈ (Lᴾ).obs a → ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ O ⊆ ((Lᴾ).chart a).target ∧
        ForcingJet (ord 2) v O {z} (A₀⁻¹ • chartTensorField ((Lᴾ).chart a) T.val)
          ((rate.coefficient:ℝ)*site.amplitude^(blockExponent r/64))) →
      (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas 𝓘(ℝ,X) ∞ M →
        ContDiffOn ℝ ∞ (A₀⁻¹ • chartTensorField ob T.val) ob.target) →
      centers V Z 2 ∧ fourthSample V Z) : selectedSrc := by
  have early := (pricedGridAmplitudeCap_spec (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁ fraction).2.2.2
  have init (t : Fin 3) (y : ℝ) (hy : y = blockExponent r ∨ y = blockExponent r+2*(P₁).β)
      (a : «ι») (z : X) (hz : z ∈ site.obs a) :
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (Lᴾ).observedVelocityWindow Uᴾ a (ord t) v ((book).2 0) ((P₁).β+(P₁).η) 0 z :=
    spatialGrowingCollared_window (q := q) R A site ν δ source center radius param target window intensity other oldWave
      j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P
      hν hδ (ord t) (quarticFeedbackSourceOrder_le m d₁ t) x radii bands y hy members intensities directions _
      (returnedVelocityAtlasBudget_covers Lᴾ m d₁ t) a z hz
  refine ⟨first,meanFirst,second,?_⟩
  intro s t hs ht zero
  have priced := MaterialGridReturn.normalized_fourth_tensor_of_modes
    j β u site phases₁ waves₁ r m rates₁ raw₁ box Uᴾ coverᴾ s t hs ht.1
    width (small.trans early) le_rfl le_rfl rfl (init 2)
  have regular := MaterialGridReturn.normalized_fourth_tensor_regular_of_modes
    j β u site phases₁ waves₁ r m rates₁ raw₁ box Uᴾ coverᴾ s t hs ht.1
    width (small.trans early) le_rfl le_rfl rfl (init 2)
  obtain ⟨observations,sampled⟩ := fourth s t hs ht zero priced regular
  refine ⟨observations,?_⟩
  apply collaredFourthMean_of_tensor_sampling
  exact sampled

local notation "tr₀" => (fun s : Fin 3 ↦ P.phaseOrderPrice (ord s))

/-- Convert raw center observations into a material stage on this
same collared register. The nominal reserve is twice the cell reserve
and is charged only from the original coarse determinant. -/
def collaredSpatialMaterialData (V Z : Fields) (s : Fin 3)
    (atlas : 2*materialGridRadius n b ≤ site.atlas.radius) (diam : 2*materialGridRadius n b ≤ P.radius)
    (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (one : ∀ i, 1 ≤ det i)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (fits : ∀ y, y = blockExponent r ∨ y = blockExponent r+2*(P₁).β → Real.sqrt (site.amplitude^y) ≤ b)
    (sizes : ∀ t : Fin 3, Δ t ≤ 1 ∧ site.amplitude^(P₁).detLoss ≤ ((raw₁).det t:ℝ)*Δ t ∧ (b:ℝ) ≤ Δ t)
    (observations : centers V Z s) (zeroMode : mean V Z s) : data V Z s := by
  classical
  refine { exponent := fun _ l ↦ fast l
           determinant := fun _ _ ↦ Δ s
           band := ?_
           determinantBudget := fun _ _ ↦ ⟨(sizes s).1,(sizes s).2.1⟩
           material := ?_
           «mean» := zeroMode }
  · intro c l
    dsimp only [materialFastestExponent]
    split <;> simp
  · intro c l seen
    let W := (observations c l seen).some
    have ge : 1 ≤ ord s := by unfold quarticFeedbackSourceOrder; omega
    have ready := spatialGrowingCollared_grid_source (H := H₀) (Q := Q₀) (q := q) R A site ν δ source center radius param target window
      intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex
      unique halo P V Z s o b c.val.1 c.val.2 atlas diam (ord s) ge x radii bands directions (inverse s) (kernels s)
      (det s) (by exact_mod_cast one s) (phaseFees s).1 (phaseFees s).2.1 (phaseFees s).2.2.1 (phaseFees s).2.2.2
      (fun y hy ↦ (fits y hy).trans (sizes s).2.2) W.domain W.openDomain W.ball W.chart W.frame W.strength W.coordinates W.rows
      W.oscillation l l.property W.determinant W.geometry
    exact ready.some

local notation "sources" => (fun (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ)) ↦
  CollaredSpatialStageSources (q := q) R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse
    cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P kernels det H₀ Q₀ o b box)
local notation "selectedSources" => (fun (o : «ι» → X) (b : Pos) (box : Finset (Fin n → ℤ)) ↦
  CollaredSpatialSelectedSources (q := q) R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse
    cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P kernels det H₀ Q₀ o b box)
local notation "history" => (fun (box : Finset (Fin n → ℤ)) ↦ SpatialQuarticHistory (q := q) j β u site phases₁ waves₁
  r m inverse raw₁ box Uᴾ coverᴾ)
local notation "family" => (fun (box : Finset (Fin n → ℤ)) (hist : history box) ↦
  hist.family j β u site phases₁ waves₁ r m inverse raw₁ box Uᴾ coverᴾ)

private def collaredInstallCore
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (β₀ : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n))) (u₀ : Module.Basis (Fin n) ℝ F)
    (inv₀ : Fin 3 → MixedInverseRates) (ker₀ : Fin 3 → MaterialGridKernelCosts) (cost₀ : NativeGridSeedCosts)
    (L₀ : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (φ₀ : (ℕ ⊕ ℕ) → M → ℝ) (ω₀ : (ℕ ⊕ ℕ) → ℝ)
    (r₀ m₀ : ℕ) (origin : «ι» → X) (mesh₀ : Pos) (box₀ : Finset (Fin n → ℤ))
    (enough : ∀ a z, z ∈ tsupport (L₀.atlas.part a) →
      gridCardinalStencil (nativeChart (L₀.chart a) (origin a) mesh₀ z) ⊆ box₀)
    (U₀ : Fields) (cover₀ : MixedPrimaryCover (L₀.withMaterialPhases φ₀ ω₀) U₀)
    (V Z : Fields) (s : Fin 3)
    (D₀ : CommonGridMaterialData (q := q) j₀ β₀ u₀ inv₀ ker₀ cost₀ L₀ φ₀ ω₀ r₀ m₀ origin mesh₀ box₀
      U₀ cover₀ V Z s)
    (atl : 2*materialGridRadius n mesh₀ ≤ L₀.atlas.radius)
    (locality : ∀ c l, materialGridRadius n mesh₀ ≤
      ((ker₀ s).spectralFraction j₀ β₀ u₀ (inv₀ s):ℝ)*D₀.determinant c l) :
    SelectedMaterialGridForcing (q := q) j₀ β₀ u₀ L₀ φ₀ ω₀ r₀ m₀
      (fun t : Fin 3 ↦ MaterialGridKernelCosts.rates u₀ (inv₀ t)) cost₀ origin mesh₀ box₀ U₀ cover₀ V Z s := by
  refine ⟨?_,D₀.mean⟩
  refine selectedGridInputs_of_material (q := q) j₀ β₀ u₀ L₀ φ₀ ω₀ r₀ m₀
    (fun t : Fin 3 ↦ MaterialGridKernelCosts.rates u₀ (inv₀ t)) cost₀
    origin mesh₀ box₀ enough U₀ cover₀ V Z s (inv₀ s) (ker₀ s) rfl
    D₀.exponent D₀.determinant atl ?_ D₀.band (fun c l ↦ (D₀.determinantBudget c l).2) D₀.material
  intro c l
  have paid := D₀.determinantBudget c l
  have positive : 0 < D₀.determinant c l := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos L₀.positive _).trans_le paid.2) (cost₀.det s).2
  exact ⟨positive,paid.1,locality c l⟩

/-- Build the collared history. All center events are on the actual
selected label; the common mesh provides every geometric collar, and
the unnormalized Gaussian law supplies the observed weight one used
at all three source orders. -/
theorem PhysicalIterationStandard.exists_selected_spatial_collared_quartic
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap)
    (width : site.exponent = blockExponent r+2*(P₁).β) (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf stageRates (count₁).coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (blocks r).ε (P₁).detLoss fraction ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (selectedSources o b box → ∃ H : history box,
        (H.third.output j β u).weight.mean = 0 ∧
        (family box H).field 0 = ∑ c,Real.sqrt (space₁ c) • ((R c).weightField (G₁ c) (width₁ c)).field ∧
        ∀ a z, z ∈ site.obs a → Nonempty (QuarticPacketPrices (family box H) (Lᴾ).demand (Lᴾ).reference
          ((Lᴾ).chart a) z block m (Real.sqrt site.amplitude) (Lᴾ).σ site.amplitude (Lᴾ).δ)) := by
  intro total budget
  obtain ⟨b,equal,oneB,atlas,collar,fit,sizes⟩ := std.exists_collared_spatial_mesh
    (q := q) (Tag := Tag) (N := N) A site j β u r m inverse cost haloPrice overlapLoss atom freq P kernels det
    same exp one charged small
  refine ⟨b,equal,?_⟩
  intro o
  obtain ⟨box,stencil⟩ := exists_gridStencil_truncation site.atlas site.center site.scale o b
  refine ⟨box,stencil,(physicalGridPartition_spec site.atlas site.center site.scale o b box stencil).2.2.1,?_⟩
  intro «D»
  let sub (V Z : Fields) (i : Fin 3) := SelectedMaterialGridForcing (q := q) j β u site phases₁ waves₁ r m
    rates₁ raw₁ o b box Uᴾ coverᴾ V Z i
  let convert (V Z : Fields) (i : Fin 3)
      (O : CollaredSpatialObservations (q := q) R A site ν δ source center radius param target window intensity other oldWave
        j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P
        kernels det H₀ Q₀ o b box V Z i) (mu : mean V Z i) : sub V Z i := by
    let M₀ := collaredSpatialMaterialData (q := q) R A site ν δ source center radius param target window intensity other oldWave
      j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P
      kernels det H₀ Q₀ o b box V Z i atlas collar x radii bands directions one phaseFees fit
      (fun t ↦ ⟨(sizes t).1,(sizes t).2.1,(sizes t).2.2.1⟩) O mu
    exact collaredInstallCore (q := q) j β u inverse kernels raw₁ site phases₁ waves₁ r m
      o b box stencil Uᴾ coverᴾ V Z i M₀ atlas (fun _ _ ↦ (sizes i).2.2.2)
  have early := (pricedGridAmplitudeCap_spec (κ := Key) (q := q) j β u site.atlas win₁ r m rates₁ raw₁ fraction).2.2.2
  have init (t : Fin 3) (y : ℝ) (hy : y = blockExponent r ∨ y = blockExponent r+2*(P₁).β)
      (a : «ι») (z : X) (hz : z ∈ site.obs a) :
      let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩
      (Lᴾ).observedVelocityWindow Uᴾ a (ord t) v ((book).2 0) ((P₁).β+(P₁).η) 0 z :=
    spatialGrowingCollared_window (q := q) R A site ν δ source center radius param target window intensity other oldWave
      j β u r m inverse cost haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P
      hν hδ (ord t) (quarticFeedbackSourceOrder_le m d₁ t) x radii bands y hy members intensities directions _
      (returnedVelocityAtlasBudget_covers Lᴾ m d₁ t) a z hz
  obtain ⟨s,hs,t,ht,zero,v,hv⟩ := exists_selected_history_with_zero_cubic_mean (q := q) j β u
    site phases₁ waves₁ r m rates₁ raw₁ o b box stencil Uᴾ coverᴾ oneB fit width
    (small.trans early) le_rfl le_rfl carry init (convert Uᴾ Uᴾ 0 «D».first «D».meanFirst) rfl
    (fun s hs ↦ (convert (s.output j β u) Uᴾ 1 («D».second s hs)
      (actualSecondReturn_cubicMeanData j β u site phases₁ waves₁ r m rates₁ raw₁
        (buf 0) (stageRates 0) (quarticFeedbackBase m d₁ 0) d₁ Uᴾ Uᴾ coverᴾ rfl s)).word)
    (fun s t hs ht zero ↦ by
      obtain ⟨observations,⟨mu⟩⟩ := «D».fourth s t hs ht zero
      exact ⟨convert (s.output j β u) (t.output j β u) 2 observations mu⟩)
  let hist : history box := ⟨s,hs,t,ht,v,hv⟩
  obtain ⟨W,chosen,firstPrice⟩ := QuarticComponentSolve.exists_weight
    ((paid₁).components cells₁ law₁ id rawField₁ chosenWave₁).componentSolve
  have actual : W = (Uᴾ).weight := chosen
  subst W
  refine ⟨hist,zero,spatialPrimaryWeight_field R space₁ (fun _ ↦ Real.rpow_nonneg site.positive.le _) G₁ width₁,?_⟩
  exact quarticPackets_of_prepaid_grid_history j β u site phases₁ waves₁ r m rates₁ raw₁ box Uᴾ coverᴾ s t v block
    K₀ E₀ firstPrice le_rfl budget


private theorem collaredBlockPriceBounds (m : ℕ) (prices : Fin 3 → ℝ × ℝ) (k₀ e₀ : ℝ) :
    let K : Fin 4 → ℝ≥0 := Fin.cases k₀.toNNReal (fun i ↦ (prices i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases e₀.toNNReal (fun i ↦ (prices i).2.toNNReal)
    let movement := max 0 k₀ + ∑ i : Fin 3, (prices i).1
    let error := max 0 e₀ + ∑ i : Fin 3, (prices i).2
    0 ≤ movement →
    4*movement ≤ (quarticBlockVelocityPrice K:ℝ) ∧
    4*error + 2^m*(10*movement^2) ≤ (quarticBlockComparisonPrice m K fee:ℝ) := by
  intro K fee movement error positive
  have movementBound : movement ≤ ∑ i, (K i:ℝ) := by
    rw [Fin.sum_univ_succ]
    change max 0 k₀ + ∑ i : Fin 3, (prices i).1 ≤ (K 0:ℝ) + ∑ i : Fin 3, (K i.succ:ℝ)
    exact add_le_add (max_le (K 0).property (Real.le_coe_toNNReal k₀))
      (Finset.sum_le_sum (fun i _ ↦ Real.le_coe_toNNReal (prices i).1))
  have errorBound : error ≤ ∑ i, (fee i:ℝ) := by
    rw [Fin.sum_univ_succ]
    change max 0 e₀ + ∑ i : Fin 3, (prices i).2 ≤ (fee 0:ℝ) + ∑ i : Fin 3, (fee i.succ:ℝ)
    exact add_le_add (max_le (fee 0).property (Real.le_coe_toNNReal e₀))
      (Finset.sum_le_sum (fun i _ ↦ Real.le_coe_toNNReal (prices i).2))
  constructor
  · simpa [quarticBlockVelocityPrice] using
      mul_le_mul_of_nonneg_left movementBound (by norm_num : (0:ℝ) ≤ 4)
  · have squared := pow_le_pow_left₀ positive movementBound 2
    simpa [quarticBlockComparisonPrice] using add_le_add
      (mul_le_mul_of_nonneg_left errorBound (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left squared (by norm_num : (0:ℝ) ≤ 10))
        (by positivity : (0:ℝ) ≤ 2^m))

private def collaredNonnegativePrimary {L : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {k₀ e₀ : ℝ} {grade : ℕ} (sampled : PrimaryFeedbackComponents L grade k₀ e₀) :
    PrimaryFeedbackComponents L grade k₀.toNNReal e₀.toNNReal :=
  { sampled with
    movement := fun a z hz ↦ (sampled.movement a z hz).trans (mul_le_mul_of_nonneg_right
      (Real.le_coe_toNNReal k₀) (mul_nonneg (Real.rpow_nonneg L.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg L.positive.le _) _)))
    comparison := fun a z hz k hk ↦ (sampled.comparison a z hz k hk).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal e₀) (Real.rpow_nonneg L.positive.le _)) }

/-- Read the mean and modal fields of the one selected collared history with the
four slot prices used by the finite continuation. -/
theorem PhysicalIterationStandard.exists_selected_spatial_collared_components
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap)
    (width : site.exponent = blockExponent r+2*(P₁).β) (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (block : TransferBlock) :
    let prices := spatialFeedbackPrices (q := q) j β u site.atlas win₁ r m inverse raw₁
    let K : Fin 4 → ℝ≥0 := Fin.cases K₀.toNNReal (fun i ↦ (prices i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases E₀.toNNReal (fun i ↦ (prices i).2.toNNReal)
    (quarticBlockVelocityPrice K : ℝ) ≤ block.velocityPrice →
    (quarticBlockComparisonPrice m K fee : ℝ) ≤ block.comparisonPrice →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (blocks r).ε (P₁).detLoss fraction ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
        (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
        (selectedSources o b box → ∃ H : history box, (H.third.output j β u).weight.mean = 0 ∧
          (family box H).field 0 = ∑ c,Real.sqrt (space₁ c) • ((R c).weightField (G₁ c) (width₁ c)).field ∧
          ∃ parts : FeedbackComponentWeights Lᴾ m K fee,
            parts.weights = ![(Uᴾ).weight,(H.second.output j β u).weight,
              (H.third.output j β u).weight,(H.fourth.output j β u).weight]) := by
  classical
  intro prices K fee velocity comparison
  let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf stageRates (count₁).coefficient K₀ E₀
  have paidTotals := earlyMixedTotals_spec (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf stageRates
    (count₁).coefficient.property K₀ E₀
  have bounds : 4*total.1 ≤ (quarticBlockVelocityPrice K:ℝ) ∧
      4*total.2+2^m*(10*total.1^2) ≤ (quarticBlockComparisonPrice m K fee:ℝ) :=
    collaredBlockPriceBounds m prices K₀ E₀ paidTotals.1
  obtain ⟨b,spacing,chooseBox⟩ := PhysicalIterationStandard.exists_selected_spatial_collared_quartic
    (q := q) R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse cost
    haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P kernels det
    H₀ Q₀ std same exp one charged small width carry hν hδ x radii bands members intensities directions phaseFees
    block ⟨bounds.1.trans velocity,bounds.2.trans comparison⟩
  refine ⟨b,spacing,?_⟩
  intro o
  obtain ⟨box,stencil,count,build⟩ := chooseBox o
  refine ⟨box,stencil,count,?_⟩
  intro reachedInputs
  obtain ⟨H,zero,first,_⟩ := build reachedInputs
  let paid := collaredNonnegativePrimary ((paid₁).components cells₁ law₁ id rawField₁ chosenWave₁)
  exact ⟨H,zero,first,H.componentWeights j β u site phases₁ waves₁ r m inverse raw₁ box Uᴾ coverᴾ paid rfl le_rfl⟩


/-- The mesh is selected before any center test.  With the sources on that
mesh, the rephased primary, its cover and the four returns share one index
set and the same cost register, as required by spatial continuation. -/
theorem PhysicalIterationStandard.exists_selected_spatial_collared_history
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap)
    (width : site.exponent = blockExponent r+2*(P₁).β) (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (block : TransferBlock) :
    let prices := spatialFeedbackPrices (q := q) j β u site.atlas win₁ r m inverse raw₁
    let K : Fin 4 → ℝ≥0 := Fin.cases K₀.toNNReal (fun i ↦ (prices i).1.toNNReal)
    let fee : Fin 4 → ℝ≥0 := Fin.cases E₀.toNNReal (fun i ↦ (prices i).2.toNNReal)
    (quarticBlockVelocityPrice K : ℝ) ≤ block.velocityPrice →
    (quarticBlockComparisonPrice m K fee : ℝ) ≤ block.comparisonPrice →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (blocks r).ε (P₁).detLoss fraction ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
        (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
        (selectedSources o b box →
          ∃ (phase : Key → M → ℝ) (wave : Key → ℝ)
            (entry : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m K₀.toNNReal E₀.toNNReal)
            (atlas : MixedPrimaryCover (site.withMaterialPhases phase wave) entry.selected),
            atlas.countRate ≤ (raw₁).primaryCount.coefficient ∧
              Nonempty (SpatialQuarticHistory (q := q) j β u site phase wave r m inverse raw₁ box entry.selected atlas)) := by
  intro prices K fee velocity comparison
  obtain ⟨b,spacing,chooseBox⟩ := PhysicalIterationStandard.exists_selected_spatial_collared_components
    (q := q) R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse cost
    haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P kernels det
    H₀ Q₀ std same exp one charged small width carry hν hδ x radii bands members intensities directions phaseFees
    block velocity comparison
  refine ⟨b,spacing,?_⟩
  intro o
  obtain ⟨box,stencil,count,build⟩ := chooseBox o
  refine ⟨box,stencil,count,?_⟩
  intro chosenInputs
  obtain ⟨H,_⟩ := build chosenInputs
  let paid := collaredNonnegativePrimary ((paid₁).components cells₁ law₁ id rawField₁ chosenWave₁)
  exact ⟨phases₁,waves₁,paid,coverᴾ,le_rfl,⟨H⟩⟩

/-- The doubled carrier of one actual sampled primary sees the bilinear Gram of
both physical velocity quadratures. Its vanishing tests the difference of the
two real Grams and the symmetrized cross term. -/
theorem spatialCollared_primary_double_velocity_grams (ob : «ι») (a : Fin (Uᴾ).weight.count) (y v w : X) :
    let W := (Uᴾ).weight
    let T := WeightCarrierTable.integer W (Uᴾ).label ((Lᴾ).phase ob) ((Lᴾ).wavelength ob)
    let phase := T.phase a y
    let vel := fun t ↦ weightFourierVelocity W T.phase ((Lᴾ).chart ob) (some a) y t
    let realV := fun t ↦ weightChartVelocity ((Lᴾ).chart ob) (W.realField a) y t
    let imagV := fun t ↦ weightChartVelocity ((Lᴾ).chart ob) (W.imagField a) y t
    let diagonal := inner ℝ (realV v) (realV w) - inner ℝ (imagV v) (imagV w)
    let cross := inner ℝ (realV v) (imagV w) + inner ℝ (imagV v) (realV w)
    let doubled := ∑ k, vel v k * vel w k
    phase^2 * doubled = (⟨diagonal,cross⟩ : ℂ) ∧
      fourierDoublePair phase (vel v) (vel w) = diagonal/2 ∧
      (doubled = 0 ↔ diagonal = 0 ∧ cross = 0) := by
  classical
  intro W T phase vel realV imagV diagonal cross doubled
  have nz : phase ≠ 0 := T.slot_ne_zero (some a) y
  have recover (t : X) (k : Fin (criticalDim n)) :
      phase * vel t k = (realV t k : ℂ) + Complex.I * (imagV t k : ℂ) :=
    demodulatedVelocity_recovers nz (realV t) (imagV t) k
  have gram : phase^2 * doubled = (⟨diagonal,cross⟩ : ℂ) := by
    calc
      phase^2 * doubled =
          ∑ k, ((realV v k : ℂ) + Complex.I*(imagV v k : ℂ)) *
            ((realV w k : ℂ) + Complex.I*(imagV w k : ℂ)) := by
              rw [show doubled = ∑ k, vel v k*vel w k from rfl,Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              rw [← recover v k,← recover w k]
              ring
      _ = _ := by
        apply Complex.ext
        · simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
            Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
            mul_zero,mul_one,sub_zero,zero_sub,zero_add,add_zero,diagonal,PiLp.inner_apply,Real.inner_apply,
            ← Finset.sum_sub_distrib] <;> exact Finset.sum_congr rfl (fun k _ ↦ by ring)
        · simp only [Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
            Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
            mul_zero,mul_one,sub_zero,zero_sub,zero_add,add_zero,cross,PiLp.inner_apply,Real.inner_apply,
            ← Finset.sum_add_distrib] <;> exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  refine ⟨gram,?_,?_⟩
  · have read := congrArg (fun z : ℂ ↦ z.re/2) gram
    simpa only [fourierDoublePair,doubled,Finset.mul_sum,Complex.re_sum,Finset.sum_div] using read
  · constructor
    · intro zero
      rw [zero,mul_zero] at gram
      exact ⟨(congrArg Complex.re gram).symm,(congrArg Complex.im gram).symm⟩
    · rintro ⟨hr,hi⟩
      have zero : (⟨diagonal,cross⟩ : ℂ) = 0 := Complex.ext hr hi
      exact (mul_eq_zero.mp (gram.trans zero)).resolve_left (pow_ne_zero _ nz)


/-- Existing stage suppliers also provide the selected history on the
same mesh and with the same finite budget. -/
theorem PhysicalIterationStandard.exists_spatial_collared_quartic
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap)
    (width : site.exponent = blockExponent r+2*(P₁).β) (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (block : TransferBlock) :
    let total := earlyMixedTotals (κ := Key) (q := q) j β u site.atlas win₁ m d₁ buf stageRates (count₁).coefficient K₀ E₀
    (4*total.1 ≤ block.velocityPrice ∧ 4*total.2+2^m*(10*total.1^2) ≤ block.comparisonPrice) →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing site.amplitude p.width (blocks r).ε (P₁).detLoss fraction ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
        gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
      (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (sources o b box → ∃ H : history box,
        (family box H).field 0 = ∑ c,Real.sqrt (space₁ c) • ((R c).weightField (G₁ c) (width₁ c)).field ∧
        ∀ a z, z ∈ site.obs a → Nonempty (QuarticPacketPrices (family box H) (Lᴾ).demand (Lᴾ).reference
          ((Lᴾ).chart a) z block m (Real.sqrt site.amplitude) (Lᴾ).σ site.amplitude (Lᴾ).δ)) := by
  intro total budget
  obtain ⟨b,spacing,chooseBox⟩ := PhysicalIterationStandard.exists_selected_spatial_collared_quartic
    (q := q) R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse cost
    haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P kernels det
    H₀ Q₀ std same exp one charged small width carry hν hδ x radii bands members intensities directions phaseFees
    block budget
  refine ⟨b,spacing,?_⟩
  intro o
  obtain ⟨box,stencil,count,build⟩ := chooseBox o
  refine ⟨box,stencil,count,?_⟩
  intro «D»
  have chosen : selectedSources o b box := CollaredSpatialStageSources.selectedInputs
    (q := q) R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse cost
    haloPrice overlapLoss atom freq primary tag owner owners gridOrigin mesh latticeIndex unique halo P kernels det
    H₀ Q₀ o b box «D»
  obtain ⟨H,_,first,prices⟩ := build chosen
  exact ⟨H,first,prices⟩

local notation "slot" => Fin (Fintype.card (C × Fin N))
local notation "Bnode" => (fun a : slot ↦ D₁ (index₁ a).1 (node₁ a))
local notation "dₛ" => (fun a : slot ↦ radius (index₁ a).1)
local notation "Gains" => spatialPrimaryTotalPrice n (Fintype.card Tag) N haloPrice atom

/-- Convert the original cutoff's fixed radius to the halo of the
physical lattice, retaining the actual exponents of the mesh and
cutoff. This sharper halo serves the primary reconstruction. -/
theorem spatialCollared_lattice_halo
    (originalRadius : ∀ y ∈ tsupport A.cutoff, ∀ t, |y t| ≤ (haloPrice:ℝ))
    (originEq : ∀ c, center c = nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c))
    (meshEq : ∀ c, (mesh (tag c):ℝ) = (radius c:ℝ)*site.amplitude^δ)
    (c : C) (y : X) (hy : y ∈ body₁ c) (t : Fin n) :
    |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) t| ≤
      (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(δ+ν))) := by
  have offset := scaled_primary_cutoff_radius A.cutoff (Real.rpow_pos_of_pos site.positive ν) originalRadius
  have native := primaryCutoffBody_coordinate_bound χ₁ (center c) (radius c) offset y hy t
  rw [← originEq c,meshEq c]
  apply native.trans_eq
  rw [div_eq_mul_inv,← Real.rpow_neg site.positive.le]
  calc
    _ = (radius c:ℝ)*(haloPrice:ℝ)*(site.amplitude^δ*site.amplitude^(-(δ+ν))) := by
      rw [← Real.rpow_add site.positive,show δ + -(δ+ν) = -ν by ring]
      ring
    _ = _ := by ring

/-- Primitive reconstruction information at each original spatial
node. The regularity and the scaled derivative bound are supplied
on its genuine compact body. The true remaining homogeneous row has
one wavelength factor and the full reconstruction-depth gain. -/
structure SpatialPrimaryReconstruction (S₀ : ℕ) (buffer : Pos) (E₀ : ℝ≥0) where
  row : slot → X → X → X → ℝ
  identity : ∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ v w,
    (Bnode a).spatialSite.sourceProjection site.reference site.σ v w =ᶠ[𝓝 z]
      (chosenWave₁ a*(((dₛ a):ℝ)/buffer)^S₀) • row a v w
  regular : ∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ v w, ContDiffAt ℝ m (row a v w) z
  price : ∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ k ≤ m, ∀ v w,
    site.δ^k*‖iteratedFDeriv ℝ k (row a v w) z‖ ≤ (E₀:ℝ)*‖v‖*‖w‖

local notation "rebuild" => SpatialPrimaryReconstruction R A site ν source center radius param target window m

/-- A price for the mixed variation of the actual placed position directly
supplies the reconstruction rows. The wavelength and Taylor gain are removed
only after that same variation has paid the common error price. -/
def spatialPrimaryReconstruction_of_variation
    (steps : ℕ) (buffer : Pos) (E₀ : ℝ≥0)
    (Ω : slot → Set X) (op : ∀ a, IsOpen (Ω a)) (V : slot → X → Y)
    (price : slot → X → X → ℝ)
    (seen : ∀ a, (Bnode a).body ⊆ Ω a)
    (inside : ∀ a, Ω a ⊆ (Bnode a).spatialSite.chart.target)
    (placed : ∀ a, EqOn (Bnode a).spatialSite.localReal (V a) (Ω a)) :
    let scale : Pos := ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩
    (∀ a v w, ForcingJet m scale (Ω a) (Bnode a).body
      (fun z ↦ GlobalEmbedding.Paper.incrementsCoordinateMetricVariation
        (site.reference ∘ ((Bnode a).spatialSite.chart.symm : X → M)) (V a) z v w)
      (price a v w)) →
    (∀ a v w, price a v w ≤ |site.σ| *
      ((dₛ a : ℝ)^2 * ((dₛ a : ℝ)/buffer)^steps) * ((E₀ : ℝ)*‖v‖*‖w‖)) →
    rebuild steps buffer E₀ := by
  intro scale variation paid
  let «D» := fun a : slot ↦ (Bnode a).spatialSite
  let gain := fun a : slot ↦ (dₛ a : ℝ)^2 * ((dₛ a : ℝ)/buffer)^steps
  let row := fun (a : slot) (v w : X) ↦ (gain a)⁻¹ • («D» a).sourceProjection site.reference site.σ v w
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have rows (a : slot) (v w : X) := normalized_primary_projection_of_variation
    («D» a) site.reference site.smooth site.σ nz (V a) v w steps buffer
    (op a) (seen a) (inside a) (placed a) (variation a v w) (paid a v w)
  refine ⟨row,?_,?_,?_⟩
  · intro a z hz v w
    exact Filter.Eventually.of_forall (fun y ↦ congrFun (rows a v w).1 y)
  · intro a z hz v w
    exact ((rows a v w).2.smooth.contDiffAt ((op a).mem_nhds (seen a hz))).of_le (by simp)
  · intro a z hz k hk v w
    exact (rows a v w).2.budget.2.2 k hk z hz

/-- Use the section and the actual cut position available at each observer.
The common price is chosen before the nodes. The union may be empty,
and no sign choice for the installed slope enters the price. -/
def spatialPrimaryReconstruction_of_local_variations (steps : ℕ) (buffer : Pos) (E₀ : ℝ≥0) :
    let scale : Pos := ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩
    (∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ v w : X,
      ∃ O : Set X, ∃ V : X → Y, ∃ c : ℝ, IsOpen O ∧ z ∈ O ∧
        O ⊆ (Bnode a).spatialSite.chart.target ∧ EqOn (Bnode a).spatialSite.localReal V O ∧
        ForcingJet m scale O {z} (fun y ↦ GlobalEmbedding.Paper.incrementsCoordinateMetricVariation
          (site.reference ∘ ((Bnode a).spatialSite.chart.symm : X → M)) V y v w) c ∧
        c ≤ |site.σ| * ((dₛ a : ℝ)^2 * ((dₛ a : ℝ)/buffer)^steps) * ((E₀:ℝ)*‖v‖*‖w‖)) →
    rebuild steps buffer E₀ := by
  intro scale native
  let «D» := fun a : slot ↦ (Bnode a).spatialSite
  let gain := fun a : slot ↦ (dₛ a : ℝ)^2 * ((dₛ a : ℝ)/buffer)^steps
  let row := fun (a : slot) (v w : X) ↦ (gain a)⁻¹ • («D» a).sourceProjection site.reference site.σ v w
  have nz : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have rows (a : slot) (v w : X) := normalized_primary_projection_of_local_variations
    («D» a) site.reference site.smooth site.σ nz v w steps buffer scale m (Bnode a).body
    ((E₀:ℝ)*‖v‖*‖w‖) (mul_nonneg (mul_nonneg E₀.property (norm_nonneg _)) (norm_nonneg _))
    (fun z hz ↦ native a z hz v w)
  choose Ω opened seen _chart identity paid using rows
  refine ⟨row, ?_, ?_, ?_⟩
  · intro a z hz v w
    exact Filter.Eventually.of_forall (fun y ↦ congrFun (identity a v w) y)
  · intro a z hz v w
    exact ((paid a v w).smooth.contDiffAt ((opened a v w).mem_nhds (seen a v w hz))).of_le (by simp)
  · intro a z hz k hk v w
    exact (paid a v w).budget.2.2 k hk z hz

private def spatialReconstruction_of_priced_projections (steps : ℕ) (buffer : Pos) (E₀ : ℝ≥0) :
    let scale : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let gain := fun a : slot ↦ (dₛ a:ℝ)^2*((dₛ a:ℝ)/buffer)^steps
    (∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ v w : X, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet m scale O {z} ((Bnode a).spatialSite.sourceProjection site.reference site.σ v w)
        (gain a*((E₀:ℝ)*‖v‖*‖w‖))) → rebuild steps buffer E₀ := by
  intro scale gain leaf
  let row := fun (a : slot) (v w : X) ↦
    (gain a)⁻¹ • (Bnode a).spatialSite.sourceProjection site.reference site.σ v w
  have gainPos (a : slot) : 0 < gain a :=
    mul_pos (pow_pos (dₛ a).property _) (pow_pos (div_pos (dₛ a).property buffer.property) _)
  have paid (a : slot) (z : X) (hz : z ∈ (Bnode a).body) (v w : X) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ForcingJet m scale O {z} (row a v w) ((E₀:ℝ)*‖v‖*‖w‖) := by
    obtain ⟨O,op,mem,native⟩ := leaf a z hz v w
    have h := ForcingJet.scale op (singleton_subset_iff.mpr mem) (gain a)⁻¹ native
    exact ⟨O,op,mem,by
      simpa only [row,abs_of_pos (inv_pos.mpr (gainPos a)),← mul_assoc,inv_mul_cancel₀ (gainPos a).ne',one_mul] using h⟩
  refine ⟨row,?_,?_,?_⟩
  · intro a z hz v w
    have eqn : (Bnode a).spatialSite.sourceProjection site.reference site.σ v w = gain a • row a v w := by
      simp [row,smul_smul,(gainPos a).ne']
    exact Filter.Eventually.of_forall (congrFun eqn)
  · intro a z hz v w
    obtain ⟨O,op,mem,jet⟩ := paid a z hz v w
    exact (jet.smooth.contDiffAt (op.mem_nhds mem)).of_le (by simp)
  · intro a z hz k hk v w
    obtain ⟨_,_,_,jet⟩ := paid a z hz v w
    exact jet.budget.2.2 k hk z (mem_singleton z)

/-- The fixed reference has a common velocity price on every native chart
window, before any material node, error width or tangent pair is chosen. -/
theorem exists_spatial_reference_velocity_price :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ i, ∀ x ∈ (site.chart i) '' site.window i, ∀ O ⊆ (site.chart i).target,
      ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {x}
        (fderiv ℝ (site.reference ∘ ((site.chart i).symm : X → M))) A₀ := by
  let «G» := fun i ↦ site.reference ∘ ((site.chart i).symm : X → M)
  let K := fun i ↦ (site.chart i) '' site.window i
  have compact (i : «ι») : IsCompact (K i) :=
    (site.closed i).isCompact.image_of_continuousOn ((site.chart i).continuousOn.mono (site.inside i))
  have inside (i : «ι») : K i ⊆ (site.chart i).target := by
    rintro _ ⟨p,hp,rfl⟩
    exact (site.chart i).map_source (site.inside i hp)
  have reg (i : «ι») : ContDiffOn ℝ ∞ («G» i) (site.chart i).target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale))).contDiffOn
  obtain ⟨A₀,hA,velocityBound⟩ := exists_compact_coefficient_jet_price K compact «G»
    (fun i x hx ↦ (reg i).contDiffAt ((site.chart i).open_target.mem_nhds (inside i hx))) 1 m
  refine ⟨A₀,hA,?_⟩
  intro i x hx O fit
  have dg := ((reg i).fderiv_of_isOpen (site.chart i).open_target (m := ∞) (by simp)).mono fit
  refine ⟨dg,dg.of_le (by simp),hA,?_⟩
  intro k hk y hy
  have small : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  rw [mem_singleton_iff.mp hy,norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.rpow_nonneg site.positive.le _) small)).trans
    (velocityBound i k hk x hx)

/-- The two local position and projection prices on the same material
node. The slope and reference cap specify the cost of differentiating
the position error on its own width. -/
abbrev SpatialPrimaryPositionRemainders (steps : ℕ) (buffer : Pos) (slope A₀ : ℝ)
    (forward error : ℝ≥0) (T : slot → FixedGaussianSite n M) : Prop :=
    let scale : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let gain := fun a : slot ↦ (dₛ a:ℝ)^2*((dₛ a:ℝ)/buffer)^steps
    ∀ a : slot, ∀ z ∈ (Bnode a).body, ∃ O : Set X, ∃ ell : Pos, ∃ E : ℝ,
      IsOpen O ∧ z ∈ O ∧ O ⊆ (Bnode a).spatialSite.chart.target ∧ site.δ ≤ ell ∧
      ForcingJet (m+1) ell O {z} ((Bnode a).spatialSite.localReal-(T a).localReal) E ∧
      |slope⁻¹| * ((2:ℝ)^(m+1)*A₀*(E/(ell:ℝ))) ≤ gain a*(error:ℝ) ∧
      ∀ v w : X, ForcingJet m scale O {z} ((T a).sourceProjection site.reference site.σ v w)
        (gain a*((forward:ℝ)*‖v‖*‖w‖))

local notation "remainders" => SpatialPrimaryPositionRemainders R A site ν source center radius param target window m

private theorem spatialPrimaryReconstruction_of_reference_velocity (steps : ℕ) (buffer : Pos) (A₀ : ℝ)
    (reference : ∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ O : Set X, IsOpen O → z ∈ O →
      O ⊆ (Bnode a).spatialSite.chart.target →
      ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {z}
        (fderiv ℝ (site.reference ∘ ((Bnode a).spatialSite.chart.symm : X → M))) A₀)
    (forward error : ℝ≥0) (T : slot → FixedGaussianSite n M)
    (chart : ∀ a, (T a).chart = (Bnode a).spatialSite.chart)
    (leaf : remainders steps buffer site.σ A₀ forward error T) :
    Nonempty (rebuild steps buffer (forward+error)) := by
  let scale : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let gain := fun a : slot ↦ (dₛ a:ℝ)^2*((dₛ a:ℝ)/buffer)^steps
  refine ⟨spatialReconstruction_of_priced_projections R A site ν source center radius param target window m
    steps buffer (forward+error) ?_⟩
  intro a z hz v w
  obtain ⟨O,ell,E,op,mem,fit,small,positions,fee,base⟩ := leaf a z hz
  have h := primary_projection_of_position_remainder (Bnode a).spatialSite (T a) (chart a)
    site.reference site.smooth site.σ v w m ell scale small O {z} op (singleton_subset_iff.mpr mem)
    fit A₀ E (gain a*((forward:ℝ)*‖v‖*‖w‖)) (reference a z hz O op mem fit) positions (base v w)
  refine ⟨O,op,mem,h.increase ?_⟩
  have pair := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee (norm_nonneg v)) (norm_nonneg w)
  change gain a*((forward:ℝ)*‖v‖*‖w‖)+_ ≤ gain a*((((forward+error:ℝ≥0):ℝ))*‖v‖*‖w‖)
  rw [NNReal.coe_add]
  calc
    _ = gain a*((forward:ℝ)*‖v‖*‖w‖)+
        (|site.σ⁻¹| * ((2:ℝ)^(m+1)*A₀*(E/(ell:ℝ))))*‖v‖*‖w‖ := by ring
    _ ≤ gain a*((forward:ℝ)*‖v‖*‖w‖)+(gain a*(error:ℝ))*‖v‖*‖w‖ :=
      add_le_add le_rfl pair
    _ = _ := by ring

/-- Add the paid profile remainder to the forward projection at the same
spatial node, with a reference price uniform on the original chart windows. -/
theorem exists_spatialPrimaryReconstruction_of_position_remainders (steps : ℕ) (buffer : Pos) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (forward error : ℝ≥0) (T : slot → FixedGaussianSite n M),
    (∀ a, (T a).chart = (Bnode a).spatialSite.chart) →
    remainders steps buffer site.σ A₀ forward error T →
    Nonempty (rebuild steps buffer (forward+error)) := by
  obtain ⟨A₀,hA,refPrice⟩ := exists_spatial_reference_velocity_price site m
  refine ⟨A₀,hA,?_⟩
  intro forward error T chart leaf
  refine spatialPrimaryReconstruction_of_reference_velocity R A site ν source center radius param target window m
    steps buffer A₀ ?_ forward error T chart leaf
  intro a z hz O _ _ fit
  let «D» := Bnode a
  have hit : z ∈ (site.chart «D».source) '' site.window «D».source :=
    ⟨«D».chart.symm z,«D».window ⟨z,hz,rfl⟩,«D».chart.right_inv («D».target hz)⟩
  exact refPrice «D».source z hit O fit

/-- The chart observation bodies are admissible closed material windows
before the spatial centers, phases and the physical state are selected. -/
def spatialObservedPriceGeometry (atlas : BufferedScalarAtlas «ι» n M) : MixedPriceGeometry atlas :=
  ⟨atlas.observationBody,fun i ↦ (atlas.compact_observationBody i).isClosed,atlas.observationBody_subset_source⟩

/-- These same observed windows carry the partition rows used by the
collared assembly. -/
theorem spatialObservedPriceGeometry_carries (atlas : BufferedScalarAtlas «ι» n M) (i : «ι») :
    tsupport (atlas.part i) ⊆ (spatialObservedPriceGeometry atlas).window i := by
  intro x hx
  have insideChart := atlas.subordinate i hx
  have one : atlas.cutoff i (atlas.chart i x) = 1 :=
    atlas.plateau i x hx (Metric.mem_ball_self atlas.radius_pos)
  exact ⟨atlas.chart i x,subset_tsupport _ (one.trans_ne one_ne_zero),(atlas.chart i).left_inv insideChart⟩

/-- On the original observation bodies, the comparison table of the
reached state pays the velocity of its actual smoothed reference. In
physical units the factor from that velocity cancels the chart scale
in the slope. The remaining division is by the installation slope. -/
theorem PhysicalCorrectionOrderAt.spatialPrimaryReconstruction_of_position_remainders
    {atlas : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks atlas} {c : «ι» → X}
    {s : Pos} {hs : (s:ℝ) ≤ 1} {g : Reference.Draft.Metric n M} {F : M → Y}
    {μ L α ρ : ℝ} {orders : ℕ} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (sampling : PhysicalFeedbackParameters n r)
    (windows : FeedbackMaterialWindows atlas Key)
    (reached : site = reachedMixedPhysicalSite atlas B c s hs g F smooth μ hμ hμ₁ r sampling p windows)
    (std : PhysicalIterationStandard atlas c s hs B.block g F ((s:ℝ)*μ) r p)
    (exp : (B.block r).ε = blockExponent r/2048)
    (held : PhysicalCorrectionOrderAt atlas c s B.block g F μ L α ρ r orders p) (grade : m ≤ orders)
    (observed : ∀ i, windows.geometry.window i ⊆ atlas.observationBody i)
    (steps : ℕ) (buffer : Pos) (forward error : ℝ≥0) (T : slot → FixedGaussianSite n M)
    (chart : ∀ a, (T a).chart = (Bnode a).spatialSite.chart)
    (leaf : remainders steps buffer μ (max 1 L) forward error T) :
    Nonempty (rebuild steps buffer (forward+error)) := by
  subst site
  let site : Site := reachedMixedPhysicalSite atlas B c s hs g F smooth μ hμ hμ₁ r sampling p windows
  let w := p.width*p.amplitude^(B.block r).ε
  have wpos : 0 < w := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have wsmall : w ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (B.block r).ε_pos.le)
  have width : site.δ ≤ w := by
    change p.amplitude^(blockExponent r+2*sampling.β) ≤ p.amplitude^p.incomingExponent*p.amplitude^(B.block r).ε
    rw [← Real.rpow_add p.positive]
    apply Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le
    linarith only [std.feedback_margin exp,physicalFeedbackMargin_pos r,blockExponent_pos r,sampling.beta_pos]
  refine spatialPrimaryReconstruction_of_reference_velocity R A site ν source center radius param target window m
    steps buffer ((s:ℝ)*max 1 L) ?_ forward error T chart ?_
  · intro a z hz O op mem fit
    let ownerCell := (index₁ a).1
    let «D» := A.material site (source ownerCell) (param ownerCell (node₁ a))
      (center ownerCell) (radius ownerCell)
      (⟨site.amplitude^ν, Real.rpow_pos_of_pos site.positive _⟩ : Pos)
      (target ownerCell) (window ownerCell)
    let i := «D».source
    have obs : z ∈ site.obs i := by
      obtain ⟨x,hx,eq⟩ := observed i («D».window ⟨z,hz,rfl⟩)
      have insideChart : c i+(s:ℝ) • z ∈ (atlas.chart i).target := «D».target hz
      change (atlas.chart i).symm x = (atlas.chart i).symm (c i+(s:ℝ) • z) at eq
      have pt := congrArg (atlas.chart i) eq
      rw [(atlas.chart i).right_inv (atlas.supportCutoff i hx),(atlas.chart i).right_inv insideChart] at pt
      change z ∈ tsupport (nativeOuterCutoff (atlas.cutoff i) (c i) s)
      rw [nativeOuterCutoff_tsupport]
      change c i + (s:ℝ) • z ∈ tsupport (atlas.cutoff i)
      rwa [← pt]
    let «G» := site.reference ∘ ((site.chart i).symm : X → M)
    let H := site.«G» ∘ ((site.chart i).symm : X → M)
    have reg : ContDiffOn ℝ ∞ «G» (site.chart i).target :=
      (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (atlas.smoothChart i) (c i) s))).contDiffOn
    have hreg : ContDiffOn ℝ ∞ H (site.chart i).target := reg.const_smul (s:ℝ)⁻¹
    have rows := held.global_comparison_jets hs i z obs
    have native : ForcingJet m ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩ O {z}
        (fderiv ℝ H) (max 1 L) := by
      have dg := (hreg.fderiv_of_isOpen (site.chart i).open_target (m := ∞) (by simp)).mono fit
      refine ⟨dg,dg.of_le (by simp),zero_le_one.trans (le_max_left _ _),?_⟩
      intro k hk y hy
      rw [mem_singleton_iff.mp hy,norm_iteratedFDeriv_fderiv]
      by_cases low : k ≤ 2
      · have paid : ‖iteratedFDeriv ℝ (k+1) H z‖ ≤ L := rows.2.1 (k+1) (by omega) (by omega)
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (Real.rpow_nonneg site.positive.le _) (width.trans wsmall))).trans
          (paid.trans (le_max_right _ _))
      · have high : w^(k-1)*‖iteratedFDeriv ℝ (k+1) H z‖ ≤ 1 := by
          have paid := rows.2.2 (k+1) (by omega) (by omega)
          rw [show k+1-2 = k-1 by omega] at paid
          exact paid
        have smaller := (pow_le_pow_left₀ (Real.rpow_nonneg site.positive.le _) width k).trans
          (pow_le_pow_of_le_one wpos.le wsmall (Nat.sub_le k 1))
        exact (mul_le_mul_of_nonneg_right smaller (norm_nonneg _)).trans (high.trans (le_max_left _ _))
    have same : «G» = fun y ↦ (s:ℝ) • H y := by
      funext y
      change «G» y = (s:ℝ) • ((s:ℝ)⁻¹ • «G» y)
      rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
    have scaled := ForcingJet.scale op (singleton_subset_iff.mpr mem) (s:ℝ) native
    rw [abs_of_pos s.property] at scaled
    apply ForcingJet.congr op (singleton_subset_iff.mpr mem) scaled
    intro y hy
    change fderiv ℝ «G» y = (s:ℝ) • fderiv ℝ H y
    rw [same]
    exact (((hreg.contDiffAt ((site.chart i).open_target.mem_nhds (fit hy))).differentiableAt
      (by simp)).hasFDerivAt.const_smul (s:ℝ)).fderiv
  · intro a z hz
    obtain ⟨O,ell,E,op,mem,fit,small,positions,fee,base⟩ := leaf a z hz
    refine ⟨O,ell,E,op,mem,fit,small,positions,?_,base⟩
    apply le_trans (le_of_eq ?_) fee
    change |((s:ℝ)*μ)⁻¹| * ((2:ℝ)^(m+1)*((s:ℝ)*max 1 L)*(E/(ell:ℝ))) =
      |μ⁻¹| * ((2:ℝ)^(m+1)*max 1 L*(E/(ell:ℝ)))
    simp only [mul_inv_rev,abs_mul,abs_inv,abs_of_pos s.property,abs_of_pos hμ]
    field_simp [s.property.ne',hμ.ne',ell.property.ne'] <;> ring

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 in
open scoped Matrix ComplexOrder Classical in
/-- Assemble the actual nodes' unit-slope singleton prices. The raw shape
budgets, the angular bounds and the number of equations determine the price
before any coframe or observer is supplied. -/
theorem exists_spatialPrimaryReconstruction_of_cut_prices (steps L : ℕ) (buffer : Pos)
    (g C₁ B₁ c cut C₀ P Q amp V wCap : ℝ) (hg : 0 < g) (hC : 0 ≤ C₁) (hB : 0 ≤ B₁)
    (hc : 0 < c) (hcut : 0 ≤ cut) (h₀ : 0 ≤ C₀) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hAmp : 0 ≤ amp) (hV : 1 ≤ V) (number : ℕ) (pair : ℝ≥0)
    (slots : ∀ v w : X, ‖j.symm (symmetricSquareProduct X v w)‖ ≤ (pair:ℝ)*‖v‖*‖w‖) :
    ∃ E₀ : ℝ≥0, ∀ (H : slot → Matrix (Fin n) (Fin n) ℂ) (ξ : slot → StrongDual ℝ X)
      (symm : ∀ a, (H a).transpose = H a) (pos : ∀ a, (phaseImaginaryWeight (H a)).PosDef)
      (innerCut : slot → X → ℝ) (C₂ P₂ Q₂ A₂ : slot → ℝ),
      let W := fun a ↦ physicalCoframe (H a) (symm a) (pos a)
      let H' := fun a ↦ whitenedHessian (H a)
      let ξ' := fun a ↦ (ξ a).comp (W a).symm.toContinuousLinearMap
      let scale : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
      let ρ := site.amplitude^ν
      (∀ a y, g*‖y‖^2 ≤ primaryDamping (H a) y) →
      (∀ a, 1+‖ξ' a‖+2*‖primaryHessian (H' a)‖ ≤ V ∧ ‖(W a).toContinuousLinearMap‖ ≤ wCap) →
      (∀ a, C₂ a ∈ Icc 0 C₀ ∧ P₂ a ∈ Icc 0 P ∧ Q₂ a ∈ Icc 0 Q ∧ A₂ a ∈ Icc 0 amp) →
      ρ ∈ Icc (0:ℝ) 1 →
      (∀ a, (dₛ a:ℝ) ≤ 1 ∧ site.δ ≤ (dₛ a:ℝ)^2 ∧ ρ^(L+1) ≤ ((dₛ a:ℝ)/buffer)^steps) →
      (∀ a : slot, ∀ z ∈ (Bnode a).body, ∀ v w : X, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        let live := ρ • primaryOffset (Bnode a).center (dₛ a) z ∈ tsupport (innerCut a)
        let fee := cutSiteMetricFee m steps L (3*steps+1) (steps+1) j 1 (W a) (H' a) (ξ' a)
          (Bnode a).center z scale (dₛ a) buffer ρ C₁ B₁ c cut (C₂ a) (P₂ a) (Q₂ a) (A₂ a)
          false v w number
        ForcingJet m scale O {z} ((Bnode a).spatialSite.sourceProjection site.reference site.σ v w)
          (if live then fee else 0)) →
      Nonempty (rebuild steps buffer E₀) := by
  classical
  obtain ⟨E₀,price⟩ := exists_uniform_divided_cut_price m steps L j g C₁ B₁ c cut C₀ P Q amp V wCap
    hg hC hB hc hcut h₀ hP hQ hAmp hV number pair slots
  refine ⟨E₀,?_⟩
  intro H ξ symm pos innerCut C₂ P₂ Q₂ A₂ W H' ξ' scale ρ damp geometry raw hr widths leaf
  refine ⟨spatialReconstruction_of_priced_projections R A site ν source center radius param target window m
    steps buffer E₀ ?_⟩
  intro a z hz v w
  obtain ⟨O,op,mem,jet⟩ := leaf a z hz v w
  have bound := price (H a) (symm a) (pos a) (ξ a) (damp a) (geometry a).1 (geometry a).2
    (C₂ a) (raw a).1 (P₂ a) (raw a).2.1 (Q₂ a) (raw a).2.2.1 (A₂ a) (raw a).2.2.2
    (Bnode a).center z scale (dₛ a) buffer (widths a).1 (widths a).2.1 ρ hr (widths a).2.2 v w
  refine ⟨O,op,mem,jet.increase ?_⟩
  split
  · exact bound
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (dₛ a).property.le buffer.property.le) _))
      (mul_nonneg (mul_nonneg E₀.property (norm_nonneg _)) (norm_nonneg _))

/-- At both installed bands the elected positive cutoff exponent pays one
order for every node and every subsequent buffer of size at most one. -/
theorem spatialCollared_cutoff_order (sampling : PhysicalFeedbackParameters n r) (steps : ℕ) :
    ∃ L : ℕ, ∀ x : C → ℝ,
      (∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c))) →
      (∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*sampling.β) →
      site.exponent = blockExponent r+2*sampling.β →
      site.amplitude^sampling.β ∈ Icc (0:ℝ) 1 ∧ ∀ b : Pos, (b:ℝ) ≤ 1 →
      ∀ c, (radius c:ℝ) ≤ 1 ∧ site.δ ≤ (radius c:ℝ)^2 ∧
        (site.amplitude^sampling.β)^(L+1) ≤ ((radius c:ℝ)/b)^steps := by
  obtain ⟨L,paid⟩ := exists_fixedGaussian_cutoff_order (blockExponent r) sampling.β sampling.β
    sampling.beta_pos steps
  refine ⟨L,?_⟩
  intro x radii bands width
  refine ⟨⟨(Real.rpow_pos_of_pos site.positive _).le,
    Real.rpow_le_one site.positive.le site.small sampling.beta_pos.le⟩,?_⟩
  intro b hb c
  have lower : blockExponent r ≤ x c := by
    rcases bands c with eq | eq <;> rw [eq] <;> linarith only [sampling.beta_pos]
  have upper : x c ≤ blockExponent r+2*sampling.β := by
    rcases bands c with eq | eq <;> rw [eq] <;> linarith only [sampling.beta_pos]
  rw [radii]
  refine ⟨(Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
    ((blockExponent_pos r).le.trans lower))).trans (by norm_num),?_,
    paid site.positive site.small upper b.property hb⟩
  change site.amplitude^site.exponent ≤ (Real.sqrt (site.amplitude^(x c)))^2
  rw [width,Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small upper

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.Phase1 in
/-- Reconstruct the primary row on each selected spatial and angular node
from its finite covector expansion. The common price only charges the
coefficients above the vanishing order and the kernel argument bound. -/
def spatialPrimaryReconstruction_of_kernel_covectors {k : ℕ}
    (α : ℝ) (length steps : ℕ) (buffer : Pos) (price : Fin length → ℝ≥0) (K : ℝ≥0)
    (Ω : slot → Set X) (op : ∀ a, IsOpen (Ω a)) (C₀ : slot → X → X)
    (terms : slot → Fin length → X → X)
    (frame : slot → X → E k →L[ℝ] Y) (strength : slot → X → E k →L[ℝ] E k) :
    let «D» := fun a : slot ↦ (Bnode a).spatialSite
    let t := fun a : slot ↦ (dₛ a : ℝ)/buffer
    let «G» := fun a : slot ↦ site.reference ∘ ((«D» a).chart.symm : X → M)
    let B := fun a : slot ↦ physicalMaterialShapeRow j site.σ («G» a) (frame a) (strength a)
    let arg := fun a : slot ↦ primaryKernelArgument j (B a)
    let coeff := fun (a : slot) (l : Fin length) (x : X) ↦
      (2 : ℝ) • homogeneousStress j («G» a) (terms a l) x
    let scale : Pos := ⟨site.δ, Real.rpow_pos_of_pos site.positive _⟩
    let fee : ℝ≥0 := 2^m * (∑ l ∈ primaryHighCoefficients length steps, price l) * K
    (∀ a, (dₛ a : ℝ) ≤ buffer) → (∀ a, (Bnode a).body ⊆ Ω a) →
    (∀ a, Ω a ⊆ («D» a).chart.target) →
    (∀ a, PhysicalShapeRowSource site.σ α («G» a) (frame a) (strength a) (Ω a)) →
    (∀ a x, x ∈ Ω a → Injective (fderiv ℝ («G» a) x)) →
    (∀ a, ContDiffOn ℝ ∞ (frame a) (Ω a)) →
    (∀ a, ContDiffOn ℝ ∞ (strength a) (Ω a)) →
    (∀ a x, x ∈ Ω a → ∀ z : E k, frame a x (strength a x z) ∈ (LinearMap.range (fderiv ℝ («G» a) x).toLinearMap)ᗮ) →
    (∀ a, EqOn («D» a).localReal (reconstructedPosition j site.σ («G» a) (C₀ a) (frame a) (strength a)) (Ω a)) →
    (∀ a l, ContDiffOn ℝ ∞ (terms a l) (Ω a)) →
    (∀ a, EqOn (C₀ a) (fun x ↦ ∑ l, ((dₛ a : ℝ)^2*(t a)^l.val) • terms a l x) (Ω a)) →
    (∀ a l, l.val < steps → ∀ x ∈ Ω a, ∀ v w, coeff a l x (arg a v w x) = 0) →
    (∀ a l, steps ≤ l.val → ForcingJet m scale (Ω a) (Bnode a).body (coeff a l) (price l)) →
    (∀ a v w, ForcingJet m scale (Ω a) (Bnode a).body (arg a v w) ((K : ℝ)*(‖v‖*‖w‖))) →
    rebuild steps buffer fee := by
  intro «D» t «G» B arg coeff scale fee narrow containsBody chart physical imm hf hs normal same smooth poly low high kernel
  have nonzero : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hc (a : slot) : ContDiffOn ℝ ∞ (C₀ a) (Ω a) := by
    refine ContDiffOn.congr ?_ (poly a)
    exact ContDiffOn.sum (s := Finset.univ) (fun l _ ↦ (smooth a l).const_smul _)
  have rows (a : slot) := placed_primary_projection_of_kernel_coefficients («D» a) site.reference site.smooth j
    site.σ α nonzero (C₀ a) (frame a) (strength a) (Ω a) (op a) (containsBody a) (chart a)
    length steps m buffer scale (narrow a) (coeff a) price K (physical a) (imm a) (hc a) (hf a) (hs a)
    (normal a) (same a) (fun _ hx ↦ primaryStress_of_finite_covector j («G» a) (C₀ a) length
      ((dₛ a : ℝ)^2) (t a) (terms a) (Ω a) (op a) (smooth a) (poly a) hx) (low a) (high a) (kernel a)
  refine ⟨fun a ↦ primaryFiniteKernelRow (coeff a) (arg a) steps (t a), fun a ↦ (rows a).1,
    fun a ↦ (rows a).2.1, ?_⟩
  intro a z hz l hl v w
  have paid := (rows a).2.2 z hz l hl v w
  simp [fee] at paid ⊢
  exact paid

local notation "buffer" => (⟨p.width*p.amplitude^(blocks r).ε,
  mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)⟩ : Pos)
local notation "nativeFee" => packetTransitionPrice (site.transition maxOrder) maxOrder*
  spatialPrimaryNativePrice maxOrder freq (A.positionPrice (maxOrder+1))
local notation "errorFee" => gaussianProjectionFactor site.atlas site.window site.closed site.inside m

/-- Reprice the position jet at its elected collared node. The two copies
of the radius square are available before passing to the strain estimate. -/
theorem PhysicalIterationStandard.spatialCollared_taylor_position_jet
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (steps Q : ℕ) (order : steps + spatialTaylorSquareReserve (P₁) ≤ Q+1)
    (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (a : slot) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {ell : Pos} {O Z : Set X} {f : X → V} {E : ℝ≥0}
    (jet : ForcingJet k ell O Z f ((E:ℝ)*((dₛ a:ℝ)^2*((dₛ a:ℝ)/buffer)^(Q+1)))) :
    ForcingJet k ell O Z f ((E:ℝ)*((dₛ a:ℝ)^4*((dₛ a:ℝ)/buffer)^steps)) := by
  apply jet.increase
  apply mul_le_mul_of_nonneg_left _ E.property
  rw [radii,same]
  exact (std.spatialCollared_taylor_square exp (P₁) steps Q order (bands (index₁ a).1)).2

#print axioms PhysicalIterationStandard.spatialCollared_taylor_position_jet

include owners unique in
/-- Construct the exact sampled costs used at the collared stage
from the physical reconstruction at the attained state. The chart
support and profile price of every Gaussian mark come from the
original menu rather than a separately supplied native table. -/
def PhysicalIterationStandard.spatialCollaredPrimaryCosts
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (width : site.exponent = blockExponent r+2*(P₁).β)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (originalRadius : ∀ y ∈ tsupport A.cutoff, ∀ t, |y t| ≤ (haloPrice:ℝ))
    (originEq : ∀ c, center c = nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c))
    (meshEq : ∀ c, (mesh (tag c):ℝ) = (radius c:ℝ)*site.amplitude^δ)
    (S₀ : ℕ) (depth : d₁+1 ≤ S₀) (E : ℝ≥0) (rows : rebuild S₀ buffer E) :
    SampledPrimaryCosts cells₁ law₁ id rawField₁ chosenWave₁ L₁ m d₁ (Gains*nativeFee) (Gains*(errorFee*E)) := by
  classical
  let tr (b : «ι») (z : X) (w : Tag) : Fin n → ℝ :=
    (mesh w:ℝ)⁻¹ • (site.chart (owner w) ((site.chart b).symm z)-gridOrigin w)
  have sharp := spatialCollared_lattice_halo (n := n) A site ν δ center radius haloPrice tag gridOrigin mesh latticeIndex
    originalRadius originEq meshEq
  have live (b : «ι») (z : X) (_ : z ∈ site.obs b) (a : slot)
      (ha : a ∈ activeIntegerPacketModes site.chart (fun a : slot ↦ (Bnode a).source) (fun a ↦ (Bnode a).body) b z) :
      ∀ i, |tr b z (tag (index₁ a).1) i-(latticeIndex (index₁ a).1 i:ℝ)| ≤ (haloPrice:ℝ)*site.amplitude^(-(δ+ν)) := by
    let c := (index₁ a).1
    obtain ⟨y,hy,eq⟩ := (Finset.mem_filter.mp ha).2
    have coordinate : site.chart (owner (tag c)) ((site.chart b).symm z) = y := by
      rw [← owners c,← eq]
      exact (site.chart (source c)).right_inv (target c hy)
    change ∀ i, |((mesh (tag c):ℝ)⁻¹ • (site.chart (owner (tag c)) ((site.chart b).symm z)-gridOrigin (tag c))) i
      - (latticeIndex c i:ℝ)| ≤ _
    rw [coordinate]
    exact primaryGrid_coordinate_bound _ _ _ _ (sharp c y hy)
  let native (a : slot) := A.sampled site (source (index₁ a).1) (param (index₁ a).1 (node₁ a))
    (center (index₁ a).1) (dₛ a) ρ₁ (target (index₁ a).1) (window (index₁ a).1) (members _ _)
    (Real.rpow_le_one site.positive.le site.small hν) maxOrder
  have lower (c : C) : blockExponent r ≤ x c := by
    rcases bands c with eq | eq <;> rw [eq] <;> linarith only [(P₁).beta_pos]
  have coarse (a : slot) : (dₛ a:ℝ) ≤ 1 := by
    rw [radii]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small ((blockExponent_pos r).le.trans (lower _)))).trans (by norm_num)
  have band (a : slot) : site.δ ≤ chosenWave₁ a := by
    change site.amplitude^site.exponent ≤ (radius (index₁ a).1:ℝ)^2
    rw [radii,Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    rw [width]
    rcases bands (index₁ a).1 with eq | eq <;> rw [eq] <;> linarith only [(P₁).beta_pos]
  have ratio (a : slot) : (dₛ a:ℝ)/buffer ≤ site.amplitude^(physicalFeedbackMargin r) := by
    rw [radii,same]
    exact (std.spatialPrimary_ratio exp (lower _)).1
  let purchased := spatialPrimaryCosts_of_reconstruction site R D₁ intensity m d₁ r S₀ depth δ ν hδ hν reserve
    tag latticeIndex unique tr haloPrice atom freq (A.positionPrice (maxOrder+1)) E
    (fun a ↦ intensities _ _) live native (fun _ ↦ le_rfl) (fun a ↦ directions _ _) coarse band buffer ratio
    rows.row rows.identity rows.regular rows.price
  exact ⟨purchased.value,purchased.error,purchased.wave_ne,purchased.native,purchased.homogeneous,purchased.movement,purchased.comparison⟩

/-- The actual growing-profile lattice has the overlap bought by the
mixed-stage ledger as soon as the sum of its grid and tail exponents
fits that ledger. No second cover of the selected Gaussian is used. -/
theorem spatialCollared_paid_halo
    (originalRadius : ∀ y ∈ tsupport A.cutoff, ∀ t, |y t| ≤ (haloPrice:ℝ))
    (originEq : ∀ c, center c = nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c))
    (meshEq : ∀ c, (mesh (tag c):ℝ) = (radius c:ℝ)*site.amplitude^δ)
    (loss : δ+ν ≤ (overlapLoss:ℝ)*(τ₁:ℝ)) (c : C) (y : X) (hy : y ∈ body₁ c) (k : Fin n) :
    |(y-nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c)) k| ≤
      (mesh (tag c):ℝ)*((haloPrice:ℝ)*site.amplitude^(-(overlapLoss:ℝ)*(τ₁:ℝ))) := by
  apply (spatialCollared_lattice_halo A site ν δ center radius haloPrice tag gridOrigin mesh latticeIndex
    originalRadius originEq meshEq c y hy k).trans
  apply mul_le_mul_of_nonneg_left _ (mesh _).2.le
  apply mul_le_mul_of_nonneg_left _ haloPrice.property
  exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [loss])

include owners unique in
/-- The reconstruction rows and the original compact cutoff purchase
the very costs and halo read by all three solves. The resulting
implication starts with the numerical block allocation, then chooses
one mesh before any center observation or selected material word. -/
def PhysicalIterationStandard.spatialCollaredQuarticFromReconstruction
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap)
    (width : site.exponent = blockExponent r+2*(P₁).β) (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (loss : δ+ν ≤ (overlapLoss:ℝ)*(τ₁:ℝ))
    (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (originalRadius : ∀ y ∈ tsupport A.cutoff, ∀ t, |y t| ≤ (haloPrice:ℝ))
    (originEq : ∀ c, center c = nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c))
    (meshEq : ∀ c, (mesh (tag c):ℝ) = (radius c:ℝ)*site.amplitude^δ)
    (S₀ : ℕ) (depth : d₁+1 ≤ S₀) (E : ℝ≥0) (rows : rebuild S₀ buffer E)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Q : PencilStressCoordinates n →ₗ[ℝ] T) (block : TransferBlock) :=
  let paid := PhysicalIterationStandard.spatialCollaredPrimaryCosts (q := q)
    R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse cost
    haloPrice overlapLoss atom freq tag owner owners gridOrigin mesh latticeIndex unique std
    same exp width hν hδ reserve x radii bands members intensities directions originalRadius originEq meshEq S₀ depth E rows
  let overlap := spatialCollared_paid_halo (q := q) (N := N) A site ν δ center radius j β u r m inverse cost
    haloPrice overlapLoss atom freq tag gridOrigin mesh latticeIndex originalRadius originEq meshEq loss
  PhysicalIterationStandard.exists_spatial_collared_quartic (q := q) R A site ν δ source center radius param target window
    intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq paid tag owner owners
    gridOrigin mesh latticeIndex unique overlap P kernels det H Q std same exp one charged small width carry
    hν hδ x radii bands members intensities directions phaseFees block

include owners unique in
/-- Return the four actual component fields paid by the original reconstruction and compact cutoff. -/
def PhysicalIterationStandard.spatialCollaredComponentsFromReconstruction
    (std : PhysicalIterationStandard site.atlas site.center site.scale site.smallScale blocks metric Fstar σ r p)
    (same : site.amplitude = p.amplitude) (exp : (blocks r).ε = blockExponent r/2048)
    (one : ∀ i, 1 ≤ det i) (charged : ∀ i, 2*(det i:ℝ) ≤ ((raw₁).det i:ℝ)) (small : site.amplitude ≤ cap)
    (width : site.exponent = blockExponent r+2*(P₁).β) (carry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (reserve : spatialPrimaryLoss n δ ν ≤ 1/40)
    (loss : δ+ν ≤ (overlapLoss:ℝ)*(τ₁:ℝ))
    (x : C → ℝ) (radii : ∀ c, (radius c:ℝ) = Real.sqrt (site.amplitude^(x c)))
    (bands : ∀ c, x c = blockExponent r ∨ x c = blockExponent r+2*(P₁).β)
    (members : ∀ c l, param c ((R c).node l) ∈ A.parameters)
    (intensities : ∀ c l, intensity c ((R c).node l) ≤ (atom:ℝ)^2)
    (directions : ∀ c l, ‖(A.mark (param c ((R c).node l))).frequency‖ ≤ freq)
    (originalRadius : ∀ y ∈ tsupport A.cutoff, ∀ t, |y t| ≤ (haloPrice:ℝ))
    (originEq : ∀ c, center c = nativeGridCenter (gridOrigin (tag c)) (mesh (tag c)) (latticeIndex c))
    (meshEq : ∀ c, (mesh (tag c):ℝ) = (radius c:ℝ)*site.amplitude^δ)
    (S₀ : ℕ) (depth : d₁+1 ≤ S₀) (E : ℝ≥0) (rows : rebuild S₀ buffer E)
    (phaseFees : ∀ t : Fin 3, (freq:ℝ)*tr₀ t ≤ (inverse t).phase ∧ (freq:ℝ)*(tr₀ t)^2 ≤ (kernels t).hessian ∧
      (freq:ℝ)*(tr₀ t)^(ord t+1) ≤ (inverse t).phaseJet ∧ 4*((inverse t).phase:ℝ)+1 ≤ (kernels t).angles)
    (H : PencilStressCoordinates n →ₗ[ℝ] (Fin (verticalSlotCount n) → ℝ))
    (Q : PencilStressCoordinates n →ₗ[ℝ] T) (block : TransferBlock) :=
  let paid := PhysicalIterationStandard.spatialCollaredPrimaryCosts (q := q)
    R A site ν δ source center radius param target window intensity other oldWave j β u r m inverse cost
    haloPrice overlapLoss atom freq tag owner owners gridOrigin mesh latticeIndex unique std
    same exp width hν hδ reserve x radii bands members intensities directions originalRadius originEq meshEq S₀ depth E rows
  let overlap := spatialCollared_paid_halo (q := q) (N := N) A site ν δ center radius j β u r m inverse cost
    haloPrice overlapLoss atom freq tag gridOrigin mesh latticeIndex originalRadius originEq meshEq loss
  PhysicalIterationStandard.exists_selected_spatial_collared_components (q := q) R A site ν δ source center radius param target window
    intensity other oldWave j β u r m inverse cost haloPrice overlapLoss atom freq paid tag owner owners
    gridOrigin mesh latticeIndex unique overlap P kernels det H Q std same exp one charged small width carry
    hν hδ x radii bands members intensities directions phaseFees block


end GrowingLattice

section StrainResidual

/-- A moving stress test can be priced on one fixed basis. Only its real
coordinates and the values at the fixed tests are differentiated. -/
theorem ForcingJet.moving_complex_test
    {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype I]
    (basis : Module.Basis I ℝ V) (row : X → V →ₗ[ℝ] ℂ) (test : X → V)
    {J : ℕ} {width : Pos} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {C : ℝ} {fee : I → ℝ} (moving : ForcingJet J width Ω Z test C)
    (fixed : ∀ i, ForcingJet J width Ω Z (fun y ↦ row y (basis i)) (fee i)) :
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    ForcingJet J width Ω Z (fun y ↦ row y (test y))
      (∑ i, (2:ℝ)^J * (‖read i‖ * C) * fee i) := by
  classical
  intro read
  let component := fun i y ↦ read i (test y) * row y (basis i)
  have paid (i : I) : ForcingJet J width Ω Z (component i)
      ((2:ℝ)^J * (‖read i‖ * C) * fee i) :=
    ForcingJet.bilinear op inside (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (ForcingJet.linear op inside (read i) moving) (fixed i)
  have total := ForcingJet.sum op inside Finset.univ component
    (fun i ↦ (2:ℝ)^J * (‖read i‖ * C) * fee i) (fun i _ ↦ paid i)
  apply ForcingJet.congr op inside total
  intro y _
  have h := congrArg (row y) (basis.sum_repr (test y))
  rw [map_sum] at h
  simp only [map_smul, Complex.real_smul] at h
  exact h.symm

#print axioms ForcingJet.moving_complex_test

/-- A nonzero carrier can be demodulated after solving the physical
equation. Its real error is exactly the real strain defect. -/
private theorem demodulated_strain_identity (σ w r s : ℝ) (c p : ℂ)
    (hσ : σ ≠ 0) (hw : w ≠ 0) (hc : c ≠ 0) :
    let z := (r : ℂ) + Complex.I * (s : ℂ)
    let t := (w : ℂ)⁻¹ * ((σ : ℂ)⁻¹ * (c⁻¹ * z) - p)
    c⁻¹ * z = (σ : ℂ) * (p + (w : ℂ) * t) ∧
      w * (c * t).re = σ⁻¹ * r - (c * p).re := by
  intro z t
  have hs : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
  have hp : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have wt : (w : ℂ) * t = (σ : ℂ)⁻¹ * (c⁻¹ * z) - p := by
    dsimp only [t]
    rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  constructor
  · rw [wt, add_comm p, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  · have eq : (w : ℂ) * (c * t) = ((σ⁻¹ : ℝ) : ℂ) * z - c * p := by
      rw [mul_left_comm, wt, mul_sub, Complex.ofReal_inv,
        mul_left_comm c, ← mul_assoc c, mul_inv_cancel₀ hc, one_mul]
    simpa [z, Complex.mul_re] using congrArg Complex.re eq

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- Construct the transport term of a placed mode directly from the
physical variation. This works for a pure return with singular pencil
as well as for a mixed carrier. The jet is charged only once. -/
theorem QuarticModeGerm.of_strain_defect (V : QuarticModeField n M) (F : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (e : OpenPartialHomeomorph M X) (a d z : X)
    (k : ℕ) (σ δ w fee : ℝ) (carrier principal : X → ℂ)
    (hσ : σ ≠ 0) (hw : w ≠ 0) (hc : ∀ y, carrier y ≠ 0)
    (jet : QuarticComponentJet (fun y ↦
      quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y -
        (carrier y * principal y).re) z k δ fee) :
    Nonempty (QuarticModeGerm V F e a d z k σ δ w fee carrier principal) := by
  let first (U : M → Y) (y : X) := deriv (fun t : ℝ ↦ quarticPacketComponent e a d
    (inducedMetric (I := IM) (fun x ↦ F x + t • U x)) y) 0
  let total (y : X) := (first V.realField y : ℂ) + Complex.I * (first V.imagField y : ℂ)
  let transport (y : X) :=
    (w : ℂ)⁻¹ * ((σ : ℂ)⁻¹ * ((carrier y)⁻¹ * total y) - principal y)
  have read (y : X) := demodulated_strain_identity σ w (first V.realField y)
    (first V.imagField y) (carrier y) (principal y) hσ hw (hc y)
  have realPart (y : X) : σ⁻¹ * first V.realField y =
      quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y := by
    dsimp only [first, quarticPacketComponent, chartBilinCoefficient, materialTensorComponent]
    rw [deriv_actual_metric_path F V.realField hF V.realSmooth] <;> rfl
  have same : (fun y ↦ w * (carrier y * transport y).re) =
      (fun y ↦ quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y -
        (carrier y * principal y).re) := by
    funext y
    exact (read y).2.trans (congrArg (fun t : ℝ ↦ t - (carrier y * principal y).re) (realPart y))
  have paid : QuarticComponentJet (fun y ↦ w * (carrier y * transport y).re) z k δ fee :=
    same.symm ▸ jet
  exact ⟨⟨transport,paid,fun y _ ↦ hc y,fun y _ ↦ (read y).1⟩⟩

#print axioms QuarticModeGerm.of_strain_defect

/-- Extract the paid real defect on the very same window.  No
nonvanishing wavelength or regularity of the imaginary field is needed
in this direction. -/
theorem QuarticModeGerm.strain_defect {V : QuarticModeField n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {a d z : X} {k : ℕ} {σ δ w fee : ℝ}
    {carrier principal : X → ℂ}
    (g : QuarticModeGerm V F e a d z k σ δ w fee carrier principal)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hσ : σ ≠ 0) :
    Nonempty (QuarticComponentJet (fun y ↦
      quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y -
        (carrier y * principal y).re) z k δ fee) := by
  let first (U : M → Y) (y : X) := deriv (fun t : ℝ ↦ quarticPacketComponent e a d
    (inducedMetric (I := IM) (fun x ↦ F x + t • U x)) y) 0
  have same : EqOn (fun y ↦
      quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y -
        (carrier y * principal y).re)
      (fun y ↦ w * (carrier y * g.transport y).re) g.jet.window := by
    intro y hy
    let Z := (first V.realField y : ℂ) + Complex.I * (first V.imagField y : ℂ)
    have dem : (carrier y)⁻¹ * Z =
        (σ : ℂ) * (principal y + (w : ℂ) * g.transport y) := g.demodulated y hy
    have eq : ((σ⁻¹ : ℝ) : ℂ) * Z - carrier y * principal y =
        (w : ℂ) * (carrier y * g.transport y) := by
      have hs : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      have scale : (σ : ℂ)⁻¹ * ((carrier y)⁻¹ * Z) =
          principal y + (w : ℂ) * g.transport y := by
        rw [dem,← mul_assoc,inv_mul_cancel₀ hs,one_mul]
      rw [Complex.ofReal_inv]
      calc
        _ = carrier y * ((σ : ℂ)⁻¹ * ((carrier y)⁻¹ * Z)) - carrier y * principal y := by
          rw [mul_left_comm (carrier y),← mul_assoc (carrier y),mul_inv_cancel₀ (g.nonzero y hy),one_mul]
        _ = _ := by rw [scale]; ring
    have realPart : σ⁻¹ * first V.realField y =
        quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y := by
      dsimp only [first, quarticPacketComponent, chartBilinCoefficient, materialTensorComponent]
      rw [deriv_actual_metric_path F V.realField hF V.realSmooth] <;> rfl
    change quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y -
      (carrier y * principal y).re = w * (carrier y * g.transport y).re
    rw [← realPart]
    simpa only [Z, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero] using congrArg Complex.re eq
  refine ⟨⟨g.jet.window,g.jet.isOpen,g.jet.mem,?_,?_⟩⟩
  · exact g.jet.reg.congr_of_mem (fun _ hy ↦ same hy) g.jet.mem
  · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k g.jet.mem]
    exact g.jet.bound

/-- At any index, including a pure harmonic, the original modal contract
is equivalent to an estimate on the real strain minus the realized
principal.  Both sides retain exactly the same field and fees. -/
theorem QuarticComponentData.modeReady_iff_strain_defect {«ι» : Type*} {N : ℕ}
    («D» : QuarticComponentData n «ι» N) (chart : «ι» → OpenPartialHomeomorph M X)
    (observe : «ι» → Set X) (F : M → Y) (σ δ : ℝ) (m : ℕ) (j : Fin N)
    (V : QuarticModeField n M) (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hσ : σ ≠ 0) (hw : «D».wavelength j ≠ 0) (hc : ∀ b y, «D».carrier b j y ≠ 0) :
    «D».ModeReady chart observe F σ δ m j V ↔
      ∀ b, ∀ z ∈ observe b, NativePacketBound (chart b) z (m+2) δ V.realField («D».packetValue b z j) ∧
      ∀ k ≤ m, ∀ a d, Nonempty (QuarticComponentJet (fun y ↦
        quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F V.realField) y -
          («D».carrier b j y * «D».principal b j a d y).re) z k δ
            («D».packetError b z k j * (‖a‖*‖d‖))) := by
  constructor
  · intro mode b z hz
    refine ⟨(mode b z hz).1,?_⟩
    intro k hk a d
    obtain ⟨g⟩ := (mode b z hz).2 k hk a d
    exact g.strain_defect hF hσ
  · intro paid b z hz
    refine ⟨(paid b z hz).1,?_⟩
    intro k hk a d
    obtain ⟨jet⟩ := (paid b z hz).2 k hk a d
    exact QuarticModeGerm.of_strain_defect V F hF (chart b) a d z k σ δ _ _ _ _ hσ hw (hc b) jet

/-- Transfer a solved local mode into a differently indexed table. Only
the real principal product must agree near each observation. In particular
a doubled representation can be returned to its original harmonic
without identifying the wavelengths, phases or imaginary principals. -/
theorem QuarticComponentData.ModeReady.of_local_real_product {«ι» : Type*} {N N' : ℕ}
    {«D» : QuarticComponentData n «ι» N} {chart : «ι» → OpenPartialHomeomorph M X}
    {observe : «ι» → Set X} {F : M → Y} {σ δ : ℝ} {m : ℕ} {j : Fin N}
    {V : QuarticModeField n M} (old : «D».ModeReady chart observe F σ δ m j V)
    (E₁ : QuarticComponentData n «ι» N') (l : Fin N') (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hσ : σ ≠ 0) (hw : E₁.wavelength l ≠ 0) (hc : ∀ b y, E₁.carrier b l y ≠ 0)
    (value : ∀ b z, z ∈ observe b → «D».packetValue b z j ≤ E₁.packetValue b z l)
    (error : ∀ b z, z ∈ observe b → ∀ k ≤ m, «D».packetError b z k j ≤ E₁.packetError b z k l)
    (read : ∀ b z, z ∈ observe b → ∀ a d, ∀ᶠ y in 𝓝 z,
      (E₁.carrier b l y * E₁.principal b l a d y).re =
        («D».carrier b j y * «D».principal b j a d y).re) :
    E₁.ModeReady chart observe F σ δ m l V := by
  apply (E₁.modeReady_iff_strain_defect chart observe F σ δ m l V hF hσ hw hc).mpr
  intro b z hz
  obtain ⟨native,germs⟩ := old b z hz
  refine ⟨⟨native.1.trans (value b z hz),fun i hi ↦ (native.2 i hi).trans (value b z hz)⟩,?_⟩
  intro k hk a d
  obtain ⟨g⟩ := germs k hk a d
  obtain ⟨jet⟩ := g.strain_defect hF hσ
  let f := quarticPacketComponent (chart b) a d (linearStrain (I := IM) σ F V.realField)
  have same : (fun y ↦ f y - (E₁.carrier b l y * E₁.principal b l a d y).re) =ᶠ[𝓝 z]
      fun y ↦ f y - («D».carrier b j y * «D».principal b j a d y).re := by
    filter_upwards [read b z hz a d] with y hy
    rw [hy]
  dsimp only [f] at same
  refine ⟨⟨jet.window,jet.isOpen,jet.mem,?_,?_⟩⟩
  · exact ((jet.reg.contDiffAt (jet.isOpen.mem_nhds jet.mem)).congr_of_eventuallyEq same).contDiffWithinAt
  · rw [iteratedFDerivWithin_of_isOpen k jet.isOpen jet.mem, (same.iteratedFDeriv ℝ k).eq_of_nhds]
    have paid := jet.bound
    rw [iteratedFDerivWithin_of_isOpen k jet.isOpen jet.mem] at paid
    exact paid.trans (mul_le_mul_of_nonneg_right (error b z hz k hk)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

#print axioms QuarticModeGerm.strain_defect
#print axioms QuarticComponentData.modeReady_iff_strain_defect
#print axioms QuarticComponentData.ModeReady.of_local_real_product

/-- A local formula for the placed complex residual suffices at any
observation in its region of validity. No lower bound for a pencil
determinant is used in the passage to a mode germ. -/
theorem QuarticModeGerm.of_placed_residual (V : QuarticModeField n M) (F : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (e : OpenPartialHomeomorph M X) (a d z : X)
    (k : ℕ) (σ δ w fee : ℝ) (carrier principal residual : X → ℂ)
    (hσ : σ ≠ 0) (hw : w ≠ 0) (hc : ∀ y, carrier y ≠ 0)
    (eq : ∀ᶠ y in 𝓝 z,
      (quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y : ℂ) +
        Complex.I * (quarticPacketComponent e a d (linearStrain (I := IM) σ F V.imagField) y : ℂ) -
        carrier y * principal y = residual y)
    (jet : QuarticComponentJet (fun y ↦ (residual y).re) z k δ fee) :
    Nonempty (QuarticModeGerm V F e a d z k σ δ w fee carrier principal) := by
  have same : (fun y ↦ quarticPacketComponent e a d (linearStrain (I := IM) σ F V.realField) y -
      (carrier y * principal y).re) =ᶠ[𝓝 z] fun y ↦ (residual y).re := by
    filter_upwards [eq] with y hy
    simpa only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero] using congrArg Complex.re hy
  apply QuarticModeGerm.of_strain_defect V F hF e a d z k σ δ w fee carrier principal hσ hw hc
  refine ⟨jet.window, jet.isOpen, jet.mem, ?_, ?_⟩
  · exact ((jet.reg.contDiffAt (jet.isOpen.mem_nhds jet.mem)).congr_of_eventuallyEq same).contDiffWithinAt
  · rw [iteratedFDerivWithin_of_isOpen k jet.isOpen jet.mem, (same.iteratedFDeriv ℝ k).eq_of_nhds]
    have paid := jet.bound
    rw [iteratedFDerivWithin_of_isOpen k jet.isOpen jet.mem] at paid
    exact paid

#print axioms QuarticModeGerm.of_placed_residual

open CriticalEmbedding.Phase1 in
/-- Price both moving tests in the double return from the same projection.
The remainder is read on a fixed basis of the central kernel. The drift
uses two copies of the variation, even when the stress metric varies. -/
theorem ForcingJet.double_return_moving_tests
    {S Q L I : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [Fintype I]
    {J : ℕ} {d : Pos} {U Z : Set X} (op : IsOpen U) (sub : Z ⊆ U)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (met₀ : S ≃L[ℝ] StrongDual ℝ S)
    (B : X → S →L[ℝ] Q) (B₀ : S →L[ℝ] Q)
    (pos : ∀ y ∈ U, ∀ v : S, v ≠ 0 → 0 < met y v v)
    (onto : ∀ y ∈ U, Function.Surjective (B y))
    (back : S →L[ℝ] L) (basis : Module.Basis I ℝ L) (rem : X → L →ₗ[ℝ] ℂ)
    (fee : I → ℝ) (C Δ : ℝ)
    (fixed : ∀ i, ForcingJet J d U Z (fun y ↦ rem y (basis i)) (fee i)) :
    let P := fun y ↦ metricKernelProjection (met y) (B y)
    let P₀ := metricKernelProjection met₀ B₀
    let R₀ := metricRowRightInverse met₀ B₀
    let read := fun i ↦ Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * C)) * fee i
    let drift := ((2:ℝ)^J*Δ)^2 * ((2:ℝ)^J*C)
    ForcingJet J d U Z P C → ForcingJet J d U Z (fun y ↦ P y-P₀) Δ →
    0 ≤ price ∧ 0 ≤ drift ∧
    (∀ v, ForcingJet J d U Z (fun y ↦ rem y (back (P y v))) (price*‖v‖)) ∧
    (∀ v, ForcingJet J d U Z (fun y ↦ (P y-P₀) (R₀ ((B y-B₀) (P y v)))) (drift*‖v‖)) := by
  intro P P₀ R₀ read price drift proj variation
  have nn := proj.budget.2.1
  have amount : 0 ≤ price := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) nn))) (fixed i).budget.2.1
  refine ⟨amount, mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) nn), ?_, ?_⟩
  · intro v
    let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S v
    have evBound : ‖ev‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      (fun f ↦ (f.le_opNorm v).trans_eq (mul_comm _ _))
    have moving : ForcingJet J d U Z (fun y ↦ back (P y v)) (‖back‖ * (‖v‖ * C)) :=
      ForcingJet.linear op sub back ((ForcingJet.linear op sub ev proj).increase
        (mul_le_mul_of_nonneg_right evBound nn))
    apply (ForcingJet.moving_complex_test basis rem _ op sub moving fixed).increase
    dsimp only [price, read]
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl (fun i _ ↦ by ring))
  · intro v
    exact moving_kernel_drift_jet op sub met met₀ B B₀ pos onto C Δ v proj variation

#print axioms ForcingJet.double_return_moving_tests

open IsManifold CriticalEmbedding.Phase1 in
/-- The same double return pays the moving kernel remainder in the source
coordinates and the two transported tangent slots at the observer. Only the
order requested by the observer is taken from the available jet. -/
theorem QuarticModeGerm.of_observed_double_return
    {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (V : QuarticModeField n M) (F : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (e obs : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (ho : obs ∈ maximalAtlas IM ∞ M) (Ω : Set X) (op : IsOpen Ω) (inside : Ω ⊆ e.target)
    (z c y₀ : X) (hz : z ∈ obs.target) (hc : obs.symm z ∈ e.source) (hzΩ : e (obs.symm z) ∈ Ω)
    (σ δ w T : ℝ) (hσ : σ ≠ 0) (hw : w ≠ 0) (hδ : 0 < δ) (small : δ ≤ 1) (hT : 0 ≤ T)
    (J k : ℕ) (hk : k ≤ J) (d : Pos) (center : e (obs.symm z) = c + (d:ℝ) • y₀)
    (carrier : X → ℂ) (p r : X → StrongDual ℝ S) (res : X → X → X → ℂ)
    (wave : ContDiffOn ℝ ∞ carrier Ω) (sr : ContDiffOn ℝ ∞ p Ω) (si : ContDiffOn ℝ ∞ r Ω)
    (actual : ∀ᶠ x in 𝓝 (e (obs.symm z)), ∀ u t : X,
      let v := j.symm (symmetricSquareProduct X u t)
      (quarticPacketComponent e u t (linearStrain (I := IM) σ F V.realField) x : ℂ) +
        Complex.I * (quarticPacketComponent e u t (linearStrain (I := IM) σ F V.imagField) x : ℂ) -
        carrier x * ((p x v : ℂ) + Complex.I * (r x v : ℂ)) = res x u t)
    (U Z : Set X) (ou : IsOpen U) (sub : Z ⊆ U) (hit : y₀ ∈ Z)
    (phase : X → ℂ) (rem : X → S → ℂ) (row hom : X → S →L[ℝ] ℂ) (drift : X → S → S)
    (A P B H Δ : ℝ) (hp : 0 ≤ P) (hΔ : 0 ≤ Δ)
    (osc : ForcingJet J d U Z phase A) (forcing : ForcingJet J d U Z row B)
    (stress : ForcingJet J d U Z hom H)
    (kernel : ∀ v, ForcingJet J d U Z (fun y ↦ rem y v) (P * ‖v‖))
    (slide : ∀ v, ForcingJet J d U Z (fun y ↦ drift y v) (Δ * ‖v‖))
    (split : ∀ u t, let v := j.symm (symmetricSquareProduct X u t)
      ∀ᶠ y in 𝓝 y₀, res (c + (d:ℝ) • y) u t =
        2*phase y*rem y v + phase y*row y (drift y v) - 2*hom y (drift y v))
    (a b : X) (witness principal : X → ℂ) (nz : ∀ y, witness y ≠ 0) :
    let R := (e : M → X) ∘ (obs.symm : X → M)
    let C := ‖Complex.reCLM‖ * doubleReturnResidualFee J A P B H Δ * ‖normalMeanStressReader j‖
    (∀ l, 1 ≤ l → l ≤ k+1 → ‖iteratedFDeriv ℝ l R z‖ ≤ T^l) →
    (∀ᶠ y in 𝓝 z, let v := j.symm (symmetricSquareProduct X (fderiv ℝ R y a) (fderiv ℝ R y b))
      witness y = carrier (R y) ∧ principal y = (p (R y) v : ℂ) + Complex.I * (r (R y) v : ℂ)) →
    Nonempty (QuarticModeGerm V F obs a b z k σ δ w
      ((packetTransportPrice T k * (max 1 ((δ / (d:ℝ)^2)^k) * C)) * (‖a‖*‖b‖)) witness principal) := by
  intro R C transition symbols
  let overlap := obs.target ∩ (obs.symm : X → M) ⁻¹' e.source
  have opened : IsOpen overlap := obs.isOpen_inter_preimage_symm e.open_source
  have smooth : ContDiffOn ℝ ∞ R overlap := maximalTransition_contDiffOn he ho
  let window := overlap ∩ R ⁻¹' Ω
  have ow : IsOpen window := smooth.continuousOn.isOpen_inter_preimage opened op
  have mem : z ∈ window := ⟨⟨hz,hc⟩,hzΩ⟩
  have bound := double_return_offset_bound j ou sub c y₀ hit phase rem row hom drift res
    A P B H Δ hp hΔ osc forcing stress kernel slide split
  have nn : 0 ≤ doubleReturnResidualFee J A P B H Δ := by
    have ha := osc.budget.2.1
    have hb := forcing.budget.2.1
    have hh := stress.budget.2.1
    unfold doubleReturnResidualFee
    positivity
  have pos : 0 ≤ C := mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg Complex.reCLM) nn)
    (ContinuousLinearMap.opNorm_nonneg (normalMeanStressReader j))
  obtain ⟨jet⟩ := observed_placed_residual_jet j e he F hF V σ Ω window op ow inside R
    (smooth.mono inter_subset_left) (fun _ hy ↦ hy.2) carrier p r res wave sr si z c y₀ mem k δ d T C
    hδ small d.property hT pos center actual transition (fun q hq ↦ bound q (hq.trans hk)) a b
  refine QuarticModeGerm.of_placed_residual V F hF obs a b z k σ δ w _ witness principal
    (fun y ↦ res (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)) hσ hw nz ?_ jet
  have pull : ∀ᶠ y in 𝓝 z, ∀ u t : X,
      let v := j.symm (symmetricSquareProduct X u t)
      (quarticPacketComponent e u t (linearStrain (I := IM) σ F V.realField) (R y) : ℂ) +
        Complex.I * (quarticPacketComponent e u t (linearStrain (I := IM) σ F V.imagField) (R y) : ℂ) -
        carrier (R y) * ((p (R y) v : ℂ) + Complex.I * (r (R y) v : ℂ)) = res (R y) u t :=
    (smooth.continuousOn.continuousAt (opened.mem_nhds mem.1)).eventually actual
  filter_upwards [opened.mem_nhds mem.1, symbols, pull] with y hy sym decomp
  rw [quarticPacketComponent_chart_transition e obs he ho
        (linearStrain (I := IM) σ F V.realField) y a b hy.1 hy.2,
      quarticPacketComponent_chart_transition e obs he ho
        (linearStrain (I := IM) σ F V.imagField) y a b hy.1 hy.2,
      sym.1, sym.2]
  exact decomp (fderiv ℝ R y a) (fderiv ℝ R y b)

#print axioms QuarticModeGerm.of_observed_double_return

section HarmonicPlacement
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation

private theorem harmonicNarrowJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {N : ℕ} {b w : Pos} {Ω Z : Set X} {C : ℝ}
    (le : (w : ℝ) ≤ b) (jet : ForcingJet N b Ω Z f C) :
    ForcingJet N w Ω Z f C := by
  simpa only [max_eq_left ((div_le_one b.property).2 le),one_pow,one_mul] using
    jet.change_width (v := w) (le_refl N) (Subset.refl Ω) (Subset.refl Z)

/-- The position price is differentiated once. Only the remaining derivatives
pay for changing from the harmonic wavelength to the observation width. -/
theorem ForcingJet.harmonic_native_bound {g : ℕ} {w : Pos} {Ω Z : Set X}
    {e : OpenPartialHomeomorph M X} {U : M → Y} {C δ : ℝ} {z : X}
    (jet : ForcingJet (g+1) w Ω Z (U ∘ (e.symm : X → M)) C)
    (hit : z ∈ Z) (target : z ∈ e.target) (small : (w : ℝ) ≤ 1) (hδ : 0 ≤ δ) :
    NativePacketBound e z g δ U ((max 1 (δ/(w:ℝ)))^g * (C/(w:ℝ))) := by
  have nn := jet.budget.2.1
  have wp := w.property
  have one : 1 ≤ max 1 (δ/(w:ℝ)) := le_max_left _ _
  constructor
  · have val := jet.budget.2.2 0 (Nat.zero_le _) z hit
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at val
    exact val.trans (((le_div_iff₀ wp).2 (mul_le_of_le_one_right nn small)).trans
      (le_mul_of_one_le_left (div_nonneg nn wp.le) (one_le_pow₀ one)))
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target target]
  have pay := jet.budget.2.2 (i+1) (Nat.add_le_add_right hi 1) z hit
  have cmp : (δ/(w:ℝ))^i ≤ (max 1 (δ/(w:ℝ)))^g :=
    (pow_le_pow_left₀ (div_nonneg hδ wp.le) (le_max_right _ _) i).trans
      (pow_le_pow_right₀ one hi)
  calc
    _ = (δ/(w:ℝ))^i * (((w:ℝ)^(i+1) *
        ‖iteratedFDeriv ℝ (i+1) (U ∘ (e.symm : X → M)) z‖)/(w:ℝ)) := by
          rw [div_pow,pow_succ]
          field_simp [wp.ne'] <;> ring
    _ ≤ _ := mul_le_mul cmp (div_le_div_of_nonneg_right pay wp.le)
      (by positivity) (pow_nonneg (zero_le_one.trans one) _)

set_option maxHeartbeats 5200000 in
/-- Place a real quadrature of a harmonic return and price that very field.
The geometry is purchased before choosing the cutoff, wavelength or input.
The normal price uses the difference of the covector stress and half the
forcing, so cancellations may be taken before any norm. The stress metric
need not be the Riesz metric used by the geometry budget. -/
theorem exists_priced_harmonic_quadrature [T2Space M]
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (F : M → Y) (_ : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (e : OpenPartialHomeomorph M X)
      (_ : e ∈ maximalAtlas IM ∞ M) (μ : ℝ) (_ : μ ≠ 0)
      (χ : X → ℝ) (C : X → X) (T : X → StrongDual ℝ S)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z K : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω → Ω ⊆ e.target →
      IsCompact K → K ⊆ Ω → tsupport χ ⊆ K → (∀ x ∈ Ω, x ∉ K → T x = 0) →
      ContDiffOn ℝ ∞ χ Ω → ContDiffOn ℝ ∞ C Ω → ContDiffOn ℝ ∞ T Ω →
      let G := F ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow j μ G frame strength
      let cut := fun x ↦ χ x • C x
      let H := homogeneousStress j G cut
      PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (g+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ Z, ‖B x‖ ≤ B₀) →
      ∃ U : M → Y, ContMDiff IM 𝓘(ℝ,Y) ∞ U ∧ tsupport U ⊆ e.symm '' K ∧
        (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
          let P := metricKernelProjection met (B x)
          quarticPacketComponent e u v (linearStrain (I := IM) μ F U) x =
            T x t - T x (P t) + 2 * H x (P t)) ∧
        ∀ (w : Pos) (L R : ℝ), (w:ℝ) ≤ b →
          ForcingJet (g+1) w Ω Z cut L →
          ForcingJet (g+1) w Ω Z (fun x ↦ H x - (1/2 : ℝ) • T x) R →
          let cost := A * (|μ| * L) + D₀ * R
          ForcingJet (g+1) w Ω Z (U ∘ (e.symm : X → M)) cost ∧
            ∀ z ∈ Z, ∀ δ : ℝ, 0 ≤ δ →
              NativePacketBound e z g δ U ((max 1 (δ/(w:ℝ)))^g * (cost/(w:ℝ))) := by
  let N := g+1
  let a := (2:ℝ)^N
  let tangent := a*G₀*slowInverseMajorant cG⁻¹ (a*G₀^2) N
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : 0 ≤ tangent := mul_nonneg (mul_nonneg ha hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (mul_nonneg ha (sq_nonneg _)) N)
  obtain ⟨s,hs,normal⟩ := PhysicalSourceRowGeometry.normalSynthesisMap_jet
    (k := q) j N B₀ R₀ R_B F₀ E₀ hB hR hright hF hE
  let Mrow := B₀ + ‖Coefficients.ReachedShape.assembleShapeRows q j‖ * R₀
  obtain ⟨p,hp,projection⟩ := exists_metricKernelProjection_field_jet_price
    (n := n) (W := E q) met positive R_B Mrow N
  let I := ContinuousLinearMap.id ℝ S
  refine ⟨a*tangent,a*s*(a*(‖I‖+p)),mul_nonneg ha ht,
    mul_nonneg (mul_nonneg ha hs) (mul_nonneg ha (add_nonneg (norm_nonneg _) hp)),?_⟩
  intro F smooth e chart μ nonzero χ C T frame strength Ω Z K b hb op inside target
    compact buffer cutoff off hχ hC hT G B cut H geo zero
  obtain ⟨U,su,ku,localU,read⟩ := exists_placed_material_forcing_covector F smooth e chart j met
    positive nonzero χ C T frame strength op target compact buffer cutoff off hχ hC hT geo
  refine ⟨U,su,ku,read,?_⟩
  let riesz := (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  let sectionR := fun x ↦ metricRowRightInverse riesz (B x)
  have right (x : X) (hx : x ∈ Ω) : RightInverse (sectionR x) (B x) :=
    metricRowRightInverse_rightInverse riesz (fun _ h ↦ real_inner_self_pos.mpr h) (B x) (geo.onto x hx)
  have row : ForcingJet N b Ω Z B Mrow := primary_material_row_jet j geo op inside hb hR hB zero
  have proj := projection b Ω Z B op inside geo.onto geo.rowSmooth
    (fun k _ hk ↦ row.budget.2.2 k hk)
    (fun x hx ↦ ⟨sectionR x,ContinuousLinearMap.ext (right x (inside hx)),geo.inverse x hx⟩)
  have complement := ForcingJet.sub op inside (ForcingJet.const I) proj
  obtain ⟨_,_,transfer⟩ := exists_metricRowRightInverse_transfer_price (W := E q) met positive
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := geo.smooth.fderiv_of_isOpen op (by simp)
  obtain ⟨sr,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    (fderiv ℝ G) Ω Z op inside reg geo.immersion N b cG G₀ b.property hcG hg geo.gram
    (fun k hk x hx ↦ by rw [norm_iteratedFDeriv_fderiv]; exact geo.position k hk x hx)
  have lift : ForcingJet N b Ω Z (fun x ↦ freeGramRightInverse (fderiv ℝ G x)) tangent :=
    ⟨sr,sr.of_le (by simp),ht,paid⟩
  have synth := normal b hb μ cG G₀ G frame strength Ω Z op inside geo zero
  intro w L R narrow cov err cost
  have tang := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (X →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le (harmonicNarrowJet narrow lift) (ForcingJet.scale op inside μ cov)
  have reduced := ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) err (harmonicNarrowJet narrow complement)
  have corrected := ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ S →L[ℝ] Y))
    ContinuousLinearMap.norm_id_le (harmonicNarrowJet narrow synth) reduced
  have total := ForcingJet.add op inside tang corrected
  have jet : ForcingJet N w Ω Z (U ∘ (e.symm : X → M)) cost := by
    have fee : a*tangent*(|μ| *L) + a*s*(a*R*(‖I‖+p)) ≤ cost := by
      dsimp only [cost]
      exact le_of_eq (by ring)
    apply ForcingJet.congr op inside (total.increase fee)
    intro x hx
    rw [(localU x hx).eq_of_nhds]
    change freeGramRightInverse (fderiv ℝ G x) (μ • cut x) +
      frame x (strength x ((InnerProductSpace.toDual ℝ (E q)).symm
        ((H x - (1/2 : ℝ) • T x).comp (metricRowRightInverse met (B x))))) = _
    rw [(transfer (B x) (sectionR x) (right x hx)).2.1] <;> rfl
  exact ⟨jet,fun z hz δ hδ ↦ jet.harmonic_native_bound hz (target (inside hz)) (narrow.trans hb) hδ⟩

#print axioms ForcingJet.harmonic_native_bound
#print axioms exists_priced_harmonic_quadrature

end HarmonicPlacement

section HarmonicObservation
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open scoped Classical

variable {κ ι₁ : Type*} [Fintype ι₁]

/-- The same atlas constant works for every carrier and every observing
chart. Only observations in the actual support need a source sample. -/
theorem MixedPhysicalSite.harmonic_observed_native (site : MixedPhysicalSite κ ι₁ n M)
    (i : ι₁) {U : M → Y} (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ U)
    (window : tsupport U ⊆ site.window i) {g : ℕ} {w : Pos} {Ω Z : Set X} {C : ℝ}
    (small : (w:ℝ) ≤ 1)
    (jet : ForcingJet (g+1) w Ω Z (U ∘ ((site.chart i).symm : X → M)) C)
    (sample : ∀ b z, z ∈ site.obs b → (site.chart b).symm z ∈ tsupport U →
      site.chart i ((site.chart b).symm z) ∈ Z) :
    let price := packetTransitionPrice (site.transition (g-2)) g *
      ((max 1 (site.δ/(w:ℝ)))^g * (C/(w:ℝ)))
    ∀ b z, z ∈ site.obs b → NativePacketBound (site.chart b) z g site.δ U
      (if (site.chart b).symm z ∈ tsupport U then price else 0) := by
  intro price b z hz
  have obs := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  by_cases active : (site.chart b).symm z ∈ tsupport U
  · rw [if_pos active]
    have mem := window active
    have src : (site.chart b).symm z ∈ (site.chart i).source := site.inside i mem
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
    have hd := nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have pos : 0 ≤ site.δ := (Real.rpow_pos_of_pos site.positive _).le
    have tiny : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside (g-2)
    have raw := ForcingJet.harmonic_native_bound (e := site.chart i) (U := U) jet
      (sample b z hz active) ((site.chart i).map_source src) small pos
    exact nativePacketBound_chart_transition (site.chart i) (site.chart b) he hd U smooth z obs src
      g site.δ pos tiny (site.transition (g-2)) _ tr.1
      (fun p hp hpg ↦ tr.2 site.center site.scale site.smallScale i b z hz mem p hp (by omega)) raw
  · rw [if_neg active]
    exact nativePacketBound_off_support U (site.chart b) z obs active g site.δ

/-- Use the same carrier, folded rows and pair of cut covectors for the
complex strain and the observed velocity prices. Geometry constants precede
the site and profiles. Both quadratures use one velocity price, with zero
cost outside their respective supports. -/
theorem exists_observed_harmonic_pair [T2Space M]
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧
    ∀ (site : MixedPhysicalSite κ ι₁ n M) (i : ι₁)
      (F : M → Y) (_ : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (μ : ℝ) (_ : μ ≠ 0)
      (χ : X → ℝ) (C : X → X × X) (carrier : X → ℂ) (T₁ T₂ : X → StrongDual ℝ S)
      (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
      (Ω Z K : Set X) (b : Pos), (b:ℝ) ≤ 1 → IsOpen Ω → Z ⊆ Ω → Ω ⊆ (site.chart i).target →
      IsCompact K → K ⊆ Ω → tsupport χ ⊆ K → (∀ x ∈ Ω, x ∉ K → T₁ x = 0 ∧ T₂ x = 0) →
      ContDiffOn ℝ ∞ χ Ω → ContDiffOn ℝ ∞ (fun x ↦ (C x).1) Ω →
      ContDiffOn ℝ ∞ (fun x ↦ (C x).2) Ω → ContDiffOn ℝ ∞ carrier Ω →
      ContDiffOn ℝ ∞ T₁ Ω → ContDiffOn ℝ ∞ T₂ Ω →
      let e := site.chart i
      let G := F ∘ (e.symm : X → M)
      let B := physicalMaterialShapeRow j μ G frame strength
      let c₁ := fun x ↦ χ x • (C x).1
      let c₂ := fun x ↦ χ x • (C x).2
      let H₁ := homogeneousStress j G c₁
      let H₂ := homogeneousStress j G c₂
      PhysicalSourceRowGeometry j μ G frame strength Ω Z b b (g+1) cG G₀ R₀ R_B F₀ E₀ →
      (∀ x ∈ Z, ‖B x‖ ≤ B₀) →
      ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
        tsupport P.realField ⊆ e.symm '' K ∧ tsupport P.imagField ⊆ e.symm '' K ∧
        (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
          let k := metricKernelProjection met (B x) t
          let strain := fun f ↦ quarticPacketComponent e u v (linearStrain (I := IM) μ F f) x
          (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
            carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
              2 * ((H₁ x k : ℂ) + Complex.I * (H₂ x k : ℂ))) ∧
        ∀ (w : Pos) (L H R W : ℝ), (w:ℝ) ≤ b →
          ForcingJet (g+1) w Ω Z c₁ L → ForcingJet (g+1) w Ω Z c₂ L →
          ForcingJet (g+1) w Ω Z H₁ H → ForcingJet (g+1) w Ω Z H₂ H →
          ForcingJet (g+1) w Ω Z T₁ R → ForcingJet (g+1) w Ω Z T₂ R →
          ForcingJet (g+1) w Ω Z carrier W →
          e.symm '' K ⊆ site.window i →
          (∀ a z, z ∈ site.obs a → (site.chart a).symm z ∈ e.symm '' K →
            e ((site.chart a).symm z) ∈ Z) →
          let rotated := (2:ℝ)^(g+1)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*W)*R
          let cost := A * (|μ| * L) + D₀ * (H + |(1/2:ℝ)| * rotated)
          let price := packetTransitionPrice (site.transition (g-2)) g *
            ((max 1 (site.δ/(w:ℝ)))^g * (cost/(w:ℝ)))
          ∀ a z, z ∈ site.obs a →
            NativePacketBound (site.chart a) z g site.δ P.realField
              (if (site.chart a).symm z ∈ tsupport P.realField then price else 0) ∧
            NativePacketBound (site.chart a) z g site.δ P.imagField
              (if (site.chart a).symm z ∈ tsupport P.imagField then price else 0) := by
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_priced_harmonic_quadrature (M := M) (q := q)
    j met positive g cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  refine ⟨A,D₀,ha,hd,?_⟩
  intro site i F smooth μ nonzero χ C carrier T₁ T₂ frame strength Ω Z K b hb op inside target
    compact buffer cutoff off hχ hc₁ hc₂ wave ht₁ ht₂ e G B c₁ c₂ H₁ H₂ geo zero
  have chart := nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  let realRow := fun x ↦ (carrier x).re • T₁ x - (carrier x).im • T₂ x
  let imagRow := fun x ↦ (carrier x).im • T₁ x + (carrier x).re • T₂ x
  have re := Complex.reCLM.contDiff.comp_contDiffOn wave
  have im := Complex.imCLM.contDiff.comp_contDiffOn wave
  obtain ⟨U,su,ku,ru,pu⟩ := buy F smooth e chart μ nonzero χ (fun x ↦ (C x).1) realRow
    frame strength Ω Z K b hb op inside target compact buffer cutoff
    (fun x hx out ↦ by simp [realRow,(off x hx out).1,(off x hx out).2])
    hχ hc₁ ((re.smul ht₁).sub (im.smul ht₂)) geo zero
  obtain ⟨V,sv,kv,rv,pv⟩ := buy F smooth e chart μ nonzero χ (fun x ↦ (C x).2) imagRow
    frame strength Ω Z K b hb op inside target compact buffer cutoff
    (fun x hx out ↦ by simp [imagRow,(off x hx out).1,(off x hx out).2])
    hχ hc₂ ((im.smul ht₁).add (re.smul ht₂)) geo zero
  refine ⟨⟨U,V,su⟩,sv,ku,kv,?_,?_⟩
  · intro x hx u v t k strain
    dsimp only [strain]
    rw [ru x hx u v,rv x hx u v]
    apply Complex.ext <;> simp [realRow,imagRow,t,k,H₁,H₂,c₁,c₂,B,G,Complex.mul_re,Complex.mul_im] <;> ring
  intro w L H R W narrow cut₁ cut₂ stress₁ stress₂ row₁ row₂ osc window sample rotated cost price a z hz
  have reJet := ForcingJet.linear op inside Complex.reCLM osc
  have imJet := ForcingJet.linear op inside Complex.imCLM osc
  have left : ForcingJet (g+1) w Ω Z realRow rotated := by
    apply (ForcingJet.sub op inside (ForcingJet.product op inside reJet row₁)
      (ForcingJet.product op inside imJet row₂)).increase
    exact le_of_eq (by dsimp only [rotated]; ring)
  have right : ForcingJet (g+1) w Ω Z imagRow rotated := by
    apply (ForcingJet.add op inside (ForcingJet.product op inside imJet row₁)
      (ForcingJet.product op inside reJet row₂)).increase
    exact le_of_eq (by dsimp only [rotated]; ring)
  have realJet := (pu w L _ narrow cut₁
    (ForcingJet.sub op inside stress₁ (ForcingJet.scale op inside (1/2:ℝ) left))).1
  have imagJet := (pv w L _ narrow cut₂
    (ForcingJet.sub op inside stress₂ (ForcingJet.scale op inside (1/2:ℝ) right))).1
  exact ⟨site.harmonic_observed_native i su (ku.trans window) (narrow.trans hb) realJet
    (fun d y hy hit ↦ sample d y hy (ku hit)) a z hz,
    site.harmonic_observed_native i sv (kv.trans window) (narrow.trans hb) imagJet
    (fun d y hy hit ↦ sample d y hy (kv hit)) a z hz⟩

#print axioms MixedPhysicalSite.harmonic_observed_native
#print axioms exists_observed_harmonic_pair

end HarmonicObservation

section HarmonicProfiles
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport CriticalEmbedding.NewBatch08
set_option synthInstance.maxSize 4096

private theorem harmonicCenteredJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d w : Pos} (le : (w:ℝ) ≤ d) (N : ℕ) (c : X) (f : SchwartzMap X V) (Ω Z : Set X) :
    ForcingJet N w Ω Z (centeredProfile (d:ℝ) c f) (schwartzPacketPrice 0 N f) := by
  have smooth : ContDiff ℝ ∞ (centeredProfile (d:ℝ) c f) :=
    f.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have pay (k : ℕ) (hk : k ≤ N) (x : X) :
      (d:ℝ)^k * ‖iteratedFDeriv ℝ k (centeredProfile (d:ℝ) c f) x‖ ≤ schwartzPacketPrice 0 N f := by
    simpa only [pow_zero,one_mul] using centeredProfile_jet_le d.property c x f 0 N k hk
  have nn := pay 0 (Nat.zero_le _) c
  rw [pow_zero,one_mul] at nn
  exact harmonicNarrowJet le ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),
    (norm_nonneg _).trans nn,fun k hk x _ ↦ pay k hk x⟩

/-- Both cut quadratures of the ordinary return, with the leading and
complementary powers of d kept separate. All four input fees are finite
Schwartz seminorms at the original profile scale. -/
theorem ForcingJet.harmonic_cut_profiles
    {N : ℕ} {Ω Z : Set X} {d w : Pos} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    (le : (w:ℝ) ≤ d) (c : X) (β : Fin 2 → StrongDual ℝ X)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    {χ : X → ℝ} {carrier : X → ℂ} {K W : ℝ}
    (cut : ForcingJet N w Ω Z χ K) (wave : ForcingJet N w Ω Z carrier W) :
    let y := fun x : X ↦ (d:ℝ)⁻¹ • (x-c)
    let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let plus := fun x ↦ carrier x * (A (y x) + B (y x))
    let minus := fun x ↦ carrier x * Complex.I * (A (y x) - B (y x))
    let smallR := fun x ↦ (carrier x).re • a (y x) - (carrier x).im • b (y x)
    let smallI := fun x ↦ (carrier x).re • b (y x) + (carrier x).im • a (y x)
    let cov := fun x ↦
      ((d:ℝ) • ((plus x).re • sharp (β 0) + (minus x).re • sharp (β 1)) +
          (d:ℝ)^2 • sharp (smallR x),
       (d:ℝ) • ((plus x).im • sharp (β 0) + (minus x).im • sharp (β 1)) +
          (d:ℝ)^2 • sharp (smallI x))
    let t := (2:ℝ)^N
    let p := schwartzPacketPrice 0 N A + schwartzPacketPrice 0 N B
    let q := fun (f : SchwartzMap X (StrongDual ℝ X)) ↦ schwartzPacketPrice 0 N f
    let leading := fun r : ℝ ↦ t*(r*(t*W*p))*‖sharp (β 0)‖ +
      t*(r*(t*(t*W*‖Complex.I‖)*p))*‖sharp (β 1)‖
    let correction := fun u v : ℝ ↦ ‖sharp‖ * (t*(‖Complex.reCLM‖*W)*u + t*(‖Complex.imCLM‖*W)*v)
    let cost := fun r u v : ℝ ↦ t*K*(|(d:ℝ)| *leading r + |(d:ℝ)^2| *correction u v)
    let L := max (cost ‖Complex.reCLM‖ (q a) (q b)) (cost ‖Complex.imCLM‖ (q b) (q a))
    ForcingJet N w Ω Z (fun x ↦ χ x • (cov x).1) L ∧
      ForcingJet N w Ω Z (fun x ↦ χ x • (cov x).2) L := by
  intro y sharp plus minus smallR smallI cov t p q leading correction cost L
  have ja := harmonicCenteredJet le N c a Ω Z
  have jb := harmonicCenteredJet le N c b Ω Z
  have jA := harmonicCenteredJet le N c A Ω Z
  have jB := harmonicCenteredJet le N c B Ω Z
  have jp := ForcingJet.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) wave (ForcingJet.add op sub jA jB)
  have rot := ForcingJet.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) wave (ForcingJet.const Complex.I)
  have jm := ForcingJet.bilinear op sub (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) rot (ForcingJet.sub op sub jA jB)
  have main (r : ℂ →L[ℝ] ℝ) :
      ForcingJet N w Ω Z (fun x ↦ r (plus x) • sharp (β 0) + r (minus x) • sharp (β 1))
        (leading ‖r‖) :=
    ForcingJet.add op sub
      (ForcingJet.product op sub (ForcingJet.linear op sub r jp) (ForcingJet.const (sharp (β 0))))
      (ForcingJet.product op sub (ForcingJet.linear op sub r jm) (ForcingJet.const (sharp (β 1))))
  have re := ForcingJet.linear op sub Complex.reCLM wave
  have im := ForcingJet.linear op sub Complex.imCLM wave
  have realPart := ForcingJet.linear op sub sharp (ForcingJet.sub op sub
    (ForcingJet.product op sub re ja) (ForcingJet.product op sub im jb))
  have imagPart := ForcingJet.linear op sub sharp (ForcingJet.add op sub
    (ForcingJet.product op sub re jb) (ForcingJet.product op sub im ja))
  exact ⟨(ForcingJet.product op sub cut (ForcingJet.add op sub
      (ForcingJet.scale op sub (d:ℝ) (main Complex.reCLM))
      (ForcingJet.scale op sub ((d:ℝ)^2) realPart))).increase (le_max_left _ _),
    (ForcingJet.product op sub cut (ForcingJet.add op sub
      (ForcingJet.scale op sub (d:ℝ) (main Complex.imCLM))
      (ForcingJet.scale op sub ((d:ℝ)^2) imagPart))).increase (le_max_right _ _)⟩

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The same cut covector pays the entire stress as a dual map, before
any kernel tests. The derivative term costs one inverse wavelength. -/
theorem ForcingJet.harmonic_covector_stress (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    {N : ℕ} {Ω Z : Set X} {w : Pos} (op : IsOpen Ω) (sub : Z ⊆ Ω)
    {C : X → X} {L : ℝ} {H : Fin n → ℝ} (cov : ForcingJet (N+1) w Ω Z C L)
    (connection : ∀ i, ForcingJet N w Ω Z
      (homogeneousStress j G (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ i)) (H i)) :
    let axis := EuclideanSpace.basisFun (Fin n) ℝ
    let dual := fun i ↦ InnerProductSpace.toDual ℝ X (axis i)
    let read := fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (axis i) : StrongDual ℝ X →L[ℝ] ℝ)
    let slot := fun i ↦ ‖(EuclideanSpace.proj i : X →L[ℝ] ℝ)‖ * L
    let fee := ∑ i, ((2:ℝ)^N*slot i*H i + ∑ l, (2:ℝ)^N*(‖read l‖*(slot i/(w:ℝ)))*
      ‖mixedStressCovector j (dual l) (dual i)‖)
    ForcingJet N w Ω Z (homogeneousStress j G C) fee := by
  intro axis dual read slot fee
  let a := fun i : Fin n ↦ fun x ↦ C x i
  let M₀ := fun i l ↦ mixedStressCovector j (dual l) (dual i)
  have paid (i : Fin n) : ForcingJet (N+1) w Ω Z (a i) (slot i) :=
    ForcingJet.linear op sub (EuclideanSpace.proj i : X →L[ℝ] ℝ) cov
  have low (i : Fin n) : ForcingJet N w Ω Z (a i) (slot i) :=
    ⟨(paid i).smooth,(paid i).smooth.of_le (by simp),(paid i).budget.2.1,
      fun k hk ↦ (paid i).budget.2.2 k (hk.trans (Nat.le_succ _))⟩
  have deriv (i : Fin n) : ForcingJet N w Ω Z (fderiv ℝ (a i)) (slot i/(w:ℝ)) := by
    apply ForcingJet.derivative op (paid i).smooth (div_nonneg (paid i).budget.2.1 w.property.le)
    intro k hk x hx
    rw [le_div_iff₀ w.property]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      (paid i).budget.2.2 (k+1) (Nat.succ_le_succ hk) x hx
  let part := fun i l x ↦ fderiv ℝ (a i) x (axis l) • M₀ i l
  let cost := fun i l ↦ (2:ℝ)^N*(‖read l‖*(slot i/(w:ℝ)))*‖M₀ i l‖
  have component (i l : Fin n) : ForcingJet N w Ω Z (part i l) (cost i l) :=
    ForcingJet.product op sub (ForcingJet.linear op sub (read l) (deriv i)) (ForcingJet.const (M₀ i l))
  let col := fun i x ↦ a i x • homogeneousStress j G (fun _ ↦ axis i) x + ∑ l, part i l x
  let price := fun i ↦ (2:ℝ)^N*slot i*H i + ∑ l, cost i l
  have column (i : Fin n) : ForcingJet N w Ω Z (col i) (price i) :=
    ForcingJet.add op sub (ForcingJet.product op sub (low i) (connection i))
      (ForcingJet.sum op sub Finset.univ (part i) (cost i) (fun l _ ↦ component i l))
  apply ForcingJet.congr op sub (ForcingJet.sum op sub Finset.univ col price (fun i _ ↦ column i))
  intro x hx
  have same : C = primaryRealCovector (fun y i ↦ a i y) := by
    funext y
    rw [primaryRealCovector_eq] <;> rfl
  have regular (i : Fin n) : DifferentiableAt ℝ (a i) x :=
    ((paid i).smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro v
  rw [same,homogeneousStress_coordinates j G (fun y i ↦ a i y) x regular v]
  simp only [col,part,M₀,axis,dual,_root_.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

#print axioms ForcingJet.harmonic_cut_profiles
#print axioms ForcingJet.harmonic_covector_stress

private theorem harmonicComposeJet
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {f : X → (V →L[ℝ] W)} {g : X → (U →L[ℝ] V)} {c d : ℝ}
    (hf : ForcingJet N b Ω Z f c) (hg : ForcingJet N b Ω Z g d) :
    ForcingJet N b Ω Z (fun x => (f x).comp (g x)) ((2 : ℝ)^N * c * d) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ U V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hf hg

private theorem harmonicPostJet (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {d : Pos} {O Z : Set X} (op : IsOpen O) (inside : Z ⊆ O)
    {f : X → V →L[ℝ] W} {c : ℝ} (hf : ForcingJet N d O Z f c) :
    ForcingJet N d O Z (fun x => ContinuousLinearMap.compL ℝ U V W (f x)) c := by
  have h := ForcingJet.linear (V := V →L[ℝ] W) (P := (U →L[ℝ] V) →L[ℝ] U →L[ℝ] W)
    op inside (ContinuousLinearMap.compL ℝ U V W) hf
  exact h.increase (mul_le_of_le_one_left hf.budget.2.1 (ContinuousLinearMap.norm_compL_le _ _ _ _))

private theorem harmonicFixedStress (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (a x : X) (inj : Function.Injective (fderiv ℝ G x)) :
    homogeneousStress j G (fun _ ↦ a) x =
    -integerFeedbackStressRead j
      ((ContinuousLinearMap.compL ℝ X Y ℝ ((innerSL ℝ) (freeGramRightInverse (fderiv ℝ G x) a))).comp
        (ShapeResponse.rawHessian G x)) := by
  let lift := fun z ↦ freeGramRightInverse (fderiv ℝ G z)
  let dual : Y →L[ℝ] StrongDual ℝ Y := innerSL ℝ
  have same : packetLeviCivitaForm G (fun _ ↦ a) x =
      (-2:ℝ) • ((ContinuousLinearMap.compL ℝ X Y ℝ (dual (lift x a))).comp (ShapeResponse.rawHessian G x)) := by
    ext u v
    have read := increments_hessian_pairing_gram_normal G x u v a (0:Y) inj (by simp)
    change inner ℝ (ShapeResponse.rawHessian G x u v) (lift x a+0) =
      inner ℝ (primaryChristoffel G x u v) a+inner ℝ (primaryNormalHessian G x u v) 0 at read
    simp only [add_zero,inner_zero_right] at read
    change inner ℝ (fderiv ℝ (fun _ : X ↦ a) x u) v + inner ℝ (fderiv ℝ (fun _ : X ↦ a) x v) u -
      2*inner ℝ (primaryChristoffel G x u v) a = (-2)*inner ℝ (lift x a) (ShapeResponse.rawHessian G x u v)
    have dc : fderiv ℝ (fun _ : X ↦ a) x = 0 := (hasFDerivAt_const (𝕜:=ℝ) a x).fderiv
    simp only [dc,ContinuousLinearMap.zero_apply,inner_zero_left,zero_add,zero_sub,←read]
    rw [real_inner_comm (lift x a)]
    ring
  change (1/2:ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm G (fun _ ↦ a) x) = _
  rw [same,map_smul,smul_smul,show (1/2:ℝ)*(-2) = -1 by norm_num]
  have negRead (w : StrongDual ℝ S) : (-1:ℝ) • w = -w := by
    ext y
    change (-1 : ℝ) * w y = -(w y)
    ring
  exact negRead (integerFeedbackStressRead j
    ((ContinuousLinearMap.compL ℝ X Y ℝ (dual (lift x a))).comp (ShapeResponse.rawHessian G x)))

open GlobalEmbedding.Continuation in
/-- The same source geometry pays the fixed covectors of the connection.
One additional position order supplies the Hessian. Neither the sign of
the slope nor the ratio between the two widths costs a constant. -/
theorem PhysicalSourceRowGeometry.harmonic_connection
    {q N : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {G : X → Y}
    {frame : X → E q →L[ℝ] Y} {strength : X → E q →L[ℝ] E q}
    {μ cG G₀ R₀ R_B F₀ E₀ Δ : ℝ} {Ω Z : Set X} {b w : Pos}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z b Δ (N+1) cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen Ω) (sub : Z ⊆ Ω) (hc : 0 < cG) (hg : 0 ≤ G₀) (le : (w:ℝ) ≤ b) :
    let R := (2:ℝ)^N*G₀*slowInverseMajorant cG⁻¹ ((2:ℝ)^N*G₀^2) N
    let D₀ := ‖integerFeedbackStressRead j‖*((2:ℝ)^N*R*(G₀/(b:ℝ)))
    ∀ a : X, ForcingJet N w Ω Z (homogeneousStress j G (fun _ ↦ a)) (D₀*‖a‖) := by
  intro R D₀ a
  apply harmonicNarrowJet le
  let A := fderiv ℝ G
  let lift := fun x ↦ freeGramRightInverse (A x)
  have hr : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity) hg)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) _)
  have sA : ContDiffOn ℝ ∞ A Ω := geo.smooth.fderiv_of_isOpen op (by simp)
  have raw : ForcingJet N b Ω Z (ShapeResponse.rawHessian G) (G₀/(b:ℝ)) := by
    apply ForcingJet.derivative op sA (div_nonneg hg b.property.le)
    intro k hk x hx
    rw [le_div_iff₀ b.property]
    dsimp only [A]
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using
      geo.position (k+1) (Nat.succ_le_succ hk) x hx
  obtain ⟨reg,paid⟩ := actual_freeGramRightInverse_slow_jets_on_samples
    A Ω Z op sub sA geo.immersion N b cG G₀ b.property hc hg geo.gram
    (fun k hk x hx ↦ by
      rw [norm_iteratedFDeriv_fderiv]
      exact geo.position k (hk.trans (Nat.le_succ _)) x hx)
  have jet : ForcingJet N b Ω Z lift R := ⟨reg,reg.of_le (by simp),hr,paid⟩
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y a
  have hEv : ‖ev‖ ≤ ‖a‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun f ↦ (f.le_opNorm a).trans_eq (mul_comm _ _))
  let dual : Y →L[ℝ] StrongDual ℝ Y := innerSL ℝ
  have hDual : ‖dual‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y ↦ by
    change ‖InnerProductSpace.toDual ℝ Y y‖ ≤ 1*‖y‖
    rw [LinearIsometryEquiv.norm_map,one_mul])
  have pole := (ForcingJet.linear op sub dual ((ForcingJet.linear op sub ev jet).increase
    (mul_le_mul_of_nonneg_right hEv hr))).increase
    (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) hr) hDual)
  have raised := harmonicPostJet X (V := Y) (W := ℝ) op sub pole
  have product := harmonicComposeJet op sub raised raw
  have price := ForcingJet.neg op sub (ForcingJet.linear op sub (integerFeedbackStressRead j) product)
  apply ForcingJet.congr op sub (price.increase (le_of_eq (by dsimp only [D₀]; ring)))
  intro x hx
  exact harmonicFixedStress j G a x (geo.immersion x hx)

#print axioms PhysicalSourceRowGeometry.harmonic_connection

end HarmonicProfiles

section HarmonicGeometry
open scoped Classical

/-- The registered letter needs its affine germ only at the points where
derivatives are charged. At the harmonic clock the frequency is exactly
twice the original covector, independently of the selected multiplicity. -/
theorem ForcingJet.harmonic_affine_carrier {κ : Type*} [DecidableEq κ]
    (l : κ) (h : ℤ) (hp : 0 < h) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (N : ℕ) (w : Pos) (clock : (h:ℝ)*(w:ℝ) = 2*wave l)
    (ξ : StrongDual ℝ X) (c : X) {Ω Z : Set X}
    (smooth : ContDiffOn ℝ ∞ (φ l) Ω)
    (localPhase : ∀ z ∈ Z, φ l =ᶠ[𝓝 z] fun x ↦ ξ (x-c)) :
    let p := (max 1 ‖(2:ℝ) • ξ‖)^N
    ForcingJet N w Ω Z (materialIntegerPhase (Finsupp.single l h) φ wave)
      (‖Complex.ofRealCLM‖*p + (2:ℝ)^N*p*‖Complex.I‖) := by
  intro p
  have hpos : 0 < (h:ℝ) := by exact_mod_cast hp
  have pos : 0 < wave l := by
    have := mul_pos hpos w.property
    rw [clock] at this
    linarith
  let carrier := materialIntegerPhase (Finsupp.single l h) φ wave
  have angle : carrier = fun x ↦ Complex.exp (Complex.I*(((h:ℝ) * φ l x / wave l : ℝ) : ℂ)) := by
    funext x
    have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
      (Finsupp.single l h) φ wave) x
    simpa [carrier,materialIntegerPhase,hp.ne',Finsupp.prod] using value
  have regular : ContDiffOn ℝ ∞ carrier Ω := by
    rw [angle]
    exact (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiffOn_const.mul smooth).div_const _))).cexp
  let θ := fun x ↦ GaussianPrimary.phase ((2:ℝ) • ξ) c x / (w:ℝ)
  let model := fun x ↦ (Real.cos (θ x) : ℂ) + Real.sin (θ x) • Complex.I
  have cosJet := spatialPrimary_affine_trig Real.cos Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
    ((2:ℝ) • ξ) c w N univ Z
  have sinJet := spatialPrimary_affine_trig Real.sin Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
    ((2:ℝ) • ξ) c w N univ Z
  have paid : ForcingJet N w univ Z model (‖Complex.ofRealCLM‖*p + (2:ℝ)^N*p*‖Complex.I‖) :=
    ForcingJet.add isOpen_univ (subset_univ _)
      (ForcingJet.linear isOpen_univ (subset_univ _) Complex.ofRealCLM cosJet)
      (ForcingJet.product isOpen_univ (subset_univ _) sinJet (ForcingJet.const Complex.I))
  refine ⟨regular,regular.of_le (by simp),paid.budget.2.1,?_⟩
  intro k hk z hz
  have eq : carrier =ᶠ[𝓝 z] model := by
    rw [angle]
    filter_upwards [localPhase z hz] with x hx
    have arg : (h:ℝ)*φ l x / wave l = θ x := by
      change (h:ℝ)*φ l x / wave l = 2 * ξ (x-c) / (w:ℝ)
      rw [hx,div_eq_div_iff pos.ne' w.property.ne']
      linear_combination ξ (x-c) * clock
    rw [arg,mul_comm Complex.I]
    apply Complex.ext <;> simp [model,Complex.real_smul,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    all_goals simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re]
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k carrier z‖ ≤ _
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact paid.budget.2.2 k hk z hz

/-- The actual phase extension of the selected primary supplies both
smoothness on the chart and the required local affine identities on its
open buffer, including the collar outside the primary cutoff. -/
theorem FixedGaussianMaterial.harmonic_carrier_jet
    [T2Space M] {ι₁ : Type*} [Fintype ι₁] {site : MixedPhysicalSite Key ι₁ n M}
    (mat : FixedGaussianMaterial site) (l : Key) (h : ℤ) (hp : 0 < h)
    (φ : Key → X → ℝ) (wave : Key → ℝ) (N : ℕ) (w : Pos)
    (clock : (h:ℝ)*(w:ℝ) = 2*wave l)
    (registered : φ l = mat.extension.phase ∘ (mat.chart.symm : X → M))
    {Ω Z : Set X} (inside : Ω ⊆ mat.chart.target) (buffer : Z ⊆ mat.extension.buffer) :
    let p := (max 1 ‖(2:ℝ) • mat.frequency‖)^N
    ForcingJet N w Ω Z (materialIntegerPhase (Finsupp.single l h) φ wave)
      (‖Complex.ofRealCLM‖*p + (2:ℝ)^N*p*‖Complex.I‖) := by
  apply ForcingJet.harmonic_affine_carrier l h hp φ wave N w clock mat.frequency mat.center
  · rw [registered]
    exact (mat.extension.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas mat.localPhase.smoothChart)).contDiffOn.mono inside
  · intro z hz
    rw [registered]
    exact (mat.extension.native_germ (buffer hz)).symm

/-- Select both masks in normalized coordinates. The two seminorm fees
precede the center, scale, carrier and cell weight. The outer plateau
holds near the full support of the localized source. -/
theorem exists_priced_harmonic_masks {K O : Set X} (compact : IsCompact K)
    (opened : IsOpen O) (inside : K ⊆ O) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (c : X) (d : Pos) (Ω : Set X),
      IsOpen Ω → MapsTo (fun y ↦ c + (d:ℝ) • y) O Ω →
      ∀ mask : X → ℝ, ContDiffOn ℝ ∞ mask Ω →
      ∃ source χ : X → ℝ, ContDiff ℝ ∞ source ∧ HasCompactSupport source ∧
        tsupport source ⊆ Ω ∧ EqOn source mask ((fun y ↦ c+(d:ℝ) • y) '' K) ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
        (∀ x ∈ tsupport source, χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        ∀ (w : Pos), (w:ℝ) ≤ d → ∀ Z ⊆ Ω,
          ForcingJet N w Ω Z χ B ∧ ∀ L : ℝ, ForcingJet N w Ω Z mask L →
            ForcingJet N w Ω Z source ((2:ℝ)^N*A*L) := by
  obtain ⟨gate,W,sg,cg,kg,_,_,inner,one⟩ := Smoothing.exists_buffer_cutoff compact opened inside
  obtain ⟨outer,V,so,co,ko,_,ov,buffer,flat⟩ :=
    Smoothing.exists_buffer_cutoff (show IsCompact (tsupport gate) from cg) opened kg
  let g := cg.toSchwartzMap sg
  let f := co.toSchwartzMap so
  let u : Pos := ⟨1,one_pos⟩
  refine ⟨NewBatch08.schwartzPacketPrice 0 N g,NewBatch08.schwartzPacketPrice 0 N f,
    (harmonicCenteredJet (d := u) (w := u) (le_refl (u:ℝ)) N (0:X) g univ univ).budget.2.1,
    (harmonicCenteredJet (d := u) (w := u) (le_refl (u:ℝ)) N (0:X) f univ univ).budget.2.1,?_⟩
  intro c d Ω op maps mask smooth
  let offset := GaussianPrimary.offset c d
  have sd : ContDiff ℝ ∞ offset := (contDiff_id.sub contDiff_const).const_smul _
  let mul := gate ∘ offset
  let χ := outer ∘ offset
  let source := fun x ↦ mul x * mask x
  have body {θ : X → ℝ} (fin : HasCompactSupport θ) (sub : tsupport θ ⊆ O) :
      HasCompactSupport (θ ∘ offset) ∧ tsupport (θ ∘ offset) ⊆ Ω ∧
      ∀ x ∈ tsupport (θ ∘ offset), offset x ∈ tsupport θ := by
    have ck := primaryCutoffBody_compact θ fin c d
    have small : tsupport (θ ∘ offset) ⊆ primaryCutoffBody θ c d :=
      closure_minimal (fun x hx ↦ (primaryCutoffBody_offset θ c d x).mpr
        (subset_tsupport θ (show θ (offset x) ≠ 0 from hx))) ck.isClosed
    refine ⟨ck.of_isClosed_subset (isClosed_tsupport _) small,small.trans ?_,
      fun x hx ↦ (primaryCutoffBody_offset θ c d x).mp (small hx)⟩
    rintro _ ⟨y,hy,rfl⟩
    exact maps (sub hy)
  obtain ⟨cm,km,back⟩ := body cg kg
  obtain ⟨cc,kc,_⟩ := body co ko
  have active : tsupport source ⊆ tsupport mul := by
    apply closure_mono
    intro x hx
    change mul x ≠ 0
    intro h
    exact hx (by simp [source,h])
  have inO := active.trans km
  have good : ContDiff ℝ ∞ source := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hz : x ∈ tsupport source
    · exact (sg.comp sd).contDiffAt.mul (smooth.contDiffAt (op.mem_nhds (inO hz)))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  refine ⟨source,χ,good,(show IsCompact (tsupport mul) from cm).of_isClosed_subset
    (isClosed_tsupport _) active,inO,?_,so.comp sd,cc,kc,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    change gate (GaussianPrimary.offset c d (c+(d:ℝ) • y)) * _ = _
    rw [GaussianPrimary.offset_centered d.property.ne',show gate y = 1 from one (inner hy),one_mul]
  · intro x hx
    have nearV : ∀ᶠ y in 𝓝 x, offset y ∈ V :=
      sd.continuous.continuousAt (ov.mem_nhds (buffer (back x (active hx))))
    exact nearV.mono (fun y hy ↦ flat hy)
  · intro w le Z sub
    refine ⟨harmonicCenteredJet le N c f Ω Z,?_⟩
    intro L paid
    exact ForcingJet.product op sub (harmonicCenteredJet le N c g Ω Z) paid

#print axioms ForcingJet.harmonic_affine_carrier
#print axioms FixedGaussianMaterial.harmonic_carrier_jet
#print axioms exists_priced_harmonic_masks

end HarmonicGeometry

section BufferedHarmonicWindow

private theorem harmonicWindow_extend {N : ℕ} {w : Pos} {O Ω Z : Set X}
    {f : X → ℝ} {C : ℝ} (smooth : ContDiff ℝ ∞ f) (held : tsupport f ⊆ O)
    (jet : ForcingJet N w O (Z ∩ O) f C) : ForcingJet N w Ω Z f C := by
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),jet.budget.2.1,?_⟩
  intro k hk z hz
  by_cases live : z ∈ O
  · exact jet.budget.2.2 k hk z ⟨hz,live⟩
  have zero : f =ᶠ[𝓝 z] (fun _ : X ↦ (0:ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun mem ↦ live (held mem))
  rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact jet.budget.2.1

/-- The installed closed ball and the half-radius partition support suffice
for one pure return. Its phase center may differ from the room center.
The source agrees with the cell weight on the original primary body K,
while the entire registered ball pays both masks and the carrier. -/
theorem exists_buffered_harmonic_window [T2Space M] {ι₁ : Type*} [Fintype ι₁] (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ {site : MixedPhysicalSite Key ι₁ n M} (mat : FixedGaussianMaterial site)
      (c : X) (r : Pos) (W K : Set X) (amplitude π₀ : M → ℝ),
      mat.body = closedBall c (r:ℝ) →
      closedBall c (r:ℝ) ⊆ W →
      K ⊆ mat.body →
      mat.chart.symm '' K ⊆ tsupport amplitude →
      tsupport amplitude ⊆ mat.chart.source ∩ (mat.chart : M → X) ⁻¹' ball c ((r:ℝ)/2) →
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ π₀ →
      let Ω := W ∩ mat.chart.target
      let mask := π₀ ∘ (mat.chart.symm : X → M)
      K ⊆ mat.chart.target ∩ Ω ∧
      ∃ source χ : X → ℝ, ContDiff ℝ ∞ source ∧ HasCompactSupport source ∧
        tsupport source ⊆ Ω ∧ EqOn source mask K ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
        (∀ x ∈ tsupport source, χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        tsupport χ ⊆ mat.body ∧ mat.chart.symm '' tsupport χ ⊆ site.window mat.source ∧
        (∀ a z, z ∈ site.obs a → (site.chart a).symm z ∈ mat.chart.symm '' tsupport χ →
          mat.chart ((site.chart a).symm z) ∈ mat.body) ∧
        (∀ z ∈ mat.body, mat.extension.phase ∘ (mat.chart.symm : X → M) =ᶠ[𝓝 z]
          fun x ↦ mat.frequency (x-mat.center)) ∧
        ∀ w : Pos,
          let changeFee := (max 1 ((w:ℝ)/(r:ℝ)))^N
          ForcingJet N w Ω mat.body χ (changeFee*B) ∧
          (∀ L : ℝ, ForcingJet N w Ω mat.body mask L →
            ForcingJet N w Ω mat.body source (changeFee*((2:ℝ)^N*A*L))) ∧
          ∀ (l : Key) (h : ℤ) (φ : Key → X → ℝ) (wave : Key → ℝ),
            0 < h → (h:ℝ)*(w:ℝ) = 2*wave l →
            φ l = mat.extension.phase ∘ (mat.chart.symm : X → M) →
            let p := (max 1 ‖(2:ℝ) • mat.frequency‖)^N
            ForcingJet N w Ω mat.body (materialIntegerPhase (Finsupp.single l h) φ wave)
              (‖Complex.ofRealCLM‖*p + (2:ℝ)^N*p*‖Complex.I‖) := by
  obtain ⟨A,B,ha,hb,buy⟩ := exists_priced_harmonic_masks
    (isCompact_closedBall (0:X) (1/2:ℝ)) (show IsOpen (ball (0:X) 1) from isOpen_ball)
    (closedBall_subset_ball (by norm_num)) N
  refine ⟨A,B,ha,hb,?_⟩
  intro site mat c r W K amplitude π₀ wide region small held subordinate smooth Ω mask
  let O := ball c (r:ℝ)
  have room : mat.body ⊆ Ω := fun _ hx ↦ ⟨region (wide ▸ hx),mat.target hx⟩
  have outer : O ⊆ mat.body := by rw [wide]; exact ball_subset_closedBall
  have fit : O ⊆ Ω := outer.trans room
  have maps : MapsTo (fun y : X ↦ c + (r:ℝ) • y) (ball (0:X) 1) O := by
    intro y hy
    have unit : ‖y‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hy
    change dist (c + (r:ℝ) • y) c < (r:ℝ)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos r.property]
    simpa only [mul_one] using mul_lt_mul_of_pos_left unit r.property
  have inner : K ⊆ (fun y : X ↦ c + (r:ℝ) • y) '' closedBall (0:X) (1/2:ℝ) := by
    intro x hx
    have nearCenter := (subordinate (held ⟨x,hx,rfl⟩)).2
    change mat.chart (mat.chart.symm x) ∈ ball c ((r:ℝ)/2) at nearCenter
    rw [mat.chart.right_inv (mat.target (small hx)),mem_ball,dist_eq_norm] at nearCenter
    refine ⟨(r:ℝ)⁻¹ • (x-c),?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr r.property),inv_mul_le_iff₀ r.property]
      linarith
    · change c + (r:ℝ) • ((r:ℝ)⁻¹ • (x-c)) = x
      rw [smul_smul,mul_inv_cancel₀ r.property.ne',one_smul]
      abel
  have regular : ContDiffOn ℝ ∞ mask O :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas mat.localPhase.smoothChart)).contDiffOn.mono
      (fit.trans inter_subset_right)
  obtain ⟨source,χ,ss,cs,ks,equal,sc,cc,kc,flat,pay⟩ := buy c r O isOpen_ball maps mask regular
  have bound := kc.trans outer
  refine ⟨fun _ hx ↦ ⟨mat.target (small hx),room (small hx)⟩,source,χ,ss,cs,ks.trans fit,
    fun _ hx ↦ equal (inner hx),sc,cc,kc.trans fit,flat,bound,(image_mono bound).trans mat.window,?_,?_,?_⟩
  · rintro a z _ ⟨x,hx,eq⟩
    rw [← eq,mat.chart.right_inv (mat.target (bound hx))]
    exact bound hx
  · exact fun _ hz ↦ (mat.extension.body_germ hz).symm
  intro w changeFee
  have sample : mat.body ∩ O ⊆ O := inter_subset_right
  have atScale (v : Pos) (le : (v:ℝ) ≤ r) :
      ForcingJet N v Ω mat.body χ B ∧
      ∀ L : ℝ, ForcingJet N v Ω mat.body mask L →
        ForcingJet N v Ω mat.body source ((2:ℝ)^N*A*L) := by
    obtain ⟨cut,src⟩ := pay v le (mat.body ∩ O) sample
    refine ⟨harmonicWindow_extend sc kc cut,?_⟩
    intro L price
    have localPrice : ForcingJet N v O (mat.body ∩ O) mask L :=
      ⟨price.smooth.mono fit,price.budget.1.mono fit,price.budget.2.1,
        fun k hk x hx ↦ price.budget.2.2 k hk x hx.1⟩
    exact harmonicWindow_extend ss ks (src L localPrice)
  refine ⟨?_,?_,?_⟩
  · exact (atScale r le_rfl).1.change_width (v := w) le_rfl Subset.rfl Subset.rfl
  · intro L price
    by_cases narrow : (w:ℝ) ≤ r
    · simpa only [changeFee,max_eq_left ((div_le_one r.property).mpr narrow),one_pow,one_mul] using
        (atScale w narrow).2 L price
    · have smallWidth := harmonicNarrowJet (le_of_not_ge narrow) price
      exact ((atScale r le_rfl).2 L smallWidth).change_width (v := w) le_rfl Subset.rfl Subset.rfl
  · intro l h φ wave hp clock registered
    exact mat.harmonic_carrier_jet l h hp φ wave N w clock registered inter_subset_right mat.extension.bodyIn

#print axioms exists_buffered_harmonic_window

end BufferedHarmonicWindow

section HarmonicSupport
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open scoped Classical
set_option synthInstance.maxSize 4096
variable {ι₁ : Type*} [Fintype ι₁]

/-- Select the masks before solving for the profiles. The same pair that
realizes the complex strain and the observed prices is supported on the
compact image of the outer cutoff, inside the registered closed ball. -/
theorem exists_supported_harmonic_pair [T2Space M]
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (g : ℕ) (cG G₀ B₀ R₀ R_B F₀ E₀ : ℝ) (hcG : 0 < cG) (hg : 0 ≤ G₀)
    (hB : 0 ≤ B₀) (hR : 0 ≤ R₀) (hright : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ∃ A D₀ gate cut : ℝ, 0 ≤ A ∧ 0 ≤ D₀ ∧ 0 ≤ gate ∧ 0 ≤ cut ∧
    ∀ {site : MixedPhysicalSite Key ι₁ n M} (mat : FixedGaussianMaterial site)
      (c : X) (r : Pos) (W K : Set X) (amplitude π₀ : M → ℝ),
      mat.body = closedBall c (r:ℝ) → IsOpen W → closedBall c (r:ℝ) ⊆ W →
      K ⊆ mat.body → mat.chart.symm '' K ⊆ tsupport amplitude →
      tsupport amplitude ⊆ mat.chart.source ∩ (mat.chart : M → X) ⁻¹' ball c ((r:ℝ)/2) →
      ContMDiff IM 𝓘(ℝ,ℝ) ∞ π₀ →
      let e := mat.chart
      let Ω := W ∩ e.target
      let mask := π₀ ∘ (e.symm : X → M)
      ∃ source χ : X → ℝ, ContDiff ℝ ∞ source ∧ HasCompactSupport source ∧
        tsupport source ⊆ Ω ∧ EqOn source mask K ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
        (∀ x ∈ tsupport source, χ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        let room := e.symm '' tsupport χ
        IsCompact room ∧ room ⊆ e.symm '' closedBall c (r:ℝ) ∧ room ⊆ site.window mat.source ∧
        ∀ (w : Pos) (l : Key) (h : ℤ) (φ : Key → X → ℝ) (wave : Key → ℝ),
          0 < h → (h:ℝ)*(w:ℝ) = 2*wave l → φ l = mat.extension.phase ∘ (e.symm : X → M) →
          let carrier := materialIntegerPhase (Finsupp.single l h) φ wave
          let factor := (max 1 ((w:ℝ)/(r:ℝ)))^(g+2)
          let p := (max 1 ‖(2:ℝ) • mat.frequency‖)^(g+2)
          let osc := ‖Complex.ofRealCLM‖*p + (2:ℝ)^(g+2)*p*‖Complex.I‖
          ForcingJet (g+2) w Ω mat.body χ (factor*cut) ∧
          ForcingJet (g+2) w Ω mat.body carrier osc ∧
          (∀ L : ℝ, ForcingJet (g+2) w Ω mat.body mask L →
            ForcingJet (g+2) w Ω mat.body source (factor*((2:ℝ)^(g+2)*gate*L))) ∧
          ∀ (C : X → X × X) (R₁ R₂ : X → StrongDual ℝ S)
            (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
            (b : Pos), (b:ℝ) ≤ 1 →
            ContDiffOn ℝ ∞ (fun x ↦ (C x).1) Ω → ContDiffOn ℝ ∞ (fun x ↦ (C x).2) Ω →
            ContDiffOn ℝ ∞ R₁ Ω → ContDiffOn ℝ ∞ R₂ Ω →
            let T₁ := fun x ↦ source x • R₁ x
            let T₂ := fun x ↦ source x • R₂ x
            let G := site.reference ∘ (e.symm : X → M)
            let B := physicalMaterialShapeRow j site.σ G frame strength
            let c₁ := fun x ↦ χ x • (C x).1
            let c₂ := fun x ↦ χ x • (C x).2
            let H₁ := homogeneousStress j G c₁
            let H₂ := homogeneousStress j G c₂
            PhysicalSourceRowGeometry j site.σ G frame strength Ω mat.body b b (g+1)
              cG G₀ R₀ R_B F₀ E₀ →
            (∀ x ∈ mat.body, ‖B x‖ ≤ B₀) →
            ∃ P : QuarticModeField n M, ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
              tsupport P.realField ∪ tsupport P.imagField ⊆ room ∧
              (∀ x ∈ Ω, ∀ u v : X, let t := j.symm (symmetricSquareProduct X u v)
                let k := metricKernelProjection met (B x) t
                let strain := fun f ↦ quarticPacketComponent e u v
                  (linearStrain (I := IM) site.σ site.reference f) x
                (strain P.realField : ℂ) + Complex.I * (strain P.imagField : ℂ) =
                  carrier x * (((T₁ x t - T₁ x k : ℝ) : ℂ) + Complex.I * ((T₂ x t - T₂ x k : ℝ) : ℂ)) +
                    2 * ((H₁ x k : ℂ) + Complex.I * (H₂ x k : ℂ))) ∧
              ∀ (L H R : ℝ), (w:ℝ) ≤ b →
                ForcingJet (g+1) w Ω mat.body c₁ L → ForcingJet (g+1) w Ω mat.body c₂ L →
                ForcingJet (g+1) w Ω mat.body H₁ H → ForcingJet (g+1) w Ω mat.body H₂ H →
                ForcingJet (g+1) w Ω mat.body T₁ R → ForcingJet (g+1) w Ω mat.body T₂ R →
                let rotated := (2:ℝ)^(g+1)*((‖Complex.reCLM‖+‖Complex.imCLM‖)*osc)*R
                let cost := A * (|site.σ| * L) + D₀ * (H + |(1/2:ℝ)| * rotated)
                let price := packetTransitionPrice (site.transition (g-2)) g *
                  ((max 1 (site.δ/(w:ℝ)))^g * (cost/(w:ℝ)))
                ∀ a z, z ∈ site.obs a →
                  NativePacketBound (site.chart a) z g site.δ P.realField
                    (if (site.chart a).symm z ∈ tsupport P.realField then price else 0) ∧
                  NativePacketBound (site.chart a) z g site.δ P.imagField
                    (if (site.chart a).symm z ∈ tsupport P.imagField then price else 0) := by
  obtain ⟨A,D₀,ha,hd,buy⟩ := exists_observed_harmonic_pair
    (κ := Key) (ι₁ := ι₁) (M := M) (q := q) j met positive g cG G₀ B₀ R₀ R_B F₀ E₀ hcG hg hB hR hright hF hE
  obtain ⟨gate,cut,hg₁,hc₁,masks⟩ := exists_buffered_harmonic_window (n := n) (M := M) (ι₁ := ι₁) (g+2)
  refine ⟨A,D₀,gate,cut,ha,hd,hg₁,hc₁,?_⟩
  intro site mat c r W K amplitude π₀ wide op region small held subordinate smooth e Ω mask
  obtain ⟨_,source,χ,ss,cs,ks,equal,sc,cc,kc,flat,bound,window,sample,_,jets⟩ :=
    masks mat c r W K amplitude π₀ wide region small held subordinate smooth
  refine ⟨source,χ,ss,cs,ks,equal,sc,cc,kc,flat,?_⟩
  intro room
  have compact : IsCompact room := (show IsCompact (tsupport χ) from cc).image_of_continuousOn
    (e.continuousOn_symm.mono (kc.trans inter_subset_right))
  have fit : room ⊆ e.symm '' closedBall c (r:ℝ) := by
    rw [← wide]
    exact image_mono bound
  refine ⟨compact,fit,window,?_⟩
  intro w l h φ wave hp clock registered carrier factor p osc
  obtain ⟨cutJet,sourceJet,carrierJet⟩ := jets w
  have paid := carrierJet l h φ wave hp clock registered
  refine ⟨cutJet,paid,sourceJet,?_⟩
  intro C R₁ R₂ frame strength b hb reg₁ reg₂ sr₁ sr₂ T₁ T₂ G B c₁ c₂ H₁ H₂ geo zero
  have off (x : X) (_ : x ∈ Ω) (out : x ∉ tsupport χ) : T₁ x = 0 ∧ T₂ x = 0 := by
    have missing : x ∉ tsupport source := fun hit ↦ out (subset_tsupport χ
      (show χ x ≠ 0 by rw [(flat x hit).eq_of_nhds]; exact one_ne_zero))
    simp [T₁,T₂,image_eq_zero_of_notMem_tsupport missing]
  have active : mat.body ⊆ Ω := fun _ hx ↦ ⟨region (wide ▸ hx),mat.target hx⟩
  have slope : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  obtain ⟨P,sm,realHit,imagHit,strain,price⟩ :=
    buy site mat.source site.reference site.smooth site.σ slope χ C carrier T₁ T₂ frame strength
      Ω mat.body (tsupport χ) b hb (op.inter e.open_target) active inter_subset_right cc kc Subset.rfl
      off sc.contDiffOn reg₁ reg₂ paid.smooth (ss.contDiffOn.smul sr₁) (ss.contDiffOn.smul sr₂) geo zero
  refine ⟨P,sm,union_subset realHit imagHit,strain,?_⟩
  intro L H R narrow u v hu hv t₁ t₂
  have low : ForcingJet (g+1) w Ω mat.body carrier osc :=
    ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
      fun k hk ↦ paid.budget.2.2 k (hk.trans (Nat.le_succ _))⟩
  exact price w L H R osc narrow u v hu hv t₁ t₂ low window sample

#print axioms exists_supported_harmonic_pair

/-- On each grid cell retain just the partition support and the compact
cutoff images of its selected single-letter returns. This is the least
such family, even among windows that are not closed. -/
theorem RegisteredGridSpectrum.exists_harmonic_rooms [T2Space M]
    {κ Cut : Type*} [DecidableEq κ] [Fintype Cut]
    {site : MixedPhysicalSite κ ι₁ n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum site U V Z i Cut) :
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    let cell := fun a : Fin G.count ↦ mixedGridCell G.labels a
    ∀ (room : ∀ a, single a → Set M), (∀ a h, IsCompact (room a h)) →
      ∃ windows : Cut → Set M, (∀ c, IsClosed (windows c)) ∧
        (∀ c, tsupport (G.partition c) ⊆ windows c) ∧
        (∀ a h, room a h ⊆ windows (cell a)) ∧
        (∀ (p : Fin G.count → QuarticModeField n M),
          (∀ a h, tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ room a h) →
          ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ windows (cell a)) ∧
        ∀ other : Cut → Set M, (∀ c, tsupport (G.partition c) ⊆ other c) →
          (∀ a h, room a h ⊆ other (cell a)) → ∀ c, windows c ⊆ other c := by
  intro single cell room compact
  let members := fun c ↦ {a : Fin G.count // single a ∧ cell a = c}
  let windows := fun c ↦ tsupport (G.partition c) ∪ ⋃ a : members c, room a.val a.property.1
  have placed (a : Fin G.count) (h : single a) : room a h ⊆ windows (cell a) := by
    intro x hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨a,h,rfl⟩,hx⟩)
  refine ⟨windows,?_,fun _ ↦ subset_union_left,placed,?_,?_⟩
  · intro c
    exact (isClosed_tsupport _).union (isClosed_iUnion_of_finite
      (fun a : members c ↦ (compact a.val a.property.1).isClosed))
  · intro p hp a h
    exact (hp a h).trans (placed a h)
  · intro other part fit c x hx
    rcases hx with h | h
    · exact part c h
    obtain ⟨a,ha⟩ := mem_iUnion.mp h
    rw [← a.property.2]
    exact fit a.val a.property.1 ha

#print axioms RegisteredGridSpectrum.exists_harmonic_rooms

end HarmonicSupport

section HarmonicGridDerivative
open CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] [T2Space M] [CompactSpace M]
set_option synthInstance.maxSize 4096

private def harmonicGridBump (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨Real.sqrt (n:ℝ)+1/2,Real.sqrt (n:ℝ)+1,by positivity,by linarith⟩

private theorem harmonicGridBump_support (c : X) (b : Pos) :
    tsupport ((harmonicGridBump n : X → ℝ) ∘ GaussianPrimary.offset c b) ⊆
      closedBall c (materialGridRadius n b) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  have live := subset_tsupport (harmonicGridBump n : X → ℝ)
    (show harmonicGridBump n (GaussianPrimary.offset c b z) ≠ 0 from hz)
  rw [(harmonicGridBump n).tsupport_eq,mem_closedBall,dist_zero_right] at live
  change ‖(b:ℝ)⁻¹ • (z-c)‖ ≤ Real.sqrt (n:ℝ)+1 at live
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.2),inv_mul_le_iff₀ b.2] at live
  rw [mem_closedBall,dist_eq_norm,materialGridRadius,mul_comm]
  exact live

private theorem harmonicGridBump_placement (site : MixedPhysicalSite Key I n M)
    (origins : I → X) (b : Pos) (o : I) (idx : Fin n → ℤ)
    (fits : 2*materialGridRadius n b ≤ site.atlas.radius) :
    let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
    let c := nativeGridCenter (origins o) b idx
    let e := site.chart o
    ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
      (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      ∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ e.symm '' closedBall c (materialGridRadius n b) ∧
        x ∈ site.atlas.observationBody o ∧
        θ =ᶠ[𝓝 x] ((harmonicGridBump n : X → ℝ) ∘ GaussianPrimary.offset c b) ∘ (e : M → X) := by
  intro body c e
  by_cases live : body.Nonempty
  · let «D» := closedBall c (materialGridRadius n b)
    let η := harmonicGridBump n
    let f := (η : X → ℝ) ∘ GaussianPrimary.offset c b
    have sf : ContDiff ℝ ∞ f := η.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
    have active : (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty := by
      obtain ⟨x,hx⟩ := live
      exact ⟨e x,x,hx,rfl⟩
    have obs := physicalGrid_closedBall_observed site origins b o idx active fits
    have inside : «D» ⊆ e.target := fun _ hz ↦
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ (obs hz)
    have compact : IsCompact (e.symm '' «D») :=
      (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono inside)
    have buffer : closure (e.symm '' «D») ⊆ e.source := by
      rw [compact.isClosed.closure_eq]
      rintro _ ⟨z,hz,rfl⟩
      exact e.map_target (inside hz)
    obtain ⟨smooth,supp,source,_⟩ :=
      CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
        e (nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale)
        f sf.contDiffOn (harmonicGridBump_support c b) buffer
    rw [compact.isClosed.closure_eq] at supp
    let θ := e.source.indicator (f ∘ (e : M → X))
    have germ (x : M) (hx : x ∈ e.source) : θ =ᶠ[𝓝 x] f ∘ (e : M → X) := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    refine ⟨θ,smooth,?_,?_⟩
    · intro x hx
      have src : x ∈ e.source := site.atlas.subordinate o
        (physicalGridMask_tsupport site.atlas site.center site.scale origins b o idx hx)
      have member : e x ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx :=
        ⟨x,hx,rfl⟩
      let v := e x - c
      have each (k : Fin n) : (v k)^2 ≤ (b:ℝ)^2 := by
        have bound := physicalGridSourceBody_coordinate site origins b o idx member k
        exact sq_le_sq.mpr (by rw [abs_of_pos b.2]; exact bound.trans (by linarith only [b.2.le]))
      have sum : ‖v‖^2 ≤ (n:ℝ)*(b:ℝ)^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
          Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
      have radical : ‖v‖ ≤ Real.sqrt (n:ℝ)*(b:ℝ) := by
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) b.2.le)).mp
        simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum
      have core : GaussianPrimary.offset c b (e x) ∈ ball (0:X) η.rIn := by
        rw [mem_ball,dist_zero_right]
        change ‖(b:ℝ)⁻¹ • v‖ < Real.sqrt (n:ℝ)+1/2
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.2),inv_mul_lt_iff₀ b.2]
        exact radical.trans_lt (by linarith only [b.2])
      have sd : Continuous (GaussianPrimary.offset c b) :=
        (show ContDiff ℝ ∞ (GaussianPrimary.offset c b) from
          (contDiff_id.sub contDiff_const).const_smul _).continuous
      exact (germ x src).trans ((η.eventuallyEq_one_of_mem_ball core).comp_tendsto
        (sd.continuousAt.comp (e.continuousAt src)))
    · intro x hx
      refine ⟨live,supp hx,?_,germ x (source hx)⟩
      obtain ⟨z,hz,rfl⟩ := supp hx
      have raw : z ∈ tsupport (nativeOuterCutoff (site.atlas.cutoff o) (site.center o) site.scale) := obs hz
      rw [nativeOuterCutoff_tsupport] at raw
      exact ⟨_,raw,rfl⟩
  · refine ⟨fun _ ↦ 0,contMDiff_const,fun x hx ↦ (live ⟨x,hx⟩).elim,?_⟩
    intro x hx
    have zero : (fun _ : M ↦ (0:ℝ)) =ᶠ[𝓝 x] fun _ ↦ 0 := by rfl
    exact ((notMem_tsupport_iff_eventuallyEq.mpr zero) hx).elim

/-- One price before the site, centers, mode labels and all lattice positions.
At every width up to the mesh, the grid gate has a constant price. Multiply
before changing width, so the product pays only one scale ratio. -/
theorem exists_harmonic_grid_product_price
    (A : BufferedScalarAtlas I n M) (window : I → Set M)
    (closed : ∀ i, IsClosed (window i)) (inside : ∀ i, window i ⊆ (A.chart i).source)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (site : MixedPhysicalSite Key I n M), site.atlas = A → site.window = window →
    ∀ (origins : I → X) (b : Pos) (o : I) (idx : Fin n → ℤ),
      (b:ℝ) ≤ 1 → 2*materialGridRadius n b ≤ site.atlas.radius →
      let body := tsupport (physicalGridMask site.atlas site.center site.scale origins b o idx)
      ∃ θ : M → ℝ, ContMDiff IM 𝓘(ℝ,ℝ) ∞ θ ∧
        (∀ x ∈ body, θ =ᶠ[𝓝 x] fun _ ↦ 1) ∧
        (∀ x ∈ tsupport θ, body.Nonempty ∧ x ∈ (site.chart o).symm ''
          closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)) ∧
        ∀ (a : I) (Ω Z : Set X), IsOpen Ω → Ω ⊆ (site.chart a).target → Z ⊆ Ω →
          (site.chart a).symm '' Z ⊆ site.window a →
          let gate := θ ∘ ((site.chart a).symm : X → M)
          ForcingJet N b Ω Z gate C ∧
          ∀ (v w : Pos), (v:ℝ) ≤ b → ∀ (χ : X → ℝ) («D» : ℝ), ForcingJet N v Ω Z χ «D» →
            ForcingJet N w Ω Z (fun x ↦ gate x * χ x)
              ((max 1 ((w:ℝ)/(v:ℝ)))^N*((2:ℝ)^N*C*«D»)) := by
  let K (o a : I) := A.chart a '' (A.observationBody o ∩ window a)
  have compact (o a : I) : IsCompact (K o a) :=
    ((A.compact_observationBody o).inter_right (closed a)).image_of_continuousOn
      ((A.chart a).continuousOn.mono (fun _ hx ↦ inside a hx.2))
  have sub (o a : I) : K o a ⊆ (A.chart a).target ∩ (A.chart a).symm ⁻¹' (A.chart o).source := by
    rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
    have src := inside a ha
    exact ⟨(A.chart a).map_source src,by
      simpa only [mem_preimage,(A.chart a).left_inv src] using A.observationBody_subset_source o hx⟩
  obtain ⟨T,one,power⟩ := exists_finite_nativeTransition_power_bound A.chart A.smoothChart K compact sub N
  let η := harmonicGridBump n
  obtain ⟨d,hd,bounds⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    η.hasCompactSupport isOpen_univ (Set.subset_univ _) (η : X → ℝ) η.contDiff.contDiffOn
  let F := ∑ k ∈ Finset.range (N+1), d k
  have nn : 0 ≤ F := Finset.sum_nonneg fun k _ ↦ hd k
  have outer (z : X) (k : ℕ) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k (η : X → ℝ) z‖ ≤ F := by
    by_cases active : z ∈ tsupport (η : X → ℝ)
    · exact (bounds k z active).trans
        (Finset.single_le_sum (fun l _ ↦ hd l) (by simpa using hk : k ∈ Finset.range (N+1)))
    have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
    rw [eq.eq_of_nhds]
    change ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0:ℝ)) z‖ ≤ F
    rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact nn
  obtain ⟨C,hC,buy⟩ := ForcingJet.exists_weighted_composition_price (n := n) (η : X → ℝ) N F (T^N) nn
  refine ⟨C,hC,?_⟩
  intro site atlasEq windowEq origins b o idx small fits body
  subst A
  subst window
  obtain ⟨θ,smooth,flat,placed⟩ := harmonicGridBump_placement site origins b o idx fits
  refine ⟨θ,smooth,flat,fun x hx ↦ ⟨(placed x hx).1,(placed x hx).2.1⟩,?_⟩
  intro a Ω Z op target samples held gate
  let e := site.chart o
  let u := site.chart a
  let c := nativeGridCenter (origins o) b idx
  let O := u.target ∩ (u.symm : X → M) ⁻¹' e.source
  let g := (e : M → X) ∘ (u.symm : X → M)
  let row : X → X := (b:ℝ)⁻¹ • (g - fun _ : X ↦ c)
  have maximal (i : I) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have sg : ContDiffOn ℝ ∞ g O := maximalTransition_contDiffOn (maximal o) (maximal a)
  have opened : IsOpen O := u.isOpen_inter_preimage_symm e.open_source
  have sr : ContDiffOn ℝ ∞ row O := by
    change ContDiffOn ℝ ∞ (fun z ↦ (b:ℝ)⁻¹ • (g z - c)) O
    exact (sg.sub (contDiffOn_const (c := c))).const_smul (b:ℝ)⁻¹
  have regular : ContDiffOn ℝ ∞ gate Ω :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (maximal a))).contDiffOn.mono target
  have paid : ForcingJet N b Ω Z gate C := by
    refine ⟨regular,regular.of_le (by simp),hC,?_⟩
    intro k hk z hz
    have obs : z ∈ u.target := target (samples hz)
    by_cases live : u.symm z ∈ tsupport θ
    · obtain ⟨_,_,inBody,germ⟩ := placed _ live
      have here : z ∈ O := ⟨obs,site.atlas.observationBody_subset_source o inBody⟩
      have tr (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ N) : ‖iteratedFDeriv ℝ j g z‖ ≤ T^j := by
        apply power o a (site.center o) (site.center a) site.scale site.smallScale j hj hn z
        exact ⟨u.symm z,⟨inBody,held ⟨z,hz,rfl⟩⟩,(site.atlas.chart a).right_inv obs⟩
      have inner (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ N) :
          ∀ x ∈ ({z} : Set X), (b:ℝ)^j * ‖iteratedFDeriv ℝ j row x‖ ≤ T^N := by
        intro x hx
        rw [mem_singleton_iff.mp hx]
        have reg : ContDiffAt ℝ (j : ℕ∞ω) g z := (sg.contDiffAt (opened.mem_nhds here)).of_le (by simp)
        unfold row
        rw [iteratedFDeriv_const_smul_apply (a := (b:ℝ)⁻¹) (f := g - fun _ : X ↦ c)
          (reg.sub (contDiffAt_const (c := c))),
          iteratedFDeriv_sub_apply (f := g) (g := fun _ : X ↦ c) reg contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : j ≠ 0) c,
          Pi.zero_apply,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.2),← mul_assoc]
        have scale : (b:ℝ)^j * (b:ℝ)⁻¹ ≤ 1 := by
          have less := pow_le_pow_of_le_one b.2.le small hj
          rw [pow_one] at less
          exact (mul_le_mul_of_nonneg_right less (inv_nonneg.mpr b.2.le)).trans_eq (mul_inv_cancel₀ b.2.ne')
        exact (mul_le_of_le_one_left (norm_nonneg _) scale).trans
          ((tr j hj hn).trans (pow_le_pow_right₀ one hn))
      have jet := buy b O {z} row opened (singleton_subset_iff.mpr here) sr
        (η.contDiff.comp_contDiffOn sr) inner (fun x _ ↦ ⟨η.contDiff.contDiffAt,outer _⟩)
      have same : gate =ᶠ[𝓝 z] (η : X → ℝ) ∘ row :=
        germ.comp_tendsto (u.symm.continuousAt obs)
      rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
      exact jet.budget.2.2 k hk z (mem_singleton _)
    · have zero : gate =ᶠ[𝓝 z] (fun _ : X ↦ (0:ℝ)) :=
        (notMem_tsupport_iff_eventuallyEq.mp live).comp_tendsto (u.symm.continuousAt obs)
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
      exact hC
  refine ⟨paid,?_⟩
  intro v w le χ «D» jet
  exact (ForcingJet.product op samples (harmonicNarrowJet le paid) jet).change_width
    (v := w) (le_refl N) (Subset.refl Ω) (Subset.refl Z)

#print axioms exists_harmonic_grid_product_price
end HarmonicGridDerivative

end StrainResidual

/-- Read the four separately priced components at the actual reached site.
The new phase table only changes the carriers. The forcing, observation
sets, smoothed reference and native scale still belong to the same state.
The chosen block prices therefore pay for this very packet, without a
common bound on the four fees or an inverse for every integer word. -/
theorem physicalQuarticPacketSolve_of_registered_components
    {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»] [DecidableEq κ]
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (P : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (book : QuarticBlockPrices B
      (fun j ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (j+1))) (K j) (fee j))
      (fun j ↦ quarticBlockVelocityPrice (K j)))
    (components : FeedbackComponentWeights
      ((reachedMixedPhysicalSite A B c s hs g F smooth μ hμ hμ₁ r P p windows).withMaterialPhases phase wave)
      (B.block (r+1)).grade (K r) (fee r)) :
    PhysicalQuarticPacketSolve A c s hs B.block g F ((s:ℝ)*μ) r P.β p := by
  have paid : PricedQuarticWeights A c s hs B.block g F ((s:ℝ)*μ) r P.β p (K r) (fee r)
      components.weights := by
    intro i b z hz
    exact components.prices i b z hz
  have velocity : quarticBlockVelocityPrice (K r) ≤ (B.block r).velocityPrice :=
    (book r).2.2.2.ge
  have comparison : quarticBlockComparisonPrice (B.block (r+1)).grade (K r) (fee r) ≤
      (B.block r).comparisonPrice := by
    rw [(book (r+1)).1]
    exact (book r).2.2.1.ge
  exact ⟨QuarticPacketFamily.ofWeights components.weights,
    PricedQuarticWeights.packet A c s hs B.block g F ((s:ℝ)*μ) paid velocity comparison⟩

#print axioms physicalQuarticPacketSolve_of_registered_components

/-- Assemble the three registered returns with the actual lower outputs.
For the uniform five-unit estimate we charge a common bound directly, so
the four equal charges are counted only once in the block inequalities. -/
theorem physicalQuarticPacketSolve_of_split_stages
    {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (c : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ)
    (P : PhysicalFeedbackParameters n r) (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A κ) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄] :
    let site := reachedMixedPhysicalSite A B c s hs g Fstar smooth μ hμ hμ₁ r P p windows
    let m := (B.block (r+1)).grade
    let price : ℝ := ((5 : ℝ≥0) : ℝ)
    4 * price ≤ (B.block r).velocityPrice →
    4 * price + (2 : ℝ)^m * (10 * price^2) ≤ (B.block r).comparisonPrice →
    ∀ (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
      (second : RegisteredSplitStage (q:=q) j dual basis site phase wave r m raw cost
        primary.selected primary.selected primary.selected 0 C₂)
      (third : RegisteredSplitStage (q:=q) j dual basis site phase wave r m raw cost
        primary.selected second.output primary.selected 1 C₃),
      RegisteredSplitStage (q:=q) j dual basis site phase wave r m raw cost
        primary.selected second.output third.output 2 C₄ →
      PhysicalQuarticPacketSolve A c s hs B.block g Fstar ((s:ℝ)*μ) r P.β p := by
  intro site m price velocity comparison primary second third fourth
  obtain ⟨parts,_⟩ := feedbackComponents_of_split_stages (q:=q) j dual basis site phase wave
    r m raw cost primary second third fourth
  let live := site.withMaterialPhases phase wave
  refine ⟨QuarticPacketFamily.ofWeights parts.weights, ?_⟩
  intro b z hz
  change z ∈ live.obs b at hz
  refine ⟨quarticPacketPrices_of_weightPrices parts.weights live.demand live.reference
    (live.chart b) z (B.block r) m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
    price price (5 : ℝ≥0).property velocity comparison ?_⟩
  intro i
  exact (parts.prices i b z hz).some

#print axioms physicalQuarticPacketSolve_of_split_stages

/-- Assemble the registered fields on the original material windows, before
any late choice of phases.  The primary uses only one unit of each budget.
Each later return is charged at its own index.  The equality fixes all four
outputs at once, including the fields seen by the next forcing. -/
theorem feedbackComponents_on_original_windows_of_split_stages
    {M «ι» κ J S F : Type*} {q : ℕ} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄]
    (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
    (second : RegisteredSplitStage (q:=q) j dual basis site phase wave r m raw cost
      primary.selected primary.selected primary.selected 0 C₂)
    (third : RegisteredSplitStage (q:=q) j dual basis site phase wave r m raw cost
      primary.selected second.output primary.selected 1 C₃)
    (fourth : RegisteredSplitStage (q:=q) j dual basis site phase wave r m raw cost
      primary.selected second.output third.output 2 C₄)
    {K fee : Fin 4 → ℝ≥0}
    (movement : ∀ i, (if i = 0 then (1:ℝ) else 5) ≤ (K i : ℝ))
    (comparison : ∀ i, (if i = 0 then (1:ℝ) else 5) ≤ (fee i : ℝ)) :
    ∃ parts : FeedbackComponentWeights site m K fee,
      parts.weights = ![primary.selected.weight,second.output.weight,third.output.weight,fourth.output.weight] := by
  have width : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  apply feedbackComponents_of_fixed_weights
  intro i
  fin_cases i
  · exact quarticComponentSolve_retain_field primary.componentSolve le_rfl site.positive.le width
      (movement 0) (comparison 0) rfl
  · exact quarticComponentSolve_retain_field second.solve le_rfl site.positive.le width
      (movement 1) (comparison 1) rfl
  · exact quarticComponentSolve_retain_field third.solve le_rfl site.positive.le width
      (movement 2) (comparison 2) rfl
  · exact quarticComponentSolve_retain_field fourth.solve le_rfl site.positive.le width
      (movement 3) (comparison 3) rfl

#print axioms feedbackComponents_on_original_windows_of_split_stages

#print axioms ForcingJet.exists_open_neighborhood
#print axioms PhysicalIterationStandard.exists_collared_spatial_mesh
#print axioms collaredSpatialMaterialData
#print axioms PhysicalIterationStandard.exists_spatial_collared_quartic
#print axioms PhysicalIterationStandard.spatialCollaredPrimaryCosts
#print axioms PhysicalIterationStandard.spatialCollaredQuarticFromReconstruction
#print axioms PhysicalIterationStandard.exists_selected_spatial_collared_components
#print axioms PhysicalIterationStandard.exists_selected_spatial_collared_history
#print axioms PhysicalIterationStandard.spatialCollaredComponentsFromReconstruction
#print axioms spatialCollared_primary_double_velocity_grams

section MeanPair
open CriticalEmbedding.Phase1
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

private def halfMeanField (P : QuarticMeanField n M) : QuarticMeanField n M :=
  ⟨(1/2:ℝ) • P.field, (show ContDiff ℝ ∞ (fun v : Y => (1/2:ℝ) • v) from
    contDiff_id.const_smul _).contMDiff.comp P.smooth⟩

/-- Restrict a reading and halve its forcing on the original stress row.
In particular no new right inverse or rank condition is required. -/
private theorem halfMeanReading {G : M → Y} {e : OpenPartialHomeomorph M X}
    {σ : ℝ} {P : QuarticMeanField n M} {O W : Set X} {read : X → X → X → ℝ}
    (live : NormalMeanReading G e σ P O read) (sub : W ⊆ O) :
    NormalMeanReading G e σ (halfMeanField P) W (fun u v z => (1/2:ℝ) * read u v z) := by
  cases live with
  | inactive outside =>
    have incl : tsupport (halfMeanField P).field ⊆ tsupport P.field :=
      tsupport_smul_subset_right (fun _ : M => (1/2:ℝ)) P.field
    simp only [mul_zero]
    exact .inactive (fun z hz h => outside z (sub hz) (incl h))
  | active B inside same ann =>
    let A := { B with
      forcing := (1/2:ℝ) • B.forcing
      forcingSmooth := B.forcingSmooth.const_smul (1/2:ℝ)
      vanishes := fun z hz ho => by
        rw [Pi.smul_apply, B.vanishes z hz ho, smul_zero] }
    have position (z : X) : A.position z = (1/2:ℝ) • B.position z := by
      have coef : A.coefficient z = (1/2:ℝ) • B.coefficient z := by
        ext v
        change (-1/2:ℝ) * ((1/2:ℝ) * B.forcing z (metricRowRightInverse (B.metric z) (B.row z) v)) =
          (1/2:ℝ) * ((-1/2:ℝ) * B.forcing z (metricRowRightInverse (B.metric z) (B.row z) v))
        ring
      unfold NormalMeanChart.position
      rw [coef,map_smul,map_smul] <;> rfl
    refine NormalMeanReading.active A (sub.trans inside) ?_ ?_
    · intro z hz
      change (1/2:ℝ) • (P.field ∘ (e.symm : X → M)) z = A.position z
      rw [same (sub hz),position]
    · intro z hz q hq
      change (1/2:ℝ) * B.forcing z q = 0
      rw [ann z (sub hz) q hq,mul_zero]

private theorem halfPair_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : X → V} {z : X} {k : ℕ}
    (hf : ContDiffAt ℝ k f z) (hg : ContDiffAt ℝ k g z) :
    ‖iteratedFDeriv ℝ k ((1/2:ℝ) • (f+g)) z‖ ≤
      (1/2:ℝ) * (‖iteratedFDeriv ℝ k f z‖ + ‖iteratedFDeriv ℝ k g z‖) := by
  have reg : ContDiffAt ℝ k (f+g) z := hf.add hg
  have split : iteratedFDeriv ℝ k (f+g) z =
      iteratedFDeriv ℝ k f z + iteratedFDeriv ℝ k g z := iteratedFDeriv_add_apply hf hg
  rw [iteratedFDeriv_const_smul_apply (a := (1/2:ℝ)) reg, split,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

/-- Each estimate is read at the same physical point. Openness allows
different original windows, without a global extension of either germ. -/
theorem QuarticComponentJet.average {f g : X → ℝ} {z : X} {k : ℕ} {δ c d : ℝ}
    (F₀ : QuarticComponentJet f z k δ c) (G₀ : QuarticComponentJet g z k δ d) (hδ : 0 ≤ δ) :
    Nonempty (QuarticComponentJet (fun y => (1/2:ℝ) * (f y + g y)) z k δ ((1/2:ℝ)*(c+d))) := by
  have hf := F₀.reg.contDiffAt (F₀.isOpen.mem_nhds F₀.mem)
  have hg := G₀.reg.contDiffAt (G₀.isOpen.mem_nhds G₀.mem)
  have mem : z ∈ F₀.window ∩ G₀.window := ⟨F₀.mem,G₀.mem⟩
  have op := F₀.isOpen.inter G₀.isOpen
  refine ⟨⟨_,op,mem,((hf.add hg).const_smul (1/2:ℝ)).contDiffWithinAt,?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen k op mem]
  have a := F₀.bound
  have b := G₀.bound
  rw [iteratedFDerivWithin_of_isOpen k F₀.isOpen F₀.mem] at a
  rw [iteratedFDerivWithin_of_isOpen k G₀.isOpen G₀.mem] at b
  refine (mul_le_mul_of_nonneg_left (halfPair_derivative hf hg) (pow_nonneg hδ k)).trans ?_
  linarith only [a,b]

private theorem halfPair_movement {f g : X → Y} {z : X} (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    meanObservationPrice ((1/2:ℝ) • (f+g)) z m δ ≤
      (1/2:ℝ) * (meanObservationPrice f z m δ + meanObservationPrice g z m δ) := by
  unfold meanObservationPrice
  apply max_le
  · rw [Pi.smul_apply, Pi.add_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))) (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (le_max_right _ _) (le_max_right _ _))
      (by norm_num : (0:ℝ) ≤ 1/2))
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [norm_iteratedFDeriv_fderiv]
    have h := halfPair_derivative (k := j.val+1) (hf.of_le (by simp)) (hg.of_le (by simp))
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hδ j.val)).trans_eq (by ring)

variable {κ L J S F : Type*} {q : ℕ} [DecidableEq κ] [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [T2Space M] [CompactSpace M]

private theorem smoothMeanChart (site : MixedPhysicalSite κ L n M)
    (a : L) (z : X) (hz : z ∈ site.obs a) (P : QuarticMeanField n M) :
    ContDiffAt ℝ ∞ (P.field ∘ ((site.chart a).symm : X → M)) z := by
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale) target
  exact (P.smooth.contMDiffAt.comp z inverse).contDiffAt

set_option maxHeartbeats 4600000 in
/-- Combine two paid mean packets on their original charts, retaining every
summand and charging the arithmetic mean of the two original costs.
The identity is required on the actual formal mean of the third packet. -/
def MaterialGridMeanData.average
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {β : Module.Basis J ℝ (StrongDual ℝ (E n))}
    {basis : Module.Basis J ℝ F} {site : MixedPhysicalSite κ L n M}
    {phase : κ → M → ℝ} {wave : κ → ℝ} {r m : ℕ}
    {rates : Fin 3 → MixedInverseRates} {raw : NativeGridSeedCosts}
    {U V Z U₀ V₀ Z₀ U₁ V₁ Z₁ : MixedPhysicalWeight κ n M} {i : Fin 3}
    (A : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw U₀ V₀ Z₀ i)
    (B : MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw U₁ V₁ Z₁ i)
    (agree : let T := site.withMaterialPhases phase wave
      ∀ a u v y, (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y =
        (1/2:ℝ) * ((mixedChartLift T U₀ V₀ Z₀ i).formalMean a (T.chart a) u v y +
                    (mixedChartLift T U₁ V₁ Z₁ i).formalMean a (T.chart a) u v y)) :
    MaterialGridMeanData (q:=q) j β basis site phase wave r m rates raw U V Z i := by
  classical
  let T := site.withMaterialPhases phase wave
  let Idx := Fin A.count ⊕ Fin B.count
  let pick : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let both : Idx → QuarticMeanField n M := Sum.elim A.summands B.summands
  let means := fun l => halfMeanField (both (pick l))
  let value := fun a z => (1/2:ℝ) * (A.value a z+B.value a z)
  let error := fun a z k => (1/2:ℝ) * (A.error a z k+B.error a z k)
  have hδ : 0 ≤ T.δ := Real.rpow_nonneg T.positive.le _
  refine ⟨_,means,value,error,?_,?_,?_,?_,?_⟩
  · intro a z hz
    let P := finiteNormalMean Finset.univ A.summands
    let Q := finiteNormalMean Finset.univ B.summands
    have fields : (finiteNormalMean Finset.univ means).field =
        (1/2:ℝ) • (P.field + Q.field) := by
      change (∑ l, (1/2:ℝ) • (both (pick l)).field) = _
      rw [← Finset.smul_sum, pick.sum_comp (fun k => (both k).field)]
      simp only [Idx,Fintype.sum_sum_type,both,Sum.elim_inl,Sum.elim_inr,P,Q,finiteNormalMean]
    rw [fields]
    exact (halfPair_movement _ hδ (smoothMeanChart T a z hz P) (smoothMeanChart T a z hz Q)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (A.movement a z hz) (B.movement a z hz)) (by norm_num))
  · intro a z hz k hk u v
    obtain ⟨O₀,read₀,f,c₀,d₀,op₀,mem₀,act₀,pay₀,⟨left₀⟩,⟨right₀⟩⟩ := A.remaining a z hz k hk u v
    obtain ⟨O₁,read₁,g,c₁,d₁,op₁,mem₁,act₁,pay₁,⟨left₁⟩,⟨right₁⟩⟩ := B.remaining a z hz k hk u v
    let row : Idx → X → X → X → ℝ := Sum.elim read₀ read₁
    let read := fun l s t y => (1/2:ℝ) * row (pick l) s t y
    let avg := fun y => (1/2:ℝ) * (f y + g y)
    refine ⟨O₀ ∩ O₁,read,avg,(1/2:ℝ)*(c₀+c₁),(1/2:ℝ)*(d₀+d₁),op₀.inter op₁,
      ⟨mem₀,mem₁⟩,?_,?_,?_,?_⟩
    · intro l _
      have live (p : Idx) : NormalMeanReading T.G (T.chart a) T.slope (halfMeanField (both p))
          (O₀ ∩ O₁) (fun s t y => (1/2:ℝ) * row p s t y) := by
        cases p with
        | inl x => exact halfMeanReading (act₀ x (Finset.mem_univ _)) Set.inter_subset_left
        | inr x => exact halfMeanReading (act₁ x (Finset.mem_univ _)) Set.inter_subset_right
      exact live (pick l)
    · dsimp only [error]
      linarith only [pay₀,pay₁]
    · have eq : (fun y => (mixedChartLift T U V Z i).formalMean a (T.chart a) u v y - avg y) =
          fun y => (1/2:ℝ) * (((mixedChartLift T U₀ V₀ Z₀ i).formalMean a (T.chart a) u v y - f y) +
            ((mixedChartLift T U₁ V₁ Z₁ i).formalMean a (T.chart a) u v y - g y)) := by
        funext y
        rw [agree a u v y]
        unfold avg
        ring
      rw [eq]
      exact left₀.average left₁ hδ
    · have eq : (fun y => avg y - ∑ l, read l u v y) =
          fun y => (1/2:ℝ) * ((f y - ∑ l, read₀ l u v y) + (g y - ∑ l, read₁ l u v y)) := by
        funext y
        dsimp only [read,avg]
        rw [← Finset.mul_sum, pick.sum_comp (fun p => row p u v y)]
        simp only [Idx, Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr]
        ring
      rw [eq]
      exact right₀.average right₁ hδ
  · intro a z hz
    unfold value
    linarith only [A.paidPosition a z hz, B.paidPosition a z hz]
  · intro a z hz k hk
    unfold error
    linarith only [A.paidError a z hz k hk, B.paidError a z hz k hk]
  · intro l hl a z hz
    obtain ⟨f,pf,hf⟩ := A.jets l hl a z hz
    obtain ⟨g,pg,hg⟩ := B.jets l hl a z hz
    let cost : Idx → ℝ := Sum.elim f g
    refine ⟨fun t => (1/2:ℝ)*cost (pick t),?_,?_⟩
    · rw [← Finset.mul_sum, pick.sum_comp cost]
      simp only [Idx,Fintype.sum_sum_type,cost,Sum.elim_inl,Sum.elim_inr]
      exact ⟨mul_nonneg (by norm_num) (add_nonneg pf.nonneg pg.nonneg),
        by linarith only [pf.bound,pg.bound]⟩
    · intro t k hk
      let width := Real.sqrt (site.amplitude^(blockExponent r))
      let chart := fun p : Idx => (both p).field ∘ ((T.chart a).symm : X → M)
      have paid (p : Idx) : width^k * ‖iteratedFDeriv ℝ (k+1) (chart p) z‖ ≤ cost p := by
        cases p with
        | inl x => exact hf x k hk
        | inr x => exact hg x k hk
      have reg : ContDiffAt ℝ (k+1:ℕ) (chart (pick t)) z :=
        (smoothMeanChart T a z hz (both (pick t))).of_le (by simp)
      change width^k * ‖iteratedFDeriv ℝ (k+1) ((1/2:ℝ) • chart (pick t)) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply reg, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left (paid (pick t)) (by norm_num)

#print axioms QuarticComponentJet.average
#print axioms MaterialGridMeanData.average
end MeanPair

/-- The least two orders that cover every seminorm used by the two rows.
These depend only on the solver and the requested output order. -/
theorem registered_profile_required_orders (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ)) :
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i ↦ ids i.1 i.2
    ∀ W N : ℕ, req.sup Prod.fst ≤ W ∧ req.sup Prod.snd ≤ N ↔
      ∀ k l : ℕ, k ≤ J+2 → l ≤ J+1 → ∀ i ∈ ids k l, i.1 ≤ W ∧ i.2 ≤ N := by
  classical
  intro out req W N
  constructor
  · rintro ⟨hw,hn⟩ k l hk hl i hi
    have pair : (k,l) ∈ out := Finset.mem_Iic.mpr ⟨hk,hl⟩
    have mem : i ∈ req := Finset.mem_biUnion.mpr ⟨(k,l),pair,hi⟩
    exact ⟨(Finset.le_sup (s:=req) (f:=Prod.fst) mem).trans hw,
      (Finset.le_sup (s:=req) (f:=Prod.snd) mem).trans hn⟩
  · intro h
    have bounds (i : ℕ × ℕ) (hi : i ∈ req) : i.1 ≤ W ∧ i.2 ≤ N := by
      obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi
      have le : j ≤ (J+2,J+1) := Finset.mem_Iic.mp hj
      exact h j.1 j.2 le.1 le.2 i hit
    exact ⟨Finset.sup_le fun i hi ↦ (bounds i hi).1,
      Finset.sup_le fun i hi ↦ (bounds i hi).2⟩

/-- A local scaled jet on the actual support pays the whole solver input.
Only derivative order consumes inverse width. -/
theorem registered_scaled_schwartz_price (req : Finset (ℕ × ℕ))
    (f : SchwartzMap X ℂ) {R d C : ℝ} (hd : 0 < d) (hc : 0 ≤ C)
    (radius : ∀ y ∈ tsupport (f : X → ℂ), ‖y‖ ≤ R)
    (jet : ∀ l ≤ req.sup Prod.snd, ∀ y ∈ tsupport (f : X → ℂ),
      d^l * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖ ≤ C) :
    (req.sup (schwartzSeminormFamily ℂ X ℂ)) f ≤
      (max 1 R)^(req.sup Prod.fst) * (max 1 d⁻¹)^(req.sup Prod.snd) * C := by
  have r1 : 1 ≤ max 1 R := le_max_left _ _
  have d1 : 1 ≤ max 1 d⁻¹ := le_max_left _ _
  have nn : 0 ≤ (max 1 R)^(req.sup Prod.fst) * (max 1 d⁻¹)^(req.sup Prod.snd) * C :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans r1) _)
      (pow_nonneg (zero_le_one.trans d1) _)) hc
  apply Seminorm.finset_sup_apply_le nn
  rintro ⟨k,l⟩ hi
  have hk : k ≤ req.sup Prod.fst := Finset.le_sup (s:=req) (f:=Prod.fst) hi
  have hl : l ≤ req.sup Prod.snd := Finset.le_sup (s:=req) (f:=Prod.snd) hi
  apply SchwartzMap.seminorm_le_bound ℂ k l f nn
  intro y
  by_cases hy : y ∈ tsupport (f : X → ℂ)
  · have wr := (pow_le_pow_left₀ (norm_nonneg _) ((radius y hy).trans (le_max_right 1 R)) k).trans
        (pow_le_pow_right₀ r1 hk)
    have wd := (pow_le_pow_left₀ (inv_nonneg.mpr hd.le) (le_max_right 1 d⁻¹) l).trans
        (pow_le_pow_right₀ d1 hl)
    rw [mul_assoc]
    refine mul_le_mul wr ?_ (norm_nonneg _) (pow_nonneg (zero_le_one.trans r1) _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right wd hc)
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hd l)]
    exact jet l hl y hy
  · have off : (f : X → ℂ) =ᶠ[𝓝 y] (fun _ : X ↦ (0:ℂ)) := notMem_tsupport_iff_eventuallyEq.mp hy
    rw [(off.iteratedFDeriv ℝ l).eq_of_nhds]
    cases l with
    | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using nn
    | succ l =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℂ),Pi.zero_apply,norm_zero,mul_zero]
      exact nn

/-- Charge both tests against their own scaled jets. No estimate for a
weighted seminorm or an inverse operator is needed from the caller. -/
theorem registered_two_row_schwartz_price (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (input : Fin 2 → SchwartzMap X ℂ) {R d : ℝ} (hd : 0 < d)
    (C : Fin 2 → ℝ) (hc : ∀ i, 0 ≤ C i)
    (radius : ∀ i, ∀ y ∈ tsupport (input i : X → ℂ), ‖y‖ ≤ R) :
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i ↦ ids i.1 i.2
    (∀ i, ∀ l ≤ req.sup Prod.snd, ∀ y ∈ tsupport (input i : X → ℂ),
      d^l * ‖iteratedFDeriv ℝ l (input i : X → ℂ) y‖ ≤ C i) →
    ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i) ≤
      (max 1 R)^(req.sup Prod.fst) * (max 1 d⁻¹)^(req.sup Prod.snd) * (C 0+C 1) := by
  intro out req jet
  rw [Fin.sum_univ_two,mul_add]
  exact add_le_add (registered_scaled_schwartz_price req (input 0) hd (hc 0) (radius 0) (jet 0))
    (registered_scaled_schwartz_price req (input 1) hd (hc 1) (radius 1) (jet 1))

/-- Pay the two output rows on a fixed finite collection of seminorms.
The input orders are pooled before taking the two suprema. -/
theorem registered_signed_schwartz_cap
    (out : Finset (ℕ × ℕ)) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (fee : ℕ → ℕ → ℝ) (nn : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ) (A B : SchwartzMap X ℂ)
    {v w : ℝ} (nw : 0 ≤ w) (cost : v ≤ w)
    (pay : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l * v * ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) :
    let p := schwartzSeminormFamily ℂ X ℂ
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup p) (input i)
    (out.sup p) A + (out.sup p) B ≤ (2*∑ i ∈ out, fee i.1 i.2)*w*size := by
  intro p req size
  let charge := ∑ i ∈ out, fee i.1 i.2
  have hs : 0 ≤ size := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have nc : 0 ≤ charge := Finset.sum_nonneg fun i _ => nn i.1 i.2
  have each (i : ℕ × ℕ) (hi : i ∈ out) : p i A + p i B ≤ charge*w*size := by
    have cap : fee i.1 i.2 ≤ charge := Finset.single_le_sum (fun j _ => nn j.1 j.2) hi
    have incl : (ids i.1 i.2).sup p ≤ req.sup p :=
      Finset.sup_mono (Finset.subset_biUnion_of_mem (fun j : ℕ × ℕ => ids j.1 j.2) hi)
    have h₁ := mul_le_mul_of_nonneg_left cost (nn i.1 i.2)
    exact (pay i.1 i.2).trans (mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right cap nw))
      (Finset.sum_le_sum fun j _ => incl (input j))
      (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (mul_nonneg nc nw))
  have pos : 0 ≤ charge*w*size := mul_nonneg (mul_nonneg nc nw) hs
  have left := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=A) pos
    (fun i hi => (le_add_of_nonneg_right (apply_nonneg (p i) B)).trans (each i hi))
  have right := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=B) pos
    (fun i hi => (le_add_of_nonneg_left (apply_nonneg (p i) A)).trans (each i hi))
  exact (add_le_add left right).trans_eq (by unfold charge; ring)

/-- Forcing jets in the normalized coordinates pay the two signed
Schwartz outputs without any additional inverse-width factor. Only the
orders actually requested on each input support are used. -/
theorem registered_unit_schwartz_solver
    (J : ℕ) (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (fee : ℕ → ℕ → ℝ) (nn : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ) (A B : SchwartzMap X ℂ)
    {R v w : ℝ} (nw : 0 ≤ w) (cost : v ≤ w)
    (C : Fin 2 → ℝ) (U : Fin 2 → Set X)
    (radius : ∀ i, ∀ y ∈ tsupport (input i : X → ℂ), ‖y‖ ≤ R)
    (pay : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l * v * ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i)) :
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i ↦ ids i.1 i.2
    let p := schwartzSeminormFamily ℂ X ℂ
    (∀ i, ForcingJet (req.sup Prod.snd) ⟨1,zero_lt_one⟩ (U i)
      (tsupport (input i : X → ℂ)) (input i : X → ℂ) (C i)) →
    (out.sup p) A + (out.sup p) B ≤
      (2*∑ i ∈ out, fee i.1 i.2)*w*((max 1 R)^(req.sup Prod.fst)*(C 0+C 1)) := by
  intro out req p jet
  have paid := registered_signed_schwartz_cap out ids fee nn input A B nw cost pay
  have bound : ∑ i : Fin 2, (req.sup p) (input i) ≤
      (max 1 R)^(req.sup Prod.fst)*(C 0+C 1) := by
    have h := registered_two_row_schwartz_price J ids input (d:=1) zero_lt_one C
      (fun i => (jet i).budget.2.1) radius (fun i l hl x hx => (jet i).budget.2.2 l hl x hx)
    simpa only [inv_one, max_self, one_pow, mul_one] using h
  have fee0 : 0 ≤ ∑ i ∈ out, fee i.1 i.2 := Finset.sum_nonneg fun i _ => nn i.1 i.2
  exact paid.trans (mul_le_mul_of_nonneg_left bound (mul_nonneg (mul_nonneg (by norm_num) fee0) nw))

#print axioms registered_signed_schwartz_cap
#print axioms registered_unit_schwartz_solver

#print axioms registered_profile_required_orders
#print axioms registered_scaled_schwartz_price
#print axioms registered_two_row_schwartz_price
end CriticalEmbedding.Convergence
end
