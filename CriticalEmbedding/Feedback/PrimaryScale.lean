import CriticalEmbedding.Feedback.GroundEnergy
import CriticalEmbedding.Feedback.KernelProjection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section RegisteredPhysicalSlotSolve
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances
open scoped TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 4096
variable [DecidableEq L]
section RegisteredKernelProjection
section RegisteredGainSteps

/-- The ordinary two-row solver differentiates a carrier at frequency
two. This width converts it to the original first harmonic. -/
def registeredPrimaryWidth (w : Pos) : Pos :=
  ⟨Real.sqrt (2*(w:ℝ)^2),Real.sqrt_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos w.property))⟩

theorem registeredPrimaryWidth_sq (w : Pos) :
    (registeredPrimaryWidth w : ℝ)^2 = 2*(w:ℝ)^2 := Real.sq_sqrt (by positivity)

/-- Multiplication by minus i cancels the quarter turn in the leading
normal symbol. The cubic power compensates for the d multiplying the
covector and the d⁻² in the oscillatory derivative. -/
def registeredPrimaryScale (d : Pos) : ℂ := -Complex.I * ((d:ℝ):ℂ)^3 / 4

set_option maxHeartbeats 7000000 in
theorem registered_primary_frequency
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (w : Pos) (c x : X)
    (A : SchwartzMap X ℂ) :
    let d := registeredPrimaryWidth w
    let y := GaussianPrimary.offset c d x
    let φ := fun _ : Unit => fun u => m.frequency (u-c)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let re := registeredGroundCarrier m (fun _ => 1) 1 w c false x
    let im := registeredGroundCarrier m (fun _ => 1) 1 w c true x
    A y = registeredPrimaryScale d *
      (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ)) →
    ((d:ℝ):ℂ) * (carrier x * A y) = ((w:ℝ):ℂ)^2 * ((im:ℂ) - Complex.I*(re:ℂ)) ∧
    Complex.I*(2/((d:ℝ):ℂ)) * (carrier x * A y) = (re:ℂ) + Complex.I*(im:ℂ) := by
  intro d y φ wave carrier re im lead
  let v := GaussianPrimary.offset c w x
  let t := m.frequency (x-c)/(w:ℝ)^2 + m.chirp v v/2
  have ds : (d:ℝ)^2 = 2*(w:ℝ)^2 := registeredPrimaryWidth_sq w
  have dn := d.property.ne'
  have wn := w.property.ne'
  have quad (B : X →L[ℝ] StrongDual ℝ X) : B y y = B v v / 2 := by
    simp only [y,v,GaussianPrimary.offset,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [← mul_assoc,← sq,inv_pow,ds,← mul_assoc,← sq,inv_pow]
    field_simp <;> ring
  have phase : carrier x =
      Complex.exp (((m.frequency (x-c)/(w:ℝ)^2:ℝ):ℂ)*Complex.I) := by
    have h : carrier x =
        Complex.exp (Complex.I*(((2:ℝ)*m.frequency (x-c)/(d:ℝ)^2:ℝ):ℂ)) := by
      have value := congrFun (Correction.IntegerCarriers.integer_carrier_product_eq_exp
        (Finsupp.single () (2:ℤ)) φ wave) x
      simpa [carrier,materialIntegerPhase,Finsupp.prod,φ,wave] using value
    rw [h,ds,show 2*m.frequency (x-c)/(2*(w:ℝ)^2) = m.frequency (x-c)/(w:ℝ)^2 by
      field_simp, mul_comm Complex.I]
  have spin : carrier x * physicalSchwartzChirp 2 0 m.chirp y = Complex.exp ((t:ℂ)*Complex.I) := by
    rw [phase,physicalSchwartzChirp,← Complex.exp_add]
    congr 1
    simp only [physicalRealPhase,ContinuousLinearMap.zero_apply,zero_add,quad,t]
    push_cast
    ring
  let g := Real.exp (-(m.damping v v)/2)
  have ca : carrier x * A y = registeredPrimaryScale d * (Complex.exp ((t:ℂ)*Complex.I) * (g:ℂ)) := by
    rw [lead,← spin,quad m.damping,← neg_div]
    unfold g
    ring
  have split : Complex.exp ((t:ℂ)*Complex.I) = (Real.cos t:ℂ)+Complex.I*(Real.sin t:ℂ) := by
    apply Complex.ext <;> simp only [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,one_mul,zero_sub,sub_zero,zero_add,add_zero]
  have rr : re = (w:ℝ)^2*g*Real.cos t := by
    simp only [re,registeredGroundCarrier,g,t,v,mul_one,Bool.false_eq_true,if_false]
  have ii : im = (w:ℝ)^2*g*Real.sin t := by
    simp only [im,registeredGroundCarrier,g,t,v,mul_one,if_true]
  have dc : ((d:ℝ):ℂ)^2 = 2*((w:ℝ):ℂ)^2 := by exact_mod_cast ds
  have nc : ((d:ℝ):ℂ) ≠ 0 := by exact_mod_cast dn
  have first : ((d:ℝ):ℂ) * (carrier x * A y) = ((w:ℝ):ℂ)^2 * ((im:ℂ) - Complex.I*(re:ℂ)) := by
    rw [ca,rr,ii,registeredPrimaryScale]
    calc
      _ = -Complex.I * ((((d:ℝ):ℂ)^2)^2/4) * (Complex.exp ((t:ℂ)*Complex.I) * (g:ℂ)) := by ring
      _ = _ := by
        rw [dc,split]
        push_cast
        ring_nf
        <;> rw [Complex.I_sq]
        <;> ring
  refine ⟨first,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 nc)
  calc
    _ = Complex.I*2*(((d:ℝ):ℂ) * (carrier x * A y)) := by field_simp <;> ring
    _ = _ := by
      rw [first,dc]
      ring_nf
      <;> rw [Complex.I_sq]
      <;> ring

#print axioms registered_primary_frequency

set_option maxHeartbeats 9000000 in
/-- Both physical covectors split into the quarter-turn pair at the
original width and the priced complementary displacement. -/
theorem registered_primary_covectors
    (m : PolynomialMark (Fin 1) n (criticalDim n)) (w : Pos) (c x : X)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) :
    let d := registeredPrimaryWidth w
    let y := GaussianPrimary.offset c d x
    let φ := fun _ : Unit => fun u => m.frequency (u-c)
    let wave := fun _ : Unit => (d:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2 : ℤ)) φ wave
    let re := registeredGroundCarrier m (fun _ => 1) 1 w c false x
    let im := registeredGroundCarrier m (fun _ => 1) 1 w c true x
    let cov := ordinaryReturnCovectors c d β carrier A 0 a b
    let sharp := (InnerProductSpace.toDual ℝ X).symm
    let smallR := (carrier x).re • a y - (carrier x).im • b y
    let smallI := (carrier x).re • b y + (carrier x).im • a y
    A y = registeredPrimaryScale d *
      (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ)) →
    (cov x).1 = (w:ℝ)^2 • (im • sharp (β 0) + re • sharp (β 1)) + (d:ℝ)^2 • sharp smallR ∧
    (cov x).2 = (w:ℝ)^2 • (-(re • sharp (β 0)) + im • sharp (β 1)) + (d:ℝ)^2 • sharp smallI := by
  intro d y φ wave carrier re im cov sharp smallR smallI lead
  have eq := (registered_primary_frequency m w c x A lead).1
  let p := carrier x * A y
  have reP : (d:ℝ)*p.re = (w:ℝ)^2*im := by
    have val := congrArg Complex.re eq
    rw [← Complex.ofReal_pow] at val
    simpa only [p,im,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero] using val
  have imP : (d:ℝ)*p.im = -((w:ℝ)^2*re) := by
    have val := congrArg Complex.im eq
    rw [← Complex.ofReal_pow] at val
    simpa only [p,re,Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_sub,one_mul,zero_add,add_zero,mul_neg] using val
  have zero : (0 : SchwartzMap X ℂ) y = 0 := rfl
  have plus : carrier x * (A y+(0 : SchwartzMap X ℂ) y) = p := by rw [zero,add_zero]
  have minus : carrier x * Complex.I * (A y-(0 : SchwartzMap X ℂ) y) = Complex.I*p := by
    rw [zero,sub_zero]
    unfold p
    ring
  have r : (Complex.I*p).re = -p.im := by simp [Complex.mul_re]
  have i : (Complex.I*p).im = p.re := by simp [Complex.mul_im]
  change (d:ℝ) • ((carrier x*(A y+(0 : SchwartzMap X ℂ) y)).re • sharp (β 0) +
      (carrier x*Complex.I*(A y-(0 : SchwartzMap X ℂ) y)).re • sharp (β 1)) +
        (d:ℝ)^2 • sharp smallR = _ ∧
    (d:ℝ) • ((carrier x*(A y+(0 : SchwartzMap X ℂ) y)).im • sharp (β 0) +
      (carrier x*Complex.I*(A y-(0 : SchwartzMap X ℂ) y)).im • sharp (β 1)) +
        (d:ℝ)^2 • sharp smallI = _
  simp only [plus,minus,r,i,smul_add,smul_neg,smul_smul,mul_neg,reP,imP,neg_neg,neg_smul,
    and_self]

#print axioms registered_primary_covectors

set_option maxHeartbeats 8000000 in
/-- Inside the plateau the gradient vanishes. Across its boundary
use N more moments of the original Schwartz rectangle to gain R⁻ᴺ. -/
theorem registered_primary_weighted_columns
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Fin 2 → StrongDual ℝ X)
    (k : X → S) (χ : X → ℝ) (c : X) {J : ℕ} {U : Set X} {d b bχ : Pos} {C T K : ℝ}
    (op : IsOpen U) (fit : (d:ℝ) ≤ b) (small : (b:ℝ) ≤ 1) (hk : 0 ≤ K)
    (fits : (d:ℝ) ≤ bχ) (cut : ForcingJet (J+1) bχ U U χ C) (test : ForcingJet J d U U k T)
    (raw : ℝ → (X → ℂ) × (Fin n → X → ℂ) × (X → ℂ))
    (pos : RegisteredOffsetExtension c U b J K (raw 1))
    (neg : RegisteredOffsetExtension c U b J K (raw (-1)))
    (A B : SchwartzMap X ℂ) {price gap size : ℝ} (hp : 0 ≤ price) (hs : 0 ≤ size) (pg : 0 < gap)
    (priced : ordinarySchwartzRectangle n J A + ordinarySchwartzRectangle n J B ≤ price*(1+gap⁻¹)*size)

    (p N l : ℕ) (hw : p+N ≤ J) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ U)
    {R : ℝ} (hr : 0 < R)
    (flat : ‖y‖ < R → χ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let rem := fun s => ordinaryOffsetRemainder d 2 c (raw s).1 (raw s).2.1 (raw s).2.2
    let read := fun s y => registeredCutRead j β k χ s (x y)
    let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
      (size*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/b*(1+gap⁻¹))))
    let grad := size*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/bχ*(1+gap⁻¹)))
    let f := fun y => (χ (x y):ℂ)*(rem 1 A y+rem (-1) B y) +
      ((d:ℝ):ℂ)*(A y*read 1 y+B y*read (-1) y)
    ‖y‖^p * ‖iteratedFDeriv ℝ l f y‖ ≤ max 0 off + max 0 grad / R^N := by
  intro x O rem read off grad f
  have tiny := fit.trans small
  have sx : ContDiff ℝ ∞ x := contDiff_const.add (contDiff_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx.continuous
  let plus := ordinaryOffsetRemainder d 2 c pos.sym.1 pos.sym.2.1 pos.sym.2.2 A
  let minus := ordinaryOffsetRemainder d 2 c neg.sym.1 neg.sym.2.1 neg.sym.2.2 B
  have sp : ContDiff ℝ ∞ plus := registered_offset_smooth d c _ _ _ A pos.principal pos.direction pos.connection
  have sn : ContDiff ℝ ∞ minus := registered_offset_smooth d c _ _ _ B neg.principal neg.direction neg.connection
  have scalar := registeredKernelPull c tiny (ForcingJet.linear op Subset.rfl Complex.ofRealCLM
    (registered_smaller_width fits (registered_lower_jet cut)))
  let head := fun y => (χ (x y):ℂ)*(plus y+minus y)
  have reg : ContDiffOn ℝ ∞ head O := scalar.smooth.mul (sp.add sn).contDiffOn
  have first : ‖y‖^p * ‖iteratedFDeriv ℝ l head y‖ ≤ off :=
    registered_cut_offset_rectangle J c d b bχ K fit small hk χ op Subset.rfl fits
      (registered_lower_jet cut) pos.sym neg.sym pos.principal pos.direction pos.connection
      neg.principal neg.direction neg.connection pos.paid neg.paid A B hp hs pg priced
      le_rfl p l (by omega) hl y hy
  let total := fun y => ((d:ℝ):ℂ)*(A y*read 1 y+B y*read (-1) y)
  have smooth : ContDiffOn ℝ ∞ total O := by
    have reg (s : ℝ) (hs : |s| = 1) :
        ContDiffOn ℝ ∞ (fun y => ((d:ℝ):ℂ)*read s y) O :=
      (registeredKernelPull c tiny (registered_cut_read_jet j β k χ s hs op Subset.rfl fits cut test)).smooth
    apply ((A.smooth'.contDiffOn.mul (reg 1 (by norm_num))).add
      (B.smooth'.contDiffOn.mul (reg (-1) (by norm_num)))).congr
    intro y _
    dsimp only [total]
    change ((d:ℝ):ℂ)*(A y*read 1 y+B y*read (-1) y) = A y*(((d:ℝ):ℂ)*read 1 y) + B y*(((d:ℝ):ℂ)*read (-1) y)
    ring
  have second : ‖y‖^p * ‖iteratedFDeriv ℝ l total y‖ ≤ max 0 grad / R^N := by
    by_cases «near» : ‖y‖ < R
    · have zero : total =ᶠ[𝓝 y] fun _ => 0 := by
        have mask : ∀ᶠ w in 𝓝 y, χ =ᶠ[𝓝 (x w)] fun _ => 1 :=
          (sx.continuous.tendsto y).eventually (flat «near»).eventuallyEq_nhds
        filter_upwards [mask] with w hw'
        have eq : fderiv ℝ χ (x w) = 0 := by rw [hw'.fderiv_eq]; simp
        simp only [total,read,registeredCutRead,eq,mixedStressCovector_apply,
          ContinuousLinearMap.zero_apply,Complex.ofReal_zero,mul_zero,add_zero]
      rw [(zero.iteratedFDeriv ℝ l).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
      exact div_nonneg (le_max_left _ _) (by positivity)
    · apply (le_div_iff₀ (pow_pos hr N)).mpr
      calc
        _ ≤ ‖y‖^p * ‖iteratedFDeriv ℝ l total y‖ * ‖y‖^N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_of_not_gt «near») N) (by positivity)
        _ = ‖y‖^(p+N) * ‖iteratedFDeriv ℝ l total y‖ := by rw [pow_add]; ring
        _ ≤ grad := registered_cut_columns_rectangle j β k χ c op Subset.rfl fits cut test A B
          hp hs priced le_rfl (p+N) l hw hl y hy
        _ ≤ _ := le_max_right _ _
  have same : f =ᶠ[𝓝 y] head + total := by
    filter_upwards [oo.mem_nhds (show y ∈ O from hy)] with w hw'
    change (χ (x w):ℂ)*(rem 1 A w+rem (-1) B w) + total w =
      (χ (x w):ℂ)*(plus w+minus w) + total w
    unfold plus minus
    rw [pos.read A d w hw',neg.read B d w hw'] <;> rfl
  have atY := oo.mem_nhds (show y ∈ O from hy)
  have hr₁ : ContDiffAt ℝ l head y := (reg.contDiffAt atY).of_le (by simp)
  have hr₂ : ContDiffAt ℝ l total y := (smooth.contDiffAt atY).of_le (by simp)
  rw [(same.iteratedFDeriv ℝ l).eq_of_nhds,iteratedFDeriv_add_apply hr₁ hr₂]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ ‖y‖^p)).trans
  rw [mul_add]
  exact add_le_add (first.trans (le_max_right _ _)) second

#print axioms registered_primary_weighted_columns

set_option maxHeartbeats 7500000 in
/-- Pointwise charging avoids replacing a moment by the radius of
the support when estimating the complementary columns. -/
theorem registered_primary_weighted_complement (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (ξ : StrongDual ℝ X) (k : X → S) (q : S) (χ : X → ℝ) (c : X)
    {J : ℕ} {d : Pos} {U : Set X} {C T shift : ℝ} {H : Fin n → ℝ}
    (op : IsOpen U) (_small : (d:ℝ) ≤ 1)
    (test : ForcingJet J d U U k T) (moving : ForcingJet J d U U (fun z => k z-q) shift)
    (cut : ForcingJet (J+1) d U U χ C)
    (connection : ∀ i, ForcingJet J d U U
      (fun z => (d:ℝ)*homogeneousStress j G (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) z (k z)) (H i))
    (h : SchwartzMap X (StrongDual ℝ X)) {A : ℝ}
    (p l : ℕ) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ U)
    (funded : (∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i h) ≤ A) :
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let e := fun u => (InnerProductSpace.toDual ℝ X).symm (h ((d:ℝ)⁻¹ • (u-c)))
    let comp := fun y => (χ (x y):ℂ)*(Complex.I*2)*(mixedStressCovector j ξ (h y) (k (x y)-q) : ℂ) +
      ((d:ℝ):ℂ)^2*((χ (x y):ℂ)*(homogeneousStress j G e (x y) (k (x y)) : ℂ) +
        (mixedStressCovector j (fderiv ℝ χ (x y)) (h y) (k (x y)) : ℂ))
    ‖y‖^p * ‖iteratedFDeriv ℝ l comp y‖ ≤ registeredComplementFee j ξ J d C T shift H A := by
  intro x O e comp
  let w := fun z : X => h ((d:ℝ)⁻¹ • (z-c))
  have here : {x y} ⊆ U := Set.singleton_subset_iff.mpr hy
  obtain ⟨t,profile,price⟩ := registered_profile_at (J+1) p U c y d h
  have mask := registered_at_point cut hy
  have test₀ := registered_at_point test hy
  have move := registered_at_point moving hy
  have conn := fun i => registered_at_point (connection i) hy
  let ev := fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
  let a := fun i z => χ z*w z (EuclideanSpace.basisFun (Fin n) ℝ i)
  have slot (i : Fin n) : ForcingJet (J+1) d U {x y} (a i) ((2:ℝ)^(J+1)*C*‖ev i‖*t) := by
    apply (ForcingJet.product op here mask (ForcingJet.linear op here (ev i) profile)).increase
    exact le_of_eq (by ring)
  have form := registered_coordinate_stress j G k op here test₀ conn a slot
  have disp := ForcingJet.linear op here Complex.ofRealCLM
    (ForcingJet.scale op here (d:ℝ) form)
  have opJet := ForcingJet.linear op here (contractionKernelCovectorOperator j.toLinearMap)
    (registered_lower_jet profile)
  have value := ForcingJet.linear op here ξ (ForcingJet.bilinear op here
    (ContinuousLinearMap.id ℝ (S →L[ℝ] X)) ContinuousLinearMap.norm_id_le opJet move)
  have drift := ForcingJet.bilinear op here (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) (ForcingJet.const (Complex.I*2))
    (ForcingJet.linear op here Complex.ofRealCLM
      (ForcingJet.product op here (registered_lower_jet mask) value))
  let f := fun z => Complex.I*2*((χ z*mixedStressCovector j ξ (w z) (k z-q):ℝ):ℂ) +
    (((d:ℝ)*((d:ℝ)*homogeneousStress j G (primaryRealCovector (fun u i => a i u)) z (k z)):ℝ):ℂ)
  have jet : ForcingJet J d U {x y} f (registeredComplementFee j ξ J d C T shift H t) :=
    ForcingJet.add op here drift disp
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx
  have same : comp =ᶠ[𝓝 y] (fun z => f (c+(d:ℝ) • z)) := by
    filter_upwards [oo.mem_nhds (show y ∈ O from hy)] with z hz
    have sw := (profile.smooth.contDiffAt (op.mem_nhds (show x z ∈ U from hz))).differentiableAt (by simp)
    have sc := (cut.smooth.contDiffAt (op.mem_nhds (show x z ∈ U from hz))).differentiableAt (by simp)
    have eq := registered_cut_stress j G k w χ (x z) sw sc
    change homogeneousStress j G (primaryRealCovector (fun z i => a i z)) (x z) (k (x z)) =
      χ (x z)*homogeneousStress j G e (x z) (k (x z)) +
        mixedStressCovector j (fderiv ℝ χ (x z)) (w (x z)) (k (x z)) at eq
    have inv : w (x z) = h z := by simp [w,x,smul_smul,d.2.ne']
    change comp z = Complex.I*2*((χ (x z)*mixedStressCovector j ξ (w (x z)) (k (x z)-q):ℝ):ℂ) +
      (((d:ℝ)*((d:ℝ)*homogeneousStress j G (primaryRealCovector (fun z i => a i z)) (x z) (k (x z))):ℝ):ℂ)
    rw [eq,inv]
    simp only [comp,Complex.ofReal_mul,Complex.ofReal_add]
    ring
  rw [(same.iteratedFDeriv ℝ l).eq_of_nhds,registered_affine_jet_norm]
  have linear (a : ℝ) : registeredComplementFee j ξ J d C T shift H a =
      registeredComplementFee j ξ J d C T shift H 1 * a := by
    unfold registeredComplementFee
    ring
  have coeff : 0 ≤ registeredComplementFee j ξ J d C T shift H 1 := by
    have nc := cut.budget.2.1
    have nt := test.budget.2.1
    have ns := moving.budget.2.1
    have nn : 0 ≤ registeredDisplacementCost j J C T H :=
      registered_displacement_cost_nonneg j nc nt (fun i => (connection i).budget.2.1)
    dsimp only [registeredComplementFee]
    positivity
  apply (mul_le_mul_of_nonneg_left (jet.budget.2.2 l hl (x y) (Set.mem_singleton _))
    (pow_nonneg (norm_nonneg y) p)).trans
  rw [linear t,linear A,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (price.trans funded) coeff

#print axioms registered_primary_weighted_complement

private theorem registered_weighted_three
    {f g h : X → ℂ} {p l : ℕ} {y : X} {C R : ℝ}
    (sf : ContDiffAt ℝ l f y) (sg : ContDiffAt ℝ l g y) (sh : ContDiffAt ℝ l h y)
    (pf : ‖y‖^p*‖iteratedFDeriv ℝ l f y‖ ≤ C)
    (pg : ‖y‖^p*‖iteratedFDeriv ℝ l g y‖ ≤ R)
    (ph : ‖y‖^p*‖iteratedFDeriv ℝ l h y‖ ≤ R) :
    ‖y‖^p*‖iteratedFDeriv ℝ l (fun x => f x + g x + Complex.I*h x) y‖ ≤ C + R + R := by
  have last : ContDiffAt ℝ l (fun x => Complex.I • h x) y := sh.const_smul Complex.I
  change ‖y‖^p*‖iteratedFDeriv ℝ l ((f+g)+(fun x => Complex.I • h x)) y‖ ≤ _
  have fg : ContDiffAt ℝ l (f+g) y := sf.add sg
  rw [iteratedFDeriv_add_apply fg last,iteratedFDeriv_add_apply sf sg,
    iteratedFDeriv_const_smul_apply' sh]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg y) p)).trans
  rw [mul_add,norm_smul,Complex.norm_I,one_mul]
  apply add_le_add _ ph
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg y) p)).trans
  rw [mul_add]
  exact add_le_add pf pg

/-- The weighted charge includes the actual plateau radius and the
order of the unused moments. -/
def registeredWeightedKernelFee (R : ℝ) (N : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ : ℝ)
    (sectionFee price gap size : ℝ) : ℝ :=
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
    (size*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/width*(1+gap⁻¹))))
  let grad := size*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/gate*(1+gap⁻¹)))
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let comp := registeredComplementFee j ξ J d C T shift H
  max 0 off + max 0 grad / R^N + comp sectionFee + comp sectionFee

section RegisteredOffsetDilation
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option maxRecDepth 12000

private theorem registered_offset_scaled_injective (T : X →L[ℝ] Y) (inj : Injective T)
    (a : ℝ) (ha : a ≠ 0) : Injective (a • T : X →L[ℝ] Y) := by
  intro u v eq
  apply inj
  change a • T u = a • T v at eq
  simpa only [inv_smul_smul₀ ha] using congrArg (fun y : Y => a⁻¹ • y) eq

/-- The tangent lift compensates exactly for the scaling of the
reference map. The adjoint equation determines it on the tangent range. -/
private theorem registered_offset_lift_scale (T : X →L[ℝ] Y) (inj : Injective T)
    (a : ℝ) (ha : a ≠ 0) (v : X) :
    a • freeGramRightInverse (a • T) v = freeGramRightInverse T v := by
  have span (L : X →L[ℝ] Y) : ∃ u : X, L u = freeGramRightInverse L v := by
    obtain ⟨u,eq⟩ := Installation.dualTangentLift_mem_range L ((InnerProductSpace.toDual ℝ X) v)
    change L u = freeGramRightInverse L
      ((InnerProductSpace.toDual ℝ X).symm ((InnerProductSpace.toDual ℝ X) v)) at eq
    rw [LinearIsometryEquiv.symm_apply_apply] at eq
    exact ⟨u,eq⟩
  have pair (L : X →L[ℝ] Y) (good : Injective L) (x : X) :
      inner ℝ (freeGramRightInverse L v) (L x) = inner ℝ v x := by
    have fixed : L.adjoint (freeGramRightInverse L v) = v :=
      DFunLike.congr_fun (freeGramRightInverse_spec L good) v
    rw [← L.adjoint_inner_left,fixed]
  let δ := a • freeGramRightInverse (a • T) v - freeGramRightInverse T v
  have orth (x : X) : inner ℝ δ (T x) = 0 := by
    unfold δ
    rw [inner_sub_left,real_inner_smul_left,← real_inner_smul_right,pair T inj]
    exact sub_eq_zero.mpr (pair (a • T) (registered_offset_scaled_injective T inj a ha) x)
  obtain ⟨u,hu⟩ := span (a • T)
  obtain ⟨w,hw⟩ := span T
  have range : T ((a*a) • u - w) = δ := by
    unfold δ
    rw [map_sub,map_smul,← smul_smul,← hu,← hw] <;> rfl
  have zero := orth ((a*a) • u - w)
  rw [range] at zero
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp zero)

set_option maxHeartbeats 7000000 in
/-- The source prices are for the divided chart. The ordinary offset
uses the original chart. Their constant-direction connections coincide. -/
theorem registered_offset_connection_scale (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (F G : X → Y) (a : ℝ) (ha : a ≠ 0) (same : F = a • G)
    {O : Set X} (op : IsOpen O) (smooth : ContDiffOn ℝ ∞ G O)
    (imm : ∀ x ∈ O, Injective (fderiv ℝ G x)) (v : X) :
    EqOn (homogeneousStress j F (fun _ => v)) (homogeneousStress j G (fun _ => v)) O := by
  have dr : EqOn (fderiv ℝ F) (a • fderiv ℝ G) O := by
    intro x hx
    rw [same]
    exact (((smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv
  have reg : ContDiffOn ℝ ∞ (fderiv ℝ G) O := smooth.fderiv_of_isOpen op (by simp)
  intro x hx
  have first : fderiv ℝ F x = a • fderiv ℝ G x := dr hx
  have second : ShapeResponse.rawHessian F x = a • ShapeResponse.rawHessian G x :=
    (dr.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq.trans
      (((reg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv
  have inj : Injective (fderiv ℝ F x) := by
    rw [first]
    exact registered_offset_scaled_injective _ (imm x hx) a ha
  have form : (registeredGramReader v (freeGramRightInverse (fderiv ℝ F x))).comp
        (ShapeResponse.rawHessian F x) =
      (registeredGramReader v (freeGramRightInverse (fderiv ℝ G x))).comp
        (ShapeResponse.rawHessian G x) := by
    rw [first,second]
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    change inner ℝ (freeGramRightInverse (a • fderiv ℝ G x) v)
      (a • ShapeResponse.rawHessian G x u w) =
        inner ℝ (freeGramRightInverse (fderiv ℝ G x) v) (ShapeResponse.rawHessian G x u w)
    rw [real_inner_smul_right,← real_inner_smul_left,registered_offset_lift_scale _ (imm x hx) a ha]
  rw [registered_connection_read j F x v inj,registered_connection_read j G x v (imm x hx),form]

#print axioms registered_offset_connection_scale

end RegisteredOffsetDilation

set_option maxHeartbeats 16000000 in
/-- All three components of the measured negative feedback source can
be priced before discarding its offset weight. -/
theorem MaterialHaarRoom.registered_primary_weighted_kernel_scaled
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C T shift : ℝ}
    (G : X → Y) (a₀ : ℝ) (ha₀ : a₀ ≠ 0)
    (equal₀ : F₁ ∘ (chart.symm : X → M) = a₀ • G) {σ₂ : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₂ G N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q 1))
    (neg : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i))
    (p N l : ℕ) (hw : p+N ≤ J) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ U)
    {R : ℝ} (radius_pos : 0 < R)
    (flat : ‖y‖ < R → χ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun z => metricKernelProjection (N₁.metric z) (N₁.row z) q.val
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ForcingJet J d U U k T → ForcingJet J d U U (fun z => k z-q.val) shift →
    ‖y‖^p * ‖iteratedFDeriv ℝ l
      (fun y => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ) y‖ ≤
      registeredWeightedKernelFee R N N₁.stress ξ β J d width gate K C T shift cG row
        sectionFee price gap size := by
  intro field addr ξ β k x O out req size price sectionFee row test moving
  have hs : 0 ≤ size := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hb : 0 ≤ ∑ i ∈ out, fee i.1 i.2 := Finset.sum_nonneg fun i _ => hfee _ _
  have hp : 0 ≤ price := by unfold price; positivity
  have paid := registered_profile_rectangle J ids fee hfee input A B hu hv pg cost
  have columns := registeredKernelColumns N₁.stress β k χ c op fit small hk fits cut test
    (P.ordinaryOffsetSymbols j c t q) pos neg A B hp hs pg paid
  have localGeo := registered_slot_geometry geo inside sample order ell d
  have hr : 0 ≤ row := by unfold row; positivity
  have conn₀ := registered_connection_from_geometry N₁.stress localGeo op Subset.rfl hc hr
    (le_refl (J+1)) (by linarith only [d.2] : (d:ℝ) ≤ 2*(d:ℝ)) k test
  have conn (i : Fin n) : ForcingJet J d U U
      (fun z => (d:ℝ)*homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M))
        (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) z (k z))
      (registeredConnectionCost N₁.stress J cG ((2:ℝ)^(J+1)*row) T i) := by
    apply ForcingJet.congr op Subset.rfl (conn₀ i)
    intro z hz
    let v := EuclideanSpace.basisFun (Fin n) ℝ i
    have agree : homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) (fun _ => v) z =
        homogeneousStress N₁.stress G (fun _ => v) z :=
      registered_offset_connection_scale N₁.stress _ G a₀ ha₀ equal₀ op
        localGeo.smooth localGeo.immersion v hz
    change (d:ℝ)*homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M))
        (fun _ => v) z (k z) = (d:ℝ)*homogeneousStress N₁.stress G (fun _ => v) z (k z)
    rw [agree]
  have comp := registeredKernelComplement N₁.stress (F₁ ∘ (chart.symm : X → M)) ξ k q.val χ c
    op (fit.trans small) test moving (registered_smaller_width fits cut) conn
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have oo : IsOpen O := op.preimage sx
  have fund₀ := registered_section_rectangle a b er ei (le_refl invFee) sectionPaid 0 J
  have nonneg₀ (f : SchwartzMap X (StrongDual ℝ X)) :
      0 ≤ ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ 0 i f :=
    Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have fund := registered_section_rectangle a b er ei (le_refl invFee) sectionPaid p J
  have nonneg (f : SchwartzMap X (StrongDual ℝ X)) :
      0 ≤ ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i f :=
    Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have real₀ := comp a ((le_add_of_nonneg_right (nonneg₀ b)).trans fund₀)
  have other₀ := comp b ((le_add_of_nonneg_left (nonneg₀ a)).trans fund₀)

  have atY := oo.mem_nhds (show y ∈ O from hy)
  have main := registered_primary_weighted_columns N₁.stress β k χ c op fit small hk fits cut test
    (P.ordinaryOffsetSymbols j c t q) pos neg A B hp hs pg paid p N l hw hl y hy radius_pos flat
  have weight := registered_primary_weighted_complement N₁.stress (F₁ ∘ (chart.symm : X → M)) ξ k q.val χ c
    op (fit.trans small) test moving (registered_smaller_width fits cut) conn
  have left := weight a p l hl y hy ((le_add_of_nonneg_right (nonneg b)).trans fund)
  have right := weight b p l hl y hy ((le_add_of_nonneg_left (nonneg a)).trans fund)
  exact registered_weighted_three (p:=p) (l:=l) (y:=y) ((columns.smooth.contDiffAt atY).of_le (by simp))
    ((real₀.smooth.contDiffAt atY).of_le (by simp)) ((other₀.smooth.contDiffAt atY).of_le (by simp))
    main left right

#print axioms MaterialHaarRoom.registered_primary_weighted_kernel_scaled

set_option maxHeartbeats 16000000 in
theorem MaterialHaarRoom.registered_primary_weighted_kernel
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C T shift : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q 1))
    (neg : RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t q (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i))
    (p N l : ℕ) (hw : p+N ≤ J) (hl : l ≤ J) (y : X) (hy : c+(d:ℝ) • y ∈ U)
    {R : ℝ} (radius_pos : 0 < R)
    (flat : ‖y‖ < R → χ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun z => metricKernelProjection (N₁.metric z) (N₁.row z) q.val
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let sectionFee := |(2:ℝ)|⁻¹ * invFee * ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i ei) +
      ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i er)
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    ForcingJet J d U U k T → ForcingJet J d U U (fun z => k z-q.val) shift →
    ‖y‖^p * ‖iteratedFDeriv ℝ l
      (fun y => P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ) y‖ ≤
      registeredWeightedKernelFee R N N₁.stress ξ β J d width gate K C T shift cG row
        sectionFee price gap size := by
  exact P.registered_primary_weighted_kernel_scaled j c t q A B a b χ (T:=T) (shift:=shift)
    (F₁ ∘ (chart.symm : X → M)) 1 one_ne_zero (one_smul ℝ (F₁ ∘ (chart.symm : X → M))).symm geo
    op inside sample order ell hc fit small fits cut hk pos neg
    ids fee hfee input er ei sectionPaid hu hv pg cost p N l hw hl y hy radius_pos flat

#print axioms MaterialHaarRoom.registered_primary_weighted_kernel

set_option maxHeartbeats 26000000 in
/-- For the same source selected by the physical series, transfer each
required moment to the previous profiles. No positive power of the
offset support radius enters the outgoing estimate. -/
theorem MaterialHaarRoom.registered_primary_weighted_input
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j : Fin P.count) (c : X) (t : body (P.sheet j) (P.arity j))
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {J ord : ℕ} {d width gate : Pos} {U Ω Z : Set X}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ K C : ℝ}
    {I : Type*} [Fintype I] (basis : Module.Basis I ℝ (N₁.row c).ker)
    (tests : Fin 2 → (N₁.row c).ker) {T shift : I → ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U) (inside : U ⊆ Ω) (sample : U ⊆ Z) (order : J+1 ≤ ord)
    (ell : 0 < ℓ) (hc : 0 < cG) (fit : (d:ℝ) ≤ width) (small : (width:ℝ) ≤ 1)
    (fits : (d:ℝ) ≤ gate) (cut : ForcingJet (J+1) gate U U χ C)
    (hk : 0 ≤ K)
    (pos : ∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) 1))
    (neg : ∀ i, RegisteredOffsetExtension c U width J K (P.ordinaryOffsetSymbols j c t (basis i) (-1)))
    (ids : ℕ → ℕ → Finset (ℕ × ℕ)) (fee : ℕ → ℕ → ℝ) (hfee : ∀ k l, 0 ≤ fee k l)
    (input : Fin 2 → SchwartzMap X ℂ)
    (er ei : SchwartzMap X (StrongDual ℝ (N₁.row c).ker))
    {invFee : ℝ}
    (sectionPaid : ∀ k l : ℕ,
      SchwartzMap.seminorm ℝ k l a ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l ei ∧
      SchwartzMap.seminorm ℝ k l b ≤ |(2:ℝ)|⁻¹ * invFee * SchwartzMap.seminorm ℝ k l er)
    {u v gap : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (pg : 0 < gap)
    (cost : ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
      fee k l*u*v*(1+gap⁻¹)*∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ X ℂ)) (input i))
    (N : ℕ) {R : ℝ} (hr : 0 < R)
    (flat : ∀ y : X, ‖y‖ < R → χ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1)
    (held : tsupport χ ⊆ U) (compact : HasCompactSupport χ)
    (F : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (read : ∀ y q, F y q = -P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ) :
    let field := P.original j
    let addr := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let k := fun i z => metricKernelProjection (N₁.metric z) (N₁.row z) (basis i).val
    let x := fun y : X => c+(d:ℝ) • y
    let O := x ⁻¹' U
    let out := Finset.Iic (J+2,J+1)
    let req := out.biUnion fun i => ids i.1 i.2
    let size := ∑ i : Fin 2, (req.sup (schwartzSeminormFamily ℂ X ℂ)) (input i)
    let price := (2:ℝ)^(J+2)*(2*∑ i ∈ out, fee i.1 i.2)*u*v
    let row := (max 1 ((d:ℝ)/ℓ))^(J+1)*|G₀|
    let sectionFee := fun p => |(2:ℝ)|⁻¹ * invFee *
      ((∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i ei) +
        ∑ i ∈ Finset.range (J+2), SchwartzMap.seminorm ℝ p i er)
    let fixed := fun i p => registeredWeightedKernelFee R N N₁.stress ξ β J d width gate K C
        (T i) (shift i) cG row (sectionFee p) price gap size
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ (N₁.row c).ker ℂ (basis.coord i).toContinuousLinearMap
    let evaluate := fun j => ContinuousLinearMap.apply ℝ ℂ (tests j)
    let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
    let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
    (∀ i, ForcingJet J d U U (k i) (T i)) →
    (∀ i, ForcingJet J d U U (fun z => k i z-(basis i).val) (shift i)) →
    ∀ rect : Finset (ℕ × ℕ), rect.sup Prod.fst+N ≤ J → rect.sup Prod.snd ≤ J →
    let charge := fun i => ∑ r ∈ rect, max 0 (fixed i r.1)
    let outgoing := ∑ i, ‖attach i‖ * charge i
    (∀ j, (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate j) F) ≤
      ‖evaluate j‖ * outgoing) ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
      (SchwartzMap.postcompCLM re F) ≤ ‖re‖ * outgoing ∧
    (rect.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
      (SchwartzMap.postcompCLM im F) ≤ ‖im‖ * outgoing := by
  classical
  intro field addr ξ β k x O out req size price row sectionFee fixed attach evaluate re im
    test moving rect moments derivatives charge outgoing
  let L := fun y => -(F y).toLinearMap
  have eq (y : X) (q : (N₁.row c).ker) : L y q = P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ := by
    change -(F y q) = _
    rw [read,neg_neg]
  have smooth (i : I) : ContDiffOn ℝ ∞ (fun y => L y (basis i)) univ :=
    (((ContinuousLinearMap.apply ℝ ℂ (basis i)).contDiff.comp F.smooth').neg).contDiffOn
  let D₀ := x ⁻¹' tsupport χ
  have finite : IsCompact D₀ := registered_harmonic_support_compact c d.2 χ compact
  have off (y : X) (_ : y ∈ (univ : Set X)) (hy : y ∉ D₀) (i : I) : L y (basis i) = 0 :=
    (eq y _).trans (P.registered_remainder_off j c y t _ d A B a b χ hy)
  obtain ⟨F₁',_,same,_,_,paid⟩ := registered_harmonic_next_input isOpen_univ finite
    (subset_univ _) basis tests L smooth off
  have back : F₁' = F := by
    apply DFunLike.ext
    intro y
    apply ContinuousLinearMap.ext
    intro q
    rw [same y (mem_univ _),eq,read]
  rw [back] at paid
  apply paid rect charge (fun i => Finset.sum_nonneg fun _ _ => le_max_left _ _)
  intro i p l hit y hy
  have hp : p ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) hit
  have hw : p+N ≤ J := by omega
  have hl : l ≤ J := (Finset.le_sup (f:=Prod.snd) hit).trans derivatives
  have bound := P.registered_primary_weighted_kernel j c t (basis i) A B a b χ
    geo op inside sample order ell hc fit small fits cut hk (pos i) (neg i)
    ids fee hfee input er ei sectionPaid hu hv pg cost p N l hw hl y (held hy) hr (flat y)
    (test i) (moving i)
  rw [show (fun z => L z (basis i)) =
    (fun z => P.ordinaryDoubleKernelRemainder j c z t (basis i) d A B a b χ) from funext fun z => eq z _]
  apply bound.trans
  exact (le_max_right 0 (fixed i p)).trans (Finset.single_le_sum
    (f:=fun r : ℕ × ℕ => max 0 (fixed i r.1)) (fun _ _ => le_max_left _ _) hit)

#print axioms MaterialHaarRoom.registered_primary_weighted_input

set_option maxHeartbeats 4500000 in
/-- A single spatial cutoff works for every value of the compact parameter.
Only the spatial derivatives are used in the physical Taylor bill. -/
private theorem registered_primary_extension_price
    {D₁ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    {B : Set D₁} {Ω V : Set X} {θ : X → ℝ}
    (J : ℕ) (comp : IsCompact B) (op : IsOpen Ω)
    (smooth : ContDiff ℝ ∞ θ) (compact : HasCompactSupport θ)
    (inside : tsupport θ ⊆ Ω) (one : EqOn θ (fun _ => 1) V)
    (f : D₁ × X → ℂ) (reg : ContDiffOn ℝ ∞ f (univ ×ˢ Ω)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ B, ∃ F : X → ℂ,
      ContDiff ℝ ∞ F ∧ EqOn F (fun z => f (p,z)) V ∧
      ∀ k ≤ J, ∀ x, ‖iteratedFDeriv ℝ k F x‖ ≤ K := by
  classical
  let g := fun a : D₁ × X => θ a.2 • f a
  have sg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro a
    by_cases ha : a.2 ∈ Ω
    · exact (smooth.comp contDiff_snd).contDiffAt.smul
        (reg.contDiffAt ((isOpen_univ.prod op).mem_nhds ⟨mem_univ _,ha⟩))
    have off : θ =ᶠ[𝓝 a.2] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => ha (inside h))
    have germ : g =ᶠ[𝓝 a] fun _ => (0:ℂ) := by
      filter_upwards [continuous_snd.continuousAt.eventually off] with z hz
      simp only [g,show θ z.2 = 0 from hz,zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq germ
  let L := ContinuousLinearMap.inr ℝ D₁ X
  have nL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [L,Prod.norm_def]
  have each (k : Fin (J+1)) : ∃ K > (0:ℝ), ∀ p ∈ B, ∀ x,
      ‖iteratedFDeriv ℝ k.val (fun z => g (p,z)) x‖ ≤ K := by
    obtain ⟨K,hK,bound⟩ := ((comp.prod (show IsCompact (tsupport θ) from compact)).image
      (sg.continuous_iteratedFDeriv (show (k.val : ℕ∞ω) ≤ ∞ by simp))).isBounded.exists_pos_norm_le
    refine ⟨K,hK,?_⟩
    intro p hp x
    by_cases hx : x ∈ tsupport θ
    · have trans (z : X) : (p,(0:X))+L z = (p,z) := by simp [L]
      have pay := charged_affine_jet_le (f:=g) (p,0) L x k.val sg.contDiffAt
      simp only [trans] at pay
      exact (pay.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL))).trans
        (bound _ ⟨(p,x),⟨hp,hx⟩,rfl⟩)
    have vanishes : (fun z => g (p,z)) =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
      simp only [g,show θ z = 0 from hz,zero_smul]
    rw [(vanishes.iteratedFDeriv ℝ k.val).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact hK.le
  choose K nn prices using each
  refine ⟨∑ k, K k,Finset.sum_nonneg (fun k _ => (nn k).le),?_⟩
  intro p hp
  refine ⟨fun z => g (p,z),sg.comp (contDiff_const.prodMk contDiff_id),?_,?_⟩
  · intro z hz
    simp only [g,show θ z = 1 from one hz,one_smul]
  intro k hk x
  let i : Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact (prices i p hp x).trans (Finset.single_le_sum (fun j _ => (nn j).le) (Finset.mem_univ i))


private theorem registered_primary_extension_table
    {D₁ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
    {B : Set D₁} {Ω V : Set X} {θ : X → ℝ}
    (J : ℕ) (comp : IsCompact B) (op : IsOpen Ω) (opened : IsOpen V)
    (smooth : ContDiff ℝ ∞ θ) (compact : HasCompactSupport θ)
    (inside : tsupport θ ⊆ Ω) (one : EqOn θ (fun _ => 1) V)
    (a : D₁ × X → ℂ) (r : Fin n → D₁ × X → ℂ) (g : D₁ × X → ℂ)
    (sa : ContDiffOn ℝ ∞ a (univ ×ˢ Ω)) (sr : ∀ i, ContDiffOn ℝ ∞ (r i) (univ ×ˢ Ω))
    (sg : ContDiffOn ℝ ∞ g (univ ×ˢ Ω)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ B, ∀ c ∈ V, ∀ b : Pos, (b:ℝ) ≤ 1 →
      Nonempty (RegisteredOffsetExtension c V b J K
        (fun z => a (p,z),fun i z => r i (p,z),fun z => g (p,z))) := by
  classical
  obtain ⟨A,pa,extA⟩ := registered_primary_extension_price (J+2) comp op smooth compact inside one a sa
  choose D₂ pd extD using fun i =>
    registered_primary_extension_price (J+2) comp op smooth compact inside one (r i) (sr i)
  obtain ⟨G,pg,extG⟩ := registered_primary_extension_price (J+2) comp op smooth compact inside one g sg
  let K := A+(∑ i, D₂ i)+G
  have nd : 0 ≤ ∑ i, D₂ i := Finset.sum_nonneg fun i _ => pd i
  have nk : 0 ≤ K := add_nonneg (add_nonneg pa nd) pg
  refine ⟨K,nk,?_⟩
  intro p hp c hc b small
  obtain ⟨F,sf,ef,pf⟩ := extA p hp
  choose R ss es ps using fun i => extD i p hp
  obtain ⟨H,sh,eh,ph⟩ := extG p hp
  have la : A ≤ K := (le_add_of_nonneg_right nd).trans (le_add_of_nonneg_right pg)
  have lg : G ≤ K := le_add_of_nonneg_left (add_nonneg pa nd)
  have ld (i : Fin n) : D₂ i ≤ K :=
    (Finset.single_le_sum (f := D₂) (fun j _ => pd j) (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left pa).trans (le_add_of_nonneg_right pg))
  have scale : K ≤ K/(b:ℝ) := (le_div_iff₀ b.2).2 (mul_le_of_le_one_right nk small)
  have pay (k : ℕ) {x : ℝ} (nn : 0 ≤ x) (bound : x ≤ K) : (b:ℝ)^k*x ≤ K :=
    (mul_le_of_le_one_left nn (pow_le_one₀ b.2.le small)).trans bound
  refine ⟨⟨(F,R,H),sf,ss,sh,?_,ef.eventuallyEq_of_mem (opened.mem_nhds hc),fun i => es i hc,
    fun x hx => ⟨ef hx,fun i => es i hx,eh hx⟩⟩⟩
  exact ⟨fun k hk x => (pay k (norm_nonneg _) ((pf (k+2) (by omega) x).trans la)).trans scale,
    fun i k hk x => pay k (norm_nonneg _) ((ps i (k+1) (by omega) x).trans (ld i)),
    fun k hk x => (pay k (norm_nonneg _) ((ph k (by omega) x).trans lg)).trans scale⟩

set_option maxHeartbeats 16000000 in
/-- Uniformly extend the principal, directional and connection readings
on the original room. Neither the chosen center nor an individual mask
or basis test enters the choice of the compact buffer. -/
theorem MaterialHaarRoom.registered_primary_extensions
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (J : ℕ) (cap : ℝ) {Y₀ : Set X} (comp : IsCompact Y₀) (cover : Y₀ ⊆ P.window)
    {Z : Set X} {ord : ℕ} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
      (fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)) (P.window ∩ chart.target)
      Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀) :
    ∃ (V : Set X) (K : ℝ), IsOpen V ∧ Y₀ ⊆ V ∧ V ⊆ P.window ∩ chart.target ∧
      0 ≤ K ∧ ∀ (j : Fin P.count) (c : X), c ∈ V → ∀ t : body (P.sheet j) (P.arity j),
        let field := P.original j
        let addr := (c,field.offset c+P.samplingRadius • t.val)
        ‖field.frequency addr‖ ≤ cap → ‖field.angular.right addr‖ ≤ cap →
        ∀ q : (N₁.row c).ker, ‖q.val‖ ≤ cap → ∀ (b : Pos), (b:ℝ) ≤ 1 →
          Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q 1)) ∧
          Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q (-1))) := by
  classical
  let Ω := P.window ∩ chart.target
  have op : IsOpen Ω := P.openWindow.inter chart.open_target
  have whole : P.window ⊆ Ω := fun _ hz => ⟨hz,N₁.inside (P.inDomain hz)⟩
  obtain ⟨θ,W,smooth,cs,inside,_,wo,core,one⟩ := Smoothing.exists_buffer_cutoff comp op (cover.trans whole)
  let V := W ∩ Ω
  have opened : IsOpen V := wo.inter op
  let G := F₁ ∘ (chart.symm : X → M)
  have projections := contDiffOn_metricKernelProjection N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth
    N₁.positive N₁.onto
  have dom : Ω ⊆ N₁.domain := fun _ hx => P.inDomain hx.1
  let D₁ := StrongDual ℝ X × (Fin 2 → StrongDual ℝ X) × S × ℝ
  let B : Set D₁ := closedBall 0 cap ×ˢ closedBall 0 cap ×ˢ closedBall 0 cap ×ˢ closedBall 0 1
  have compact : IsCompact B :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  let Z₀ : Set (D₁ × X) := univ ×ˢ Ω
  let k := fun p : D₁ × X => metricKernelProjection (N₁.metric p.2) (N₁.row p.2) p.1.2.2.1
  let β := fun i : Fin 2 => fun p : D₁ × X => p.1.2.1 i
  let s := fun p : D₁ × X => Complex.I*(p.1.2.2.2:ℂ)
  have snd : MapsTo Prod.snd Z₀ Ω := fun _ hz => hz.2
  have sk : ContDiffOn ℝ ∞ k Z₀ := ((projections.mono dom).comp contDiffOn_snd snd).clm_apply
    (show ContDiff ℝ ∞ (fun p : D₁ × X => p.1.2.2.1) by fun_prop).contDiffOn
  have sb (i : Fin 2) : ContDiffOn ℝ ∞ (β i) Z₀ := by
    apply ContDiff.contDiffOn
    unfold β D₁
    fun_prop
  have ss : ContDiffOn ℝ ∞ s Z₀ := by
    apply contDiffOn_const.mul
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (show ContDiff ℝ ∞ (fun p : D₁ × X => p.1.2.2.2) by fun_prop).contDiffOn
  let col := fun (ζ : D₁ × X → StrongDual ℝ X) i p =>
    (mixedStressCovector N₁.stress (ζ p) (β i p) (k p) : ℂ)
  let read := fun ζ p => col ζ 0 p + s p * col ζ 1 p
  have sr (ζ : D₁ × X → StrongDual ℝ X) (sz : ContDiffOn ℝ ∞ ζ Z₀) :
      ContDiffOn ℝ ∞ (read ζ) Z₀ := by
    have sc (i : Fin 2) : ContDiffOn ℝ ∞ (col ζ i) Z₀ :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((sz.clm_comp ((contractionKernelCovectorOperator N₁.stress.toLinearMap).contDiff.comp_contDiffOn
          (sb i))).clm_apply sk)
    exact (sc 0).add (ss.mul (sc 1))

  let a := fun i p => (InnerProductSpace.toDual ℝ X).symm (β i p)
  let conn := fun i p => (homogeneousStress N₁.stress G (fun _ => a i p) p.2 (k p) : ℂ)
  have reg (i : Fin 2) : ContDiffOn ℝ ∞ (conn i) Z₀ := by
    have dg : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := geo.smooth.fderiv_of_isOpen op (by simp)
    have hess : ContDiffOn ℝ ∞ (ShapeResponse.rawHessian G) Ω := dg.fderiv_of_isOpen op (by simp)
    have gin := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) dg.contMDiffOn geo.immersion).contDiffOn
    have sa : ContDiffOn ℝ ∞ (a i) Z₀ :=
      (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (sb i)
    have tangent := (gin.comp contDiffOn_snd snd).clm_apply sa
    have dual := (innerSL ℝ (E:=Y)).contDiff.comp_contDiffOn tangent
    have gram : ContDiffOn ℝ ∞ (fun p : D₁ × X =>
        registeredGramReader (a i p) (freeGramRightInverse (fderiv ℝ G p.2))) Z₀ :=
      (ContinuousLinearMap.compL ℝ X Y ℝ).contDiff.comp_contDiffOn dual
    have form := gram.clm_comp (hess.comp contDiffOn_snd snd)
    have observe := ((integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn form).neg.clm_apply sk
    apply (Complex.ofRealCLM.contDiff.comp_contDiffOn observe).congr
    intro p hp
    simp only [conn,registered_connection_read N₁.stress G p.2 (a i p) (geo.immersion p.2 hp.2)]
    <;> rfl
  obtain ⟨K,nn,paid⟩ := registered_primary_extension_table J compact op opened smooth cs inside
    (show EqOn θ (fun _ => 1) V from fun _ hz => one hz.1)
    (read (fun p => p.1.1)) (fun i => read (fun _ => EuclideanSpace.proj i))
    (fun p => conn 0 p + s p * conn 1 p)
    (sr _ (show ContDiff ℝ ∞ (fun p : D₁ × X => p.1.1) by fun_prop).contDiffOn)
    (fun _ => sr _ contDiffOn_const) ((reg 0).add (ss.mul (reg 1)))
  refine ⟨V,K,opened,fun _ hy => ⟨core hy,whole (cover hy)⟩,inter_subset_right,nn,?_⟩
  intro j c hc t field addr freq pair q test b small
  have use (u : ℝ) (hu : |u| ≤ 1) :
      Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q u)) := by
    let p : D₁ := (field.frequency addr,field.angular.right addr,q.val,u)
    have hp : p ∈ B := by
      exact ⟨by simpa only [mem_closedBall,dist_zero_right] using freq,
        by simpa only [mem_closedBall,dist_zero_right] using pair,
        by simpa only [mem_closedBall,dist_zero_right] using test,
        by simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hu⟩
    exact paid p hp c hc b small
  exact ⟨use 1 (by norm_num),use (-1) (by norm_num)⟩

#print axioms MaterialHaarRoom.registered_primary_extensions

section RegisteredOffsetPurchase
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option maxRecDepth 12000

set_option maxHeartbeats 9000000 in
/-- At order k+1 enlarge the jet width just enough to use the extra
factor b in the positive row derivatives. Returning to width b then
recovers the full factor for the projection at that same order. -/
theorem registered_offset_projection_plan (h J : ℕ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B I : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos) (u : X) (row : X → S →L[ℝ] CriticalEmbedding.E h),
    let O := ball u (2*(16*(b:ℝ)))
    let proj := fun z => metricKernelProjection met (row z)
    (b:ℝ) ≤ 1 → ContDiffOn ℝ ∞ row O → (∀ z ∈ O, Surjective (row z)) →
    (∀ k ≤ J+1, ∀ z ∈ O, (b:ℝ)^k*‖iteratedFDeriv ℝ k (fderiv ℝ row) z‖ ≤ B) →
    (∀ z ∈ O, ∃ T : CriticalEmbedding.E h →L[ℝ] S,
      (row z).comp T = ContinuousLinearMap.id ℝ (CriticalEmbedding.E h) ∧ ‖T‖ ≤ I) →
    ForcingJet (J+2) b O O proj P ∧
    ForcingJet (J+2) b O O (fun z => proj z - proj u) (32*((b:ℝ)*P)) := by
  classical
  choose cost nn read using fun i : Fin (J+2) =>
    exists_metricKernelProjection_field_jet_price
      (n:=n) (W:=CriticalEmbedding.E h) met positive I B (i.val+1)
  let P := ∑ i, cost i
  have np : 0 ≤ P := Finset.sum_nonneg fun i _ => nn i
  have room (i : Fin (J+2)) : cost i ≤ P :=
    Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)
  refine ⟨P,np,?_⟩
  intro b u row O proj small regular onto first inv
  have pb := b.2
  have op : IsOpen O := isOpen_ball
  have inner (k : ℕ) (hk : k ≤ J+1) (z : X) (hz : z ∈ O) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) row z‖ ≤ B := by
    rw [← norm_iteratedFDeriv_fderiv]
    exact first k hk z hz
  have native (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ J+2) (z : X) (hz : z ∈ O) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ k row z‖ ≤ B := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ',mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg b.2.le _) (norm_nonneg _)) small).trans
      (inner a (by omega) z hz)
  have total : ForcingJet (J+2) b O O proj P :=
    (read (Fin.last (J+1)) b O O row op Subset.rfl onto regular native inv).increase (room _)
  have pos (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ J+2) (z : X) (hz : z ∈ O) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ k proj z‖ ≤ (b:ℝ)*P := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let s := registeredProjectionScale l b
    obtain ⟨one,upper⟩ := registeredProjectionScale_spec l b
    rw [abs_of_pos b.2,max_eq_left small] at upper
    have exactScale : s^(l+1)*(b:ℝ) = 1 := by
      have ge : (b:ℝ)⁻¹ ≤ s^(l+1) := by
        have h : (b:ℝ)⁻¹ ^ (((l+1:ℕ):ℝ)⁻¹) ≤ s := by
          unfold s registeredProjectionScale
          rw [if_neg b.2.ne',abs_of_pos b.2]
          exact le_max_right _ _
        have ne : ((l+1:ℕ):ℝ) ≠ 0 := by positivity
        have a := pow_le_pow_left₀ (Real.rpow_nonneg (inv_nonneg.mpr b.2.le) _) h (l+1)
        rwa [← Real.rpow_mul_natCast (inv_nonneg.mpr b.2.le),
          inv_mul_cancel₀ ne,Real.rpow_one] at a
      exact le_antisymm upper ((div_le_iff₀ b.2).mp (by rwa [one_div]))
    let w : Pos := ⟨s*(b:ℝ),mul_pos (zero_lt_one.trans_le one) b.2⟩
    have fit (i : ℕ) (li : 1 ≤ i) (ui : i ≤ l+1) (y : X) (hy : y ∈ O) :
        (w:ℝ)^i*‖iteratedFDeriv ℝ i row y‖ ≤ B := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have weight : s^(a+1)*(b:ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one ui) b.2.le).trans upper
      change (s*(b:ℝ))^(a+1)*‖iteratedFDeriv ℝ (a+1) row y‖ ≤ B
      rw [mul_pow,pow_succ' (b:ℝ),← mul_assoc,mul_assoc (s^(a+1)*(b:ℝ))]
      exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg b.2.le _) (norm_nonneg _)) weight).trans
        (inner a (by omega) y hy)
    let i : Fin (J+2) := ⟨l,by omega⟩
    have bound := ((read i w O O row op Subset.rfl onto regular fit inv).budget.2.2
      (l+1) le_rfl z hz).trans (room i)
    change (s*(b:ℝ))^(l+1)*‖iteratedFDeriv ℝ (l+1) proj z‖ ≤ P at bound
    rw [mul_pow,pow_succ' (b:ℝ),← mul_assoc,exactScale,one_mul] at bound
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left bound b.2.le
  have radius (z : X) (hz : z ∈ O) : ‖z-u‖ ≤ 2*(16*(b:ℝ)) := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hz).le
  have diff := Endpoint.centered_variation_jet (width:=b) op Subset.rfl
    (convex_ball u (2*(16*(b:ℝ)))) b le_rfl (Nat.succ_pos (J+1)) proj total.smooth
    ((b:ℝ)*P) (mul_nonneg b.2.le np) pos u (mem_ball_self (by positivity))
    (2*(16*(b:ℝ))) radius
  have twice : 2*(16*(b:ℝ))/(b:ℝ) = 32 := by
    rw [← mul_assoc,mul_div_cancel_right₀ _ b.2.ne']
    norm_num
  exact ⟨total,by simpa only [twice,div_self b.2.ne',max_eq_left (by norm_num : (1:ℝ) ≤ 32)] using diff⟩

#print axioms registered_offset_projection_plan

/-- Globalize the weighted jet without passing through an unweighted
Schwartz norm. Off the support the extension has a zero germ. -/
private theorem registered_offset_truncate {J : ℕ} {b : Pos} {O V : Set X}
    {θ : X → ℝ} {f : X → ℂ} {D₀ A : ℝ}
    (op : IsOpen O) (held : tsupport θ ⊆ O) (flat : EqOn θ (fun _ => 1) V)
    (cut : ForcingJet J b univ univ θ D₀) (jet : ForcingJet J b O O f A) :
    ∃ F : X → ℂ, ContDiff ℝ ∞ F ∧ EqOn F f V ∧
      ∀ k ≤ J, ∀ x, (b:ℝ)^k*‖iteratedFDeriv ℝ k F x‖ ≤ (2:ℝ)^J*D₀*A := by
  let F := fun z => θ z • f z
  have price : ForcingJet J b O O F ((2:ℝ)^J*D₀*A) :=
    registered_plateau_product op Subset.rfl le_rfl cut jet (fun _ _ => rfl)
  have off (x : X) (hx : x ∉ O) : F =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (held h))] with y hy
    simp only [F,show θ y = 0 from hy,zero_smul]
  refine ⟨F,?_,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ O
    · exact price.smooth.contDiffAt (op.mem_nhds hx)
    exact contDiffAt_const.congr_of_eventuallyEq (off x hx)
  · intro y hy
    simp only [F,show θ y = 1 from flat hy,one_smul]
  intro k hk x
  by_cases hx : x ∈ O
  · exact price.budget.2.2 k hk x hx
  rw [((off x hx).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact price.budget.2.1

/-- Keep the central constant outside the cutoff. Only the variation
has to absorb the derivative of the cutoff. -/
private theorem registered_offset_keep_constant {J : ℕ} {b : Pos} {O V : Set X}
    {θ : X → ℝ} {D₀ A : ℝ} (u : X) (f : X → ℂ)
    (op : IsOpen O) (held : tsupport θ ⊆ O) (flat : EqOn θ (fun _ => 1) V)
    (cut : ForcingJet (J+2) b univ univ θ D₀)
    (jet : ForcingJet (J+2) b O O (fun z => f z - f u) ((b:ℝ)*A)) :
    ∃ F : X → ℂ, ContDiff ℝ ∞ F ∧ EqOn F f V ∧
      ∀ k ≤ J+1, ∀ x, (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) F x‖ ≤ (2:ℝ)^(J+2)*D₀*A := by
  obtain ⟨g,sg,eg,price⟩ := registered_offset_truncate op held flat cut jet
  refine ⟨fun z => g z + f u,sg.add contDiff_const,?_,?_⟩
  · intro z hz
    exact (congrArg (fun x : ℂ => x + f u) (eg hz)).trans (sub_add_cancel _ _)
  intro k hk x
  have gs : ContDiffAt ℝ (↑(k+1:ℕ)) g x := sg.contDiffAt.of_le (by simp)
  have cs : ContDiffAt ℝ (↑(k+1:ℕ)) (fun _ : X => f u) x := contDiffAt_const
  rw [iteratedFDeriv_add_apply gs cs,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (f u),
    Pi.zero_apply,add_zero]
  apply le_of_mul_le_mul_left _ b.2
  calc
    _ = (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) g x‖ := by rw [pow_succ',mul_assoc]
    _ ≤ _ := (price (k+1) (Nat.succ_le_succ hk) x).trans_eq (by ring)

set_option maxHeartbeats 4800000 in
/-- Buy the extension before the center, the scale and the symbols.
The real width in the price is the material width, not the mask width. -/
theorem registered_offset_extension_plan (n J : ℕ) (A G : ℝ) (na : 0 ≤ A) (ng : 0 ≤ G) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u c : CriticalEmbedding.E n) (b : Pos),
    let O := ball u (2*(16*(b:ℝ)))
    let V := ball u ((7/4:ℝ)*(16*(b:ℝ)))
    c ∈ V → ∀ r : (CriticalEmbedding.E n → ℂ) × (Fin n → CriticalEmbedding.E n → ℂ) ×
        (CriticalEmbedding.E n → ℂ),
    ForcingJet (J+2) b O O (fun z => r.1 z - r.1 u) ((b:ℝ)*A) →
    (∀ i, ForcingJet (J+2) b O O (fun z => r.2.1 i z - r.2.1 i u) ((b:ℝ)*A)) →
    ForcingJet J b O O ((b:ℝ) • r.2.2) G →
    Nonempty (RegisteredOffsetExtension c V b J K r) := by
  classical
  obtain ⟨D₀,plateau⟩ := exists_registered_double_plateau_prices n (J+2)
  let first := (2:ℝ)^(J+2)*(D₀:ℝ)*A
  let last := (2:ℝ)^J*(D₀:ℝ)*G
  have nf : 0 ≤ first := by unfold first; positivity
  have nl : 0 ≤ last := by unfold last; positivity
  refine ⟨first+last,add_nonneg nf nl,?_⟩
  intro u c b O V center r principal direction connection
  have op : IsOpen O := isOpen_ball
  have opened : IsOpen V := isOpen_ball
  have pb := b.2
  let w : Pos := ⟨16*(b:ℝ),by positivity⟩
  obtain ⟨θ,_,_,held,flat,wide⟩ := plateau u w
  have narrow : (b:ℝ) ≤ w := by change (b:ℝ) ≤ 16*(b:ℝ); linarith only [b.2]
  have cut := registeredSlotNarrow narrow wide
  have one : EqOn θ (fun _ => 1) V := fun _ hz => (flat _ (ball_subset_closedBall hz)).eq_of_nhds
  obtain ⟨F,sf,ef,pf⟩ := registered_offset_keep_constant u r.1 op held one cut principal
  choose R ss es ps using fun i =>
    registered_offset_keep_constant u (r.2.1 i) op held one cut (direction i)
  have unscaled : ForcingJet J b O O r.2.2 (G/(b:ℝ)) := by
    have scaled := ForcingJet.scale op Subset.rfl (b:ℝ)⁻¹ connection
    rw [abs_of_pos (inv_pos.mpr b.2),inv_mul_eq_div] at scaled
    apply ForcingJet.congr op Subset.rfl scaled
    intro y _
    change r.2.2 y = (b:ℝ)⁻¹ • ((b:ℝ) • r.2.2 y)
    rw [inv_smul_smul₀ b.2.ne']
  obtain ⟨H,sh,eh,ph⟩ := registered_offset_truncate op held one
    (registered_lower_jet (registered_lower_jet cut)) unscaled
  refine ⟨⟨(F,R,H),sf,ss,sh,?_,ef.eventuallyEq_of_mem (opened.mem_nhds center),fun i => es i center,
    fun x hx => ⟨ef hx,fun i => es i hx,eh hx⟩⟩⟩
  refine ⟨?_,fun i k hk x => (ps i k (by omega) x).trans (le_add_of_nonneg_right nl),?_⟩
  · intro k hk x
    apply (le_div_iff₀ b.2).mpr
    rw [mul_comm _ (b:ℝ),← mul_assoc,← pow_succ']
    exact (pf (k+1) (Nat.succ_le_succ hk) x).trans (le_add_of_nonneg_right nl)
  intro k hk x
  have bound := ph k hk x
  rw [← mul_div_assoc] at bound
  exact bound.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left nf) b.2.le)

#print axioms registered_offset_extension_plan

/-- This is the position part of the physical source receipt, restricted
to the ball on which the extension cutoff is supported. -/
abbrev RegisteredOffsetMap (G : X → Y) (J : ℕ) (b : Pos) (O : Set X) (cG G₀ : ℝ) : Prop :=
  ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
    (∀ z ∈ O, ∀ w : X, cG*‖w‖^2 ≤ ‖fderiv ℝ G z w‖^2) ∧
    ∀ l ≤ J+1, ∀ z ∈ O, (b:ℝ)^l*‖iteratedFDeriv ℝ (l+1) G z‖ ≤ G₀

theorem registered_offset_map_geometry (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {q N J : ℕ} {G : X → Y} {frame : X → CriticalEmbedding.E q →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q} {U Z O : Set X} {d : Pos}
    {μ ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength U Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (inside : O ⊆ U) (sample : O ⊆ Z) (order : J+1 ≤ N) (width : (d:ℝ) ≤ 2*ell) :
    RegisteredOffsetMap G J d O cG ((2:ℝ)^(J+1)*|G₀|) := by
  have he : 0 ≤ ell := by linarith only [width,d.property]
  refine ⟨geo.smooth.mono inside,fun z hz => geo.immersion z (inside hz),
    fun z hz => geo.gram z (sample hz),?_⟩
  intro r hr z hz
  calc
    _ ≤ (2*ell)^r*‖iteratedFDeriv ℝ (r+1) G z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le width r) (norm_nonneg _)
    _ = (2:ℝ)^r*(ell^r*‖iteratedFDeriv ℝ (r+1) G z‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
      ((geo.position r (hr.trans order) z (sample hz)).trans (le_abs_self _)) (by positivity) (by positivity)

#print axioms registered_offset_map_geometry

set_option maxHeartbeats 23000000 in
/-- Pay K before the amplitude, room, scale, address and kernel test.
All three extensions agree on the inner ball for both signs. -/
theorem registered_primary_offset_purchase (h J : ℕ)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B I cap cG G₀ : ℝ) (hc : 0 < cG) (hg : 0 ≤ G₀) (nc : 0 ≤ cap) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
      {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Y}
      {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart S h F₁ chart σ₁}
      {yc : X} (P : MaterialHaarRoom law body N₁ yc),
    N₁.stress = tensor → N₁.metric = (fun _ => met) →
    ∀ (u : X) (b : Pos) {t₀ : ℝ},
    let O := ball u (2*(16*(b:ℝ)))
    let V := ball u ((7/4:ℝ)*(16*(b:ℝ)))
    (b:ℝ) ≤ 1 → (b:ℝ) ≤ 2*t₀ → O ⊆ P.window →
    PurchasedNormalRowBounds N₁ met (J+1) P.window t₀ B I →
    ∀ (G : X → Y) (a : ℝ), a ≠ 0 → (F₁ ∘ (chart.symm : X → M)) = a • G →
    RegisteredOffsetMap G J b O cG G₀ →
    ∀ (j : Fin P.count) (c : X), c ∈ V → ∀ t : body (P.sheet j) (P.arity j),
      let field := P.original j
      let addr := (c,field.offset c+P.samplingRadius • t.val)
      ‖field.frequency addr‖ ≤ cap → ‖field.angular.right addr‖ ≤ cap →
      ∀ q : (N₁.row c).ker, ‖q.val‖ ≤ cap →
        Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q 1)) ∧
        Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q (-1))) := by
  classical
  let R := max cap (∑ i : Fin n, ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖)
  have big : cap ≤ R := le_max_left _ _
  have nr := nc.trans big
  have axis (i : Fin n) : ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖ ≤ R :=
    (Finset.single_le_sum (f:=fun i : Fin n => ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨P₀,np,projection⟩ := registered_offset_projection_plan (n:=n) h J met positive B I
  let T := cap*P₀
  have nt : 0 ≤ T := mul_nonneg nc np
  obtain ⟨A,na,columns⟩ := registered_offset_columns tensor (J+2) R (32*T) nr (by positivity)
  obtain ⟨G₁,ng,connection⟩ := registered_offset_connection tensor J cG G₀ cap T hc hg nc nt
  obtain ⟨K,nk,extend⟩ := registered_offset_extension_plan n J A G₁ na ng
  refine ⟨K,nk,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P stress metric u b t₀ O V small fit inside rows G a ha same geo
  have pb := b.2
  have dom : O ⊆ N₁.domain := fun _ hz => P.inDomain (inside hz)
  have inv (z : X) (hz : z ∈ O) : ∃ L : CriticalEmbedding.E h →L[ℝ] S,
      (N₁.row z).comp L = ContinuousLinearMap.id ℝ (CriticalEmbedding.E h) ∧ ‖L‖ ≤ I :=
    ⟨metricRowRightInverse met (N₁.row z),
      ContinuousLinearMap.ext (metricRowRightInverse_rightInverse met positive (N₁.row z)
        (N₁.onto z (dom hz))), (rows.1 z (inside hz)).2.2.1⟩
  obtain ⟨full,centered⟩ := projection b u N₁.row small (N₁.rowSmooth.mono dom)
    (fun z hz => N₁.onto z (dom hz)) (rows.2 b fit O inside).2.1.2 inv
  intro j c center t field addr freq pair q test
  let k := fun z => metricKernelProjection (N₁.metric z) (N₁.row z) q.val
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S q.val
  have he : ‖ev‖ ≤ cap :=
    (ContinuousLinearMap.opNorm_le_bound ev (norm_nonneg q.val)
      (fun L => (L.le_opNorm q.val).trans_eq (mul_comm _ _))).trans test
  have op : IsOpen O := isOpen_ball
  have base : ForcingJet (J+2) b O O k T := by
    unfold k
    rw [metric]
    exact (ForcingJet.linear op Subset.rfl ev full).increase (mul_le_mul_of_nonneg_right he np)
  have diff : ForcingJet (J+2) b O O (fun z => k z - k u) ((b:ℝ)*(32*T)) := by
    have price : ‖ev‖*(32*((b:ℝ)*P₀)) ≤ (b:ℝ)*(32*T) :=
      (mul_le_mul_of_nonneg_right he (show 0 ≤ 32*((b:ℝ)*P₀) by positivity)).trans_eq
        (by unfold T; ring)
    unfold k
    rw [metric]
    exact (ForcingJet.linear op Subset.rfl ev centered).increase price
  rw [← stress] at columns connection
  have use (s : ℝ) (hs : |s| = 1) :
      Nonempty (RegisteredOffsetExtension c V b J K (P.ordinaryOffsetSymbols j c t q s)) := by
    apply extend u c b center (P.ordinaryOffsetSymbols j c t q s)
    · exact columns b O u k op diff (field.frequency addr) (field.angular.right addr) s
        (freq.trans big) (pair.trans big) hs
    · intro i
      exact columns b O u k op diff (EuclideanSpace.proj i) (field.angular.right addr) s
        (axis i) (pair.trans big) hs
    · have bound := connection b O G k op geo.1 geo.2.1 geo.2.2.1 geo.2.2.2
        (registered_lower_jet (registered_lower_jet base)) (field.angular.right addr) s pair hs
      apply ForcingJet.congr op Subset.rfl bound
      intro z hz
      let β := field.angular.right addr
      let v := fun i => (InnerProductSpace.toDual ℝ X).symm (β i)
      let F := F₁ ∘ (chart.symm : X → M)
      have agree (i : Fin 2) :
          homogeneousStress N₁.stress F (fun _ => v i) z =
            homogeneousStress N₁.stress G (fun _ => v i) z :=
        registered_offset_connection_scale N₁.stress F G a ha same op geo.1 geo.2.1 (v i) hz
      change (b:ℝ) • ((homogeneousStress N₁.stress F (fun _ => v 0) z (k z) : ℂ) +
          Complex.I*(s:ℂ)*(homogeneousStress N₁.stress F (fun _ => v 1) z (k z) : ℂ)) =
        (b:ℝ) • ((homogeneousStress N₁.stress G (fun _ => v 0) z (k z) : ℂ) +
          Complex.I*(s:ℂ)*(homogeneousStress N₁.stress G (fun _ => v 1) z (k z) : ℂ))
      rw [agree 0,agree 1]
  exact ⟨use 1 (by norm_num),use (-1) (by norm_num)⟩

#print axioms registered_primary_offset_purchase

/-- Read the position receipt directly on the owner observation. The
analytic block may carry the extra integral observations, since the
installed smoothing map and its width do not change. -/
theorem registered_offset_map_source
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {atlas : BufferedScalarAtlas L₁ n M} (windows : MixedPriceGeometry atlas)
    {c : L₁ → X} {s : {u:ℝ // 0<u}} (small : (s:ℝ) ≤ 1)
    {blocks aux : ℕ → TransferBlock} {stage : ℕ} {g₁ : Reference.Draft.Metric n M}
    {F : M → Y} (regular : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ L₀ α₀ low : ℝ} (hμ : 0 < μ) (one : μ ≤ 1) (hα : 0 < α₀)
    (par : PhysicalFeedbackParameters n stage) {state : PhysicalIterationState (n:=n) (M:=M)}
    {J Dsrc : ℕ} (order : J+1 ≤ Dsrc)
    (source : PhysicalCorrectionOrderAt atlas c s (registeredIntegralBlocks blocks aux) g₁ F μ L₀ α₀
      low stage Dsrc state)
    (ph : L₁ → (ℕ⊕ℕ) → X → ℝ) (wv : L₁ → (ℕ⊕ℕ) → ℝ) :
    let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
      stage par.β par.beta_pos.le par.fine_width state ph wv
    ∀ (o : L₁) (O : Set X), O ⊆ site.obs o →
    ∀ b : {u:ℝ // 0<u}, (b:ℝ) ≤ state.width*state.amplitude^(blocks stage).ε →
    (site.reference ∘ ((site.chart o).symm : X → M)) =
        (s:ℝ) • (site.G ∘ ((site.chart o).symm : X → M)) ∧
      RegisteredOffsetMap (site.G ∘ ((site.chart o).symm : X → M)) J b O (α₀^2) (max L₀ 1) := by
  intro site o O seen b smoothing
  let G := site.G ∘ ((site.chart o).symm : X → M)
  have paid := source.carrier_map_prices small hα o O O Subset.rfl seen (b:ℝ) b.2.le smoothing
  change ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
    (∀ z ∈ O, ∀ u : X, α₀^2*‖u‖^2 ≤ ‖fderiv ℝ G z u‖^2) ∧
    (∀ k ≤ Dsrc, ∀ z ∈ O, (b:ℝ)^k*‖iteratedFDeriv ℝ (k+1) G z‖ ≤ max L₀ 1) at paid
  refine ⟨?_,paid.1,paid.2.1,paid.2.2.1,fun k hk => paid.2.2.2 k (hk.trans order)⟩
  funext z
  exact (smul_inv_smul₀ s.2.ne' (site.reference ((site.chart o).symm z))).symm

#print axioms registered_offset_map_source

/-- The incoming width permits the full material flight, with another
e/640 in reserve. This comparison holds for the actual installed block. -/
theorem registered_offset_flight_width
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁] {atlas : BufferedScalarAtlas L₁ n M}
    {c : L₁ → X} {s : Pos} {small : (s:ℝ) ≤ 1} {blocks : ℕ → TransferBlock}
    {g₁ : Reference.Draft.Metric n M} {F : M → Y} {σ : ℝ} {stage : ℕ}
    {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard atlas c s small blocks g₁ F σ stage state)
    (exp : (blocks stage).ε = blockExponent stage/2048)
    (par : PhysicalFeedbackParameters n stage) :
    let e := blockExponent stage
    let a := state.amplitude
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    let w := t/128
    let smooth := state.width*a^(blocks stage).ε
    w = 33*a^(e/2-e/640)/128 ∧ 0 < w ∧ w ≤ smooth*a^(e/640) ∧
      w ≤ smooth ∧ w ≤ 1 ∧ w ≤ 2*t := by
  intro e a t w smooth
  have hp : 0 < a := state.positive
  have hs : a ≤ 1 := state.small.le
  have ep : 0 < e := blockExponent_pos stage
  have incoming : state.incomingExponent ≤ e * ((64/129:ℝ)*(1+1/4096)) := std.2
  have delta : (blocks stage).ε = e/2048 := exp
  have scale : smooth = a^state.incomingExponent*a^(blocks stage).ε := rfl
  have identity : w = 33*a^(e/2-e/640)/128 := by
    dsimp only [w,t]
    rw [show e/2-par.β-(e/640-par.β) = e/2-e/640 by ring]
    norm_num
  have wp : 0 < w := by rw [identity]; positivity
  have base : w ≤ a^(e/2-e/640) := by
    rw [identity]
    linarith only [Real.rpow_nonneg hp.le (e/2-e/640)]
  have bound : w ≤ smooth*a^(e/640) := by
    apply base.trans
    rw [scale,← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hs (by linarith only [incoming,delta,ep])
  have paid : w ≤ smooth :=
    bound.trans (mul_le_of_le_one_right
      (show 0 ≤ smooth by rw [scale]; positivity)
      (Real.rpow_le_one hp.le hs (by positivity)))
  have unit : w ≤ 1 := base.trans
    (Real.rpow_le_one hp.le hs (by linarith only [ep]))
  refine ⟨identity,wp,bound,paid,unit,?_⟩
  change t/128 ≤ 2*t
  change 0 < t/128 at wp
  linarith only [wp]

#print axioms registered_offset_flight_width

/-- The second source observation pays every owner on its entire
active ball at the density width. The width never depends on the mask. -/
theorem registered_offset_active_source
    {L₁ : Type*} [Fintype L₁] [DecidableEq L₁]
    {atlas : BufferedScalarAtlas L₁ n M} (windows : MixedPriceGeometry atlas)
    {c : L₁ → X} {s : Pos} {small : (s:ℝ) ≤ 1}
    {blocks aux : ℕ → TransferBlock} {stage : ℕ} {g₁ : Reference.Draft.Metric n M}
    {F : M → Y} (regular : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    {μ L₀ α₀ low σ : ℝ} (hμ : 0 < μ) (one : μ ≤ 1) (hα : 0 < α₀)
    (par : PhysicalFeedbackParameters n stage) {state : PhysicalIterationState (n:=n) (M:=M)}
    (std : PhysicalIterationStandard atlas c s small blocks g₁ F σ stage state)
    (exp : (blocks stage).ε = blockExponent stage/2048)
    {J Dsrc : ℕ} (order : J+1 ≤ Dsrc)
    (source : PhysicalCorrectionOrderAt atlas c s (registeredIntegralBlocks blocks aux) g₁ F μ L₀ α₀
      low stage Dsrc state)
    (ph : L₁ → (ℕ⊕ℕ) → X → ℝ) (wv : L₁ → (ℕ⊕ℕ) → ℝ) :
    let site := physicalMixedSite atlas windows c s small (blocks stage) g₁ F regular μ hμ one
      stage par.β par.beta_pos.le par.fine_width state ph wv
    let e := blockExponent stage
    let t := (1+32:ℝ)*state.amplitude^(e/2-par.β-(e/640-par.β))
    ∀ (w : Pos), (w:ℝ) = t/128 →
      (w:ℝ) = 33*state.amplitude^(e/2-e/640)/128 ∧ (w:ℝ) ≤ 1 ∧ (w:ℝ) ≤ 2*t ∧
      ∀ (o : L₁) (O : Set X), O ⊆ site.obs o →
        RegisteredOffsetMap (site.G ∘ ((site.chart o).symm : X → M)) J w O (α₀^2) (max L₀ 1) := by
  intro site e t w width
  obtain ⟨same,_,_,paid,unit,short⟩ := registered_offset_flight_width std exp par
  refine ⟨width.trans same,width.le.trans unit,width.le.trans short,?_⟩
  intro o O seen
  exact (registered_offset_map_source windows small regular hμ one hα par order
    source ph wv o O seen w (width.le.trans paid)).2

#print axioms registered_offset_active_source

/-- Dilation leaves the tangent range and its orthogonal complement
unchanged. The chart Hessian acquires the same factor as the gradient. -/
theorem registered_offset_divided_jets {L₁ : Type*} [Fintype L₁]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L₁ n M} (o : L₁) :
    let e := site.chart o
    let F := site.reference ∘ (e.symm : X → M)
    let G := site.G ∘ (e.symm : X → M)
    ∀ z ∈ e.target, fderiv ℝ G z = (site.scale:ℝ)⁻¹ • fderiv ℝ F z ∧
      firstJetNormal (fderiv ℝ G z) = firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v, fderiv ℝ (fderiv ℝ G) z u v = (site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F G
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : ContDiffOn ℝ ∞ F e.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn
  have dr : ContDiffOn ℝ ∞ (fderiv ℝ F) e.target := reg.fderiv_of_isOpen e.open_target (by simp)
  have first : EqOn (fderiv ℝ G) (fun z => (site.scale:ℝ)⁻¹ • fderiv ℝ F z) e.target := by
    intro z hz
    exact (((reg.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
      (site.scale:ℝ)⁻¹).fderiv
  intro z hz
  have second : fderiv ℝ (fderiv ℝ G) z = (site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    (first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq.trans
      (((dr.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.const_smul
        (site.scale:ℝ)⁻¹).fderiv
  refine ⟨first hz,?_,fun u v => congrArg (fun L : X →L[ℝ] X →L[ℝ] Y => L u v) second⟩
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
  rintro ⟨v,rfl⟩
  refine ⟨(site.scale:ℝ) • v,?_⟩
  change (site.scale:ℝ)⁻¹ • fderiv ℝ F z ((site.scale:ℝ) • v) = _
  rw [map_smul,inv_smul_smul₀ site.scale.property.ne']

#print axioms registered_offset_divided_jets

/-- Keep the original normal chart on its full open domain, including
the part outside the support of the partition amplitude. -/
private abbrev registeredOffsetNormal {site : Site} {o : L}
    (N : NormalMeanChart S h site.reference (site.chart o) site.σ) :
    NormalMeanChart S h site.G (site.chart o) site.slope where
  domain := N.domain
  openDomain := N.openDomain
  inside := N.inside
  support := N.support
  compact := N.compact
  buffered := N.buffered
  stress := N.stress
  metric := N.metric
  row := N.row
  frame := N.frame
  forcing := N.forcing
  metricSmooth := N.metricSmooth
  rowSmooth := N.rowSmooth
  frameSmooth := N.frameSmooth
  forcingSmooth := N.forcingSmooth
  positive := N.positive
  onto := N.onto
  vanishes := N.vanishes
  normal := by
    intro z hz v
    change N.frame z v ∈ firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z)
    rw [(registered_offset_divided_jets (site:=site) o z (N.inside hz)).2.1]
    exact N.normal z hz v
  shape := by
    intro z hz u v
    let G := site.G ∘ ((site.chart o).symm : X → M)
    have jets := registered_offset_divided_jets (site:=site) o z (N.inside hz)
    change N.row z (N.stress.symm (symmetricSquareProduct X u v)) =
      site.slope⁻¹ • (N.frame z).adjoint
        ((firstJetNormal (fderiv ℝ G z)).starProjection (fderiv ℝ (fderiv ℝ G) z u v))
    rw [N.shape z hz u v,jets.2.1,jets.2.2 u v]
    change ((site.scale:ℝ)*site.slope)⁻¹ • _ = _
    simp only [map_smul,smul_smul,mul_inv_rev]

set_option maxHeartbeats 24000000 in
/-- The one measured row and the second correction-order receipt give
the divided geometry at the full density width. Its prices depend only
on the purchased constants. The row is unchanged on the entire window. -/
theorem registered_offset_owner_geometry
    {site : Site} {o : L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {Host : Type*}
    {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {rad : ℝ} {x : M}
    (R : OriginalSpatialSiteRoom (h:=h) site o tensor metric law body rad x)
    {J : ℕ} {w : Pos} {t cG G₀ B I : ℝ}
    (fit : (w:ℝ) ≤ 2*t)
    (imm : ∀ z ∈ R.normal.domain, Injective
      (fderiv ℝ (site.reference ∘ ((site.chart o).symm : X → M)) z))
    (rows : PurchasedNormalRowBounds R.normal metric (J+1) R.packet.window t B I)
    (map : RegisteredOffsetMap (site.G ∘ ((site.chart o).symm : X → M)) J w R.active cG G₀) :
    let e := site.chart o
    let Ω := R.packet.window ∩ e.target
    let G := site.G ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cost := (∑ l : Fin h, ‖physicalNormalColumnRead tensor l‖)*B
    R.active ⊆ Ω ∧
    PhysicalSourceRowGeometry R.normal.stress site.slope G R.normal.frame str Ω R.active
      w 1 (J+1) cG G₀ cost (1+I) 2 1 := by
  intro e Ω G str cost
  let N := registeredOffsetNormal (site:=site) (o:=o) R.normal
  have op : IsOpen Ω := R.packet.openWindow.inter e.open_target
  have sub : Ω ⊆ N.domain := fun _ hz => R.packet.inDomain hz.1
  have incl : R.active ⊆ Ω :=
    fun _ hz => ⟨R.subset hz,R.normal.inside (R.packet.inDomain (R.subset hz))⟩
  have tm : 0 < t := by linarith only [fit,w.2]
  have data : PurchasedNormalRowBounds N metric (J+1) R.packet.window t B I := rows
  obtain ⟨high,_,frames⟩ := data.2 w fit R.active R.subset
  have inverse (z : X) (hz : z ∈ R.active) :
      FullMetricRowJetPrice (N.metric z) 0 I (N.row z) := by
    have same : N.metric z = metric := congrFun R.metric_eq z
    rw [same]
    obtain ⟨onto,right,bound,jets⟩ := data.1 z (R.subset hz)
    exact ⟨onto,right,bound,fun k hk => jets k (hk.trans (Nat.zero_le _))⟩
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have reg : ContDiffOn ℝ ∞ (site.reference ∘ (e.symm : X → M)) Ω :=
    ((site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn).mono
      inter_subset_right
  have smooth : ContDiffOn ℝ ∞ G Ω := reg.const_smul (site.scale:ℝ)⁻¹
  have inj (z : X) (hz : z ∈ Ω) : Injective (fderiv ℝ G z) := by
    unfold G e
    rw [(registered_offset_divided_jets (site:=site) o z hz.2).1]
    exact registered_offset_scaled_injective _ (imm z (sub hz)) _ (inv_ne_zero site.scale.property.ne')
  have geo := measured_material_grid_geometry N Ω R.active op sub incl (J+1) w w 1 cG G₀ B B 2 I
    w.2.le le_rfl (by rw [div_self w.2.ne']) (data.unweighted_first tm R.subset)
    high frames inverse smooth inj map.2.2.1 map.2.2.2
  have price : (∑ l : Fin h, ‖physicalNormalColumnRead N.stress l‖)*B = cost := by
    have eq : N.stress = tensor := R.tensor_eq
    rw [eq] <;> rfl
  refine ⟨incl,?_⟩
  rw [← price]
  exact geo.2.2

#print axioms registered_offset_owner_geometry

end RegisteredOffsetPurchase

variable {Kg Ig : Type*} [NormedAddCommGroup Kg] [NormedSpace ℝ Kg]
  [FiniteDimensional ℝ Kg] [Fintype Ig]

theorem registered_gain_attach (f : Kg →L[ℝ] ℝ) :
    ‖ContinuousLinearMap.smulRightL ℝ Kg ℂ f‖ ≤ ‖Complex.ofRealCLM.comp f‖ := by
  let L := Complex.ofRealCLM.comp f
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  change ‖f q • a‖ ≤ ‖L‖*‖a‖*‖q‖
  rw [norm_smul,mul_right_comm ‖L‖]
  have eq : ‖f q‖ = ‖L q‖ := by simp [L]
  exact mul_le_mul_of_nonneg_right (eq.trans_le (L.le_opNorm q)) (norm_nonneg _)

end RegisteredGainSteps
end RegisteredKernelProjection
end RegisteredPhysicalSlotSolve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
