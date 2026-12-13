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

set_option maxHeartbeats 16000000 in
/-- All three components of the measured negative feedback source can
be priced before discarding its offset weight. -/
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
  intro field addr ξ β k x O out req size price sectionFee row test moving
  have hs : 0 ≤ size := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hb : 0 ≤ ∑ i ∈ out, fee i.1 i.2 := Finset.sum_nonneg fun i _ => hfee _ _
  have hp : 0 ≤ price := by unfold price; positivity
  have paid := registered_profile_rectangle J ids fee hfee input A B hu hv pg cost
  have columns := registeredKernelColumns N₁.stress β k χ c op fit small hk fits cut test
    (P.ordinaryOffsetSymbols j c t q) pos neg A B hp hs pg paid
  have localGeo := registered_slot_geometry geo inside sample order ell d
  have hr : 0 ≤ row := by unfold row; positivity
  have conn := registered_connection_from_geometry N₁.stress localGeo op Subset.rfl hc hr
    (le_refl (J+1)) (by linarith only [d.2] : (d:ℝ) ≤ 2*(d:ℝ)) k test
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

variable {Kg Ig : Type*} [NormedAddCommGroup Kg] [NormedSpace ℝ Kg]
  [FiniteDimensional ℝ Kg] [Fintype Ig]

private theorem registered_gain_attach (f : Kg →L[ℝ] ℝ) :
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

/-- Bound the actual sum required by the projection inverse. Its common
factor, including the norm of back, is never divided out. -/
theorem registered_gain_basis_step (basis : Module.Basis Ig ℝ Kg)
    (amount next coeff : Ig → ℝ) (weight moment gain : ℝ)
    (ha : ∀ i, 0 ≤ amount i) (hw : 0 ≤ weight) (hm : 0 ≤ moment) (hg : 0 ≤ gain) :
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ Kg ℂ (basis.coord i).toContinuousLinearMap
    let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    (∀ i, next i ≤ coeff i*(moment*∑ k, ‖attach k‖*amount k)) →
    (∑ i, ‖read i‖*coeff i) ≤ gain →
    (∑ i, ‖read i‖*weight*next i) ≤ moment*(∑ i, ‖read i‖*weight*amount i)*gain := by
  intro attach read rows bound
  let cost := ∑ k, ‖attach k‖*amount k
  have nc : 0 ≤ cost := Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (ha k)
  have price : cost ≤ ∑ k, ‖read k‖*amount k := Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (registered_gain_attach _) (ha k)
  calc
    _ ≤ ∑ i, ‖read i‖*weight*(coeff i*(moment*cost)) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rows i) (by positivity)
    _ = (∑ i, ‖read i‖*coeff i)*(weight*(moment*cost)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ gain*(weight*(moment*∑ i, ‖read i‖*amount i)) :=
      mul_le_mul bound (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price hm) hw)
        (by positivity) hg
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring

/-- Reweight the entire table by the unused moments, so the recurrence
seen by the high-gain theorem has the original one-step factor. -/
theorem registered_gain_step_chain {J L : ℕ} {U Z : Set X} {d : Pos}
    (sub : Z ⊆ U)
    (small : (d:ℝ) ≤ 1) (basis : Module.Basis Ig ℝ Kg) (back : S →L[ℝ] Kg)
    (rem : Fin (L+1) → X → Kg →ₗ[ℝ] ℂ)
    (orders degree : Fin (L+1) → ℕ) (fee : Fin (L+1) → Ig → ℝ)
    (coeff : Fin L → Ig → ℝ) (R g B : ℝ) (one : 1 ≤ R) (hg : 0 ≤ g)
    (enough : ∀ a, J ≤ orders a)
    (fixed : ∀ a i, ForcingJet (orders a) ⟨1,one_pos⟩ U U (fun y => rem a y (basis i)) (fee a i)) :
    let attach := fun i => ContinuousLinearMap.smulRightL ℝ Kg ℂ (basis.coord i).toContinuousLinearMap
    let read := fun i => Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap
    let price := fun f : Ig → ℝ => ∑ i, (2:ℝ)^J * (‖read i‖ * (‖back‖ * 2)) * f i
    let M := ∑ a, degree a
    price (fee 0) ≤ B*g →
    (∀ a : Fin L, ∀ i, fee a.succ i ≤ coeff a i*
      (R^(degree a.castSucc)*(∑ k, ‖attach k‖*fee a.castSucc k))) →
    (∀ a, (∑ i, ‖read i‖*coeff a i) ≤ g) →
    ∃ paid : Fin (L+1) → Ig → ℝ,
      (∀ a i, ForcingJet J d U Z (fun y => rem a y (basis i)) (paid a i)) ∧
      price (paid 0) ≤ (R^M*B)*g ∧
      ∀ a : Fin L, price (paid a.succ) ≤ price (paid a.castSucc)*g := by
  intro attach read price M start step charge
  let tail := fun a : Fin (L+1) => ∑ k ∈ Finset.Ici a, degree k
  let paid := fun a i => R^(tail a)*fee a i
  have rp := zero_le_one.trans one
  have factor (a) : price (paid a) = R^(tail a)*price (fee a) := by
    dsimp only [price,paid]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨paid,?_,?_,?_⟩
  · intro a i
    have raw := (fixed a i).change_width (v:=d) (enough a) (Subset.refl U) sub
    have x : ForcingJet J d U Z (fun y => rem a y (basis i)) (fee a i) := by
      simpa only [div_one,max_eq_left small,one_pow,one_mul] using raw
    exact x.increase (le_mul_of_one_le_left x.budget.2.1 (one_le_pow₀ one))
  · have zero : Finset.Ici (0:Fin (L+1)) = Finset.univ := by
      ext i
      simp only [Finset.mem_Ici,Finset.mem_univ,iff_true]
      omega
    have eq : tail 0 = M := by unfold tail M; rw [zero]
    rw [factor,eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left start (pow_nonneg rp _)
  intro a
  have split : tail a.castSucc = degree a.castSucc + tail a.succ := by
    have same : Finset.Ici a.castSucc = insert a.castSucc (Finset.Ici a.succ) := by
      ext k
      simp only [Finset.mem_Ici,Finset.mem_insert]
      omega
    unfold tail
    have outside : a.castSucc ∉ Finset.Ici a.succ := by rw [Finset.mem_Ici]; omega
    rw [same,Finset.sum_insert outside]
  have est := registered_gain_basis_step basis (fee a.castSucc) (fee a.succ) (coeff a)
    ((2:ℝ)^J*(‖back‖*2)) (R^(degree a.castSucc)) g
    (fun i => (fixed a.castSucc i).budget.2.1) (by positivity) (pow_nonneg rp _) hg
    (step a) (charge a)
  have unit (f : Ig → ℝ) :
      price f = ∑ i, ‖read i‖*((2:ℝ)^J*(‖back‖*2))*f i :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [factor,factor,split,pow_add,unit,unit]
  exact (mul_le_mul_of_nonneg_left est (pow_nonneg rp (tail a.succ))).trans_eq (by ring)

#print axioms registered_gain_basis_step
#print axioms registered_gain_step_chain

/-- Intersect an existing entrance threshold with a number chosen solely
from the fixed tariff and the desired allowance. No sample is used here. -/
def registeredGainCut (old err : Pos) (C : ℝ) : Pos :=
  ⟨min (old:ℝ) (((err:ℝ)/(1+|C|))^2),
    lt_min old.property (pow_pos (div_pos err.property (by positivity)) _)⟩

theorem registered_gain_cut_le (old err : Pos) (C : ℝ) :
    (registeredGainCut old err C : ℝ) ≤ old := min_le_left _ _

theorem registered_gain_absorb (old err : Pos) {C a loss : ℝ}
    (hp : 0 < a) (small : a ≤ 1) (room : loss ≤ 1/2)
    (entered : a ≤ (registeredGainCut old err C:ℝ)) :
    C * a^(-loss) * a^(3:ℝ) ≤ a^(2:ℝ)*(err:ℝ) := by
  have e : Real.sqrt a ≤ (err:ℝ)/(1+|C|) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg err.property.le (by positivity),entered.trans (min_le_right _ _)⟩
  have pay : (1+|C|)*Real.sqrt a ≤ (err:ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1+|C|)).mp e
  have bound : C ≤ 1+|C| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have high : a^(-loss+3) ≤ a^(2:ℝ)*Real.sqrt a := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [room])
  rw [mul_assoc,← Real.rpow_add hp]
  apply (mul_le_mul bound high (Real.rpow_nonneg hp.le _) (by positivity)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left pay (Real.rpow_nonneg hp.le _)

theorem registered_gain_bill (J : ℕ) {P B R H C t : ℝ} (p : 0 ≤ P)
    (r : 0 ≤ R) (h₁ : 0 ≤ H) (c : 0 ≤ C) (one : 1 ≤ t) :
    doubleReturnResidualFee J P (t*B) R H C ≤ t*doubleReturnResidualFee J P B R H C := by
  let rest := (2:ℝ)^J * P * ((2:ℝ)^J * R * C) + 2 * ((2:ℝ)^J * H * C)
  have nn : 0 ≤ rest := by unfold rest; positivity
  have pos := le_mul_of_one_le_left nn one
  unfold doubleReturnResidualFee
  unfold rest at pos
  linarith only [pos]

/-- The moment exponent is accounted for once. The remaining coefficient
has no support-radius factor; the same cut works for every pair of slots. -/
theorem registered_gain_paid_slots
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (u v : X) (J m L₀ : ℕ)
    (old err : Pos) (a β loss ρ H₀ P B R H C κ D₀ K : ℝ)
    (hp : 0 < a) (small : a ≤ 1) (wide : 1 ≤ ρ) (nh : 0 ≤ H₀)
    (radius : ρ^m ≤ H₀^m*a^(-((m:ℝ)*β))) (reserved : (m:ℝ)*β+loss ≤ 1/2)
    (p : 0 ≤ P) (nb : 0 ≤ B) (r : 0 ≤ R) (hh : 0 ≤ H) (c : 0 ≤ C)
    (nk : 0 ≤ κ) (nd : 0 ≤ D₀) (nn : 0 ≤ K)
    (base : doubleReturnResidualFee J P B R H C * (κ*(4*D₀))^(L₀+1) ≤ K*a^(-loss)) :
    let fixed := ‖Complex.reCLM‖*H₀^m*K*‖normalMeanStressReader j‖
    let bill := doubleReturnResidualFee J P (ρ^m*B) R H C
    let q := j.symm (symmetricSquareProduct X u v)
    a ≤ (registeredGainCut old err fixed : ℝ) →
    ∀ {U Z : Set X} {d : Pos} {f : X → ℝ},
    ForcingJet J d U Z f (‖Complex.reCLM‖*(bill*(κ*(4*D₀))^(L₀+1)*a^(3:ℝ)*‖q‖)) →
    ForcingJet J d U Z f (a^(2:ℝ)*((err:ℝ)*‖u‖*‖v‖)) := by
  intro fixed bill q entered U Z d f jet
  let boost := (κ*(4*D₀))^(L₀+1)
  have np : 0 ≤ boost := by unfold boost; positivity
  have bp : 0 ≤ bill := by
    have pr := zero_le_one.trans wide
    dsimp only [bill,doubleReturnResidualFee]
    positivity
  have first : bill*boost ≤ (H₀^m*a^(-((m:ℝ)*β)))*(K*a^(-loss)) := by
    have low : 0 ≤ doubleReturnResidualFee J P B R H C * boost := by
      unfold doubleReturnResidualFee
      positivity
    apply (mul_le_mul_of_nonneg_right (registered_gain_bill (B:=B) J p r hh c
      (show 1 ≤ ρ^m from one_le_pow₀ wide)) np).trans
    rw [mul_assoc]
    exact mul_le_mul radius base low (by positivity)
  have second := registered_gain_absorb (C:=fixed) old err hp small reserved entered
  have qp : ‖q‖ ≤ ‖normalMeanStressReader j‖*‖u‖*‖v‖ :=
    Endpoint.charged_pivot_slot_bound j u v
  apply jet.increase
  calc
    _ ≤ ‖Complex.reCLM‖*(((H₀^m*a^(-((m:ℝ)*β)))*(K*a^(-loss)))*a^(3:ℝ)*
        (‖normalMeanStressReader j‖*‖u‖*‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right first (Real.rpow_nonneg hp.le _)) qp
        (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = (fixed*a^(-((m:ℝ)*β+loss))*a^(3:ℝ))*‖u‖*‖v‖ := by
      rw [neg_add,Real.rpow_add hp]
      unfold fixed
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right second (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)

#print axioms registered_gain_cut_le
#print axioms registered_gain_absorb
#print axioms registered_gain_bill
#print axioms registered_gain_paid_slots

/-- The four small parameters of the actual kernel estimate. The shift
is the drift of a fixed projected test on this ball, not its derivative
on the whole chart. -/
def registeredGainRatio (d width gate : Pos) (shift : ℝ) : ℝ :=
  max (max ((d:ℝ)/width) ((d:ℝ)/gate)) (max |shift| (d:ℝ))

def registeredGainRates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (K C T cG G₀ : ℝ) : ℝ × ℝ :=
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let drift := (2:ℝ)^J*‖Complex.I*2‖*(‖Complex.ofRealCLM‖*((2:ℝ)^J*C*
    (‖ξ‖*((2:ℝ)^J*‖contractionKernelCovectorOperator j.toLinearMap‖))))
  let move := ‖Complex.ofRealCLM‖*registeredDisplacementCost j J C T H
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K)*(2:ℝ)^J)
  let grad := (2:ℝ)^J*registeredCutCost j β J C T
  ((1+(2:ℝ)^J*‖Complex.I‖)*(|drift| + |move|),|off| + |grad|)

set_option maxHeartbeats 4400000 in
theorem registered_gain_rates (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ)
    (angle : 0 ≤ price*(1+gap⁻¹)) :
    let cost := fun a b => registeredKernelFee j ξ β J d width gate K C T shift cG G₀ a price gap b
    let ratio := registeredGainRatio d width gate shift
    let rates := registeredGainRates j ξ β J K C T cG G₀
    0 ≤ ratio ∧ 0 ≤ rates.1 ∧ 0 ≤ rates.2 ∧
    max 0 (cost 1 0) ≤ rates.1*ratio ∧
    max 0 (cost 0 1) ≤ rates.2*ratio*(price*(1+gap⁻¹)) := by
  intro cost ratio rates
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let drift := (2:ℝ)^J*‖Complex.I*2‖*(‖Complex.ofRealCLM‖*((2:ℝ)^J*C*
    (‖ξ‖*((2:ℝ)^J*‖contractionKernelCovectorOperator j.toLinearMap‖))))
  let move := ‖Complex.ofRealCLM‖*registeredDisplacementCost j J C T H
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K)*(2:ℝ)^J)
  let grad := (2:ℝ)^J*registeredCutCost j β J C T
  let a := 1+(2:ℝ)^J*‖Complex.I‖
  let w := price*(1+gap⁻¹)
  have dn := d.property.le
  have hd : (d:ℝ) ≤ ratio := (le_max_right _ _).trans (le_max_right _ _)
  have hs : |shift| ≤ ratio := (le_max_left _ _).trans (le_max_right _ _)
  have nr := dn.trans hd
  have na : 0 ≤ a := by unfold a; positivity
  have cs : cost 1 0 = a*(drift*shift+move*(d:ℝ)) := by
    dsimp only [cost,registeredKernelFee,registeredComplementFee,a,drift,move,H]
    simp only [zero_mul,mul_zero,max_self,abs_of_pos d.property]
    ring
  have ct : cost 0 1 = max 0 (off*((d:ℝ)/width)*w) + max 0 (grad*((d:ℝ)/gate)*w) := by
    dsimp only [cost,registeredKernelFee,registeredComplementFee,w,off,grad]
    simp only [zero_mul,mul_zero,add_zero,one_mul]
    congr 2 <;> ring
  change 0 ≤ ratio ∧ 0 ≤ a*(|drift| + |move|) ∧ 0 ≤ |off| + |grad| ∧
    max 0 (cost 1 0) ≤ a*(|drift| + |move|)*ratio ∧
    max 0 (cost 0 1) ≤ (|off| + |grad|)*ratio*w
  have nw : 0 ≤ w := angle
  refine ⟨nr,by positivity,by positivity,?_,?_⟩
  · rw [cs,mul_assoc a,add_mul]
    apply max_le (by positivity)
    apply mul_le_mul_of_nonneg_left _ na
    have sd := (le_abs_self (drift*shift)).trans_eq (abs_mul _ _)
    exact add_le_add (sd.trans (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
      (mul_le_mul (le_abs_self _) hd dn (abs_nonneg _))
  have each (x y : ℝ) (ny : 0 ≤ y) (hy : y ≤ ratio) :
      max 0 (x*y*w) ≤ |x| * ratio*w :=
    max_le (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hy ny (abs_nonneg _)) nw)
  rw [ct,add_mul,add_mul]
  apply max_le (by positivity)
  exact add_le_add
    (each off _ (div_nonneg dn width.property.le) ((le_max_left _ _).trans (le_max_left _ _)))
    (each grad _ (div_nonneg dn gate.property.le) ((le_max_right _ _).trans (le_max_left _ _)))

theorem registered_gain_step_rate (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ)
    (Ksec Kact a η W E «D» : ℝ) (hp : 0 < a) (small : a ≤ 1) (ne : 0 ≤ η)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact) (e : 0 ≤ E) (nd : 0 ≤ «D»)
    (angle : 0 ≤ price*(1+gap⁻¹)) (bound : price*(1+gap⁻¹) ≤ W*a^(-η)) :
    let cost := fun s b => registeredKernelFee j ξ β J d width gate K C T shift cG G₀ s price gap b
    let ratio := registeredGainRatio d width gate shift
    let rates := registeredGainRates j ξ β J K C T cG G₀
    let fixed := rates.1*(|(2:ℝ)|⁻¹*Ksec*
      («D»+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E
    registeredGainStep cost J Ksec Kact a η E «D» ≤ fixed*ratio*a^(-η) := by
  intro cost ratio rates fixed
  obtain ⟨nr,n₁,n₂,sec,scalar⟩ := registered_gain_rates j ξ β J d width gate K C T shift cG G₀ price gap angle
  let count := ((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)
  have ncount : 0 ≤ count := by unfold count; positivity
  have one : 1 ≤ a^(-η) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp small (neg_nonpos.mpr ne)
  have sectionBound : «D»+count*(Kact*a^(-η)*E) ≤ («D»+count*(Kact*E))*a^(-η) := by
    exact (add_le_add (le_mul_of_one_le_right nd one)
      (le_refl (count*(Kact*a^(-η)*E)))).trans_eq (by ring)
  have hi := mul_le_mul_of_nonneg_left sectionBound (show 0 ≤ |(2:ℝ)|⁻¹*Ksec by positivity)
  have source := scalar.trans (mul_le_mul_of_nonneg_left bound (mul_nonneg n₂ nr))
  have bottom : 0 ≤ |(2:ℝ)|⁻¹*Ksec * («D»+count*(Kact*a^(-η)*E)) := by positivity
  apply (add_le_add (mul_le_mul sec hi bottom (mul_nonneg n₁ nr))
    (mul_le_mul_of_nonneg_right source e)).trans_eq
  dsimp only [fixed,count,rates,ratio]
  ring

#print axioms registered_gain_rates
#print axioms registered_gain_step_rate

/-- The annular factor acts on the differentiated cutoff only. We may
therefore evaluate the old numerical rate at this effective width. This
does not change the cutoff or its support in the analytic estimate. -/
def registeredMomentGate (gate : Pos) (R : ℝ) (N : ℕ) (rp : 0 < R) : Pos :=
  ⟨(gate:ℝ)*R^N,mul_pos gate.property (pow_pos rp _)⟩

set_option maxHeartbeats 6400000 in
theorem registered_weighted_kernel_upper (R : ℝ) (N : ℕ) (rp : 0 < R)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d width gate : Pos) (K C T shift cG G₀ price gap : ℝ) :
    let g := registeredMomentGate gate R N rp
    let cost := fun a b => registeredKernelFee j ξ β J d width g K C T shift cG G₀ a price gap b
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      registeredWeightedKernelFee R N j ξ β J d width gate K C T shift cG G₀ a price gap b ≤
        max 0 (cost 1 0)*a + max 0 (cost 0 1)*b := by
  intro g cost a b na nb
  let H := registeredConnectionCost j J cG ((2:ℝ)^(J+1)*G₀) T
  let comp := registeredComplementFee j ξ J d C T shift H
  let off := (2:ℝ)^J*(‖Complex.ofRealCLM‖*C)*
    (b*((((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*K*price)*(2:ℝ)^J*((d:ℝ)/width*(1+gap⁻¹))))
  let grad := fun v : Pos => b*((2:ℝ)^J*registeredCutCost j β J C T*price*((d:ℝ)/v*(1+gap⁻¹)))
  have gc : max 0 (grad gate)/R^N = max 0 (grad g) := by
    have hi : 0 ≤ (R^N)⁻¹ := inv_nonneg.mpr (pow_nonneg rp.le _)
    have eq : grad g = (R^N)⁻¹*grad gate := by
      dsimp only [grad,g,registeredMomentGate]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [eq,mul_max_of_nonneg _ _ hi,mul_zero,div_eq_mul_inv,mul_comm]
  have lin (t : ℝ) : comp t = comp 1*t := by
    dsimp only [comp,registeredComplementFee]
    ring
  have charge : cost 1 0 = comp 1+(2:ℝ)^J*comp 1 := by
    dsimp only [cost,registeredKernelFee,comp,H]
    simp only [zero_mul,mul_zero,max_self,zero_add,Complex.norm_I,mul_one]
  have limit : comp 1+comp 1 ≤ max 0 (cost 1 0) := by
    rcases le_total 0 (comp 1) with h | h
    · apply le_trans _ (le_max_right _ _)
      rw [charge]
      exact add_le_add le_rfl (le_mul_of_one_le_left h (one_le_pow₀ (by norm_num)))
    · exact (add_nonpos h h).trans (le_max_left _ _)
  have scalar : max 0 off + max 0 (grad g) = cost 0 1*b := by
    have decomp : cost 0 b = cost 1 0*0 + cost 0 1*b :=
      registered_gain_kernel_linear j ξ β J d width g K C T shift cG G₀ price gap 0 b nb
    change max 0 off + max 0 (grad g) + comp 0 + (2:ℝ)^J*‖Complex.I‖*comp 0 = _ at decomp
    simpa only [lin 0,mul_zero,add_zero,zero_add] using decomp
  change max 0 off + max 0 (grad gate)/R^N + comp a + comp a ≤ _
  rw [gc,scalar,lin a]
  exact (show cost 0 1*b+comp 1*a+comp 1*a = (comp 1+comp 1)*a+cost 0 1*b by ring).le.trans
    (add_le_add (mul_le_mul_of_nonneg_right limit na)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nb))

#print axioms registered_weighted_kernel_upper

/-- Anchor the subtraction at the actual centre c. This avoids any
unpriced difference between the projection at c and at the mask centre.
The same window and projection are used in both estimates. -/
theorem registered_primary_gate_projection {J : ℕ} {d w gate : Pos}
    {C : ℝ} {u c : X} {proj : X → S →L[ℝ] S}
    (paid : ForcingJet (J+1) w (ball u (2*(gate:ℝ))) (ball u (2*(gate:ℝ))) proj C)
    (inside : c ∈ ball u (2*(gate:ℝ))) (fits : (d:ℝ) ≤ gate)
    (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1) (q : S) (fixed : proj c q = q) :
    let U := ball u (2*(gate:ℝ))
    let ev := ContinuousLinearMap.apply ℝ S q
    let shift := ‖ev‖*(4*((gate:ℝ)/w)*C)
    ForcingJet J d U U (fun z => proj z q) (‖ev‖*C) ∧
      ForcingJet J d U U (fun z => proj z q-q) shift := by
  intro U ev shift
  obtain ⟨full,diff,_⟩ :=
    registered_projection_on_ball (d:=d) paid c c inside (narrow.trans small)
  simp only [max_eq_right narrow,div_self w.property.ne',max_self,one_pow,one_mul,
    sub_self,norm_zero,add_zero] at full diff
  have distance : dist u c < 2*(gate:ℝ) := by rw [dist_comm]; exact mem_ball.mp inside
  have bound : max ((2*(gate:ℝ)+dist u c)/(w:ℝ)) ((d:ℝ)/w) ≤ 4*((gate:ℝ)/w) := by
    rw [← mul_div_assoc]
    exact max_le (div_le_div_of_nonneg_right (by linarith only [distance]) w.property.le)
      (div_le_div_of_nonneg_right (by linarith only [fits,gate.property]) w.property.le)
  exact registered_projection_test isOpen_ball full
    (diff.increase (mul_le_mul_of_nonneg_right bound paid.budget.2.1)) q fixed

/-- Seven moments suppress the cutoff derivative. Neither the gate
radius nor the source radius is substituted for the projection width.
A constant fraction of the enlarged flat ball is sufficient. -/
theorem registered_primary_gate_ratio (d w gate : Pos) (a δ B ρ T : ℝ)
    (hp : 0 < a) (np : 0 < ρ) (nt : 0 ≤ T)
    (fits : (d:ℝ) ≤ gate) (small : (w:ℝ) ≤ 1)
    (width : (gate:ℝ) ≤ B*(w:ℝ)*a^(7*δ)) :
    let R := ρ*a^(-δ)
    let g := registeredMomentGate gate R 7 (mul_pos np (Real.rpow_pos_of_pos hp _))
    let L := max (max B (ρ^7)⁻¹) (max (4*T*B) B)
    registeredGainRatio d w g (T*(4*((gate:ℝ)/w))) ≤ L*a^(7*δ) := by
  intro R g L
  have ap := (Real.rpow_pos_of_pos hp (7*δ)).le
  have ratio : (gate:ℝ)/w ≤ B*a^(7*δ) :=
    (div_le_iff₀ w.property).mpr (width.trans_eq (by ring))
  have dw : (d:ℝ)/w ≤ B*a^(7*δ) :=
    (div_le_div_of_nonneg_right fits w.property.le).trans ratio
  have dd : (d:ℝ) ≤ B*a^(7*δ) :=
    ((le_div_iff₀ w.property).mpr (mul_le_of_le_one_right d.property.le small)).trans dw
  have norm : 0 ≤ (gate:ℝ)/w := div_nonneg gate.property.le w.property.le
  have dr : |T*(4*((gate:ℝ)/w))| ≤ (4*T*B)*a^(7*δ) := by
    rw [abs_of_nonneg (mul_nonneg nt (mul_nonneg (by norm_num) norm))]
    exact (show T*(4*((gate:ℝ)/w)) = (4*T)*((gate:ℝ)/w) by ring).le.trans
      ((mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ 4*T)).trans_eq (by ring))
  have dg : (d:ℝ)/g ≤ (ρ^7)⁻¹*a^(7*δ) := by
    apply (div_le_iff₀ g.property).mpr
    apply fits.trans_eq
    change (gate:ℝ) = (ρ^7)⁻¹*a^(7*δ)*((gate:ℝ)*(ρ*a^(-δ))^7)
    rw [mul_pow,← Real.rpow_mul_natCast hp.le,
      show -δ*((7:ℕ):ℝ) = -(7*δ) by norm_num <;> ring,Real.rpow_neg hp.le]
    have pp := Real.rpow_pos_of_pos hp (7*δ)
    field_simp <;> ring
  unfold registeredGainRatio L
  refine max_le (max_le (dw.trans ?_) (dg.trans ?_)) (max_le (dr.trans ?_) (dd.trans ?_))
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) ap
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) ap
  · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ap
  · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) ap

#print axioms registered_primary_gate_projection
#print axioms registered_primary_gate_ratio

/-- A flat germ about the solving centre gives membership in the
actual cutoff window, even for an anchor chosen by another cell. -/
theorem registered_primary_projection_from_flat {J : ℕ} {d w gate : Pos}
    {C R : ℝ} {u c : X} {proj : X → S →L[ℝ] S} {θ : X → ℝ}
    (paid : ForcingJet (J+1) w (ball u (2*(gate:ℝ))) (ball u (2*(gate:ℝ))) proj C)
    (held : tsupport θ ⊆ ball u (2*(gate:ℝ)))
    (rp : 0 < R) (flat : ∀ y : X, ‖y‖ < R → θ =ᶠ[𝓝 (c+(d:ℝ) • y)] fun _ => 1)
    (fits : (d:ℝ) ≤ gate) (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1)
    (q : S) (fixed : proj c q = q) :
    let U := ball u (2*(gate:ℝ))
    let ev := ContinuousLinearMap.apply ℝ S q
    let T := ‖ev‖*C
    c ∈ U ∧ 0 ≤ T ∧
      ForcingJet J d U U (fun z => proj z q) T ∧
      ForcingJet J d U U (fun z => proj z q-q) (T*(4*((gate:ℝ)/w))) := by
  intro U ev T
  have eq : θ c = 1 := by
    simpa only [smul_zero,add_zero] using
      (flat 0 (by simpa only [norm_zero] using rp)).eq_of_nhds
  have inside : c ∈ U := held (subset_tsupport θ (ne_of_eq_of_ne eq one_ne_zero))
  have both := registered_primary_gate_projection paid inside fits narrow small q fixed
  refine ⟨inside,mul_nonneg (norm_nonneg _) paid.budget.2.1,both.1,?_⟩
  exact both.2.increase (show ‖ev‖*(4*((gate:ℝ)/w)*C) ≤ T*(4*((gate:ℝ)/w)) by
    unfold T
    exact le_of_eq (by ring))

#print axioms registered_primary_projection_from_flat

set_option maxHeartbeats 12000000 in
/-- The plateau radius controls the differentiated cutoff. The incoming
profile may already carry its own spatial moment and is charged once. -/
theorem registered_primary_gate_step_rate
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (β : Fin 2 → StrongDual ℝ X)
    (J : ℕ) (d w gate : Pos) (K C T cG G₀ price gap : ℝ)
    (Ksec Kact a η W E «D» δ B ρ : ℝ)
    (hp : 0 < a) (small : a ≤ 1) (ne : 0 ≤ η)
    (ns : 0 ≤ Ksec) (nk : 0 ≤ Kact) (e : 0 ≤ E) (nd : 0 ≤ «D»)
    (angle : 0 ≤ price*(1+gap⁻¹)) (bound : price*(1+gap⁻¹) ≤ W*a^(-η))
    (np : 0 < ρ) (nt : 0 ≤ T)
    (fits : (d:ℝ) ≤ gate) (short : (w:ℝ) ≤ 1)
    (width : (gate:ℝ) ≤ B*(w:ℝ)*a^(7*δ)) :
    let R := ρ*a^(-δ)
    let g := registeredMomentGate gate R 7 (mul_pos np (Real.rpow_pos_of_pos hp _))
    let shift := T*(4*((gate:ℝ)/w))
    let cost := fun s b => registeredKernelFee j ξ β J d w g K C T shift cG G₀ s price gap b
    let L₀ := max (max B (ρ^7)⁻¹) (max (4*T*B) B)
    let rates := registeredGainRates j ξ β J K C T cG G₀
    let fixed := rates.1*(|(2:ℝ)|⁻¹*Ksec*
      («D»+((J+2:ℕ):ℝ)*(‖Complex.imCLM‖+‖Complex.reCLM‖)*(Kact*E))) + rates.2*W*E
    0 ≤ fixed*L₀ ∧
      registeredGainStep cost J Ksec Kact a η E «D» ≤ fixed*L₀*a^(-η)*a^(7*δ) := by
  intro R g shift cost L₀ rates fixed
  have smallRatio : registeredGainRatio d w g shift ≤ L₀*a^(7*δ) :=
    registered_primary_gate_ratio d w gate a δ B ρ T hp np nt fits short width
  have nw : 0 ≤ W := by
    by_contra! h
    exact (not_lt_of_ge (angle.trans bound))
      (mul_neg_of_neg_of_pos h (Real.rpow_pos_of_pos hp _))
  have nl : 0 ≤ L₀ := (inv_nonneg.mpr (pow_nonneg np.le 7)).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨_,n₁,n₂,_⟩ := registered_gain_rates j ξ β J d w g K C T shift cG G₀ price gap angle
  have nf : 0 ≤ fixed := by
    change 0 ≤ rates.1 at n₁
    change 0 ≤ rates.2 at n₂
    unfold fixed
    positivity
  refine ⟨mul_nonneg nf nl,?_⟩
  have rate := registered_gain_step_rate j ξ β J d w g K C T shift cG G₀ price gap
    Ksec Kact a η W E «D» hp small ne ns nk e nd angle bound
  exact rate.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left smallRatio nf) (Real.rpow_nonneg hp.le (-η))).trans_eq (by ring))

#print axioms registered_primary_gate_step_rate

theorem registered_gain_order_floor (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (extra : ℕ → Finset (ℕ × ℕ)) (J k : ℕ) :
    J+k ≤ registeredGainOrder ids extra J k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    let m := registeredGainOrder ids extra J k
    have mem : (0,m+1) ∈ registeredGainRequest ids extra m :=
      Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
    exact (Nat.succ_le_succ ih).trans (Finset.le_sup (f:=Prod.snd) mem)

/-- On a coarse mesh the separate derivative-of-cutoff bound cannot
provide decay by itself. This only tests the four-term majorant. -/
theorem registered_gain_coarse_ratio (d width mesh : Pos) (shift : ℝ)
    (coarse : (mesh:ℝ) ≤ d) :
    let gate : Pos := ⟨max (d:ℝ) (mesh:ℝ),d.property.trans_le (le_max_left _ _)⟩
    1 ≤ registeredGainRatio d width gate shift := by
  intro gate
  have same : (d:ℝ)/(gate:ℝ) = 1 := by
    change (d:ℝ)/max (d:ℝ) (mesh:ℝ) = 1
    rw [max_eq_left coarse,div_self d.property.ne']
  exact same.ge.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- This optional refinement has exactly the arity of the limit in
radial_return. The old threshold and all original parameter choices
are preserved. -/
def registeredGainLimit (limit : ℕ → ℝ → ℝ → ℝ → ℝ → Pos) (err : ℕ → Pos)
    (tariff : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ) (k : ℕ) (b i s j : ℝ) : Pos :=
  registeredGainCut (limit k b i s j) (err k) (tariff k b i s j)

theorem registered_gain_limit_le (limit cap : ℕ → ℝ → ℝ → ℝ → ℝ → Pos) (err : ℕ → Pos)
    (tariff : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (leLimit : ∀ k b i s j, (limit k b i s j:ℝ) ≤ cap k b i s j)
    (k : ℕ) (b i s j : ℝ) :
    (registeredGainLimit limit err tariff k b i s j:ℝ) ≤ cap k b i s j :=
  (registered_gain_cut_le _ _ _).trans (leLimit k b i s j)

#print axioms registered_gain_order_floor
#print axioms registered_gain_coarse_ratio
#print axioms registered_gain_limit_le

end RegisteredGainSteps

/-- Nested gates in the value variable.  All gates stay inside the original
owner mask, hence inside its original ball and observation cells. The common
derivative price is fixed before the choice of scale, chart or slot. -/
theorem registered_nested_slot_masks (N depth : ℕ) (C : ℝ) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ (mesh : Pos) (source χ : X → ℝ),
      ForcingJet N mesh univ univ χ C → ∀ {z : X} {r : ℝ}, tsupport χ ⊆ ball z r →
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ => 1) →
      ∃ θ : Fin (depth+1) → X → ℝ,
        (∀ i, ForcingJet N mesh univ univ (θ i) D₀ ∧ tsupport (θ i) ⊆ tsupport χ ∧
          HasCompactSupport (θ i) ∧ ∀ z ∈ tsupport source, θ i =ᶠ[𝓝 z] fun _ => 1) ∧
        ∀ i : Fin depth, ∀ z ∈ tsupport (θ i.castSucc), θ i.succ =ᶠ[𝓝 z] fun _ => 1 := by
  classical
  let b : Fin (depth+1) → ContDiffBump (1:ℝ) := fun i =>
    ⟨(2*(i.val:ℝ)+1)/(2*(depth:ℝ)+3),(2*(i.val:ℝ)+2)/(2*(depth:ℝ)+3),
      by positivity, by apply (div_lt_div_iff_of_pos_right (by positivity)).mpr; linarith⟩
  have edge (i : Fin (depth+1)) : (b i).rOut < 1 := by
    change (2*(i.val:ℝ)+2)/(2*(depth:ℝ)+3) < 1
    rw [div_lt_one (by positivity)]
    have le : (i.val : ℝ) ≤ depth := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    linarith only [le]
  have step (i : Fin depth) : (b i.castSucc).rOut < (b i.succ).rIn := by
    change (2*(i.val:ℝ)+2)/(2*(depth:ℝ)+3) < (2*((i.val+1:ℕ):ℝ)+1)/(2*(depth:ℝ)+3)
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    push_cast
    linarith
  have existsPrice (i : Fin (depth+1)) :
      ∃ fee₀ : ℝ, 0 ≤ fee₀ ∧ ∀ (mesh : Pos) (χ : X → ℝ), ForcingJet N mesh univ univ χ C →
        ForcingJet N mesh univ univ ((b i : ℝ → ℝ) ∘ χ) fee₀ := by
    let η := b i
    have compact : IsCompact (tsupport (η : ℝ → ℝ)) := η.hasCompactSupport
    have each (j : ℕ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ y ∈ tsupport (η : ℝ → ℝ), ‖iteratedFDeriv ℝ j (η : ℝ → ℝ) y‖ ≤ C₀ := by
      obtain ⟨K,hK,bound⟩ := (compact.image
        (η.contDiff.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp))).isBounded.exists_pos_norm_le
      exact ⟨K,hK.le,fun y hy => bound _ ⟨y,hy,rfl⟩⟩
    choose d hd bounds using each
    let F := ∑ k ∈ Finset.range (N+1), d k
    have nn : 0 ≤ F := Finset.sum_nonneg fun k _ => hd k
    have outer (z : ℝ) (k : ℕ) (hk : k ≤ N) : ‖iteratedFDeriv ℝ k (η : ℝ → ℝ) z‖ ≤ F := by
      by_cases active : z ∈ tsupport (η : ℝ → ℝ)
      · exact (bounds k z active).trans
          (Finset.single_le_sum (fun l _ => hd l) (by simpa using hk : k ∈ Finset.range (N+1)))
      have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
      rw [eq.eq_of_nhds]
      change ‖iteratedFDeriv ℝ k (fun _ : ℝ => (0:ℝ)) z‖ ≤ F
      rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      exact nn
    obtain ⟨fee₀,nnD,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n) (η : ℝ → ℝ) N F C nn
    refine ⟨fee₀,nnD,?_⟩
    intro mesh χ cut
    exact buy mesh univ univ χ isOpen_univ Subset.rfl cut.smooth
      (η.contDiff.comp_contDiffOn cut.smooth) (fun j _ hj => cut.budget.2.2 j hj)
      (fun z _ => ⟨η.contDiff.contDiffAt,outer _⟩)
  choose price nn buy using existsPrice
  refine ⟨∑ i, price i,Finset.sum_nonneg fun i _ => nn i,?_⟩
  intro mesh source χ cut z₀ r buffered flat
  have compact : IsCompact (tsupport χ) := (isCompact_closedBall z₀ r).of_isClosed_subset
    (isClosed_tsupport _) (buffered.trans ball_subset_closedBall)
  let θ := fun i => (b i : ℝ → ℝ) ∘ χ
  have cont : Continuous χ := (contDiffOn_univ.mp cut.smooth).continuous
  have held (i : Fin (depth+1)) : tsupport (θ i) ⊆ χ ⁻¹' closedBall 1 (b i).rOut := by
    apply closure_minimal _ (isClosed_closedBall.preimage cont)
    intro z hz
    have hit := subset_tsupport (b i : ℝ → ℝ) (show b i (χ z) ≠ 0 from hz)
    rw [(b i).tsupport_eq] at hit
    exact hit
  have sub (i : Fin (depth+1)) : tsupport (θ i) ⊆ tsupport χ := by
    intro z hz
    by_contra away
    have hit : dist (χ z) 1 ≤ (b i).rOut := mem_closedBall.mp (held i hz)
    rw [image_eq_zero_of_notMem_tsupport away,dist_zero_left,norm_one] at hit
    exact (edge i).not_ge hit
  refine ⟨θ,?_,?_⟩
  · intro i
    refine ⟨(buy i mesh χ cut).increase
      (Finset.single_le_sum (f:=price) (fun a _ => nn a) (Finset.mem_univ i)),sub i,
      compact.of_isClosed_subset (isClosed_tsupport _) (sub i),?_⟩
    intro z hz
    exact ((b i).eventuallyEq_one_of_mem_ball (show χ z ∈ ball 1 (b i).rIn by
      rw [(flat z hz).eq_of_nhds]
      exact mem_ball_self (b i).rIn_pos)).comp_tendsto cont.continuousAt
  · intro i z hz
    have hit : χ z ∈ ball 1 (b i.succ).rIn :=
      mem_ball.mpr ((mem_closedBall.mp (held i.castSucc hz)).trans_lt (step i))
    exact ((b i.succ).eventuallyEq_one_of_mem_ball hit).comp_tendsto cont.continuousAt

#print axioms registered_nested_slot_masks

/-- Contact is measured at the primary, even if the anchor chosen for
the solve is a different point of the cell.  A grid change of chart
introduces no extra support radius. -/
private theorem registeredOwnerContact (e : OpenPartialHomeomorph M X) (mask : M → ℝ)
    {B : Set X} {z c : X} {r ρ : ℝ} (inside : B ⊆ e.target) (reach : B ⊆ closedBall c ρ)
    (contact : (tsupport mask ∩ (e.symm '' B)).Nonempty)
    (held : tsupport (e.target.indicator (mask ∘ (e.symm : X → M))) ⊆ ball z r) :
    dist z c ≤ r + ρ := by
  obtain ⟨p,active,y,hy,rfl⟩ := contact
  have target := inside hy
  let f := e.target.indicator (mask ∘ (e.symm : X → M))
  have hit : y ∈ tsupport f := by
    by_contra off
    have vanish : f =ᶠ[𝓝 y] (fun _ : X => 0) := notMem_tsupport_iff_eventuallyEq.mp off
    have src := e.map_target target
    have tend : Tendsto e (𝓝 (e.symm y)) (𝓝 y) := by
      simpa only [e.right_inv target] using (e.continuousAt src).tendsto
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_ : e.symm y ∉ tsupport mask) active
    filter_upwards [e.open_source.mem_nhds src,vanish.comp_tendsto tend] with p hp hz
    change mask p = 0
    change f (e p) = 0 at hz
    simpa only [f,Set.indicator_of_mem (e.map_source hp),Function.comp_apply,e.left_inv hp] using hz
  exact (dist_triangle _ y _).trans (add_le_add
    ((dist_comm z y).trans_le (mem_ball.mp (held hit)).le) (mem_closedBall.mp (reach hy)))

/-- The anchor and the frozen lattice center are within the primary
reach plus one paid grid radius. The resulting k-th Schwartz weight
loses kβ, for either band, including the empty rectangle k = 0. -/
theorem registered_slot_moment_price
    (site : Site) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (e : OpenPartialHomeomorph M X) (mask : M → ℝ)
    {B : Set X} (inside : B ⊆ e.target) (contact : (tsupport mask ∩ (e.symm '' B)).Nonempty)
    (c z : X) :
    let h₀ := site.amplitude
    let mesh := Real.sqrt (h₀^(blockExponent stage))
    let d := Real.sqrt (h₀^x)
    let A := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let radius := 2*(A*((2*((n:ℝ)+1))*mesh))
    let R := max 1 ((radius+dist z c)/d)
    let H := 1+8*A*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    B ⊆ closedBall c (Real.sqrt (n:ℝ)*(d*(2/h₀^par.β))) →
    tsupport (e.target.indicator (mask ∘ (e.symm : X → M))) ⊆ ball z radius →
    dist z c ≤ radius+Real.sqrt (n:ℝ)*(d*(2/h₀^par.β)) ∧
    radius+dist z c ≤ H*d*h₀^(-par.β) ∧
    ∀ k : ℕ, R^k ≤ H^k*h₀^(-((k:ℝ)*par.β)) := by
  intro h₀ mesh d A radius R H reach held
  have «near» := registeredOwnerContact e mask inside reach contact held
  have hp : 0 < h₀ := site.positive
  have hd : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have ha : 1 ≤ A := (original_charged_chart_displacement_near site.atlas
    ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose_spec.1
  have na := zero_le_one.trans ha
  have small : h₀^par.β ≤ 1 := Real.rpow_le_one hp.le site.small par.beta_pos.le
  have branch : mesh ≤ d*h₀^(-par.β) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    rcases band with lo|hi
    · have eq : d = mesh := by unfold d mesh; rw [lo]
      rw [eq]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) small
    · unfold d mesh
      rw [hi,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
        ← Real.rpow_mul hp.le,← Real.rpow_add hp]
      exact le_of_eq (by congr 1; ring)
  have sub : radius+dist z c ≤ H*d*h₀^(-par.β) := by
    have pos := Real.rpow_pos_of_pos hp (-par.β)
    calc
      _ ≤ radius+(radius+Real.sqrt (n:ℝ)*(d*(2/h₀^par.β))) := add_le_add le_rfl «near»
      _ = 8*A*((n:ℝ)+1)*mesh + 2*Real.sqrt (n:ℝ)*(d*h₀^(-par.β)) := by
        unfold radius
        rw [Real.rpow_neg hp.le,div_eq_mul_inv]
        ring
      _ ≤ 8*A*((n:ℝ)+1)*(d*h₀^(-par.β)) + 2*Real.sqrt (n:ℝ)*(d*h₀^(-par.β)) :=
        add_le_add (mul_le_mul_of_nonneg_left branch (by positivity)) le_rfl
      _ ≤ H*d*h₀^(-par.β) := by
        unfold H
        linarith only [mul_pos hd pos]
  refine ⟨«near»,sub,?_⟩
  have large : 1 ≤ H := by
    unfold H
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have loss : 1 ≤ h₀^(-par.β) := by
    rw [Real.rpow_neg hp.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp _)).mpr small
  have cap : R ≤ H*h₀^(-par.β) := by
    unfold R
    apply max_le (one_le_mul_of_one_le_of_one_le large loss)
    rw [div_le_iff₀ hd]
    exact sub.trans_eq (by ring)
  intro k
  apply (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) cap k).trans_eq
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,show -par.β*(k:ℝ) = -((k:ℝ)*par.β) by ring]

#print axioms registered_slot_moment_price

/-- Pay the moments of the entire finite chain at parameter election.
All of the older finite losses still fit their original allowance. -/
theorem registered_slot_moment_election (n stage : ℕ) :
    ∃ L : ℕ, 4 < ((L+1:ℕ):ℝ)*physicalFeedbackMargin stage ∧
      3 ≤ physicalFeedbackGain stage*((L+1:ℕ):ℝ) ∧
      ∀ {«ι» : Type*} (I : Finset «ι») (loss : «ι» → ℝ)
        (rect : Fin (L+1) → Finset (ℕ × ℕ)),
      let degree := fun j => (rect j).sup Prod.fst
      let K := ∑ j, degree j
      ∃ par : PhysicalFeedbackParameters n stage, ∀ i ∈ I,
        loss i*(par.β+par.η) ≤ 1/160 ∧
        loss i*(par.β+par.η)+(K:ℝ)*par.β ≤ 1/160 ∧
        ∀ h₀ R H : ℝ, 0 < h₀ → h₀ ≤ 1 → 0 ≤ H →
          (∀ k : ℕ, R^k ≤ H^k*h₀^(-((k:ℝ)*par.β))) →
          (∏ j, R^(degree j))*h₀^(-(loss i*(par.β+par.η))) ≤ H^K*h₀^(-(1:ℝ)/160) := by
  obtain ⟨L,depth,gain,elect⟩ := exists_physicalFeedback_parameters n stage
  refine ⟨L,depth,gain,?_⟩
  intro «ι» I loss rect degree K
  obtain ⟨par,paid⟩ := elect I (fun i => loss i+(K:ℝ))
  refine ⟨par,?_⟩
  intro i hi
  have price : (loss i+(K:ℝ))*(par.β+par.η) ≤ 1/160 := paid i hi
  have bound : loss i*(par.β+par.η)+(K:ℝ)*par.β ≤ 1/160 := by
    linarith only [price,mul_nonneg (Nat.cast_nonneg K : 0 ≤ (K:ℝ)) par.eta_pos.le]
  refine ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le)).trans bound,
    bound,?_⟩
  intro h₀ R H hp small pos moment
  have chain (s : Finset (Fin (L+1))) : (∏ j ∈ s, R^(degree j)) = R^(∑ j ∈ s, degree j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,pow_add,ih]
  rw [chain]
  apply (mul_le_mul_of_nonneg_right (moment K) (Real.rpow_nonneg hp.le _)).trans
  rw [mul_assoc,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [bound])) (pow_nonneg pos _)

#print axioms registered_slot_moment_election

end RegisteredKernelProjection

end RegisteredPhysicalSlotSolve
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
