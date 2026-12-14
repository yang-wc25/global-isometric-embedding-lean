import CriticalEmbedding.Feedback.GroundCarrier
import CriticalEmbedding.Endpoint.PhysicalHermiteTransport

noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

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

theorem registered_fine_draw (m : PolynomialMark (Fin 1) n (criticalDim n))
    (ξ : StrongDual ℝ X) (c : X) (w : Pos) (χ : X → ℝ)
    (smooth : ContDiff ℝ ∞ χ) (unit : ∀ x : X, ‖x‖ < 1 → χ x = 1)
    (β : Fin 2 → StrongDual ℝ X) (A : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X))
    (freq : m.frequency = ξ)
    (lead : ∀ y, A y = registeredPrimaryScale (registeredPrimaryWidth w) *
      (physicalSchwartzChirp 2 0 m.chirp y * (Real.exp (-m.damping y y) : ℂ))) :
    RegisteredFineDraw m ξ c w χ β A a b := by
  subst ξ
  unfold RegisteredFineDraw
  intro d₀ φ wave carrier cov sharp
  refine ⟨rfl,?_⟩
  intro ρ re im
  obtain ⟨_,_,rc,ic,dr,di⟩ := registered_ground_carrier m χ smooth unit ρ w c
  refine ⟨rc,ic,dr,di,?_⟩
  intro x y g r s
  let R := registeredGroundCarrier m (fun _ => 1) 1 w c false x
  let T := registeredGroundCarrier m (fun _ => 1) 1 w c true x
  have real : re x = g*R := by simp only [re,g,R,registeredGroundCarrier,mul_one]; ring
  have imag : im x = g*T := by simp only [im,g,T,registeredGroundCarrier,mul_one]; ring
  have ph := (registered_primary_frequency m w c x A (lead y)).2
  obtain ⟨first,second⟩ := registered_primary_covectors m w c x β A a b (lead y)
  rw [real,imag]
  refine ⟨?_,?_,?_⟩
  · rw [ph,Complex.ofReal_mul,Complex.ofReal_mul]
    change (g:ℂ)*((R:ℂ)+Complex.I*(T:ℂ)) = _
    ring
  · rw [first,smul_add,smul_comm g ((w:ℝ)^2),smul_comm g ((d₀:ℝ)^2),smul_add g,
      smul_smul g,smul_smul g]
  · rw [second,smul_add,smul_comm g ((w:ℝ)^2),smul_comm g ((d₀:ℝ)^2),smul_add g,
      smul_neg,smul_smul g,smul_smul g]

#print axioms registered_fine_draw

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
