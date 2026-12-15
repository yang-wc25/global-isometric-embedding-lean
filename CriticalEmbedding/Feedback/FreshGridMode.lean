import CriticalEmbedding.Feedback.FreshStencilMixed
import CriticalEmbedding.Feedback.FreshCenterBox

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n m : ℕ}
local notation "X₀" => CriticalEmbedding.E n
local notation "Pos₀" => {v : ℝ // 0 < v}

open Module (Basis)
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.NewBatch06
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.SignedPencils.P04
variable {Z S τ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ] {k : ℕ}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)
local notation "I₀" => Fin n
local notation "A₀" => Fin (criticalDim n)
local notation "Mat₀" => Matrix I₀ I₀ ℂ
local notation "Pol₀" => MvPolynomial I₀ ℂ
local notation "Col₀" => Fin n → Pol₀
local notation "N₀" => CriticalEmbedding.E k
local notation:max "Terms" fs:arg => Fin (List.length fs) × Fin 3
local notation "P₀" => (ℝ × Z) × X₀

local notation "J₀" => P₀ × X₀
local notation "e₀" => EuclideanSpace.basisFun I₀ ℝ



private theorem fresh_mode_coord (z : X₀) (i : I₀) :
    FreshComplex 1 (fun Y : X₀ => ((Y+z) i:ℂ)) :=
  FreshComplex.ofReal ((FreshScalar.coord i).add (FreshScalar.const (z i)))

theorem fresh_mode_damping (H : Mat₀) (z : X₀) :
    FreshScalar 2 (fun Y => -(2*primaryDamping H (Y+z))) := by
  have eq : FreshComplex 2 (fun Y => primaryHessian H (Y+z) (Y+z)) := by
    simp_rw [primaryHessian_apply]
    apply FreshComplex.sum
    intro i _
    apply FreshComplex.sum
    intro l _
    exact ((fresh_mode_coord z i).scalar (H i l)).mul (fresh_mode_coord z l)
  have same : (fun Y => -(2*primaryDamping H (Y+z))) =
      (fun Y => (-1:ℝ) * (primaryHessian H (Y+z) (Y+z)).im) := by
    funext Y; unfold primaryDamping; ring
  rw [same]
  exact eq.2.scalar _

theorem fresh_mode_polynomial (cap : ℕ) (p : Pol₀) (bound : p.totalDegree ≤ cap)
    (z : X₀) : FreshComplex (n*cap)
      (fun Y : X₀ => MvPolynomial.eval (fun i : I₀ => ((Y+z) i:ℂ)) p) := by
  simp_rw [eval_physical_box cap p bound]
  apply FreshComplex.sum
  intro b _
  apply FreshComplex.scalar
  have powers (i : I₀) : FreshComplex cap (fun Y : X₀ => ((Y+z) i:ℂ)^(b i).val) :=
    ((fresh_mode_coord z i).pow (b i).val).mono
      (by simpa only [mul_one] using Nat.le_of_lt_succ (b i).isLt)
  simpa only [Finset.card_univ,Fintype.card_fin] using
    FreshComplex.prod (f:=fun i (Y : X₀) => ((Y+z) i:ℂ)^(b i).val) Finset.univ powers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate in the *physical* parameters of the velocity, not
the auxiliary polynomial word. No spatial degree is spent. -/
theorem fresh_mode_differential {U : Set V} (op : IsOpen U)
    (F : V × X₀ → ℂ) (regular : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {d : ℕ} (coeff : ∀ p∈U, ∀ z:X₀, FreshComplex d (fun Y => F (p,Y+z)))
    (p : V) (hp : p ∈ U) (z : X₀) (dir : V × X₀) :
    FreshComplex d (fun Y => fderiv ℝ F (p,Y+z) dir) := by
  let R := fun q : V × X₀ => fun Y : X₀ => F ((0,Y)+q)
  have hit : ∀ᶠ q in 𝓝 (p,z), FreshComplex d (R q) := by
    filter_upwards [(op.prod isOpen_univ).mem_nhds
      (show (p,z) ∈ U ×ˢ (univ : Set X₀) from ⟨hp,mem_univ _⟩)] with q hq
    rcases q with ⟨q₁,q₂⟩
    simpa only [R,Prod.mk_add_mk,zero_add] using coeff q₁ hq.1 q₂
  have reg (y : X₀) : DifferentiableAt ℝ (fun q => R q y) (p,z) := by
    apply (differentiableAt_comp_add_left (𝕜:=ℝ) (f:=F) (0,y)).mpr
    exact (regular.contDiffAt ((op.prod isOpen_univ).mem_nhds
      ⟨by simpa using hp,mem_univ _⟩)).differentiableAt (by simp)
  simpa only [R,fderiv_comp_add_left,Prod.mk_add_mk,zero_add] using FreshComplex.vary hit reg dir

theorem fresh_mode_velocity (lift : X₀ →L[ℝ] V)
    (H : V → Mat₀) (ξ : V → StrongDual ℝ X₀) (width : V → ℝ) {U : Set V}
    (op : IsOpen U) (F : V × X₀ → ℂ) (regular : ContDiffOn ℝ ∞ F (U ×ˢ univ))
    {d : ℕ} (coeff : ∀ p∈U, ∀ z:X₀, FreshComplex d (fun Y => F (p,Y+z)))
    (p : V) (hp : p ∈ U) (z : X₀) (i : I₀) :
    FreshComplex (1+d) (fun Y => mixedSlowVelocity lift H ξ width F (p,Y+z) i) := by
  have linear : FreshComplex 1 (fun Y : X₀ => MvPolynomial.eval (fun l => ((Y+z) l:ℂ))
        (linearPhaseRow (H p i))) := by
    simp_rw [linearPhaseRow_eval]
    exact FreshComplex.sum _ fun l _ => (fresh_mode_coord z l).scalar _
  have dc := fresh_mode_differential op F regular coeff p hp z
  have first := ((FreshComplex.const (ξ p (e₀ i):ℂ)).add
    (linear.scalar (width p:ℂ))).scalar Complex.I
  refine ((first.mul (coeff p hp z)).add ?_).add ?_
  · exact ((dc (lift (e₀ i),0)).scalar ((width p:ℂ)^2)).mono (Nat.le_add_left _ _)
  · exact ((dc (0,e₀ i)).scalar (width p:ℂ)).mono (Nat.le_add_left _ _)

/-- The literal normalized slot is a polynomial in Y. Both first
derivatives from the mixed velocity are retained in the next step. -/
theorem fresh_mode_rescaled (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    («D» : ℕ) (w : Pos₀) (a : A₀) (p : P₀) (z : X₀) :
    FreshComplex (n*(n*(«D»+1)))
      (fun Y => freshActualAmplitude basis j μ G frame strength H ξ fs «D» w a (p,Y+z)) := by
  unfold freshActualAmplitude mixedAmplitude
  apply FreshComplex.sum
  intro u _
  exact (fresh_mode_polynomial _ _ (rebasePolynomial_degree ..) z).scalar _

abbrev freshModeDegree (n order : ℕ) := (1+n*(n*(order+1)))+(1+n*(n*(order+1)))

theorem fresh_mode_numerator (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    («D» : ℕ) (w : Pos₀) (weight : Z → ℝ) (i l : I₀)
    {U : Set P₀} (op : IsOpen U) (p : P₀) (hp : p ∈ U) (z : X₀)
    (sf : ∀ a, ContDiffOn ℝ ∞ (freshActualAmplitude basis j μ G frame strength H ξ fs «D» w a) (U ×ˢ univ)) :
    FreshScalar (freshModeDegree n «D») (fun Y =>
      freshReceiverNumerator basis j μ G frame strength H ξ fs
      (fun _ => (w:ℝ)) weight «D» i l (p,Y+z)) := by
  let F := freshActualAmplitude basis j μ G frame strength H ξ fs «D» w
  let width := fun v : P₀ => v.1.1*(w:ℝ)
  let velocity := fun a b (Y:X₀) =>
    mixedSlowVelocity receiverLift (fun v:P₀ => H v.1.2) (fun v:P₀ => ξ v.1.2)
      width (F a) (p,Y+z) b
  have coeff (a : A₀) (q : P₀) (_ : q ∈ U) (t : X₀) :
      FreshComplex (n*(n*(«D»+1))) (fun Y : X₀ => F a (q,Y+t)) :=
    fresh_mode_rescaled basis j μ G frame strength H ξ fs «D» w a q t
  have row (a : A₀) (b : I₀) : FreshComplex (1+n*(n*(«D»+1))) (velocity a b) := by
    dsimp only [velocity]
    exact fresh_mode_velocity (n:=n) (V:=P₀) (d:=n*(n*(«D»+1))) receiverLift
      (fun v : P₀ => H v.1.2) (fun v : P₀ => ξ v.1.2) width op (F a) (sf a)
      (coeff a) p hp z b
  let part := fun a (Y:X₀) => (velocity a i Y).re*(velocity a l Y).re +
    (velocity a i Y).im*(velocity a l Y).im
  have each (a) : FreshScalar (freshModeDegree n «D») (part a) :=
    ((row a i).1.mul (row a l).1).add ((row a i).2.mul (row a l).2)
  exact ((FreshScalar.sum Finset.univ (f:=part) (fun a _ => each a)).scalar
    (1/2:ℝ)).scalar (weight p.1.2)

/-- Polynomial reproduction of the ACTUAL normalized observing tensor,
at fixed width and address. The direction k varies, the physical mark
does not. No order k+1 derivative enters the price. -/
theorem fresh_mode_observe (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare X₀) (μ : ℝ)
    (G : X₀ → Y₀) (frame : X₀ → N₀ →L[ℝ] Y₀) (strength : X₀ → N₀ →L[ℝ] N₀)
    (H : Z → Mat₀) (ξ : Z → StrongDual ℝ X₀) (fs : List (Z → Col₀))
    («D» : ℕ) (w : Pos₀) (weight : Z → ℝ) (i l : I₀)
    {U : Set P₀} (op : IsOpen U) (p : P₀) (hp : p ∈ U)
    (sf : ∀ a, ContDiffOn ℝ ∞ (freshActualAmplitude basis j μ G frame strength H ξ fs «D» w a) (U ×ˢ univ))
    (su : ContDiffOn ℝ ∞ (freshReceiverNumerator basis j μ G frame strength H ξ fs
      (fun _ => (w:ℝ)) weight «D» i l) (U ×ˢ univ))
    (sv : ContDiffOn ℝ ∞ (freshReceiverExponent H) (U ×ˢ univ))
    (d : ℝ) (m : ℕ) (t : Fin m → X₀) :
    let E := ratioReceiverEnergy basis j μ G frame strength H ξ fs (fun _ => (w:ℝ)) weight «D» i l
    FreshScalar (freshModeDegree n «D» + m*2) (fun Y =>
      Real.exp (2*primaryDamping (H p.1.2) Y) *
        iteratedFDeriv ℝ m (fun z : X₀ => E ((p.1,p.2+d • z),Y+z)) 0 t) := by
  intro E
  let loc := fun z : X₀ => (p.1,p.2+d • z)
  let O := loc ⁻¹' U
  have sl : ContDiff ℝ ∞ loc := by unfold loc; fun_prop
  have oo : IsOpen O := op.preimage sl.continuous
  have hit : 0 ∈ O := by simpa [O,loc] using hp
  let u := fun z (Y:X₀) => freshReceiverNumerator basis j μ G frame strength H ξ fs
      (fun _ => (w:ℝ)) weight «D» i l (loc z,Y+z)
  let v := fun z (Y:X₀) => freshReceiverExponent H (loc z,Y+z)
  have transfer (F : J₀ → ℝ) (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) (Y:X₀) :
      ContDiffOn ℝ ∞ (fun z => F (loc z,Y+z)) O :=
    hF.comp (sl.prodMk (contDiff_const.add contDiff_id)).contDiffOn
      (fun _ hz => ⟨hz,mem_univ _⟩)
  have poly := fresh_exponential_row u v oo (transfer _ su) (transfer _ sv)
    (fun z hz => fresh_mode_numerator basis j μ G frame strength H ξ fs «D» w
      weight i l op (loc z) hz z sf) (fun z _ => fresh_mode_damping (H p.1.2) z)
    m t 0 hit
  have same (Y : X₀) : -v 0 Y = 2 * primaryDamping (H p.1.2) Y := by
    simp [v,loc,freshReceiverExponent]
  have eq : freshExponentialRow u v 0 m t = (fun Y : X₀ =>
      Real.exp (2*primaryDamping (H p.1.2) Y) *
        iteratedFDeriv ℝ m (fun z : X₀ => E ((p.1,p.2+d • z),Y+z)) 0 t) := by
    funext Y
    change Real.exp (-v 0 Y) * iteratedFDeriv ℝ m
      (fun z => u z Y * Real.exp (v z Y)) 0 t = _
    rw [same Y] <;> rfl
  rw [eq] at poly
  exact poly

#print axioms fresh_mode_observe
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
