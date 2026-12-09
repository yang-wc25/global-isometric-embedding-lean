import CriticalEmbedding.Convergence.PhysicalFiniteContinuation
import CriticalEmbedding.Convergence.QuarticPhysicalOperation
import CriticalEmbedding.Correction.IntegerCarriers

/-! Four finite families of global carrier fields for a single physical
correction. The mean and nonzero modes are chosen before an observing
chart, a tangent slot or a derivative order. -/

noncomputable section
open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)
local notation "SymTensor" => SymmetricTensorSection (I := IM) (M := M)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- Each order has one closed-manifold mean and finitely many global real
and imaginary carrier fields. Only the real field enters the displacement. -/
structure QuarticPacketFamily (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] where
  count : Fin 4 → ℕ
  mean : Fin 4 → M → E (criticalDim n)
  realField : (i : Fin 4) → Fin (count i) → M → E (criticalDim n)
  imagField : (i : Fin 4) → Fin (count i) → M → E (criticalDim n)
  meanSmooth : ∀ i, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (mean i)
  realSmooth : ∀ i j, ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (realField i j)
  wavelength : (i : Fin 4) → Fin (count i) → ℝ

namespace QuarticPacketFamily
variable (Q : QuarticPacketFamily n M)

def field (i : Fin 4) : M → Y := Q.mean i + ∑ j, Q.realField i j

theorem field_smooth (i : Fin 4) : ContMDiff IM IY ∞ (Q.field i) := by
  classical
  change ContMDiff IM IY ∞ (Q.mean i + ∑ j : Fin (Q.count i), Q.realField i j)
  exact (Q.meanSmooth i).add
    (contMDiff_finsetSum' (t := Finset.univ) (f := Q.realField i)
      (fun j _ ↦ Q.realSmooth i j))

def displacement (t : ℝ) : M → Y :=
  quarticPosition t (Q.field 0) (Q.field 1) (Q.field 2) (Q.field 3)

theorem displacement_smooth (t : ℝ) : ContMDiff IM IY ∞ (Q.displacement t) :=
  (((contMDiff_const_rescale _ (Q.field_smooth 0) t).add
    (contMDiff_const_rescale _ (Q.field_smooth 1) (t^2))).add
    (contMDiff_const_rescale _ (Q.field_smooth 2) (t^3))).add
    (contMDiff_const_rescale _ (Q.field_smooth 3) (t^4))

/-- The right hand side for the new linear strain involves only earlier
weight fields and the actual comparison demand. -/
def forcing (T : SymTensor) : Fin 4 → Tensor :=
  ![0, T.val - inducedMetric (I := IM) (Q.field 0),
    -metricCrossTerm (I := IM) (Q.field 0) (Q.field 1),
    -(metricCrossTerm (I := IM) (Q.field 0) (Q.field 2) + inducedMetric (I := IM) (Q.field 1))]

theorem coefficient_apply (T : SymTensor) (F : M → Y) (μ : ℝ) (i : Fin 4)
    (x : M) (a d : TangentSpace IM x) :
    quarticDefectCoefficient μ T F (Q.field 0) (Q.field 1) (Q.field 2) (Q.field 3) i x a d =
      Q.forcing T i x a d - linearStrain (I := IM) μ F (Q.field i) x a d := by
  let L (h : Fin 4) : Tensor := linearStrain (I := IM) μ F (Q.field h)
  let G₀ : Tensor := inducedMetric (I := IM) (Q.field 0)
  let G₁ : Tensor := inducedMetric (I := IM) (Q.field 1)
  let C₀₁ : Tensor := metricCrossTerm (I := IM) (Q.field 0) (Q.field 1)
  let C₀₂ : Tensor := metricCrossTerm (I := IM) (Q.field 0) (Q.field 2)
  have eqn : quarticDefectCoefficient μ T F (Q.field 0) (Q.field 1)
      (Q.field 2) (Q.field 3) i = Q.forcing T i - L i := by
    fin_cases i
    · change -(L 0) = (0 : Tensor) - L 0
      exact (zero_sub (L 0)).symm
    · change T.val - (L 1 + G₀) = (T.val - G₀) - L 1
      abel
    · change -(L 2 + C₀₁) = -C₀₁ - L 2
      abel
    · change -(L 3 + C₀₂ + G₁) = -(C₀₂ + G₁) - L 3
      abel
  simpa only [Pi.sub_apply, LinearMap.sub_apply, L] using
    congrArg (fun H : Tensor ↦ H x a d) eqn

end QuarticPacketFamily

abbrev quarticPacketComponent (e : OpenPartialHomeomorph M X) (a d : X) (H : Tensor) : X → ℝ :=
  materialTensorComponent (e.symm : X → M) H a d

/-- At a point the carrier identity only has to hold on an open chart
neighbourhood. Its mean error is the remaining forcing after subtracting
the strain of the chosen global mean and all the principal symbols. -/
structure QuarticPacketSlot (Q : QuarticPacketFamily n M) (T : SymTensor)
    (F : M → Y) (μ δ : ℝ) (e : OpenPartialHomeomorph M X) (i : Fin 4)
    (a d z : X) (k : ℕ) (price : ℝ) where
  window : Set X
  isOpen : IsOpen window
  mem : z ∈ window
  carrier : Fin (Q.count i) → X → ℂ
  principal : Fin (Q.count i) → X → ℂ
  transport : Fin (Q.count i) → X → ℂ
  nonzero : ∀ j, ∀ y ∈ window, carrier j y ≠ 0
  demodulated : ∀ y ∈ window, ∀ j,
    let γ := fun (P : M → Y) (t : ℝ) ↦ quarticPacketComponent e a d
      (inducedMetric (I := IM) (fun x ↦ F x + t • P x)) y
    (carrier j y)⁻¹ * (Complex.ofReal (deriv (γ (Q.realField i j) : ℝ → ℝ) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ (Q.imagField i j) : ℝ → ℝ) (0 : ℝ))) =
      (μ : ℂ) * (principal j y + (Q.wavelength i j : ℂ) * transport j y)
  meanFee : ℝ
  transportFee : Fin (Q.count i) → ℝ
  meanRegular : ContDiffWithinAt ℝ k (fun y ↦ quarticPacketComponent e a d (Q.forcing T i) y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F (Q.mean i)) y -
      ∑ j, (carrier j y * principal j y).re) window z
  transportRegular : ∀ j, ContDiffWithinAt ℝ k
    (fun y ↦ Q.wavelength i j * (carrier j y * transport j y).re) window z
  meanBound : δ^k * ‖iteratedFDerivWithin ℝ k (fun y ↦ quarticPacketComponent e a d (Q.forcing T i) y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F (Q.mean i)) y -
      ∑ j, (carrier j y * principal j y).re) window z‖ ≤ meanFee
  transportBound : ∀ j, δ^k * ‖iteratedFDerivWithin ℝ k
    (fun y ↦ Q.wavelength i j * (carrier j y * transport j y).re) window z‖ ≤ transportFee j
  total : meanFee + ∑ j, transportFee j ≤ price * (‖a‖ * ‖d‖)

/-- All four error jets come from the same packet fields. Each mean and
transport inequality is charged before multiplication by the order's
power of the quartic parameter. -/
theorem QuarticPacketSlot.bound {Q : QuarticPacketFamily n M} {T : SymTensor}
    {F : M → Y} {μ δ : ℝ} {e : OpenPartialHomeomorph M X} {i : Fin 4}
    {a d z : X} {k : ℕ} {price : ℝ} (q : QuarticPacketSlot Q T F μ δ e i a d z k price)
    (hF : ContMDiff IM IY ∞ F) (hμ : μ ≠ 0) (hδ : 0 ≤ δ) (hz : z ∈ e.target) :
    δ^k * ‖iteratedFDerivWithin ℝ k (quarticPacketComponent e a d
      (quarticDefectCoefficient μ T F (Q.field 0) (Q.field 1) (Q.field 2) (Q.field 3) i)) e.target z‖ ≤
      price * (‖a‖ * ‖d‖) := by
  classical
  let meanErr := fun y ↦ quarticPacketComponent e a d (Q.forcing T i) y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F (Q.mean i)) y -
      ∑ j, (q.carrier j y * q.principal j y).re
  let err := fun j y ↦ Q.wavelength i j * (q.carrier j y * q.transport j y).re
  let H := quarticPacketComponent e a d
    (quarticDefectCoefficient μ T F (Q.field 0) (Q.field 1) (Q.field 2) (Q.field 3) i)
  have ident : EqOn H (meanErr - ∑ j, err j) q.window := by
    intro y hy
    let u := inverseChartTangent e y a
    let w := inverseChartTangent e y d
    have h := (finite_real_packet_strain Finset.univ F (Q.mean i) (Q.realField i) (Q.imagField i)
      hF (Q.meanSmooth i) (fun j _ ↦ Q.realSmooth i j) (e.symm y) u w hμ (Q.wavelength i)
      (fun j ↦ q.carrier j y) (fun j ↦ q.principal j y) (fun j ↦ q.transport j y)
      (fun j _ ↦ q.nonzero j y hy) (fun j _ ↦ q.demodulated y hy j)).2
    change quarticDefectCoefficient μ T F (Q.field 0) (Q.field 1) (Q.field 2) (Q.field 3) i
      (e.symm y) u w = meanErr y - (∑ j, err j) y
    rw [Q.coefficient_apply, Finset.sum_apply]
    change Q.forcing T i (e.symm y) u w - linearStrain (I := IM) μ F (Q.field i) (e.symm y) u w =
      Q.forcing T i (e.symm y) u w - linearStrain (I := IM) μ F (Q.mean i) (e.symm y) u w -
        (∑ j, (q.carrier j y * q.principal j y).re) - ∑ j, Q.wavelength i j * (q.carrier j y * q.transport j y).re
    rw [show linearStrain (I := IM) μ F (Q.field i) (e.symm y) u w = _ from h]
    ring
  have reg : ContDiffWithinAt ℝ k (∑ j, err j) q.window z := by
    rw [show (∑ j, err j) = (fun y ↦ ∑ j, err j y) by funext y; rw [Finset.sum_apply]]
    exact ContDiffWithinAt.sum (s := Finset.univ) (f := err) (fun j _ ↦ q.transportRegular j)
  change δ^k * ‖iteratedFDerivWithin ℝ k H e.target z‖ ≤ _
  rw [iteratedFDerivWithin_of_isOpen k e.open_target hz,
    ← iteratedFDerivWithin_of_isOpen k q.isOpen q.mem,
    ident.iteratedFDerivWithin (𝕜 := ℝ) k q.mem,
    iteratedFDerivWithin_sub_apply q.meanRegular reg q.isOpen.uniqueDiffOn q.mem,
    iteratedFDerivWithin_sum_apply q.isOpen.uniqueDiffOn q.mem (fun j _ ↦ q.transportRegular j)]
  refine le_trans ?_ q.total
  calc
    _ ≤ δ^k * (‖iteratedFDerivWithin ℝ k meanErr q.window z‖ +
        ∑ j, ‖iteratedFDerivWithin ℝ k (err j) q.window z‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))) (pow_nonneg hδ _)
    _ ≤ _ := by
      rw [mul_add, Finset.mul_sum]
      exact add_le_add q.meanBound (Finset.sum_le_sum fun j _ ↦ q.transportBound j)

/-- Price of one real field on the native chart used by the physical
smoother. Its first derivative is measured without a width factor. -/
def NativePacketBound (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ)
    (f : M → Y) (price : ℝ) : Prop :=
  ‖f (e.symm z)‖ ≤ price ∧ ∀ j ≤ m,
    δ^j * ‖iteratedFDerivWithin ℝ (j+1) (f ∘ (e.symm : X → M)) e.target z‖ ≤ price

private theorem nativePacketBound_add (e : OpenPartialHomeomorph M X)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target) (m : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (f g : M → Y) (hf : ContMDiff IM IY ∞ f) (hg : ContMDiff IM IY ∞ g)
    (P R : ℝ) (hfP : NativePacketBound e z m δ f P) (hgR : NativePacketBound e z m δ g R) :
    NativePacketBound e z m δ (f+g) (P+R) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hfP.1 hgR.1), ?_⟩
  intro j hj
  have regular (u : M → Y) (hu : ContMDiff IM IY ∞ u) : ContDiffWithinAt ℝ (j+1 : ℕ)
      (u ∘ (e.symm : X → M)) e.target z :=
    (((hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le (by simp))
  change δ^j * ‖iteratedFDerivWithin ℝ (j+1)
    ((f ∘ (e.symm : X → M)) + (g ∘ (e.symm : X → M))) e.target z‖ ≤ P+R
  rw [iteratedFDerivWithin_add_apply (regular f hf) (regular g hg) e.open_target.uniqueDiffOn hz]
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hδ _)).trans
    (by rw [mul_add]; exact add_le_add (hfP.2 j hj) (hgR.2 j hj))

theorem QuarticPacketFamily.native_bound (Q : QuarticPacketFamily n M) (i : Fin 4)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (meanPrice : ℝ) (price : Fin (Q.count i) → ℝ)
    (hm : NativePacketBound e z m δ (Q.mean i) meanPrice)
    (hp : ∀ j, NativePacketBound e z m δ (Q.realField i j) (price j)) :
    let P := meanPrice + ∑ j, price j
    ‖Q.field i (e.symm z)‖ ≤ P ∧ NativeVelocityTable m e.target z δ
      (Q.field i ∘ (e.symm : X → M)) P := by
  classical
  intro P
  have parts (S : Finset (Fin (Q.count i))) :
      let f := Q.mean i + ∑ j ∈ S, Q.realField i j
      ContMDiff IM IY ∞ f ∧ NativePacketBound e z m δ f (meanPrice + ∑ j ∈ S, price j) := by
    induction S using Finset.induction_on with
    | empty => simpa using And.intro (Q.meanSmooth i) hm
    | @insert j S hj ih =>
      dsimp only
      simp only [Finset.sum_insert hj]
      rw [show Q.mean i + (Q.realField i j + ∑ l ∈ S, Q.realField i l) =
        (Q.mean i + ∑ l ∈ S, Q.realField i l) + Q.realField i j by abel,
        show meanPrice + (price j + ∑ l ∈ S, price l) =
          (meanPrice + ∑ l ∈ S, price l) + price j by abel]
      exact ⟨ih.1.add (Q.realSmooth i j), nativePacketBound_add e he z hz m δ hδ
        _ _ ih.1 (Q.realSmooth i j) _ _ ih.2 (hp j)⟩
  have b : NativePacketBound e z m δ (Q.field i) P := (parts Finset.univ).2
  refine ⟨b.1, (((Q.field_smooth i).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).of_le (by simp), ?_⟩
  intro j hj
  let f := Q.field i ∘ (e.symm : X → M)
  have eq : EqOn (fderivWithin ℝ f e.target) (fderiv ℝ f) e.target :=
    fun _ hy ↦ fderivWithin_of_isOpen e.open_target hy
  change δ^j * ‖iteratedFDerivWithin ℝ j (fderivWithin ℝ f e.target) e.target z‖ ≤ P
  rw [eq.iteratedFDerivWithin (𝕜 := ℝ) j hz, iteratedFDerivWithin_of_isOpen j e.open_target hz,
    norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen (j+1) e.open_target hz]
  exact b.2 j hj

/-- One chart observation of the finite Fourier solve. Its numerical fees
precede the estimates of the assembled fields and of the full tensor. -/
structure QuarticPacketPrices (Q : QuarticPacketFamily n M) (T : SymTensor)
    (F : M → Y) (e : OpenPartialHomeomorph M X) (z : X) (b : TransferBlock)
    (m : ℕ) (t μ h v : ℝ) where
  K : ℝ
  L : ℝ
  nonnegative : 0 ≤ K
  meanPrice : Fin 4 → ℝ
  packetPrice : (i : Fin 4) → Fin (Q.count i) → ℝ
  errorPrice : ℕ → Fin 4 → ℝ
  velocityPrice : 4 * K ≤ b.velocityPrice
  comparisonPrice : 4 * L + 2^m * (10 * K^2) ≤ b.comparisonPrice
  mean : ∀ i, NativePacketBound e z (m+2) v (Q.mean i) (meanPrice i)
  packet : ∀ i j, NativePacketBound e z (m+2) v (Q.realField i j) (packetPrice i j)
  degree : ∀ i : Fin 4, |t| ^ (i.val + 1) * (meanPrice i + ∑ j, packetPrice i j) ≤
    K * (h ^ (((i.val : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i.val : ℝ) / 2))
  error : ∀ k ≤ m, ∀ i : Fin 4, |t|^(i.val+1) * errorPrice k i ≤ L * h ^ (2 + 1 / 8 : ℝ)
  slot : ∀ k ≤ m, ∀ i a d, Nonempty (QuarticPacketSlot Q T F μ v e i a d z k (errorPrice k i))

section GuardedMode

open CriticalEmbedding.Phase1
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

/-- The two supported global fields of one carrier, with their demodulated
metric variation and real strain in the same tangent slots. -/
abbrev QuarticCarrierStrain
    {S : Type*} {N : Type*} {n k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (Eu n) N]
    [IsManifold 𝓘(ℝ, Eu n) ∞ N]
    (G : N → Eu (criticalDim n)) (d : OpenPartialHomeomorph N (Eu n))
    (Ω K : Set (Eu n)) (w μ : ℝ) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
    (a : Eu n → ℂ) (ξ : Eu n → StrongDual ℝ (Eu n)) : Prop :=
    let F := G ∘ (d.symm : Eu n → N)
    let pencil := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (pencil y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    ∃ WR WI : N → Eu (criticalDim n),
      ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ WR ∧
      ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      ∀ x ∈ Ω, ∀ v z : Eu n,
        let «D» := fderiv ℝ F x
        let Γ := («D».adjoint.comp «D»).inverse («D».adjoint (fderiv ℝ (fderiv ℝ F) x v z))
        let L := fun C : Eu n → Eu n =>
          inner ℝ (fderiv ℝ C x v) z + inner ℝ (fderiv ℝ C x z) v - 2 * inner ℝ Γ (C x)
        let q := j.symm (symmetricSquareProduct (Eu n) v z)
        let principal := ((TR x q : ℝ) : ℂ) + Complex.I * ((TI x q : ℝ) : ℂ)
        let transport := ((L CR : ℝ) : ℂ) + Complex.I * ((L CI : ℝ) : ℂ)
        let γ := fun (W : N → Eu (criticalDim n)) (t : ℝ) =>
          quarticPacketComponent d v z (inducedMetric (I := 𝓘(ℝ,Eu n)) (fun y ↦ G y + t • W y)) x
        a x ≠ 0 ∧
        (a x)⁻¹ * (Complex.ofReal (deriv (γ WR : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ WI : ℝ → ℝ) (0 : ℝ))) =
          (μ : ℂ) * (principal + (w : ℂ) * transport) ∧
        quarticPacketComponent d v z (linearStrain (I := 𝓘(ℝ,Eu n)) μ G WR) x =
          (a x * principal).re + w * (a x * transport).re

/-- Convert the metric identity of the actual supported carrier into the
real linear strain used by a quartic packet slot. -/
theorem quarticCarrierStrain_of_global_metric_identity
    {S : Type*} {N : Type*} {n k : ℕ}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (Eu n) N]
    [IsManifold 𝓘(ℝ, Eu n) ∞ N]
    (G : N → Eu (criticalDim n)) (hG : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ G)
    (d : OpenPartialHomeomorph N (Eu n)) (Ω K : Set (Eu n)) (w μ : ℝ) (hμ : μ ≠ 0)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (B : Eu n → S →L[ℝ] Eu k) (TR TI : Eu n → StrongDual ℝ S)
    (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (a : Eu n → ℂ) (ξ : Eu n → StrongDual ℝ (Eu n)) (hunit : ∀ x ∈ Ω, a x ≠ 0)
    (metric : Correction.IntegerCarriers.GlobalCarrierMetricIdentity
      G d Ω K w μ j H B TR TI frame strength a ξ) :
    QuarticCarrierStrain G d Ω K w μ j B TR TI a ξ := by
  classical
  delta QuarticCarrierStrain
  intro F pencil solve cR cI CR CI
  obtain ⟨hR, hI, hRS, hIS, hRC, hIC, observed⟩ := metric
  let eR := fun y : Eu n => metricRowCoefficient (H y) (B y)
    (-(mixedStressCovector j (ξ y) (cI y)) - (1 / 2 : ℝ) • TR y)
  let eI := fun y : Eu n => metricRowCoefficient (H y) (B y)
    (mixedStressCovector j (ξ y) (cR y) - (1 / 2 : ℝ) • TI y)
  let νR := fun y : Eu n => frame y (strength y
    ((InnerProductSpace.toDual ℝ (Eu k)).symm (eR y)))
  let νI := fun y : Eu n => frame y (strength y
    ((InnerProductSpace.toDual ℝ (Eu k)).symm (eI y)))
  let P := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CR y) + νR y
  let Q := fun y : Eu n => freeGramRightInverse (fderiv ℝ F y) ((μ * w) • CI y) + νI y
  let UR := fun y : Eu n => WithLp.toLp 2 (fun i : Fin (criticalDim n) =>
    (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).re)
  let UI := fun y : Eu n => WithLp.toLp 2 (fun i : Fin (criticalDim n) =>
    (a y * ((P y i : ℂ) + Complex.I * (Q y i : ℂ))).im)
  let ZR := Ω.indicator UR
  let ZI := Ω.indicator UI
  let WR := d.source.indicator (ZR ∘ (d : N → Eu n))
  let WI := d.source.indicator (ZI ∘ (d : N → Eu n))
  refine ⟨WR, WI, hR, hI, hRS, hIS, hRC, hIC, ?_⟩
  intro x hx v z «D» Γ L q principal transport γ
  have unit := hunit x hx
  obtain ⟨_, _, hdem⟩ := observed x hx v z
  have dem : (a x)⁻¹ * (Complex.ofReal (deriv (γ WR : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ WI : ℝ → ℝ) (0 : ℝ))) =
      (μ : ℂ) * (principal + (w : ℂ) * transport) := by
    have collect (r i u t : ℝ) :
        (μ : ℂ) * (((r + w * u : ℝ) : ℂ) + Complex.I * ((i + w * t : ℝ) : ℂ)) =
          (μ : ℂ) * (((r : ℂ) + Complex.I * (i : ℂ)) +
            (w : ℂ) * ((u : ℂ) + Complex.I * (t : ℂ))) := by
      push_cast
      ring
    exact hdem.trans (collect (TR x q) (TI x q) (L CR) (L CI))
  exact ⟨unit, dem, real_packet_strain_of_demodulation G WR WI hG hR (d.symm x)
    (inverseChartTangent d x v) (inverseChartTangent d x z) hμ w unit principal transport dem⟩

/-- Select the two actual global fields of a guarded nonzero mode from the
integer-carrier mixed solve. Its covariant transport remainder is computed
from the right-inverse envelope. These identities supply both the
demodulated input of a quartic packet and its real strain in tangent slots. -/
theorem exists_guarded_quartic_packet
    {«ι» : Type*} {J : Type*} {T : Type*} {S : Type*} {N : Type*} {n k : ℕ}
    [Fintype J] [DecidableEq J] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (Eu n) N]
    [IsManifold 𝓘(ℝ, Eu n) ∞ N]
    (G : N → Eu (criticalDim n)) (hG : ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ G)
    (d : OpenPartialHomeomorph N (Eu n))
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ N)
    (o : Eu n) (r : ℝ) (hr : 0 ≤ r) {K : Set (Eu n)} (hK : IsCompact K) (hKΩ : K ⊆ Metric.ball o r)
    (hΩd : Metric.ball o r ⊆ d.target)
    (himm : ∀ y ∈ Metric.ball o r, Function.Injective (fderiv ℝ (G ∘ (d.symm : Eu n → N)) y))
    (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ)
    {w μ : ℝ} (hw : 0 < w) (hμ : μ ≠ 0)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (H₂ : ℝ) (hH₂ : 0 ≤ H₂) (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4)
    (hφ₂ : ∀ z ∈ Metric.closedBall o r, ∀ l ∈ m.support, ContDiffAt ℝ 2 (φ l) z)
    (hjet : ∀ z ∈ Metric.closedBall o r, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) z‖ ≤ H₂)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) (Metric.ball o r))
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (hH : ∀ y ∈ Metric.ball o r, ∀ t : S, t ≠ 0 → 0 < H y t t)
    (B : Eu n → S →L[ℝ] Eu k) (hB : ContDiffOn ℝ ∞ B (Metric.ball o r))
    {i₀ : Eu n} (c : KernelAtlasChart B T i₀) (hchart : Metric.closedBall o r ⊆ c.domain)
    (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ T)
    (ξ₀ : StrongDual ℝ (Eu n)) (Lip : ℝ≥0) (e₀ eF g : ℝ) (hg : 0 < g)
    (hs : ∀ y ∈ Metric.ball o r, Function.Surjective (B y))
    (TR TI : Eu n → StrongDual ℝ S)
    (hTR : ContDiffOn ℝ ∞ TR (Metric.ball o r)) (hTI : ContDiffOn ℝ ∞ TI (Metric.ball o r))
    (hzero : ∀ y ∈ Metric.ball o r, y ∉ K → TR y = 0 ∧ TI y = 0)
    (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k)
    (hframe : ContDiffOn ℝ ∞ frame (Metric.ball o r)) (hstrength : ContDiffOn ℝ ∞ strength (Metric.ball o r)) :
    let F : Eu n → Eu (criticalDim n) := G ∘ (d.symm : Eu n → N)
    (∀ y ∈ Metric.ball o r, ∀ b : Eu k, frame y (strength y b) ∈
      (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) →
    (∀ y ∈ Metric.ball o r, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ F) y v z))) →
    let a := fun y : Eu n => ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let κ := fun z : Eu n => (-Complex.I * (w : ℂ) * (a z)⁻¹) • fderiv ℝ a z
    let q₀ := Complex.ofRealCLM.comp ξ₀
    let mat (z : Eu n) (q : Eu n →L[ℝ] ℂ) : Matrix J J ℝ := fun s k =>
      coordinatePencilOperator j (Complex.reCLM.comp q) (c.inclusion z) (β k) (u s)
    dist (κ o) q₀ ≤ e₀ →
    (∀ z ∈ Metric.closedBall o r, |(mat z q₀).det - (mat o q₀).det| ≤ eF) →
    (∀ z ∈ Metric.closedBall o r, LipschitzOnWith Lip (fun q => (mat z q).det)
      (Metric.closedBall q₀ (e₀ + 4 * H₂ * r))) →
    g + eF + (Lip : ℝ) * (e₀ + 4 * H₂ * r) ≤ |(mat o q₀).det| →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let pencil := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let solve := fun (T : Eu n → StrongDual ℝ S) (y : Eu n) =>
      Function.invFun (pencil y) ((T y).comp (B y).ker.subtypeL)
    let cR := fun y : Eu n => (1 / 2 : ℝ) • solve TI y
    let cI := fun y : Eu n => (-1 / 2 : ℝ) • solve TR y
    let CR := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cR y)
    let CI := fun y : Eu n => (InnerProductSpace.toDual ℝ (Eu n)).symm (cI y)
    ∃ WR WI : N → Eu (criticalDim n),
      ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ WR ∧
      ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ WI ∧
      tsupport WR ⊆ d.symm '' K ∧ tsupport WI ⊆ d.symm '' K ∧
      HasCompactSupport WR ∧ HasCompactSupport WI ∧
      ∀ x ∈ Metric.ball o r, ∀ v z : Eu n,
        let «D» := fderiv ℝ F x
        let Γ := («D».adjoint.comp «D»).inverse («D».adjoint (fderiv ℝ (fderiv ℝ F) x v z))
        let L := fun C : Eu n → Eu n =>
          inner ℝ (fderiv ℝ C x v) z + inner ℝ (fderiv ℝ C x z) v - 2 * inner ℝ Γ (C x)
        let q := j.symm (symmetricSquareProduct (Eu n) v z)
        let principal := ((TR x q : ℝ) : ℂ) + Complex.I * ((TI x q : ℝ) : ℂ)
        let transport := ((L CR : ℝ) : ℂ) + Complex.I * ((L CI : ℝ) : ℂ)
        let γ := fun (W : N → Eu (criticalDim n)) (t : ℝ) =>
          quarticPacketComponent d v z (inducedMetric (I := 𝓘(ℝ,Eu n)) (fun y ↦ G y + t • W y)) x
        a x ≠ 0 ∧
        (a x)⁻¹ * (Complex.ofReal (deriv (γ WR : ℝ → ℝ) (0 : ℝ)) + Complex.I * Complex.ofReal (deriv (γ WI : ℝ → ℝ) (0 : ℝ))) =
          (μ : ℂ) * (principal + (w : ℂ) * transport) ∧
        quarticPacketComponent d v z (linearStrain (I := 𝓘(ℝ,Eu n)) μ G WR) x =
          (a x * principal).re + w * (a x * transport).re := by
  classical
  intro F hn hshape a κ q₀ mat hcenter hmove hangle hreserve ξ pencil solve cR cI CR CI
  apply quarticCarrierStrain_of_global_metric_identity G hG d (Metric.ball o r) K w μ hμ
    j H B TR TI frame strength a ξ
  · intro x _
    exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (Complex.exp_ne_zero _)
  · exact Correction.IntegerCarriers.mixed_integer_carrier_guarded_global_metric_identity
      G hG d hd o r hr hK hKΩ hΩd himm m φ wavelength hw hμ hfast H₂ hH₂ hm hφ₂ hjet hφ
      j H hH B hB c hchart β u ξ₀ Lip e₀ eF g hg hs TR TI hTR hTI hzero frame strength
      hframe hstrength hn hshape hcenter hmove hangle hreserve

open CriticalEmbedding.NewBatch09 in
/-- The physical floor at the center and the nominal determinant reserve
give the real strain and demodulated identity of the same global mode. -/
theorem exists_quartic_packet_of_physical_row_floor
    {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) :
    ∃ Krow : ℝ, 0 < Krow ∧
    ∀ {«ι» : Type*} {J : Type*} {F : Type*} {N : Type*} {k : ℕ}
      [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]
      [TopologicalSpace N] [T2Space N] [ChartedSpace (Eu n) N] [IsManifold 𝓘(ℝ, Eu n) ∞ N]
      (G : N → Eu (criticalDim n)) (d : OpenPartialHomeomorph N (Eu n)) (o : Eu n) (r : ℝ) (K : Set (Eu n))
      (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ) (w μ : ℝ)
      (H : Eu n → S ≃L[ℝ] StrongDual ℝ S) (B : Eu n → S →L[ℝ] Eu k)
      (TR TI : Eu n → StrongDual ℝ S)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k)
      (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
      (e : (B o).ker ≃ₗᵢ[ℝ] F) (α ε : ℝ),
    let Ω := Metric.ball o r
    let f := G ∘ (d.symm : Eu n → N)
    0 < r → 0 < w → μ ≠ 0 → 0 < α →
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ G → d ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ N →
    IsCompact K → K ⊆ Ω → Ω ⊆ d.target → (∀ y ∈ Ω, Function.Injective (fderiv ℝ f y)) →
    (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ y ∈ Ω, ∀ t : S, t ≠ 0 → 0 < H y t t) →
    ContDiffOn ℝ ∞ TR Ω → ContDiffOn ℝ ∞ TI Ω →
    (∀ y ∈ Ω, y ∉ K → TR y = 0 ∧ TI y = 0) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    (∀ y ∈ Ω, ∀ b : Eu k, frame y (strength y b) ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ) →
    (∀ y ∈ Ω, ∀ v z : Eu n, B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
      μ⁻¹ • ((frame y).comp (strength y)).adjoint
        ((LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ f) y v z))) →
    (∀ z : Eu k, α * ‖z‖ ≤ ‖normalRowSynthesis μ f
      (fun (i : Fin k) y => frame y (strength y (EuclideanSpace.single i 1))) o z‖) →
    (∀ y ∈ Ω, ‖B y - B o‖ ≤ ε) →
    let γ := 1 / max 1 (Krow / α)
    let V := (∑ i, ‖u i‖) / (γ - ε)
    let Dcol := Real.toNNReal (ε * V / γ)
    let kcol := ‖contractionKernelCovectorOperator j.toLinearMap‖ * ∑ l, ‖β l‖
    ε < γ → ∀ Qbar : ℝ≥0, ∃ Kdet : ℝ≥0,
      LipschitzOnWith Kdet (fun N : J → J → ℝ => Matrix.det (N : Matrix J J ℝ))
        (Metric.closedBall 0 (kcol * V * (Qbar : ℝ))) ∧
      let Lip := Kdet * Real.toNNReal (kcol * V)
      let eF := (Kdet : ℝ) * kcol * (Qbar : ℝ) * (Dcol : ℝ)
      let a := fun y : Eu n => ∏ l ∈ m.support, Complex.exp (Complex.I *
        ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
      let ξ := fun y : Eu n => ∑ l ∈ m.support,
        ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
      ∀ (ξ₀ : StrongDual ℝ (Eu n)) (e₀ H₂ Δ : ℝ), 0 ≤ H₂ → 0 < Δ →
        (∀ y ∈ Ω, ∀ l ∈ m.support, ‖iteratedFDeriv ℝ 2 (φ l) y‖ ≤ H₂) →
        let q₀ := Complex.ofRealCLM.comp ξ₀
        let width := e₀ + 4 * H₂ * r
        let center := (B o).ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
        let nominal : Matrix J J ℝ := fun i l =>
          coordinatePencilOperator j (Complex.reCLM.comp q₀) center (β l) (u i)
        ‖q₀‖ + max 0 width ≤ (Qbar : ℝ) →
        dist ((-Complex.I * (w : ℂ) * (a o)⁻¹) • fderiv ℝ a o) q₀ ≤ e₀ →
        Δ + eF + (Lip : ℝ) * width ≤ |nominal.det| →
        QuarticCarrierStrain G d Ω K w μ j B TR TI a ξ := by
  classical
  obtain ⟨Krow, hKrow, packets⟩ :=
    Correction.IntegerCarriers.mixed_integer_carrier_global_metric_identity_of_physical_row_floor j
  refine ⟨Krow, hKrow, ?_⟩
  intro «ι» J F N k _ _ _ _ _ _ _ _ G d o r K m φ wavelength w μ H B TR TI frame strength
    β u e α ε Ω f hr hw hμ hα hG hd hK hKΩ hΩd himm hfast hm hφ hH hTR hTI hzero
    hframe hstrength hn hshape hfloor hdrift γ V Dcol kcol hεγ Qbar
  obtain ⟨Kdet, hbox, metric⟩ := packets G d o r K m φ wavelength w μ H B TR TI frame strength
    β u e α ε hr hw hμ hα hG hd hK hKΩ hΩd himm hfast hm hφ hH hTR hTI hzero
    hframe hstrength hn hshape hfloor hdrift hεγ Qbar
  refine ⟨Kdet, hbox, ?_⟩
  intro Lip eF a ξ ξ₀ e₀ H₂ Δ hH₂ hΔ hjet q₀ width center nominal hcap hbase hmargin
  apply quarticCarrierStrain_of_global_metric_identity G hG d Ω K w μ hμ j H B TR TI frame strength a ξ
  · intro x _
    exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (Complex.exp_ne_zero _)
  · exact metric ξ₀ e₀ H₂ Δ hH₂ hΔ hjet hcap hbase hmargin

#print axioms exists_guarded_quartic_packet

end GuardedMode


variable [Fintype «ι»]
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- The local existence input is for the means and the real and imaginary
finite packets of one solve at the actual inherited width. Chart-dependent
symbols and prices are chosen after the single global family. -/
def PhysicalQuarticPacketSolve
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (r : ℕ) (β : ℝ) (p : State) : Prop :=
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let d : SymTensor := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  ∃ Q : QuarticPacketFamily n M, ∀ a, ∀ z ∈ A.observationSet c s a,
    Nonempty (QuarticPacketPrices Q pair.2 (installedPosition Fstar pair.1 σ) (atlas.chart a) z (b r)
      (b (r+1)).grade (Real.sqrt p.amplitude) σ p.amplitude v)

/-- The finite solution of the four forcing equations supplies exactly the
one-step correction consumed by the physical continuation. Its value bound
uses the same native observation cover, including for a vacant manifold. -/
theorem physicalCorrection_of_quarticPackets
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ) (hstar : ContMDiff IM IY ∞ Fstar) (hσ : σ ≠ 0)
    (r : ℕ) (β : ℝ) (hβ : 2 * β ≤ blockExponent r / 4096)
    (hm : (b r).grade ≤ (b (r+1)).grade) (p : State)
    (solve : PhysicalQuarticPacketSolve A c s hs b g Fstar σ r β p) :
    ∃ U : M → Y, ContMDiff IM IY ∞ U ∧
      (∀ x, ‖U x‖ ≤ (b r).velocityPrice * p.amplitude ^ (2 / 5 : ℝ)) ∧
      ∀ a, ∀ z ∈ A.observationSet c s a,
        ExitCorrectionAt (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r+1)).grade g Fstar p.position U σ p.amplitude p.width
          (p.amplitude ^ (blockExponent r + 2 * β)) ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let d : SymTensor := originalTransferDemand (n := n) (M := M) g
    (installedPosition (n := n) (M := M) Fstar p.position σ) σ p.amplitude
  let pair := smoothedCorrectionPair (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.cutoff p.position d
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  let t := Real.sqrt p.amplitude
  have ht : t^2 = p.amplitude := Real.sq_sqrt p.positive.le
  have hv : 0 ≤ v := Real.rpow_nonneg p.positive.le _
  have hfield : ContMDiff IM IY ∞ (installedPosition Fstar p.position σ) :=
    hstar.add (contMDiff_const_rescale _ p.smooth σ)
  have hd := incoming_tensor_total_contMDiff g (installedPosition Fstar p.position σ) hfield p.positive.ne' d
    (originalTransferDemand_spec g (installedPosition Fstar p.position σ) σ p.amplitude p.positive)
  have pairSpec := smoothedCorrectionPair_spec (b r).grade (p.width * p.amplitude ^ (b r).ε)
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff (fun i ↦ (atlas.regular i).1)
    (fun i ↦ (atlas.regular i).2.1) (fun i ↦ (atlas.regular i).2.2) p.position p.smooth d hd
  have hF : ContMDiff IM IY ∞ (installedPosition Fstar pair.1 σ) :=
    hstar.add (contMDiff_const_rescale _ pairSpec.2.2.1 σ)
  obtain ⟨Q, raw⟩ := solve
  have localReturn (a : «ι») (z : X) (hz : z ∈ A.observationSet c s a) :
      ‖Q.displacement t ((atlas.chart a).symm z)‖ ≤ (b r).velocityPrice * p.amplitude ^ (2/5 : ℝ) ∧
      ExitCorrectionAt atlas (b r) (b (r+1)).grade g Fstar p.position (Q.displacement t)
        σ p.amplitude p.width v (atlas.chart a) z := by
    obtain ⟨q⟩ := raw a z hz
    have hz' : z ∈ (atlas.chart a).target := (atlas.regular a).2.2 hz
    let P := fun i ↦ q.meanPrice i + ∑ j, q.packetPrice i j
    have atom (i : Fin 4) := Q.native_bound i (atlas.chart a) (atlas.maximal a) z hz'
      ((b (r+1)).grade + 2) v hv (q.meanPrice i) (q.packetPrice i) (q.mean i) (q.packet i)
    have hP (i : Fin 4) : 0 ≤ P i := (norm_nonneg _).trans (atom i).1
    have step := quartic_operation_of_finite_errors atlas (b r) r (b (r+1)).grade hm g Fstar p.position
      hstar p.smooth Q.field Q.field_smooth (atlas.chart a) (atlas.maximal a) z hz' ht p.positive p.small.le hβ
      q.nonnegative P hP q.errorPrice q.velocityPrice q.comparisonPrice q.degree
      (fun i ↦ (atom i).1) (fun i ↦ (atom i).2) q.error
      (fun k hk i u w ↦ (q.slot k hk i u w).some.bound hF hσ hv hz')
    exact ⟨step.1, step.2.1⟩
  refine ⟨Q.displacement t, Q.displacement_smooth t, ?_, fun a z hz ↦ (localReturn a z hz).2⟩
  intro x
  obtain ⟨a, hsource, hwin⟩ := A.native_windows_cover c s x
  have hz := A.native_window_subset_cutoff c s hs a (subset_closure hwin)
  have h := (localReturn a (atlas.chart a x) hz).1
  rwa [(atlas.chart a).left_inv hsource] at h

/-- Finite continuation from a statewise finite packet solve. The same
physical scale and atlas are used by the input class, smoothing pair,
native velocity, finite step and high exit measurements. The state stores
the dimensionless displacement, so the physical multiplier here is the
product of the chart scale and the native slope. -/
theorem physicalFiniteContinuation_of_quarticPackets
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (Fstar : M → Y) (σ : ℝ)
    (hA : ∀ i w, |A.cutoff i w| ≤ 1) (hstar : ContMDiff IM IY ∞ Fstar) (hσ : σ ≠ 0)
    (grades : ∀ r, (b r).grade = Checks.outputGrade (blockExponent r))
    (heps : ∀ r, (b r).ε = blockExponent r / 2048)
    (β threshold : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hβ₀ : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (thresholdClass : ∀ r, threshold r ≤ classPropagationThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (thresholdExit : ∀ r, threshold r ≤ physicalExitThreshold (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r))
    (observe : ∀ r a z, z ∈ A.observationSet c s a →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas A c s hs) (b r) (b (r + 1)).grade ((TransferAtlas.ofBufferedScalarAtlas A c s hs).chart a) z)
    (solve : ∀ r (p : State), PhysicalIterationStandard A c s hs b g Fstar σ r p →
      p.amplitude ≤ threshold r → ‖p.low A c s‖ < ρ →
      PhysicalQuarticPacketSolve A c s hs b g Fstar σ r (β r) p) :
    FiniteCorrectionContinuation (PhysicalFiniteStep A c s hs b g Fstar σ β threshold ρ)
      (PhysicalIterationStandard A c s hs b g Fstar σ) PhysicalIterationState.amplitude
      (PhysicalIterationState.low A c s) (fun r ↦ (b r).velocityPrice) threshold
      (physicalIterationResidual A c s hs b g Fstar σ) (physicalIterationPlacement A c s hs b)
      0 ρ := by
  apply physicalFiniteContinuation_of_corrections A c s hs b g Fstar σ hA hstar hσ grades heps
    β threshold ρ hρ hβ₀ hβ thresholdClass thresholdExit observe
  intro r p standard entry near
  have hm : (b r).grade ≤ (b (r+1)).grade := by
    rw [grades r, grades (r+1)]
    exact physicalOutputGrade_mono r
  exact physicalCorrection_of_quarticPackets A c s hs b g Fstar σ hstar hσ r (β r) (hβ r) hm p
    (solve r p standard entry near)

#print axioms QuarticPacketSlot.bound
#print axioms QuarticPacketFamily.native_bound
#print axioms physicalCorrection_of_quarticPackets
#print axioms physicalFiniteContinuation_of_quarticPackets

end CriticalEmbedding.Convergence
end
