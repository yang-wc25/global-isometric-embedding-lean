import CriticalEmbedding.Endpoint.MixedStageFeedbackEndpoint

/-!
# Exact conversion of three quadratic responses to the fourth correction

Fix one reached state and its demand D. Write Q(X) = D − g(X).
Set t = δ³. The signed projection of the three quadratic sources

    Q(A + 2 t C + 2 √t B),  Q(A + 2 t C − 2 √t B),  Q(A − 2 t C)

with coefficients (1,1,−2)/(8 t) is exactly −cross(A,C) − g(B).
The weights cancel D independently of its size, and the absolute weight
sum 1/(2t) fits both original fourth prices. The three auxiliary solves
need not be first-order corrections. They do need to work for the
displayed sources; a solve for A alone does not imply this.
-/

noncomputable section
open Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing
namespace FourthPolarization

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Tensor" => TensorSection (I := IM) (M := M)
local notation "Demand" => SymmetricTensorSection (I := IM) (M := M)

def project {V : Type*} [AddCommGroup V] [Module ℝ V] (t : ℝ) (U V' W : V) : V :=
  (8*t)⁻¹ • (U + (1:ℝ) • V' + (-2:ℝ) • W)

def price (t Q : ℝ) := (8*t)⁻¹ * (4*Q)

private theorem norm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (pt : 0 < t) (hn : 0 ≤ K)
    {U V' W : V} (a : K * ‖U‖ ≤ Q) (b : K * ‖V'‖ ≤ Q) (c : K * ‖W‖ ≤ Q) :
    K * ‖project t U V' W‖ ≤ price t Q := by
  have tri : ‖U + (1:ℝ) • V' + (-2:ℝ) • W‖ ≤ ‖U‖ + ‖V'‖ + 2*‖W‖ := by
    have up := (norm_add_le (U + (1:ℝ) • V') ((-2:ℝ) • W)).trans
      (add_le_add (norm_add_le U ((1:ℝ) • V')) le_rfl)
    simpa only [one_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num)] using up
  unfold project price
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (8*t)⁻¹),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left tri hn,a,b,c]

private theorem jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t K Q : ℝ} (pt : 0 < t) (hn : 0 ≤ K) {j : ℕ} {z : X} {f g h : X → V}
    (df : ContDiffAt ℝ j f z) (dg : ContDiffAt ℝ j g z) (dh : ContDiffAt ℝ j h z)
    (a : K * ‖iteratedFDeriv ℝ j f z‖ ≤ Q) (b : K * ‖iteratedFDeriv ℝ j g z‖ ≤ Q)
    (c : K * ‖iteratedFDeriv ℝ j h z‖ ≤ Q) :
    ContDiffAt ℝ j (project t f g h) z ∧
      K * ‖iteratedFDeriv ℝ j (project t f g h) z‖ ≤ price t Q := by
  have dg' : ContDiffAt ℝ j ((1:ℝ) • g) z := dg.const_smul _
  have dh' : ContDiffAt ℝ j ((-2:ℝ) • h) z := dh.const_smul _
  have sum := df.add dg'
  have total : ContDiffAt ℝ j (f + (1:ℝ) • g + (-2:ℝ) • h) z := sum.add dh'
  refine ⟨total.const_smul (8*t)⁻¹,?_⟩
  have l : ContDiffAt ℝ j (f + (1:ℝ) • g) z := sum
  unfold project
  rw [iteratedFDeriv_const_smul_apply total,iteratedFDeriv_add_apply l dh',
    iteratedFDeriv_add_apply df dg',iteratedFDeriv_const_smul_apply dg,
    iteratedFDeriv_const_smul_apply dh]
  exact norm_bound pt hn a b c

private def energy (h : ℝ) := 5*h^(2+1/8:ℝ)
private def budget (h δ : ℝ) := 5*(h^(1-1/40:ℝ) * δ^(-3/2:ℝ))

private theorem charges {h δ : ℝ} (hp : 0 < h) (dp : 0 < δ) (fit : h ≤ δ^3) :
    |Real.sqrt h|^4 * price (δ^3) (budget h δ / h) ≤
      5 * (h^(2-1/40:ℝ) * δ^(-9/2:ℝ)) ∧
    |Real.sqrt h|^4 * price (δ^3) (energy h / h) ≤ energy h := by
  have paid (Q : ℝ) :
      h^2 * price (δ^3) (Q / h) = (1/2:ℝ) * (h * Q / δ^3) := by
    unfold price
    field_simp <;> ring
  rw [abs_of_nonneg (Real.sqrt_nonneg h),show (Real.sqrt h)^4 = ((Real.sqrt h)^2)^2 by ring,
    Real.sq_sqrt hp.le,paid,paid]
  constructor
  · have eq : h * budget h δ / δ^3 = 5 * (h^(2-1/40:ℝ)*δ^(-9/2:ℝ)) := by
      unfold budget
      rw [show (2-1/40:ℝ)=1+(1-1/40) by norm_num,Real.rpow_add hp,Real.rpow_one,
        show (-9/2:ℝ) = -3/2-((3:ℕ):ℝ) by norm_num,Real.rpow_sub dp,Real.rpow_natCast]
      ring
    rw [eq]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  · have nonneg : 0 ≤ h * energy h / δ^3 := by unfold energy; positivity
    apply (mul_le_of_le_one_left nonneg (by norm_num : (1/2:ℝ) ≤ 1)).trans
    rw [div_le_iff₀ (pow_pos dp 3), mul_comm h]
    exact mul_le_mul_of_nonneg_left fit (by unfold energy; positivity)

/-- Raw second source. The seed is a smooth displacement, not an
additional first component of the selected packet. -/
def source («D» : Demand) (V : M → Y) : Tensor :=
  «D».val - inducedMetric (I:=IM) V

def plus (t : ℝ) (A B C : QuarticWeight n M) : M → Y :=
  A.field + (2*t) • C.field + (2*Real.sqrt t) • B.field

def reflected (t : ℝ) (A B C : QuarticWeight n M) : M → Y :=
  A.field + (2*t) • C.field + (-2*Real.sqrt t) • B.field

def axis (t : ℝ) (A C : QuarticWeight n M) : M → Y :=
  A.field + (-2*t) • C.field

private theorem regular (W : QuarticWeight n M) : ContMDiff IM IY ∞ W.field :=
  (QuarticPacketFamily.ofWeights (fun _ ↦ W)).field_smooth 0

private theorem velocity_scale (F : M → Y) (smooth : ContMDiff IM IY ∞ F) (x : M) (c : ℝ) :
    actualVelocity (I:=IM) (c • F) x = c • actualVelocity (I:=IM) F x := by
  unfold actualVelocity
  rw [ambientDerivative_const_rescale F smooth]

def answer (t : ℝ) (U V W : QuarticWeight n M) : QuarticMeanField n M where
  field := project t U.field V.field W.field
  smooth := contMDiff_const_rescale _
    (((regular U).add (contMDiff_const_rescale _ (regular V) 1)).add
      (contMDiff_const_rescale _ (regular W) (-2))) (8*t)⁻¹

private theorem gram_line (A : M → Y) (hA : ContMDiff IM IY ∞ A) (C : QuarticWeight n M) (x : M) (u v : TangentSpace IM x)
    (c : ℝ) :
    inducedMetric (I:=IM) (A + c • C.field) x u v =
      inducedMetric (I:=IM) A x u v + c * metricCrossTerm (I:=IM) A C.field x u v +
        c^2 * inducedMetric (I:=IM) C.field x u v := by
  have mov : actualVelocity (I:=IM) (A + c • C.field) x =
      actualVelocity (I:=IM) A x + c • actualVelocity (I:=IM) C.field x := by
    unfold actualVelocity
    rw [ambientDerivative_add _ _ hA (contMDiff_const_rescale _ (regular C) c),
      ambientDerivative_const_rescale _ (regular C)]
  let val := fun (F : M → Y) (w : TangentSpace IM x) ↦ actualVelocity (I:=IM) F x w
  change inner ℝ (val (A + c • C.field) u) (val (A + c • C.field) v) =
    inner ℝ (val A u) (val A v) +
    c * (inner ℝ (val A u) (val C.field v) + inner ℝ (val C.field u) (val A v)) +
    c^2 * inner ℝ (val C.field u) (val C.field v)
  unfold val
  rw [mov]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Tensor identity before taking derivatives, norms or maxima. -/
theorem projection {t : ℝ} (pt : 0 < t) («D» : Demand) (A B C : QuarticWeight n M)
    (x : M) (u v : TangentSpace IM x) :
    quarticFourthForcing A B C x u v =
      project t (source «D» (plus t A B C) x u v) (source «D» (reflected t A B C) x u v)
        (source «D» (axis t A C) x u v) := by
  let G := fun (F : M → Y) ↦ inducedMetric (I:=IM) F x u v
  change -(metricCrossTerm (I:=IM) A.field C.field x u v + G B.field) =
    (8*t)⁻¹ * ((«D».val x u v - G (plus t A B C)) + 1 * («D».val x u v - G (reflected t A B C)) +
      (-2) * («D».val x u v - G (axis t A C)))
  have mh : ContMDiff IM IY ∞ (A.field + (2*t) • C.field) :=
    (regular A).add (contMDiff_const_rescale _ (regular C) _)
  unfold G plus reflected axis
  rw [gram_line _ mh B x u v (2*Real.sqrt t), gram_line _ mh B x u v (-2*Real.sqrt t),
    gram_line _ (regular A) C x u v (2*t),gram_line _ (regular A) C x u v (-2*t),
    mul_pow (2:ℝ) (Real.sqrt t),mul_pow (-2:ℝ) (Real.sqrt t),Real.sq_sqrt pt.le]
  field_simp <;> ring

private theorem linear (F : M → Y) (U V W : QuarticWeight n M) (σ t : ℝ)
    (x : M) (u v : TangentSpace IM x) :
    linearStrain (I:=IM) σ F (answer t U V W).field x u v =
      project t (linearStrain (I:=IM) σ F U.field x u v)
        (linearStrain (I:=IM) σ F V.field x u v) (linearStrain (I:=IM) σ F W.field x u v) := by
  have hV := contMDiff_const_rescale _ (regular V) 1
  have hW := contMDiff_const_rescale _ (regular W) (-2)
  have hUV := (regular U).add hV
  have mov : actualVelocity (I:=IM) (answer t U V W).field x =
      project t (actualVelocity (I:=IM) U.field x) (actualVelocity (I:=IM) V.field x)
        (actualVelocity (I:=IM) W.field x) := by
    change actualVelocity (I:=IM)
      ((8*t)⁻¹ • (U.field + (1:ℝ) • V.field + (-2:ℝ) • W.field)) x = _
    rw [velocity_scale _ (hUV.add hW)]
    unfold actualVelocity project
    rw [ambientDerivative_add _ _ hUV hW, ambientDerivative_add _ _ (regular U) hV,
      ambientDerivative_const_rescale _ (regular V), ambientDerivative_const_rescale _ (regular W)]
  let op := fun (P : M → Y) (a : TangentSpace IM x) ↦ actualVelocity (I:=IM) P x a
  let S := fun (P : M → Y) ↦ σ⁻¹ * (inner ℝ (op F u) (op P v) + inner ℝ (op P u) (op F v))
  change S (answer t U V W).field = project t (S U.field) (S V.field) (S W.field)
  unfold S op
  rw [mov]
  simp only [project,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
  ring

def error (e : OpenPartialHomeomorph M X) (u v : X) (H : Tensor) (F P : M → Y) (σ : ℝ) :
    X → ℝ := fun y ↦ quarticPacketComponent e u v H y -
      quarticPacketComponent e u v (linearStrain (I:=IM) σ F P) y

private theorem error_project {t : ℝ} (pt : 0 < t) («D» : Demand)
    (A B C U V W : QuarticWeight n M) (e : OpenPartialHomeomorph M X) (u v : X) (F : M → Y) (σ : ℝ) :
    error e u v (quarticFourthForcing A B C) F (answer t U V W).field σ =
      project t (error e u v (source «D» (plus t A B C)) F U.field σ)
        (error e u v (source «D» (reflected t A B C)) F V.field σ)
        (error e u v (source «D» (axis t A C)) F W.field σ) := by
  funext y
  let x := e.symm y
  let a := inverseChartTangent e y u
  let d := inverseChartTangent e y v
  change quarticFourthForcing A B C x a d -
      linearStrain (I:=IM) σ F (answer t U V W).field x a d =
    project t (source «D» (plus t A B C) x a d - linearStrain (I:=IM) σ F U.field x a d)
      (source «D» (reflected t A B C) x a d - linearStrain (I:=IM) σ F V.field x a d)
      (source «D» (axis t A C) x a d - linearStrain (I:=IM) σ F W.field x a d)
  rw [projection pt «D»,linear]
  simp only [project,smul_eq_mul]
  ring

private theorem slot {W : QuarticWeight n M} {H : Tensor}
    {F : M → Y} {μ δ : ℝ} {e : OpenPartialHomeomorph M X}
    {a d z : X} {k : ℕ} {fee : ℝ} (q : QuarticWeightSlot W H F μ δ e a d z k fee)
    (hF : ContMDiff IM IY ∞ F) (hμ : μ ≠ 0) (hδ : 0 ≤ δ) :
    ContDiffAt ℝ k (error e a d H F W.field μ) z ∧
    δ^k * ‖iteratedFDeriv ℝ k (error e a d H F W.field μ) z‖ ≤ fee * (‖a‖ * ‖d‖) := by
  classical
  let meanErr := fun y ↦ quarticPacketComponent e a d H y -
    quarticPacketComponent e a d (linearStrain (I := IM) μ F W.mean) y -
      ∑ j, (q.carrier j y * q.principal j y).re
  let err := fun j y ↦ W.wavelength j * (q.carrier j y * q.transport j y).re
  let Y' := error e a d H F W.field μ
  have ident : EqOn Y' (meanErr - ∑ j, err j) q.window := by
    intro y hy
    let u := inverseChartTangent e y a
    let w := inverseChartTangent e y d
    have h := (finite_real_packet_strain Finset.univ F W.mean W.realField W.imagField
      hF W.meanSmooth (fun j _ ↦ W.realSmooth j) (e.symm y) u w hμ W.wavelength
      (fun j ↦ q.carrier j y) (fun j ↦ q.principal j y) (fun j ↦ q.transport j y)
      (fun j _ ↦ q.nonzero j y hy) (fun j _ ↦ q.demodulated y hy j)).2
    change Y' y = meanErr y - (∑ j, err j) y
    rw [Finset.sum_apply]
    change H (e.symm y) u w - linearStrain (I := IM) μ F W.field (e.symm y) u w =
      H (e.symm y) u w - linearStrain (I := IM) μ F W.mean (e.symm y) u w -
        (∑ j, (q.carrier j y * q.principal j y).re) - ∑ j, W.wavelength j * (q.carrier j y * q.transport j y).re
    rw [show linearStrain (I := IM) μ F W.field (e.symm y) u w = _ from h]
    ring
  have reg : ContDiffWithinAt ℝ k (∑ j, err j) q.window z := by
    rw [show (∑ j, err j) = (fun y ↦ ∑ j, err j y) by funext y; rw [Finset.sum_apply]]
    exact ContDiffWithinAt.sum (s := Finset.univ) (f := err) (fun j _ ↦ q.transportRegular j)
  refine ⟨((q.meanRegular.sub reg).congr_of_mem (fun _ hy ↦ ident hy) q.mem).contDiffAt (q.isOpen.mem_nhds q.mem),?_⟩
  change δ^k * ‖iteratedFDeriv ℝ k Y' z‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen k q.isOpen q.mem,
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

private structure Response (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ)
    (δ h σ : ℝ) (F : M → Y) (H : Tensor) (W : QuarticWeight n M) : Prop where
  move : NativePacketBound e z (m+2) δ W.field (budget h δ / h)
  defect : ∀ k ≤ m, ∀ a d : X, ContDiffAt ℝ k (error e a d H F W.field σ) z ∧
    δ^k * ‖iteratedFDeriv ℝ k (error e a d H F W.field σ) z‖ ≤
      (energy h / h) * (‖a‖ * ‖d‖)

private theorem extract {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ h σ : ℝ} {F : M → Y} {H : Tensor} {W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target)
    (dp : 0 < δ) (hp : 0 < h) (sn : σ ≠ 0) (hF : ContMDiff IM IY ∞ F)
    (q : QuarticWeightPrices 1 H W F e z m (Real.sqrt h) σ h δ 5 5) :
    Response e z m δ h σ F H W := by
  let all := QuarticPacketFamily.ofWeights (fun _ ↦ W)
  have bound := all.native_bound 1 e he z hz (m+2) δ dp.le
    q.meanPrice q.packetPrice q.mean q.packet
  have fee : q.meanPrice + ∑ j, q.packetPrice j ≤ budget h δ / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have deg := q.degree
    change |Real.sqrt h|^2 * (q.meanPrice + ∑ j, q.packetPrice j) ≤
      5 * (h^((((1:ℕ):ℝ)+1)/2-1/40) * δ^(-3*((1:ℕ):ℝ)/2)) at deg
    rw [Nat.cast_one,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le,
      show ((1:ℝ)+1)/2 = 1 by norm_num,mul_one] at deg
    exact deg
  refine ⟨⟨bound.1.trans fee,?_⟩,?_⟩
  · intro j hj
    have d := bound.2.2 j hj
    rw [norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hz] at d
    exact d.trans fee
  intro k hk a d
  obtain ⟨data⟩ := q.slot k hk a d
  have got := slot data hF sn dp.le
  have cap : q.errorPrice k ≤ energy h / h := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    have err := q.error k hk
    change |Real.sqrt h|^2 * q.errorPrice k ≤ energy h at err
    rwa [abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le] at err
  exact ⟨got.1,got.2.trans (mul_le_mul_of_nonneg_right cap (by positivity))⟩

private theorem combine_moves {e : OpenPartialHomeomorph M X} {z : X} {m : ℕ}
    {δ t q : ℝ} {U V W : QuarticWeight n M}
    (he : e ∈ maximalAtlas IM ∞ M) (hz : z ∈ e.target) (pt : 0 < t) (dp : 0 < δ)
    (a : NativePacketBound e z m δ U.field q)
    (b : NativePacketBound e z m δ V.field q)
    (c : NativePacketBound e z m δ W.field q) :
    NativePacketBound e z m δ (answer t U V W).field (price t q) := by
  constructor
  · change ‖project t (U.field (e.symm z)) (V.field (e.symm z)) (W.field (e.symm z))‖ ≤ _
    simpa only [one_mul] using norm_bound (U:=U.field (e.symm z)) (V':=V.field (e.symm z))
      (W:=W.field (e.symm z)) pt (zero_le_one : (0:ℝ) ≤ 1)
      ((one_mul _).le.trans a.1) ((one_mul _).le.trans b.1) ((one_mul _).le.trans c.1)
  intro j hj
  let f := fun (P : QuarticWeight n M) ↦ P.field ∘ (e.symm : X → M)
  have reg (P : QuarticWeight n M) : ContDiffAt ℝ (j+1:ℕ) (f P) z :=
    ((((regular P).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have pay (P : QuarticWeight n M) (p : NativePacketBound e z m δ P.field q) :
      δ^j * ‖iteratedFDeriv ℝ (j+1) (f P) z‖ ≤ q := by
    rw [← iteratedFDerivWithin_of_isOpen _ e.open_target hz]
    exact p.2 j hj
  rw [iteratedFDerivWithin_of_isOpen _ e.open_target hz]
  exact (jet pt (pow_nonneg dp.le j) (reg U) (reg V) (reg W) (pay U a) (pay V b) (pay W c)).2

variable {idx : Type v} [Fintype idx] {ag : BufferedScalarAtlas idx n M}
  {c : idx → CriticalEmbedding.E n} {s : {x : ℝ // 0 < x}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {r : ℕ} {p : PhysicalIterationState (n:=n) (M:=M)}

set_option maxHeartbeats 2100000 in
/-- The three auxiliary calls need only return arbitrary solutions, not
designated fields and not new first-stage seeds. No collar, dimension
threshold or extra state-smallness cap is used in this conversion. -/
theorem physical_packet_of_three_quadratic_responses
    {κ : Type*} [DecidableEq κ] [T2Space M]
    (blocks : PhysicalTransferBlocks ag)
    (smooth : ContMDiff IM IY ∞ Fstar) (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1)
    (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ)
    (book : 4*(16:ℝ) ≤ (blocks.block r).velocityPrice ∧
      4*16+(2:ℝ)^(blocks.block (r+1)).grade*(10*16^2) ≤ (blocks.block r).comparisonPrice) :
    let L := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ unit r sampling p windows
    let m := (blocks.block (r+1)).grade
    let h := L.amplitude
    let t := L.δ^3
    let solve := fun (i : Fin 4) (H : Tensor) (K : ℝ) (out : Set (QuarticWeight n M)) ↦
      QuarticComponentSolve L.chart L.obs i H L.reference m (Real.sqrt h) L.σ h L.δ K K out
    let quad := fun X₀ : M → Y ↦ solve 1 (source L.demand X₀) 5 univ
    ∀ A B C : QuarticWeight n M, solve 0 0 1 {A} →
      solve 1 (quarticSecondForcing L.demand A) 5 {B} →
      solve 2 (quarticThirdForcing A B) 5 {C} →
      quad (plus t A B C) → quad (reflected t A B C) → quad (axis t A C) →
      PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r
        (blockExponent r/8192) p := by
  intro L m h t solve quad A B C first second third pos mid neg
  obtain ⟨U,_,up⟩ := QuarticComponentSolve.exists_weight pos
  obtain ⟨V,_,vp⟩ := QuarticComponentSolve.exists_weight mid
  obtain ⟨W,_,wp⟩ := QuarticComponentSolve.exists_weight neg
  let P := answer t U V W
  let w := h^(blockExponent r+2*(blockExponent r/8192))
  have hp : 0 < h := L.positive
  have positive : 0 < w := Real.rpow_pos_of_pos hp _
  have fit : w ≤ L.δ :=
    Real.rpow_le_rpow_of_exponent_ge hp L.small (by
      change blockExponent r+2*sampling.β ≤ blockExponent r+2*(blockExponent r/8192)
      linarith only [sampling.fine_width])
  have dp : 0 < L.δ := positive.trans_le fit
  have pt : 0 < t := pow_pos dp _
  have sn : L.σ ≠ 0 := mul_ne_zero s.property.ne' hμ.ne'
  have ground : h ≤ L.δ^3 := by
    change h ≤ (h^(blockExponent r+2*sampling.β))^3
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le]
    exact (Real.rpow_one h).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hp L.small
      (by norm_num; linarith only [blockExponent_le r,sampling.fine_width]))
  obtain ⟨movement,accuracy⟩ := charges hp dp ground
  let fee := price t (budget h L.δ / h)
  let err := price t (energy h / h)
  let data : QuarticComponentData n idx 0 :=
    ⟨fun _ ↦ 0,fun _ _ _ ↦ 0,fun _ _ _ _ _ ↦ 0,fun _ _ ↦ fee,
      fun _ _ _ ↦ 0,fun _ _ _ ↦ err,fun _ _ _ _ ↦ 0⟩
  let modes : Fin 0 → QuarticModeField n M := fun j ↦ Fin.elim0 j
  let last := QuarticWeight.fromComponents data.wavelength P modes
  refine physicalQuarticPacketSolve_of_two_widths ag blocks c s hs g Fstar smooth μ hμ unit
    r sampling p windows A B C last book first second third ?_
  refine ⟨0,data,{P},fun _ j ↦ {modes j},?_,?_,?_,⟨P,rfl,?_⟩,?_⟩
  · rintro T ⟨P',member,X',_,eq⟩
    have same : P' = P := member
    subst P'
    have unique : X' = modes := funext fun j ↦ Fin.elim0 j
    subst X'
    exact eq
  · intro i z _
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change |Real.sqrt h|^4 * fee ≤ 5 * (h^(((3:ℝ)+1)/2-1/40)*w^(-3*(3:ℝ)/2))
    rw [show ((3:ℝ)+1)/2 = 2 by norm_num, show -3*(3:ℝ)/2 = -(9/2:ℝ) by norm_num]
    refine movement.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg hp.le _)) (by norm_num))
    rw [neg_div,Real.rpow_neg positive.le,Real.rpow_neg dp.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos positive _) (Real.rpow_le_rpow positive.le fit (by norm_num))
  · intro i z _ k _
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change |Real.sqrt h|^4 * err ≤ energy h
    exact accuracy
  · intro i z seen
    have inside : z ∈ (L.chart i).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale seen
    have he : L.chart i ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
    have ru := extract he inside dp hp sn L.smooth (up i z seen).some
    have rv := extract he inside dp hp sn L.smooth (vp i z seen).some
    have rw' := extract he inside dp hp sn L.smooth (wp i z seen).some
    have cap := combine_moves he inside pt dp ru.move rv.move rw'.move
    refine ⟨⟨cap.1,?_⟩,?_⟩
    · intro j hj
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le fit j)
        (norm_nonneg _)).trans (cap.2 j hj)
    intro k hk a d
    have r1 := ru.defect k hk a d
    have r2 := rv.defect k hk a d
    have r3 := rw'.defect k hk a d
    have total := jet pt (pow_nonneg dp.le k) r1.1 r2.1 r3.1 r1.2 r2.2 r3.2
    rw [← error_project pt L.demand A B C U V W] at total
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
    change Nonempty (QuarticComponentJet
      (error (L.chart i) a d (quarticFourthForcing A B C) L.reference P.field L.σ) z k w
      (err*(‖a‖*‖d‖)))
    refine ⟨⟨univ,isOpen_univ,mem_univ z,total.1.contDiffWithinAt,?_⟩⟩
    rw [iteratedFDerivWithin_of_isOpen k isOpen_univ (mem_univ z)]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le fit k)
      (norm_nonneg _)).trans (total.2.trans (le_of_eq ?_))
    unfold err price
    ring
  · intro _ _ _ j
    exact Fin.elim0 j

#print axioms projection
#print axioms physical_packet_of_three_quadratic_responses
end FourthPolarization
end CriticalEmbedding.Convergence
end

