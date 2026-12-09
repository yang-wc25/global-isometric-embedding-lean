import CriticalEmbedding.Convergence.PhysicalIntegerPacket

/-! Quantitative mixed returns at the two physical carrier widths. The
intermediate transport is the inhomogeneous forcing of the next return.
It cancels before taking absolute values in the final component ledger. -/

noncomputable section
open Function Set Manifold IsManifold Bundle Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing Endpoint

/-- At old width and at fine width the exit scale is no larger than the
fastest surviving carrier. The grade consequently costs no width loss. -/
theorem integerReturn_width_band {h a β : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ a)
    (hβ : 0 ≤ β) {w : ℝ} (label : w = h^a ∨ w = h^(a+2*β)) (grade : ℕ) :
    0 < h^(a+2*β) ∧ h^(a+2*β) ≤ w ∧ w ≤ 1 ∧
      integerModeWidthCost w (h^(a+2*β)) grade = 1 := by
  have band : h^(a+2*β) ≤ h^a := Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)
  have lower : 0 < h^(a+2*β) := Real.rpow_pos_of_pos hh _
  have bound : h^(a+2*β) ≤ w ∧ w ≤ 1 := by
    rcases label with rfl | rfl
    · exact ⟨band,Real.rpow_le_one hh.le h1 ha⟩
    · exact ⟨le_rfl,band.trans (Real.rpow_le_one hh.le h1 ha)⟩
  exact ⟨lower,bound.1,bound.2,integerModeWidthCost_of_le (lower.trans_le bound.1) bound.1 grade⟩

/-- The one-step price by itself cannot yield even the fourth-weight
error exponent. With unit determinant, ell=sqrt(w), and w=h^a its
transport is h^(a/2), whereas the extra gain needed at weight four is
h^(1/8). This is a comparison of the available numerical estimates. -/
theorem single_integerReturn_shortfall {h a : ℝ} (hh : 0 < h) (h1 : h < 1)
    (ha : a < 1/4) :
    h^(2+1/8 : ℝ) < h^2 * (h^a / h^(a/2)) := by
  have quotient : h^a / h^(a/2) = h^(a/2) := by
    rw [← Real.rpow_sub hh]
    congr 1
    ring
  rw [quotient,show h^2 = h^(2 : ℝ) by simp,← Real.rpow_add hh]
  exact Real.rpow_lt_rpow_of_exponent_gt hh h1 (by linarith)

/-- With L+1 applications, stage j reserves one derivative for each
later inhomogeneous call. N=g+1 in the integer solver. -/
def integerReturnGrade (m L : ℕ) (j : Fin (L+1)) : ℕ := m+2+(L-j.val)

theorem integerReturnGrade_source_orders (m L : ℕ) :
    integerReturnGrade m L 0 + 1 = m+3+L ∧ integerReturnGrade m L 0 + 2 = m+4+L ∧
    integerReturnGrade m L (Fin.last L) = m+2 ∧
    ∀ j : Fin L, integerReturnGrade m L j.succ + 1 = integerReturnGrade m L j.castSucc := by
  simp only [integerReturnGrade,Fin.val_zero,Fin.val_last,Fin.val_succ,Fin.val_castSucc]
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  intro j
  have := j.isLt
  omega

/-- All coefficients below are the precomputed factors of the actual
integer-solver constants. Only its incoming forcing size u varies. -/
def integerReturnRawValue (μ w Δ fast CT Cnor u : ℝ) : ℝ :=
  fast * (|μ| * w*(CT*u)+Cnor*u)/Δ

def integerReturnRawVelocity (μ w Δ fast CT Cnor u : ℝ) : ℝ :=
  fast * (|μ| * w*(CT*u)+Cnor*u)/(w*Δ)

def integerReturnRawError (w ell Δ modulated Ct u : ℝ) : ℝ :=
  modulated*w*(Ct*u)/(ell*Δ)

/-- Separate the fixed table of the actual C producer from T₀. This is
the strength, frame, Gram and inverse cost in its returned value, velocity
and ER. No bound on the resulting packet or its derivatives is assumed. -/
theorem integerReturn_raw_factorization
    (μ w ell Δ fast modulated powN gram frame strength inverse transport u : ℝ) :
    let Ctan := inverse*u
    let CT := powN*gram*Ctan
    let Cnor := powN*frame*(powN*strength*Ctan)
    let Ct := transport*u
    let U := powN*gram*inverse
    let V := powN*frame*(powN*strength*inverse)
    fast*(|μ| * w*CT+Cnor)/Δ = integerReturnRawValue μ w Δ fast U V u ∧
    fast*(|μ| * w*CT+Cnor)/(w*Δ) = integerReturnRawVelocity μ w Δ fast U V u ∧
    modulated*w*Ct/(ell*Δ) = integerReturnRawError w ell Δ modulated transport u := by
  dsimp only [integerReturnRawValue,integerReturnRawVelocity,integerReturnRawError]
  constructor
  · ring
  constructor <;> ring

theorem integerReturn_native_price {μ w δ Δ fast CT Cnor u : ℝ} (grade : ℕ)
    (hw : 0 < w) (hw1 : w ≤ 1) (hδ : δ ≤ w) (hΔ : 0 < Δ)
    (hfast : 0 ≤ fast) (hCT : 0 ≤ CT) (hCnor : 0 ≤ Cnor) (hu : 0 ≤ u) :
    integerModeNativePrice w δ grade (integerReturnRawValue μ w Δ fast CT Cnor u)
      (integerReturnRawVelocity μ w Δ fast CT Cnor u) = integerReturnRawVelocity μ w Δ fast CT Cnor u := by
  unfold integerModeNativePrice
  rw [integerModeWidthCost_of_le hw hδ,one_mul]
  apply max_eq_right
  unfold integerReturnRawValue integerReturnRawVelocity
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hw hΔ) (mul_le_of_le_one_left hΔ.le hw1)

/-- With determinant and width reserves, the true velocity lies below
the one-response v^(-3/2) factor. The comparison constant is fixed
by the determinant window and the raw source operator. -/
theorem integerReturn_raw_velocity_bound {μ w v Δ fast CT Cnor u c : ℝ}
    (hv : 0 < v) (hvw : v ≤ w) (hw1 : w ≤ 1) (hΔ : 0 < Δ)
    (hc : 0 ≤ c) (reserve : v^(1/2 : ℝ) ≤ c*Δ)
    (hfast : 0 ≤ fast) (hCT : 0 ≤ CT) (hCnor : 0 ≤ Cnor) (hu : 0 ≤ u) :
    integerReturnRawVelocity μ w Δ fast CT Cnor u ≤
      (fast*(|μ| * CT+Cnor)*c) * v^(-3/2 : ℝ) * u := by
  have hw := hv.trans_le hvw
  have num : fast*(|μ| * w*(CT*u)+Cnor*u) ≤ fast*(|μ| * CT+Cnor)*u := by
    have unit : |μ| * w ≤ |μ| := by simpa using mul_le_mul_of_nonneg_left hw1 (abs_nonneg μ)
    calc
      _ ≤ fast*(|μ| * (CT*u)+Cnor*u) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right unit (mul_nonneg hCT hu)) (le_refl (Cnor*u))) hfast
      _ = _ := by ring
  have inv : 1/(w*Δ) ≤ c*v^(-3/2 : ℝ) := by
    have land : v^(3/2 : ℝ) ≤ c*(w*Δ) := by
      rw [show (3/2 : ℝ) = 1/2+1 by norm_num,Real.rpow_add hv,Real.rpow_one]
      exact (mul_le_mul reserve hvw hv.le (mul_nonneg hc hΔ.le)).trans_eq (by ring)
    rw [show (-3/2 : ℝ) = -(3/2 : ℝ) by ring,Real.rpow_neg hv.le,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (mul_pos hw hΔ) (Real.rpow_pos_of_pos hv _)).2 (by simpa using land)
  unfold integerReturnRawVelocity
  calc
    _ = (fast*(|μ| * w*(CT*u)+Cnor*u)) * (1/(w*Δ)) := by ring
    _ ≤ (fast*(|μ| * CT+Cnor)*u) * (c*v^(-3/2 : ℝ)) :=
      mul_le_mul num inv (by positivity) (by positivity)
    _ = _ := by ring

/-- The old/fine scales and the determinant reserve give a slow gain
at each application on ell=sqrt(w). The exponent can be elected once
before the number of derivatives to be observed is specified. -/
theorem integerReturn_slow_gain {h p d g c Δ : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hΔ : 0 < Δ) (reserve : h^d ≤ c*Δ) (gap : g ≤ p/2-d) :
    h^p/(h^(p/2)*Δ) ≤ c*h^g := by
  have gain := Real.rpow_le_rpow_of_exponent_ge hh h1 gap
  have hdiv : h^(p/2)/Δ ≤ c*h^(p/2-d) := by
    rw [Real.rpow_sub hh]
    apply (div_le_iff₀ hΔ).2
    calc
      _ = (h^(p/2)/h^d)*h^d := by field_simp [ne_of_gt (Real.rpow_pos_of_pos hh d)]
      _ ≤ (h^(p/2)/h^d)*(c*Δ) := mul_le_mul_of_nonneg_left reserve (by positivity)
      _ = _ := by ring
  have hc : 0 ≤ c := by
    by_contra! neg
    exact (not_lt_of_ge ((Real.rpow_pos_of_pos hh d).le.trans reserve)) (mul_neg_of_neg_of_pos neg hΔ)
  calc
    _ = h^(p/2)/Δ := by
      have sq : h^p = h^(p/2) * h^(p/2) :=
        (congrArg (fun u : ℝ ↦ h^u) (show p=p/2+p/2 by ring)).trans (Real.rpow_add hh _ _)
      rw [sq]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hh (p/2))]
    _ ≤ _ := hdiv.trans (mul_le_mul_of_nonneg_left gain hc)

/-- Exact cancellation in a single Fourier label before pricing its
last scalar error. There is one final return even when L is zero. -/
theorem integerReturn_telescope {L : ℕ} (w : ℂ) (P R : Fin (L+1) → ℂ)
    (feedback : ∀ j : Fin L, P j.succ = -(w*R j.castSucc)) :
    ∑ j, (P j + w*R j) = P 0 + w*R (Fin.last L) := by
  rw [Finset.sum_add_distrib,Fin.sum_univ_succ P,Fin.sum_univ_castSucc (fun j ↦ w*R j)]
  simp_rw [feedback]
  rw [Finset.sum_neg_distrib]
  abel

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))

/-- Differentiate along the actual sum of the ambient positions. The proof
uses the two tangent slots of the metric, with the reference fixed. -/
private theorem integerReturn_metric_sum {J : Type*} (I : Finset J) (G : M → Y) (hG : ContMDiff IM IY ∞ G)
    (W : J → M → Y) (smooth : ∀ j, ContMDiff IM IY ∞ (W j)) (e : OpenPartialHomeomorph M X) (z a b : X) :
    let γ := fun (U : M → Y) (t : ℝ) ↦ quarticPacketComponent e a b
      (inducedMetric (I := IM) (fun x ↦ G x + t • U x)) z
    ContMDiff IM IY ∞ (∑ j ∈ I, W j) ∧ deriv (γ (∑ j ∈ I, W j)) 0 = ∑ j ∈ I, deriv (γ (W j)) 0 := by
  classical
  intro γ
  have add (U V : M → Y) (hu : ContMDiff IM IY ∞ U) (hv : ContMDiff IM IY ∞ V) :
      deriv (γ (U+V)) 0 = deriv (γ U) 0 + deriv (γ V) 0 := by
    dsimp only [γ,quarticPacketComponent,chartBilinCoefficient,materialTensorComponent]
    rw [deriv_actual_metric_path G (U+V) hG (hu.add hv),deriv_actual_metric_path G U hG hu,
      deriv_actual_metric_path G V hG hv]
    let x := e.symm z
    let p := inverseChartTangent e z a
    let q := inverseChartTangent e z b
    let D := actualVelocity (I := IM) G x
    change inner ℝ («D» p) (actualVelocity (I := IM) (U+V) x q) +
      inner ℝ (actualVelocity (I := IM) (U+V) x p) («D» q) = _
    have vel : actualVelocity (I := IM) (U+V) x = actualVelocity (I := IM) U x + actualVelocity (I := IM) V x :=
      ambientDerivative_add U V hu hv x
    rw [vel]
    change inner ℝ («D» p) (actualVelocity (I := IM) U x q + actualVelocity (I := IM) V x q) +
      inner ℝ (actualVelocity (I := IM) U x p + actualVelocity (I := IM) V x p) («D» q) =
      (inner ℝ («D» p) (actualVelocity (I := IM) U x q) + inner ℝ (actualVelocity (I := IM) U x p) («D» q)) +
      (inner ℝ («D» p) (actualVelocity (I := IM) V x q) + inner ℝ (actualVelocity (I := IM) V x p) («D» q))
    rw [inner_add_right,inner_add_left]
    ring
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contMDiff_const,?_⟩
    have fixedPath : γ (0 : M → Y) = fun _ ↦ quarticPacketComponent e a b (inducedMetric (I := IM) G) z := by
      funext t
      simp [γ]
    rw [fixedPath,deriv_const]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact ⟨(smooth j).add ih.1,(add _ _ (smooth j) ih.1).trans (congrArg (deriv (γ (W j)) 0 + ·) ih.2)⟩

/-- The finite sum of the actual global fields has the sum of their native
velocity budgets, including the unweighted value and first derivative. -/
theorem integerReturn_field_budget {J : Type*} (I : Finset J) (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target) (g : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (W : J → M → Y) (smooth : ∀ j, ContMDiff IM IY ∞ (W j)) (P : J → ℝ)
    (bound : ∀ j ∈ I, NativePacketBound e z g δ (W j) (P j)) :
    NativePacketBound e z g δ (∑ j ∈ I, W j) (∑ j ∈ I, P j) := by
  classical
  constructor
  · simp only [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj ↦ (bound j hj).1))
  · intro k hk
    have reg (j : J) : ContDiffWithinAt ℝ (k+1 : ℕ) (W j ∘ (e.symm : X → M)) e.target z :=
      (((smooth j).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn z hz).of_le (by simp)
    have reps : (∑ j ∈ I, W j) ∘ (e.symm : X → M) = ∑ j ∈ I, W j ∘ (e.symm : X → M) := by
      funext y
      simp only [comp_apply,Finset.sum_apply]
    rw [reps,iteratedFDerivWithin_sum_apply e.open_target.uniqueDiffOn hz (fun j _ ↦ reg j)]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hδ _)).trans
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ (bound j hj).2 k hk)

/-- Sum all responses of a fixed word before absolute values are taken.
The residual is the last LC transport. All intermediate complex terms
cancel on the same source chart for the actual finite sum of global
positions. The final regularity and jet table come from that last solve. -/
def combinedIntegerReturnSource {L m : ℕ} (G : M → Y) (hG : ContMDiff IM IY ∞ G)
    (e : OpenPartialHomeomorph M X) (Ω Z K : Set X) (μ w : ℝ) (carrier : X → ℂ)
    (principal : Fin (L+1) → X → X → X → ℂ) (CR CI : Fin (L+1) → X → X)
    (UR UI : Fin (L+1) → X → Y) (value velocity err : Fin (L+1) → ℝ)
    (packets : ∀ j, PlacedIntegerMode G e Ω Z K μ w (integerReturnGrade m L j)
      (value j) (velocity j) (err j) carrier (principal j) (integerPacketLC G e (CR j) (CI j)) (UR j) (UI j))
    (feedback : ∀ j : Fin L, ∀ y ∈ Ω, ∀ a b,
      principal j.succ a b y = -((w : ℂ)*integerPacketLC G e (CR j.castSucc) (CI j.castSucc) a b y)) :
    let WR := ∑ j, (packets j).mode.realField
    let WI := ∑ j, (packets j).mode.imagField
    PSigma fun hR : ContMDiff IM IY ∞ WR ↦ QuarticSourceMode e Ω G (⟨WR,WI,hR⟩ : QuarticModeField n M) μ w := by
  classical
  intro WR WI
  have smoothSum (I : Finset (Fin (L+1))) (U : Fin (L+1) → M → Y) (hU : ∀ j, ContMDiff IM IY ∞ (U j)) :
      ContMDiff IM IY ∞ (∑ j ∈ I, U j) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change ContMDiff IM IY ∞ (fun _ : M ↦ (0 : Y))
      exact contMDiff_const
    | @insert j S hj ih => simpa only [Finset.sum_insert hj] using (hU j).add ih
  have hR : ContMDiff IM IY ∞ WR := smoothSum Finset.univ _ (fun j ↦ (packets j).mode.realSmooth)
  let last := Fin.last L
  refine ⟨hR,QuarticSourceMode.of_leviCivita e Ω G ⟨WR,WI,hR⟩ μ w (CR last) (CI last)
    carrier (fun y a b ↦ principal 0 a b y) (packets last).transportRegular
    (fun y hy ↦ ((packets last).metric y hy 0 0).1) ?_⟩
  intro y hy a b γ
  have r := (integerReturn_metric_sum Finset.univ G hG (fun j ↦ (packets j).mode.realField)
    (fun j ↦ (packets j).mode.realSmooth) e y a b).2
  have im := (integerReturn_metric_sum Finset.univ G hG (fun j ↦ (packets j).mode.imagField)
    (fun j ↦ (packets j).imagSmooth) e y a b).2
  change deriv (γ WR) 0 = ∑ j, deriv (γ (packets j).mode.realField) 0 at r
  change deriv (γ WI) 0 = ∑ j, deriv (γ (packets j).mode.imagField) 0 at im
  change (carrier y)⁻¹ * (Complex.ofReal (deriv (γ WR : ℝ → ℝ) (0 : ℝ)) +
      Complex.I * Complex.ofReal (deriv (γ WI : ℝ → ℝ) (0 : ℝ))) =
    (μ : ℂ) * (principal 0 a b y + (w : ℂ)*integerPacketLC G e (CR last) (CI last) a b y)
  rw [r,im]
  push_cast
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  calc
    _ = ∑ j, (μ : ℂ) * (principal j a b y + (w : ℂ)*integerPacketLC G e (CR j) (CI j) a b y) :=
      Finset.sum_congr rfl (fun j _ ↦ ((packets j).metric y hy a b).2)
    _ = _ := by
      rw [← Finset.mul_sum,integerReturn_telescope (w : ℂ) (fun j ↦ principal j a b y)
        (fun j ↦ integerPacketLC G e (CR j) (CI j) a b y) (fun j ↦ feedback j y hy a b)]

/-- The sum is a genuinely placed mode: global support and both placements
are the actual finite sums. Its sampling fee can be transported to any
new width by using each constituent at w and retaining only the common
output order. Its effective forcing is the first principal, and the
scalar error and its fee are precisely those of the final correction. -/
def combinedPlacedIntegerReturn {L m : ℕ} (G : M → Y) (hG : ContMDiff IM IY ∞ G)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (Ω Z K : Set X) (closed : IsClosed (e.symm '' K)) (samples : Z ⊆ e.target)
    (μ w : ℝ) (hw : 0 < w) (carrier : X → ℂ)
    (principal : Fin (L+1) → X → X → X → ℂ) (CR CI : Fin (L+1) → X → X)
    (UR UI : Fin (L+1) → X → Y) (value velocity err : Fin (L+1) → ℝ)
    (valVel : ∀ j, value j ≤ velocity j) (velNonneg : ∀ j, 0 ≤ velocity j)
    (packets : ∀ j, PlacedIntegerMode G e Ω Z K μ w (integerReturnGrade m L j)
      (value j) (velocity j) (err j) carrier (principal j) (integerPacketLC G e (CR j) (CI j)) (UR j) (UI j))
    (feedback : ∀ j : Fin L, ∀ y ∈ Ω, ∀ a b,
      principal j.succ a b y = -((w : ℂ)*integerPacketLC G e (CR j.castSucc) (CI j.castSucc) a b y)) :
    let last := Fin.last L
    PlacedIntegerMode G e Ω Z K μ w (m+2) (∑ j, velocity j) (∑ j, velocity j) (err last)
      carrier (principal 0) (integerPacketLC G e (CR last) (CI last)) (∑ j, UR j) (∑ j, UI j) := by
  classical
  intro last
  let R (j : Fin (L+1)) := (packets j).mode.realField
  let I (j : Fin (L+1)) := (packets j).mode.imagField
  let assembled := combinedIntegerReturnSource G hG e Ω Z K μ w carrier principal CR CI UR UI
    value velocity err packets feedback
  let V : QuarticModeField n M := ⟨∑ j, R j,∑ j, I j,assembled.1⟩
  have support (W : Fin (L+1) → M → Y) (hs : ∀ j, tsupport (W j) ⊆ e.symm '' K) :
      tsupport (∑ j, W j) ⊆ e.symm '' K := by
    apply closure_minimal _ closed
    intro x hx
    by_contra out
    apply hx
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_contra hn
      exact out (hs j (subset_tsupport (W j) hn))
  have placement (W : Fin (L+1) → M → Y) (U : Fin (L+1) → X → Y)
      (placed : ∀ j, W j = e.source.indicator (Ω.indicator (U j) ∘ (e : M → X))) :
      (∑ j, W j) = e.source.indicator (Ω.indicator (∑ j, U j) ∘ (e : M → X)) := by
    funext x
    by_cases h : x ∈ e.source <;> by_cases b : e x ∈ Ω <;>
      simp [Finset.sum_apply,placed,h,b]
  have lastGrade : integerReturnGrade m L last = m+2 := by simp [integerReturnGrade,last]
  refine ⟨V,placement R UR (fun j ↦ (packets j).realPlacement),placement I UI (fun j ↦ (packets j).imagPlacement),
    (integerReturn_metric_sum Finset.univ G hG I (fun j ↦ (packets j).imagSmooth) e 0 0 0).1,
    support R (fun j ↦ (packets j).realSupport),support I (fun j ↦ (packets j).imagSupport),?_,
    (packets last).transportRegular,?_,?_⟩
  · intro δ hδ z hz
    let W := integerModeWidthCost w δ (m+2)
    have width : 1 ≤ W := (one_le_pow₀ (le_max_left 1 (δ/w)))
    have sumVel : 0 ≤ ∑ j, velocity j := Finset.sum_nonneg (fun j _ ↦ velNonneg j)
    have price : integerModeNativePrice w δ (m+2) (∑ j, velocity j) (∑ j, velocity j) =
        ∑ j, W*velocity j := by
      unfold integerModeNativePrice
      change max _ (W*_) = _
      rw [max_eq_right (by simpa using mul_le_mul_of_nonneg_right width sumVel),Finset.mul_sum]
    rw [price]
    have repr (j : Fin (L+1)) (F : M → Y) (base : NativePacketBound e z (integerReturnGrade m L j) w F
        (integerModeNativePrice w w (integerReturnGrade m L j) (value j) (velocity j))) :
        NativePacketBound e z (m+2) δ F (W*velocity j) := by
      rw [integerModeNativePrice,integerModeWidthCost_of_le hw le_rfl,one_mul,max_eq_right (valVel j)] at base
      refine ⟨base.1.trans (by simpa using mul_le_mul_of_nonneg_right width (velNonneg j)),?_⟩
      intro q hq
      exact integerMode_change_width hw hδ (norm_nonneg _) hq
        (base.2 q (by dsimp [integerReturnGrade]; omega))
    exact ⟨integerReturn_field_budget Finset.univ e he z (samples hz) _ δ hδ R (fun j ↦ (packets j).mode.realSmooth)
        (fun j ↦ W*velocity j) (fun j _ ↦ repr j _ ((packets j).sampled w hw.le z hz).1),
      integerReturn_field_budget Finset.univ e he z (samples hz) _ δ hδ I (fun j ↦ (packets j).imagSmooth)
        (fun j ↦ W*velocity j) (fun j _ ↦ repr j _ ((packets j).sampled w hw.le z hz).2)⟩
  · intro δ hδ a b q hq z hz
    have bound := (packets last).transportBound δ hδ a b q (hq.trans lastGrade.ge) z hz
    simpa only [lastGrade] using bound
  · intro y hy a b
    exact ⟨((packets last).metric y hy a b).1,assembled.2.metric y hy a b⟩

/-- The next unmodulated real or imaginary row is minus w times the
previous slow LC. Differentiating this actual feedback costs one input
derivative in the solve, but multiplying the returned row costs only w. -/
theorem integerFeedback_slow_row {Ω : Set X} (openΩ : IsOpen Ω) {z : X} (hz : z ∈ Ω)
    (next slow : X → ℝ) (smooth : ContDiffOn ℝ ∞ slow Ω) {w ell Δ Ct u : ℝ}
    (hw : 0 ≤ w) (hell : 0 ≤ ell) (p : ℕ)
    (eq : EqOn next (fun y ↦ (-w) • slow y) Ω)
    (paid : ell^p * ‖iteratedFDeriv ℝ p slow z‖ ≤ Ct*u/(ell*Δ)) :
    ell^p * ‖iteratedFDeriv ℝ p next z‖ ≤ Ct*(w/(ell*Δ))*u := by
  have same := Filter.eventuallyEq_of_mem (openΩ.mem_nhds hz) eq
  have regular : ContDiffAt ℝ p slow z := (smooth.contDiffAt (openΩ.mem_nhds hz)).of_le (by simp)
  rw [(same.iteratedFDeriv ℝ p).eq_of_nhds,iteratedFDeriv_const_smul_apply' (a := -w) regular,norm_smul,
    Real.norm_eq_abs,abs_neg,abs_of_nonneg hw]
  calc
    _ = w * (ell^p * ‖iteratedFDeriv ℝ p slow z‖) := by ring
    _ ≤ w * (Ct*u/(ell*Δ)) := mul_le_mul_of_nonneg_left paid hw
    _ = _ := by ring

/-- Each intermediate source is the slow row of its predecessor. The
numeric recursion uses the one-step slow operator price, without any
absolute sum of intermediate ER terms. -/
theorem integerReturn_recursive_charge {L : ℕ} (u : ℕ → ℝ) {gain : ℝ} (hg : 0 ≤ gain)
    (step : ∀ j < L, u (j+1) ≤ gain*u j) :
    ∀ j ≤ L, u j ≤ gain^j * u 0 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    calc
      _ ≤ gain*u j := step j (by omega)
      _ ≤ gain*(gain^j*u 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hg
      _ = _ := by ring

/-- Every late derivative order has its own fixed operator constants.
If the slow gain is small then all actual positions may be added in
absolute value through the chosen depth. The last transport alone
gains all L+1 powers. -/
theorem integerReturn_finite_price {L : ℕ} (u : ℕ → ℝ)
    {μ w ell Δ v fast CT Cnor modulated Ct cD cG h g : ℝ}
    (hh : 0 < h) (hv : 0 < v) (hvw : v ≤ w) (hw1 : w ≤ 1) (hell : 0 < ell) (hΔ : 0 < Δ)
    (hfast : 0 ≤ fast) (hCT : 0 ≤ CT) (hCnor : 0 ≤ Cnor) (hmod : 0 ≤ modulated) (hCt : 0 ≤ Ct)
    (hcD : 0 ≤ cD) (det : v^(1/2 : ℝ) ≤ cD*Δ) (hcG : 0 ≤ cG)
    (slow : w/(ell*Δ) ≤ cG*h^g) (small : Ct*(cG*h^g) ≤ 1)
    (hu : ∀ j, 0 ≤ u j) (step : ∀ j < L, u (j+1) ≤ (Ct*(w/(ell*Δ)))*u j) :
    (∑ j ∈ Finset.range (L+1), integerReturnRawVelocity μ w Δ fast CT Cnor (u j)) ≤
      ((L+1 : ℕ) : ℝ) * (fast*(|μ| * CT+Cnor)*cD) * v^(-3/2 : ℝ) * u 0 ∧
    integerReturnRawError w ell Δ modulated Ct (u L) ≤
      (modulated*(Ct*cG)^(L+1)) * h^(g*((L+1 : ℕ) : ℝ)) * u 0 := by
  let gain := Ct*(w/(ell*Δ))
  have nonneg : 0 ≤ gain := mul_nonneg hCt (div_nonneg (hv.le.trans hvw) (mul_nonneg hell.le hΔ.le))
  have limitGain : gain ≤ (Ct*cG)*h^g := (mul_le_mul_of_nonneg_left slow hCt).trans_eq (by ring)
  have gain1 : gain ≤ 1 := (mul_le_mul_of_nonneg_left slow hCt).trans small
  have charge := integerReturn_recursive_charge u nonneg step
  constructor
  · calc
      _ ≤ ∑ _j ∈ Finset.range (L+1), (fast*(|μ| * CT+Cnor)*cD)*v^(-3/2 : ℝ)*u 0 := by
        apply Finset.sum_le_sum
        intro j hj
        have uj := (charge j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans
          (show gain^j*u 0 ≤ u 0 by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ nonneg gain1) (hu 0))
        exact (integerReturn_raw_velocity_bound hv hvw hw1 hΔ hcD det hfast hCT hCnor (hu j)).trans
          (mul_le_mul_of_nonneg_left uj (by positivity))
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  · calc
      _ = modulated*(gain*u L) := by dsimp [integerReturnRawError,gain]; ring
      _ ≤ modulated*(gain*(gain^L*u 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (charge L le_rfl) nonneg) hmod
      _ = modulated*gain^(L+1)*u 0 := by ring
      _ ≤ modulated*((Ct*cG)*h^g)^(L+1)*u 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg limitGain _) hmod) (hu 0)
      _ = _ := by rw [mul_pow,← Real.rpow_natCast (h^g) (L+1),← Real.rpow_mul hh.le]; ring

/-- The strict determinant and old/fine source-width bands are compatible.
For ell=sqrt(w) and either surviving label, the same scalar majorant is
valid at every grade. The positive margin fixes the depth independently
of the output derivative order. -/
theorem integerReturn_paper_windows {h a β d g c Δ : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (ha : 0 ≤ a) (hβ : 0 ≤ β) (hΔ : 0 < Δ)
    (det : h^d ≤ c*Δ) (gap : g ≤ a/2-d) (half : d ≤ (a+2*β)/2)
    {p : ℝ} (label : p = a ∨ p = a+2*β) :
    let v := h^(a+2*β)
    let w := h^p
    let ell := h^(p/2)
    v ≤ w ∧ w ≤ 1 ∧ v^(1/2 : ℝ) ≤ c*Δ ∧ w/(ell*Δ) ≤ c*h^g := by
  intro v w ell
  have hp : a ≤ p := by rcases label with rfl | rfl <;> linarith
  have hp' : p ≤ a+2*β := by rcases label with rfl | rfl <;> linarith
  refine ⟨Real.rpow_le_rpow_of_exponent_ge hh h1 hp',Real.rpow_le_one hh.le h1 (ha.trans hp),?_,
    integerReturn_slow_gain hh h1 hΔ det (by linarith)⟩
  change (h^(a+2*β))^(1/2 : ℝ) ≤ c*Δ
  rw [← Real.rpow_mul hh.le]
  exact (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)).trans det

/-- Products of two previously installed velocity coefficients give
the source amplitude of a nonlinear node before its next inversion.
Two input indices r,s create the coefficient of index r+s+1. -/
theorem integerReturn_forcing_product {v h A B x y loss₁ loss₂ : ℝ} (hv : 0 < v) (hh : 0 < h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hy : 0 ≤ y) (r s : ℕ)
    (left : x ≤ A*h^(-loss₁)*v^(-3*(r : ℝ)/2))
    (right : y ≤ B*h^(-loss₂)*v^(-3*(s : ℝ)/2)) :
    x*y ≤ (A*B)*h^(-(loss₁+loss₂))*v^(-3*((r+s : ℕ) : ℝ)/2) := by
  apply (mul_le_mul left right hy (by positivity)).trans_eq
  rw [Nat.cast_add,show -(loss₁+loss₂) = -loss₁ + -loss₂ by ring,Real.rpow_add hh,
    show -3*((r : ℝ)+(s : ℝ))/2 = -3*(r : ℝ)/2 + -3*(s : ℝ)/2 by ring,Real.rpow_add hv]
  ring

/-- Pay for the active local labels with the actual overlap count, separate
from the loss of the already formed source tensor. -/
theorem integerReturn_active_forcing {J : Type*} (I : Finset J) (u : J → ℝ)
    {h v B C count loss : ℝ} (hh : 0 < h) (hv : 0 < v) (hB : 0 ≤ B) (r : ℕ)
    (many : (I.card : ℝ) ≤ C*h^(-count))
    (raw : ∀ j ∈ I, u j ≤ B*h^(-loss)*v^(-3*(r : ℝ)/2)) :
    (∑ j ∈ I, u j) ≤ (C*B)*h^(-(count+loss))*v^(-3*(r : ℝ)/2) := by
  calc
    _ ≤ ∑ _j ∈ I, B*h^(-loss)*v^(-3*(r : ℝ)/2) := Finset.sum_le_sum raw
    _ = (I.card : ℝ)*(B*h^(-loss)*v^(-3*(r : ℝ)/2)) := by simp [nsmul_eq_mul]
    _ ≤ (C*h^(-count))*(B*h^(-loss)*v^(-3*(r : ℝ)/2)) := mul_le_mul_of_nonneg_right many (by positivity)
    _ = _ := by rw [show -(count+loss) = -count + -loss by ring,Real.rpow_add hh]; ring

/-- Sum the component prices of the exact mixed-return ledger. Positions
are added over *all* applications; scalar errors are added over labels but
only at the last application of each label. Width and grade may differ
among labels and the grades may differ at every application. -/
theorem integerReturn_component_fees {J : Type*} (I : Finset J) (L m k : ℕ)
    (grade : J → ℕ → ℕ) (w ell Δ : J → ℝ) (u : J → ℕ → ℝ)
    {T μ v fast CT Cnor modulated Ct cD cG h g : ℝ}
    (hT : 0 ≤ T) (hh : 0 < h) (hv : 0 < v) (hfast : 0 ≤ fast) (hCT : 0 ≤ CT) (hCnor : 0 ≤ Cnor)
    (hmod : 0 ≤ modulated) (hCt : 0 ≤ Ct) (hcD : 0 ≤ cD) (hcG : 0 ≤ cG)
    (small : Ct*(cG*h^g) ≤ 1) (hu : ∀ j ∈ I, ∀ l, 0 ≤ u j l)
    (band : ∀ j ∈ I, v ≤ w j ∧ w j ≤ 1 ∧ 0 < ell j ∧ 0 < Δ j ∧
      v^(1/2 : ℝ) ≤ cD*Δ j ∧ w j/(ell j*Δ j) ≤ cG*h^g)
    (next : ∀ j ∈ I, ∀ l < L, u j (l+1) ≤ (Ct*(w j/(ell j*Δ j)))*u j l) :
    let pos := packetTransitionPrice T (m+2)
    let tensorCost := packetTransportPrice T k
    let movement := fun j l ↦ integerModeNativePrice (w j) v (grade j l)
      (integerReturnRawValue μ (w j) (Δ j) fast CT Cnor (u j l))
      (integerReturnRawVelocity μ (w j) (Δ j) fast CT Cnor (u j l))
    let tail := fun j ↦ integerModeWidthCost (w j) v (grade j L) *
      integerReturnRawError (w j) (ell j) (Δ j) modulated Ct (u j L)
    let K := pos * ((L+1 : ℕ) : ℝ) * (fast*(|μ| * CT+Cnor)*cD)
    let E₀ := tensorCost * (modulated*(Ct*cG)^(L+1))
    (∑ j ∈ I, pos * ∑ l ∈ Finset.range (L+1), movement j l) ≤
      K * v^(-3/2 : ℝ) * (∑ j ∈ I, u j 0) ∧
    (∑ j ∈ I, tensorCost * tail j) ≤ E₀ * h^(g*((L+1 : ℕ) : ℝ)) * (∑ j ∈ I, u j 0) := by
  classical
  intro pos tensorCost movement tail K E₀
  have hp : 0 ≤ pos := by dsimp [pos,packetTransitionPrice]; positivity
  have ht : 0 ≤ tensorCost := by dsimp [tensorCost,packetTransportPrice]; positivity
  have prices (j : J) (hj : j ∈ I) :
      pos*(∑ l ∈ Finset.range (L+1), movement j l) ≤ K*v^(-3/2 : ℝ)*u j 0 ∧
      tensorCost*tail j ≤ E₀*h^(g*((L+1 : ℕ) : ℝ))*u j 0 := by
    obtain ⟨hvw,hw1,he,hd,det,slow⟩ := band j hj
    have bound := integerReturn_finite_price (μ := μ) (u j) hh hv hvw hw1 he hd hfast hCT hCnor hmod hCt hcD
      det hcG slow small (hu j hj) (next j hj)
    have eq (l : ℕ) : movement j l = integerReturnRawVelocity μ (w j) (Δ j) fast CT Cnor (u j l) :=
      integerReturn_native_price (grade j l) (hv.trans_le hvw) hw1 hvw hd hfast hCT hCnor (hu j hj l)
    constructor
    · simp_rw [eq]
      exact (mul_le_mul_of_nonneg_left bound.1 hp).trans_eq (by dsimp [K]; ring)
    · dsimp only [tail]
      rw [integerModeWidthCost_of_le (hv.trans_le hvw) hvw,one_mul]
      exact (mul_le_mul_of_nonneg_left bound.2 ht).trans_eq (by dsimp [E₀]; ring)
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ (prices j hj).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ (prices j hj).2

/-- Final purchase for a response at coefficient index r+1. The initial
forcing comes from the lower products at index r. Its loss also includes
the finite local count. At every mixed weight the same available three
powers of residual gain suffice. -/
theorem integerReturn_quartic_purchase {h A g B K E₀ S velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1/100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1/40) (depth : 3 ≤ g*((L+1 : ℕ) : ℝ)) :
    let v := h^A
    let i := r+1
    S ≤ B*h^(-loss)*v^(-3*(r : ℝ)/2) →
    velocity ≤ K*v^(-3/2 : ℝ)*S →
    error ≤ E₀*h^(g*((L+1 : ℕ) : ℝ))*S →
    (Real.sqrt h)^(i+1)*velocity ≤ (K*B) * (h^(((i : ℝ)+1)/2-1/40)*v^(-3*(i : ℝ)/2)) ∧
    (Real.sqrt h)^(i+1)*error ≤ (E₀*B)*h^(2+1/8 : ℝ) := by
  intro v i raw movement last
  have hv : 0 < v := Real.rpow_pos_of_pos hh _
  have ti : (Real.sqrt h)^(i+1) = h^(((i : ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (h^(1/2 : ℝ)) (i+1),← Real.rpow_mul hh.le]
    push_cast
    congr 1
    ring
  rw [ti]
  have hi : (i : ℝ) = (r : ℝ)+1 := by simp [i]
  have hpow : 0 ≤ h^(((i : ℝ)+1)/2) := (Real.rpow_pos_of_pos hh _).le
  constructor
  · apply (mul_le_mul_of_nonneg_left
      (movement.trans (mul_le_mul_of_nonneg_left raw (by positivity))) hpow).trans
    have pv : v^(-3/2 : ℝ)*v^(-3*(r : ℝ)/2) = v^(-3*(i : ℝ)/2) := by
      rw [← Real.rpow_add hv,hi]
      congr 1
      ring
    calc
      _ = (K*B)*(h^(((i : ℝ)+1)/2)*h^(-loss))*(v^(-3/2 : ℝ)*v^(-3*(r : ℝ)/2)) := by ring
      _ ≤ (K*B)*h^(((i : ℝ)+1)/2-1/40)*v^(-3*(i : ℝ)/2) := by
        rw [pv,← Real.rpow_add hh]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith)) (mul_nonneg hK hB)) (by positivity)
      _ = _ := by ring
  · apply (mul_le_mul_of_nonneg_left
      (last.trans (mul_le_mul_of_nonneg_left raw (by positivity))) hpow).trans
    have exp : 2+1/8 ≤ ((i : ℝ)+1)/2+g*((L+1 : ℕ) : ℝ)-loss+A*(-3*(r : ℝ)/2) := by
      have rr : (r : ℝ) ≤ 2 := by exact_mod_cast hr
      have ar : A*(r : ℝ) ≤ (1/100 : ℝ)*2 := mul_le_mul smallA rr (Nat.cast_nonneg _) (by norm_num)
      rw [hi]
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    change _ ≤ (E₀*B)*h^(2+1/8 : ℝ)
    calc
      _ = (E₀*B) * h^(((i : ℝ)+1)/2+g*((L+1 : ℕ) : ℝ)-loss+A*(-3*(r : ℝ)/2)) := by
        let p := ((i : ℝ)+1)/2
        let q := g*((L+1 : ℕ) : ℝ)
        let t := -3*(r : ℝ)/2
        change h^p * (E₀*h^q*(B*h^(-loss)*(h^A)^t)) = (E₀*B)*h^(p+q-loss+A*t)
        rw [Real.rpow_add hh (p+q-loss) (A*t),Real.rpow_sub hh (p+q) loss,Real.rpow_add hh p q,
          Real.rpow_mul hh.le A t,Real.rpow_neg hh.le loss]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1 exp) (mul_nonneg hE hB)

/-- The finite return depth is fixed by the gain gap before the late output
grade is chosen. A gain at least three quarters of the elected lower
margin then supplies the three powers used above. -/
theorem exists_integerReturn_depth {g₀ : ℝ} (positive : 0 < g₀) :
    ∃ L : ℕ, 4 < ((L+1 : ℕ) : ℝ)*g₀ ∧
      ∀ g : ℝ, 3*g₀/4 ≤ g → 3 ≤ g*((L+1 : ℕ) : ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4/g₀)
  have reserve : 4 < (L : ℝ)*g₀ := (div_lt_iff₀ positive).mp hL
  refine ⟨L,by push_cast; linarith,?_⟩
  intro g hg
  have step := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) (L+1))
  push_cast at step ⊢
  nlinarith

/-- The fixed return-operator constant is absorbed by choosing the input
threshold once for this grade. -/
theorem integerReturn_gain_near_zero (C : ℝ) {g : ℝ} (positive : 0 < g) :
    ∀ᶠ h : ℝ in 𝓝 0, C*h^g ≤ 1 := by
  have conv : Tendsto (fun h : ℝ ↦ C*h^g) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).rpow_const_nhds_zero positive).const_mul C
  exact (conv.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)).mono (fun _ h ↦ h.le)

end CriticalEmbedding.Convergence
end

