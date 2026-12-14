import CriticalEmbedding.Feedback.HistoryContinuumPrice
import CriticalEmbedding.Feedback.HistoryUniformWindow
import CriticalEmbedding.Feedback.PhysicalSelectedPrice
import CriticalEmbedding.Feedback.StencilOrder

/-! Use the purchased representatives of the triangular history on the
original physical family. The same densities, window, stress, radii and
table enter the estimate of the physical mean. A single extra derivative
pays Taylor remainders through the requested observer order. -/

noncomputable section
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical NNReal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.Feedback CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev valueMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev valueMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev valueMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] valueMapNorm valueMapSeminorm valueMapSpace

private abbrev valueMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev valueMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := valueMapNorm A B
  infer_instance

attribute [local instance 2300] valueMapOpNorm valueMapTopology

private abbrev valueDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] valueDualSeminorm

private abbrev valueFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev valueFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] valueFormNorm valueFormSeminorm

private abbrev valueFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] valueFormSpace

namespace SpatialGaussianFamily
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]



/-- The fee per signed grade, independent of the actual label set and
the Gaussian family. A higher purchase depth does not change the
derivative order used to evaluate this fee. -/
def continuumHistoryFee (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate joint R mass C : ℝ) (hc : 0 < rate)
    (price : ℕ → ℝ) (degree m N : ℕ) (j : Fin (degree+1)) : ℝ :=
  let q := degree-j.val
  let D₀ := mass*(|C| * R+(2:ℝ)^(m+(q+1))*R*price j.val)
  continuumGradeFee tensor rate (max (max 1 D₀) joint) mass hc m q N

theorem continuum_history_fee_nonneg (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate joint R mass C : ℝ) (hc : 0 < rate) (hm : 0 ≤ mass)
    (price : ℕ → ℝ) (degree m N : ℕ) (j : Fin (degree+1)) :
    0 ≤ continuumHistoryFee tensor rate joint R mass C hc price degree m N j :=
  continuum_grade_nonneg _ _ _ _ _ (zero_le_one.trans
    ((le_max_left _ _).trans (le_max_left _ _))) hm _ _ _

#print axioms continuum_history_fee_nonneg

/-- A coefficient for the whole band, prior to the numerical amplitude
and all data of the realized physical table. -/
def bandContinuumFee (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate joint R mass C : ℝ) (hc : 0 < rate)
    (price : ℕ → ℝ) (degree m N count : ℕ) (maskFee : ℝ) : ℝ :=
  let fee := continuumHistoryFee tensor rate joint R mass C hc price degree m N
  let read := normalMeanStressReader tensor
  2*((2:ℝ)^m*maskFee*(‖read‖*((count:ℝ)*∑ j,fee j)))

theorem band_continuum_fee_nonneg (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (rate joint R mass C : ℝ) (hc : 0 < rate) (hm : 0 ≤ mass)
    (price : ℕ → ℝ) (degree m N count : ℕ) (maskFee : ℝ) (hn : 0 ≤ maskFee) :
    0 ≤ bandContinuumFee tensor rate joint R mass C hc price degree m N count maskFee := by
  have sum := Finset.sum_nonneg (s:=Finset.univ) (fun j _ =>
    continuum_history_fee_nonneg tensor rate joint R mass C hc hm price degree m N j)
  dsimp only [bandContinuumFee]
  positivity

theorem continuum_band_gain {stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {q degree N : ℕ}
    (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    (long : q ≤ degree+1) (far : q ≤ N)
    {h : ℝ} (hp : 0 < h) (tiny : h ≤ 1)
    (i : Fin levels) (v d : Pos) (prior : (v:ℝ) = bandWidth par levels h i.val)
    (width : (d:ℝ) = bandWidth par levels h (i.val+1)) :
    (d:ℝ)/(v:ℝ) ≤ 1 ∧
      ((d:ℝ)/(v:ℝ))^(degree+1)+(h^par.β)^N ≤ 2*h^(blockExponent stage/640) := by
  have st := (band_step par pos hp tiny i.val).2.2.2.2.2
  have ratio : (d:ℝ)/(v:ℝ) = h^stepExponent par levels := by
    apply (div_eq_iff v.property.ne').mpr
    rw [width,prior,st,mul_comm]
  have sep := (band_range par pos hp tiny (i.val+1) i.isLt).2.2.2
  have pwr (x : ℝ) (px : 0 ≤ x) (fit : x ≤ h^stepExponent par levels) (k : ℕ) (hk : q ≤ k) :
      x^k ≤ h^(blockExponent stage/640) := by
    simpa only [one_pow,one_mul] using
      (stencil_power par pos order hp tiny px (B:=1) (by rwa [one_mul]) hk)
  refine ⟨ratio.trans_le (Real.rpow_le_one hp.le tiny (step_range par pos).1.le),?_⟩
  rw [two_mul]
  exact add_le_add (pwr _ (div_nonneg d.property.le v.property.le) ratio.le _ long)
    (pwr _ (Real.rpow_pos_of_pos hp _).le sep _ far)

#print axioms band_continuum_fee_nonneg
#print axioms continuum_band_gain

private theorem narrow_continuum_jet {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p m : ℕ} {v : Pos} {W : Set X} {f : X → Y} {R : ℝ}
    (h : ForcingJet m v W W f R) (le : p ≤ m) : ForcingJet p v W W f R :=
  ⟨h.smooth,h.smooth.of_le (by simp),h.budget.2.1,fun k hk => h.budget.2.2 k (hk.trans le)⟩

variable {k : ℕ} {«ι» M I P : Type*} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
local notation "Cov" => StrongDual ℝ S
local notation "Z" => P × (ℝ × X)
local notation "O" => «D».domain

variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator


/-- The weighted continuum error for the same history that was bought
before choosing the positive width. The lower angular law, labels and
menu data are never changed. No bound on a remainder or a higher
Gaussian derivative is an input. -/
theorem continuum_history
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : «D».stress = tensor)
    (degree m N depth count : ℕ) (fit : m+1+degree ≤ depth) (size : Fintype.card I ≤ count)
    (v w d : Pos) (small : (v:ℝ) ≤ 1) (narrow : (d:ℝ)/(v:ℝ) ≤ 1)
    (ρ : ℝ) (radius : ∀ a, G.radius a d = ρ) (hr : ρ ∈ Ioc (0:ℝ) 1)
    (flight : (d:ℝ)*(2/ρ) ≤ (w:ℝ)) (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (centre : X) (inner : «D».support ⊆ closedBall centre (8*(w:ℝ)))
    (outer : closedBall centre (16*(w:ℝ)) ⊆ O)
    (rate joint R mass : ℝ) (hc : 0 < rate)
    (unit : ∀ a, G.Coefficients a unitIntensity)
    (tube : ∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' O)
    (density : I → ℝ) (fixed : ∀ a, (unit a).density = fun _ => density a)
    (cost : ∀ a, |density a| ≤ mass) (law : G.law₀.real univ ≤ mass)
    (transport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (offset : ∀ a, ForcingJet depth v O O (geo a).offset R)
    (response : ∀ a, ForcingJet depth v O O (geo a).response R)
    (l : ∀ a, Fin (G.menu a).size) (single : ∀ a, (G.menu a).size = 1)
    (cut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : ∀ a, (G.menu a).coordinate = (groundParameterMenu n rate joint hc).coordinate)
    (grade : ∀ a, (G.menu a).grade = fun _ => 0)
    (powers : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (germ : ∀ a, ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ O, ∀ᶠ p in 𝓝 (θ.val,(s,x)),
      ((unit a).raw p).width = p.2.1 ∧ ((unit a).raw p).weight = 1)
    (shape : ∀ a, WeightedJetBound depth v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ O}
      (flightRawShape (l a) (unit a).raw) joint)
    (floor : ∀ a, ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X,
      rate*‖y‖^2 ≤ ((unit a).raw (θ.val,(s,x))).damping y y)
    (H : ℕ → X → Cov) (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : O), H j z.val = (history j).1 z) (price : ℕ → ℝ)
    (bought : ∀ j ≤ depth, ForcingJet (depth-j) v O O ((v:ℝ)^j • H j) (price j))
    (positive : ∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (χ : X → ℝ) {maskFee : ℝ} (mask : ForcingJet m d O O χ maskFee)
    (off : ∀ z ∈ O, z ∉ «D».support → χ z = 0) :
    let read := normalMeanStressReader tensor
    let diff := polynomialNormalDifference «D» A (G.table pol) T C d degree
    let approx := fun x => χ x • read («D».readGlobalMeanTensor T x + diff x)
    let actual := fun x => χ x • G.historyMean pol T C degree d x
    let fee := continuumHistoryFee tensor rate joint R mass C hc price degree m N
    let budget := ((count:ℝ)*∑ j,fee j)*(((d:ℝ)/(v:ℝ))^(degree+1)+ρ^N)
    ForcingJet m d O «D».support (approx - actual) ((2:ℝ)^m*maskFee*(‖read‖*budget)) := by
  subst tensor
  intro read diff approx actual fee budget
  let W := ball centre (10*(w:ℝ))
  have cover : «D».support ⊆ W := by
    intro z hz
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (inner hz))
      (by linarith only [w.property]))
  have inside : W ⊆ O := by
    intro x hx
    exact outer (Metric.mem_closedBall.mpr (le_trans (Metric.mem_ball.mp hx).le
      (by linarith only [w.property])))
  have hm : 0 ≤ mass := measureReal_nonneg.trans law
  have nn : ∀ j, 0 ≤ fee j :=
    continuum_history_fee_nonneg «D».stress rate joint R mass C hc hm price degree m N
  refine G.paid_history_window pol T C degree «D».stress rfl v d narrow W isOpen_ball cover inside
    m count size fee nn (pow_nonneg hr.1.le N) ?_ cap positive χ mask off
  intro j a
  let p := j.val
  let q := degree-p
  let J := m+(q+1)
  have hp : p ≤ degree := Nat.le_of_lt_succ j.isLt
  have pj : J ≤ depth-p := by unfold J q; omega
  have jp : J ≤ depth := pj.trans (Nat.sub_le depth p)
  let E₀ := G.flightGradeCoefficients pol T C unit geo p (H p) (reg p) (same p) a
  have left := narrow_continuum_jet (offset a) jp
  have right := narrow_continuum_jet (response a) jp
  have forcing := narrow_continuum_jet (bought p (by omega)) pj
  have label := (geo a).price_selected_jet p C (H p) left right forcing
  have scaled := ForcingJet.scale «D».openDomain Subset.rfl (density a) label
  have valued := scaled.increase (mul_le_mul_of_nonneg_right (cost a) label.budget.2.1)
  let f := density a • ((v:ℝ)^p • (geo a).extendedSelected p C (H p))
  have sf : ContDiff ℝ ∞ f :=
    (((geo a).extendedSelected_smooth p C (H p) (reg p)).const_smul ((v:ℝ)^p)).const_smul (density a)
  have tie (u : Z) : (v:ℝ)^p*E₀.density u = f u.2.2 := by
    change (v:ℝ)^p*((geo a).extendedSelected p C (H p) u.2.2 * (unit a).density u) =
      density a*((v:ℝ)^p*(geo a).extendedSelected p C (H p) u.2.2)
    rw [fixed]
    ring
  have reduced : WeightedJetBound J v {u : Z | u.1 ∈ Kθ ∧ u.2.2 ∈ O}
      (flightRawShape (l a) (unit a).raw) joint :=
    ⟨(shape a).1, fun b hb => (shape a).2 b (hb.trans jp)⟩
  have rad : G.radius a d ∈ Ioc (0:ℝ) 1 := (radius a).symm ▸ hr
  have reach : (d:ℝ)*(2/G.radius a d) ≤ (w:ℝ) := (radius a).symm ▸ flight
  have result := E₀.continuum_grade_price pol (l a) (single a) (transport a)
    rate (mass*(|C| * R+(2:ℝ)^J*R*price p)) joint mass hc law (cut a) (coords a) (grade a) (powers a)
    v w d small narrow (cap a) rad reach (tube a) centre inner outer m p q N f sf tie
    ⟨valued.budget.2.1,valued.budget.2.2⟩ (germ a) reduced (floor a)
  rw [radius a] at result
  exact result

#print axioms continuum_history

/-- The same order that pays the stencil also pays the physical
continuum. This is the common observer-scale error on the actual
reweighted finite-width family. -/
theorem band_continuum_history {stage levels : ℕ} (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) {q : ℕ}
    (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    {h : ℝ} (hp : 0 < h) (tiny : h ≤ 1) (band : Fin levels)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (stress : «D».stress = tensor)
    (degree m N depth count : ℕ) (fit : m+1+degree ≤ depth) (size : Fintype.card I ≤ count)
    (v w d : Pos) (small : (v:ℝ) ≤ 1)
    (long : q ≤ degree+1) (far : q ≤ N)
    (prior : (v:ℝ) = bandWidth par levels h band.val)
    (width : (d:ℝ) = bandWidth par levels h (band.val+1))
    (radius : ∀ a, G.radius a d = h^par.β)
    (flight : (d:ℝ)*(2/h^par.β) ≤ (w:ℝ)) (cap : ∀ a, (d:ℝ) ≤ (G.plan a).cap)
    (centre : X) (inner : «D».support ⊆ closedBall centre (8*(w:ℝ)))
    (outer : closedBall centre (16*(w:ℝ)) ⊆ O)
    (rate joint R mass : ℝ) (hc : 0 < rate)
    (unit : ∀ a, G.Coefficients a unitIntensity)
    (tube : ∀ a, (unit a).buffer = (Prod.snd : ℝ × X → X) ⁻¹' O)
    (density : I → ℝ) (fixed : ∀ a, (unit a).density = fun _ => density a)
    (cost : ∀ a, |density a| ≤ mass) (law : G.law₀.real univ ≤ mass)
    (transport : ∀ a, G.transport a = ContinuousLinearEquiv.refl ℝ _)
    (geo : ∀ a, G.SelectedLabelGeometry a)
    (offset : ∀ a, ForcingJet depth v O O (geo a).offset R)
    (response : ∀ a, ForcingJet depth v O O (geo a).response R)
    (l : ∀ a, Fin (G.menu a).size) (single : ∀ a, (G.menu a).size = 1)
    (cut : ∀ a, (G.menu a).cutoff = physicalGroundCutoff n)
    (coords : ∀ a, (G.menu a).coordinate = (groundParameterMenu n rate joint hc).coordinate)
    (grade : ∀ a, (G.menu a).grade = fun _ => 0)
    (powers : ∀ a, (G.menu a).multi = fun _ _ => 0)
    (germ : ∀ a, ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ O, ∀ᶠ p in 𝓝 (θ.val,(s,x)),
      ((unit a).raw p).width = p.2.1 ∧ ((unit a).raw p).weight = 1)
    (shape : ∀ a, WeightedJetBound depth v {p : Z | p.1 ∈ Kθ ∧ p.2.2 ∈ O}
      (flightRawShape (l a) (unit a).raw) joint)
    (floor : ∀ a, ∀ s ∈ Icc (0:ℝ) (d:ℝ), ∀ θ : Kθ, ∀ x ∈ O, ∀ y : X,
      rate*‖y‖^2 ≤ ((unit a).raw (θ.val,(s,x))).damping y y)
    (H : ℕ → X → Cov) (reg : ∀ j, ContDiff ℝ ∞ (H j))
    (same : ∀ j (z : O), H j z.val = (history j).1 z) (price : ℕ → ℝ)
    (bought : ∀ j ≤ depth, ForcingJet (depth-j) v O O ((v:ℝ)^j • H j) (price j))
    (positive : ∀ a x θ, 0 ≤ G.historyWeight pol T C degree a d x θ)
    (χ : X → ℝ) {maskFee : ℝ} (mask : ForcingJet m d O O χ maskFee)
    (off : ∀ z ∈ O, z ∉ «D».support → χ z = 0) :
    let read := normalMeanStressReader tensor
    let diff := polynomialNormalDifference «D» A (G.table pol) T C d degree
    let approx := fun x => χ x • read («D».readGlobalMeanTensor T x + diff x)
    let actual := fun x => χ x • G.historyMean pol T C degree d x
    ForcingJet m d O «D».support (approx - actual)
      (bandContinuumFee tensor rate joint R mass C hc price degree m N count maskFee *
        h^(blockExponent stage/640)) := by
  intro read diff approx actual
  have gain := continuum_band_gain par pos order long far hp tiny band v d prior width
  have rad : h^par.β ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le tiny par.beta_pos.le⟩
  have jet := G.continuum_history pol T C tensor stress degree m N depth count fit size v w d small gain.1
    (h^par.β) radius rad flight cap centre inner outer rate joint R mass hc unit tube density fixed cost law
    transport geo offset response l single cut coords grade powers germ shape floor H reg same price bought
    positive χ mask off
  let fee := continuumHistoryFee tensor rate joint R mass C hc price degree m N
  have hm : 0 ≤ mass := measureReal_nonneg.trans law
  have nf : 0 ≤ (count:ℝ)*∑ j,fee j :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ =>
      continuum_history_fee_nonneg tensor rate joint R mass C hc hm price degree m N j))
  let K := (2:ℝ)^m*maskFee*(‖read‖*((count:ℝ)*∑ j,fee j))
  have nk : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) mask.budget.2.1)
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg read) nf)
  apply jet.increase
  apply le_trans _ ((mul_le_mul_of_nonneg_left gain.2 nk).trans_eq
    (show K*(2*h^(blockExponent stage/640)) =
      bandContinuumFee tensor rate joint R mass C hc price degree m N count maskFee *
        h^(blockExponent stage/640) by
      change _ = 2*K*h^(blockExponent stage/640)
      ring))
  change (2:ℝ)^m*maskFee*(‖read‖*(((count:ℝ)*∑ j,fee j)*_)) ≤ K*_
  unfold K
  exact le_of_eq (by ring)

#print axioms band_continuum_history
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
