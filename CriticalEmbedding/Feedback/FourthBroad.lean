import CriticalEmbedding.Endpoint.NativeSelectedMeanCoefficients

/-! Pay one zeroth-grade broad column for an entire family of actual
signed sheets. The price is expressed only in terms of the margin,
number of columns, size of each column and observation map, and a
common dual budget. It is independent of the chosen tensor, the number
of observing cells, and the outcome of moment inversion. -/
noncomputable section
open Filter Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Correction.Phase1 Convergence Convergence.Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

namespace FourthBroad
section FiniteFrame
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {N : ℕ} {v : Fin N → V} {ν K : ℝ}

/-- The same pointwise hypothesis is applied to both the true
exponential multiplier and the true inverse Gram vector. -/
def Margin (v : Fin N → V) (ν : ℝ) : Prop :=
  ∀ x : V, ∃ i, ν * ‖x‖ ≤ inner ℝ (v i) x

theorem Margin.of_unit {v : Fin N → V} (positive : 0 < N)
    (test : ∀ u : V, ‖u‖ = 1 → ∃ i, ν ≤ inner ℝ (v i) u) : Margin v ν := by
  intro u
  by_cases hu : u = 0
  · exact ⟨⟨0,positive⟩,by simp [hu]⟩
  have up := norm_pos_iff.mpr hu
  have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr up),inv_mul_cancel₀ up.ne']
  obtain ⟨i,hi⟩ := test _ unit
  rw [real_inner_smul_right,← div_eq_inv_mul] at hi
  exact ⟨i,(le_div_iff₀ up).mp hi⟩

/-- All projected columns may move simultaneously over a real sheet
as long as the common chart price puts them into this ball. -/
theorem Margin.stable {v w : Fin N → V} {ε : ℝ}
    (base : Margin v ν) (close₀ : ∀ i, ‖w i - v i‖ ≤ ε) :
    Margin w (ν-ε) := by
  intro x
  obtain ⟨i,hi⟩ := base x
  have err := ((le_abs_self _).trans (abs_real_inner_le_norm (v i - w i) x)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).trans_le (close₀ i)) (norm_nonneg x))
  rw [inner_sub_left] at err
  exact ⟨i,by linarith only [hi,err]⟩

theorem Margin.signed (h : Margin v ν) (hp : 0 < ν) :
    ∀ x : V, x ≠ 0 → ∃ i, 0 < inner ℝ (v i) x := by
  intro x hx
  obtain ⟨i,hi⟩ := h x
  exact ⟨i,lt_of_lt_of_le (mul_pos hp (norm_pos_iff.mpr hx)) hi⟩

private theorem tangent (t : ℝ) : Real.exp t - Real.exp t * t ≤ 1 := by
  have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at aux
  linarith

theorem Margin.zero_weight [Nonempty (Fin N)] (h : Margin v ν) (hp : 0 < ν)
    (bound : ∀ i, ‖v i‖ ≤ K) {B : ℕ} (cap : N ≤ B) :
    let w := matrixExponentialMomentInverse v 0
    ∀ j, Real.exp (-(K * (Real.log (B + 1 : ℝ) / ν))) ≤ Real.exp (inner ℝ (v j) w) ∧
      Real.exp (inner ℝ (v j) w) ≤ (B : ℝ) := by
  intro w
  obtain ⟨i,hi⟩ := h w
  let x := fun z ↦ inner ℝ (v z) w
  have z : ∑ l, Real.exp (x l) • v l = 0 :=
    matrixExponentialMomentInverse_moment v (h.signed hp) 0
  have along : ∑ l, Real.exp (x l) * x l = 0 := by
    have s := congrArg (fun y : V ↦ inner ℝ y w) z
    simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using s
  have total : ∑ l, Real.exp (x l) ≤ (B : ℝ) := by
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ tangent (x i))
    rw [Finset.sum_sub_distrib,along,sub_zero] at s
    exact s.trans (by simpa using (show (N : ℝ) ≤ B by exact_mod_cast cap))
  have upper (j) : Real.exp (x j) ≤ (B : ℝ) :=
    (Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (x k)).le) (Finset.mem_univ j)).trans total
  have size : ‖w‖ ≤ Real.log (B + 1 : ℝ) / ν := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    apply hi.trans
    exact (Real.le_log_iff_exp_le (by positivity : (0:ℝ) < B + 1)).mpr
      ((upper i).trans (le_add_of_nonneg_right zero_le_one))
  intro j
  refine ⟨Real.exp_le_exp.mpr ?_,upper j⟩
  have bd := mul_le_mul (bound j) size (norm_nonneg w) ((norm_nonneg _).trans (bound j))
  exact (abs_le.mp ((abs_real_inner_le_norm (v j) w).trans bd)).1

/-- Use the inverse of the actual Hessian at zero. No op-norm
of a chosen section, dimension-dependent expansion, or change
of support is required. -/
theorem Margin.gram (h : Margin v ν) (hp : 0 < ν) (y : V) :
    let w := (matrixExponentialHessian v 0).inverse y
    ∀ j, |inner ℝ (v j) w| ≤ ‖y‖ / ν := by
  intro w
  obtain ⟨i,hi⟩ := h w
  let x := fun z ↦ inner ℝ (v z) w
  have sum : ∑ l, x l • v l = y := by
    have gram : matrixExponentialHessian v 0 w = ∑ l, x l • v l := by
      simp [x,matrixExponentialHessian,ContinuousLinearMap.sum_apply,InnerProductSpace.rankOne_apply]
    exact gram.symm.trans ((matrixExponentialHessian_isInvertible v (h.signed hp) 0).self_apply_inverse y)
  have energy : ∑ l, (x l)^2 = inner ℝ y w := by
    have s := congrArg (fun z : V ↦ inner ℝ z w) sum
    simpa only [x,pow_two,sum_inner,real_inner_smul_left] using s
  have term (j : Fin N) : (x j)^2 ≤ ‖y‖ * ‖w‖ := by
    apply (Finset.single_le_sum (s:=Finset.univ) (fun l _ ↦ sq_nonneg (x l))
      (Finset.mem_univ j)).trans
    rw [energy]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have side : ν^2*‖w‖ ≤ ‖y‖ := by
    rcases (norm_nonneg w).eq_or_lt with zero | pos
    · rw [←zero,mul_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ pos
    calc
      ν^2*‖w‖*‖w‖ = (ν*‖w‖)^2 := by ring
      _ ≤ (x i)^2 := pow_le_pow_left₀ (mul_nonneg hp.le (norm_nonneg _)) hi _
      _ ≤ _ := term i
  intro j
  apply (le_div_iff₀ hp).mpr
  have small : (|x j| * ν)^2 ≤ ‖y‖^2 := by
    calc
      _ = (x j)^2 * ν^2 := by rw [mul_pow,sq_abs]
      _ ≤ (‖y‖*‖w‖) * ν^2 := mul_le_mul_of_nonneg_right (term j) (sq_nonneg _)
      _ = ‖y‖ * (ν^2*‖w‖) := by ring
      _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_left side (norm_nonneg _)
      _ = ‖y‖^2 := by ring
  exact le_of_sq_le_sq small (norm_nonneg _)

end FiniteFrame

/-- The fourth argument is the bound on the original coefficient
reader. Broad is common to *all* sheets, not summed over samples. -/
def broad (N : ℕ) (K ν A B : ℝ) : ℝ :=
  Real.exp (K * (Real.log (N + 1 : ℝ) / ν)) * (1 + A * B / ν)



section Sheet

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {q d : ℕ}
open Metric

/-- A single physical sheet in the same norm and order as templateRaw.
The two scalar entries are the mask and guard, respectively. -/
abbrev Desk (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d q : ℕ) :=
  (Fin q → V) × ((V →L[ℝ] E d) × (ℝ × ℝ))

def columns (p : Desk V d q) (j : Fin q) : E d := p.2.1 (p.1 j)

theorem column_smooth (j : Fin q) :
    ContDiff ℝ ∞ (fun p : Desk V d q ↦ columns p j) := by
  unfold columns
  fun_prop

def reader (j : Fin q) : Desk V d q → V →L[ℝ] ℝ :=
  nativeMeanResponse columns (fun p ↦ p.2.2.1) (fun p ↦ p.2.1) j

def body (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d q : ℕ) (K ν : ℝ) :
    Set (Desk V d q) := {p | ‖p‖ ≤ K ∧ Margin (columns p) ν}

private theorem compact_body (K ν : ℝ) : IsCompact (body V d q K ν) := by
  let closed : Set (Desk V d q) :=
    ⋂ x : E d, ⋃ j : Fin q, {p | ν*‖x‖ ≤ inner ℝ (columns p j) x}
  have hc : IsClosed closed := isClosed_iInter fun x ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_le continuous_const ((column_smooth j).continuous.inner continuous_const)
  have eq : body V d q K ν = closedBall (0:Desk V d q) K ∩ closed := by
    ext p
    simp only [body,Margin,closed,mem_setOf_eq,mem_inter_iff,mem_closedBall,
      dist_zero_right,mem_iInter,mem_iUnion]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right hc

def room (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d q : ℕ) (ν : ℝ) :
    Set (Desk V d q) := interior {p | Margin (columns p) (ν/2)}

private theorem inside_room {K ν : ℝ} (hp : 0 < ν) :
    body V d q K ν ⊆ room V d q ν := by
  intro p h
  have cv : Continuous (columns : Desk V d q → Fin q → E d) :=
    continuous_pi fun j ↦ (column_smooth j).continuous
  apply mem_interior_iff_mem_nhds.mpr
  have near₁ : columns ⁻¹' Metric.ball (columns p) (ν/2) ∈ 𝓝 p :=
    cv.continuousAt (Metric.ball_mem_nhds _ (half_pos hp))
  filter_upwards [near₁] with t ht
  have close : ‖columns t - columns p‖ < ν/2 := by
    change dist (columns t) (columns p) < ν/2 at ht
    simpa only [dist_eq_norm] using ht
  have paid := h.2.stable (w:=columns t) (ε:=ν/2)
    (fun j ↦ (norm_le_pi_norm (columns t - columns p) j).trans close.le)
  rw [show ν-ν/2 = ν/2 by ring] at paid
  exact paid

private theorem reader_smooth {ν : ℝ} (hp : 0 < ν) (j : Fin q) :
    ContDiffOn ℝ ∞ (reader (V:=V) (d:=d) j) (room V d q ν) := by
  exact nativeMeanResponse_smoothOn (room V d q ν) isOpen_interior columns
    (fun p ↦ p.2.2.1) (fun p ↦ p.2.1) (fun l ↦ (column_smooth l).contDiffOn)
    (by fun_prop) (by fun_prop)
    (fun p h ↦ (show Margin (columns p) (ν/2) from interior_subset h).signed (half_pos hp)) j

private theorem response_cost (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (d q J : ℕ) (K ν : ℝ) (hp : 0 < ν) :
    ∃ A ≥ (0:ℝ), ∀ j : Fin q, ∀ k ≤ J, ∀ p ∈ body V d q K ν,
      ‖iteratedFDeriv ℝ k (reader j) p‖ ≤ A := by
  obtain ⟨A,nn,price⟩ := exists_compact_coefficient_jet_price (fun _ : Fin q ↦ body V d q K ν)
    (fun _ ↦ compact_body _ _) (fun j ↦ reader j)
    (fun j _ hx ↦ (reader_smooth hp j).contDiffAt
      (isOpen_interior.mem_nhds (inside_room hp hx))) 0 J
  exact ⟨A,nn,fun j k hk p h ↦ by simpa only [Nat.add_zero] using price j k hk p h⟩

/-- Before the actual table and active subfamily are chosen, price the
response on every possible table size together. The domain may be larger
than the sample and no lower bound for the observed target is needed. -/
theorem response_prices (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (d N J : ℕ) (K ν L : ℝ) (hp : 0 < ν) (hL : 1 ≤ L) :
    ∃ C ≥ (0:ℝ), ∀ q ≤ N, ∀ j : Fin q, ∀ n : ℕ, ∀ U Z : Set (E n),
    IsOpen U → Z ⊆ U → ∀ v : {r:ℝ // 0 < r}, ∀ raw : E n → Desk V d q,
      ContDiffOn ℝ ∞ raw U → MapsTo raw U (body V d q K ν) →
      (∀ k : ℕ, 1 ≤ k → k ≤ J → ∀ x ∈ Z, (v:ℝ)^k * ‖iteratedFDeriv ℝ k raw x‖ ≤ L) →
      ForcingJet J v U Z (reader j ∘ raw) C := by
  choose price nn charge using fun q ↦ response_cost V d q J K ν hp
  let A := ∑ q ∈ Finset.range (N+1), price q
  have hA : 0 ≤ A := Finset.sum_nonneg fun q _ ↦ nn q
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  refine ⟨(J.factorial:ℝ)*A*L^J,by positivity,?_⟩
  intro q hq j n U Z openU inside v raw hraw into slow
  have small : price q ≤ A := Finset.single_le_sum (fun q _ ↦ nn q) (Finset.mem_range.mpr (by omega))
  let W := room V d q ν
  have openW : IsOpen W := isOpen_interior
  have maps : MapsTo raw U W := fun _ hx ↦ inside_room hp (into hx)
  have hg : ContDiffOn ℝ ∞ (reader j) W := reader_smooth hp j
  have reg := hg.comp hraw maps
  refine ⟨reg,reg.of_le (by simp),by positivity,?_⟩
  intro k hk x hx
  have hit := inside hx
  have outer (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i (reader j) W (raw x)‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen i openW (maps hit)]
    exact (charge q j i (hi.trans hk) (raw x) (into hit)).trans small
  have innerB (i : ℕ) (hi : 1 ≤ i) (hd : i ≤ k) :
      ‖iteratedFDerivWithin ℝ i raw U x‖ ≤ (L/(v:ℝ))^i := by
    rw [iteratedFDerivWithin_of_isOpen i openU hit,div_pow]
    apply (le_div_iff₀ (pow_pos v.property i)).mpr
    rw [mul_comm]
    exact (slow i hi (hd.trans hk) x hx).trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hL hi)
  have chain := norm_iteratedFDerivWithin_comp_le hg hraw (n:=k) (by simp)
    openW.uniqueDiffOn openU.uniqueDiffOn maps hit outer innerB
  rw [iteratedFDerivWithin_of_isOpen k openU hit] at chain
  calc
    _ ≤ (v:ℝ)^k*((k.factorial:ℝ)*A*(L/(v:ℝ))^k) :=
      mul_le_mul_of_nonneg_left chain (pow_nonneg v.property.le k)
    _ = (k.factorial:ℝ)*A*L^k := by
      rw [div_pow]
      field_simp [v.property.ne'] <;> ring
    _ ≤ (J.factorial:ℝ)*A*L^J :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hA)
        (pow_le_pow_right₀ hL hk) (pow_nonneg hL₀ k) (mul_nonneg (Nat.cast_nonneg _) hA)

end Sheet


/-- Keep the evaluation over the generic fibre until both jet estimates
have been combined, so Lean need not unfold a triple operator norm. -/
private theorem evaluate_sheet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n J : ℕ} {v : {r:ℝ // 0<r}} {U Z : Set (E n)} {A B : ℝ}
    {R : E n → V →L[ℝ] ℝ} {H : E n → V} {D₀ : E n → ℝ}
    (op : IsOpen U) (inside : Z ⊆ U) (paid : ForcingJet J v U Z R A)
    (cost : ForcingJet J v U Z H B)
    (same : ∀ z ∈ U, D₀ z = R z (H z)) :
    ForcingJet J v U Z D₀ (2^J*A*B) := by
  have useR := ForcingJet.bilinear op inside
    (ContinuousLinearMap.id ℝ (V →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le paid cost
  exact ForcingJet.congr op inside useR (fun z hz ↦ same z hz)

open MeasureTheory
open scoped Classical
section NamedGeometry

variable {n k : ℕ} {M P I : Type*} {S : Type}
  [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) I n M

variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) I n M} {i : I} {σ : ℝ} {F : M → (E (criticalDim n))}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {L : Type*} [Fintype L]

/-- Uniform positivity with a fixed reserve one on the original
two-position Gaussian sheets, simultaneously for the entire dual ball.
This is a bound on the original cell *before* its amplitude and the
angular weight are applied. -/
theorem selected_interval {G : SpatialGaussianFamily A L}
    (g : ∀ l, G.SelectedLabelGeometry l)
    (N : ℕ) (K ν P₁ B : ℝ) (margin : 0 < ν) (readPrice : 0 ≤ P₁) (hB : 0 ≤ B)
    (count : ∀ l, (g l).count ≤ N)
    (size : ∀ l, ∀ z : «D».domain, ∀ j, ‖(g l).columns z.1 j‖ ≤ K)
    (buffer : ∀ l, ∀ z : «D».domain, Margin ((g l).columns z.1) ν)
    (reader : ∀ l, ∀ z : «D».domain, ‖(g l).read z.1‖ ≤ P₁)
    (one : ∀ l, ∀ z : «D».domain, (g l).guard z.1 = 1 ∧ (g l).mask z.1 = 1) :
    ∀ C : ℝ, broad N K ν P₁ B ≤ C →
    ∀ (l : L) (z : «D».domain) (H : Cov), ‖H‖ ≤ B →
      (A z).selected 0 C H (G.labels z l).1 (G.labels z l).2 ∈
        Set.Icc (1:ℝ) (C*N + P₁*B/ν) := by
  intro C cap l z H price
  let E₀ := g l
  letI : Nonempty (Fin E₀.count) := ⟨E₀.label⟩
  let t := K * (Real.log (N + 1 : ℝ) / ν)
  let V := E₀.columns z.1
  let w := Real.exp (inner ℝ (V E₀.label) (matrixExponentialMomentInverse V 0))
  let u := inner ℝ (V E₀.label) ((matrixExponentialHessian V 0).inverse (E₀.read z.1 H))
  have amp : Real.exp (-t) ≤ w ∧ w ≤ (N:ℝ) :=
    (buffer l z).zero_weight margin (size l z) (count l) E₀.label
  have paid : |u| ≤ P₁ * B / ν := by
    apply ((buffer l z).gram margin (E₀.read z.1 H) E₀.label).trans
    exact div_le_div_of_nonneg_right (((E₀.read z.1).le_opNorm H).trans
      (mul_le_mul (reader l z) price (norm_nonneg _) readPrice)) margin.le
  change Real.exp t * (1 + P₁*B/ν) ≤ C at cap
  have cp : 0 ≤ C := le_trans (by positivity) cap
  have low : 1 + P₁*B/ν ≤ C*w := by
    have held := mul_le_mul cap amp.1 (Real.exp_pos _).le cp
    rw [mul_right_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at held
    exact held
  have id : (A z).selected 0 C H (G.labels z l).1 (G.labels z l).2 = C*w+u := by
    rw [E₀.selected_same]
    change (if (0:ℕ) = 0 then C else 0) * ((E₀.guard z.1)^2*w) + (E₀.mask z.1)^2*u = _
    have h₁ : E₀.guard z.1 = 1 := (one l z).1
    have h₂ : E₀.mask z.1 = 1 := (one l z).2
    simp only [ite_true,h₁,h₂,one_pow,one_mul]
  rw [id]
  exact ⟨by linarith only [low,(abs_le.mp paid).1],
    add_le_add (mul_le_mul_of_nonneg_left amp.2 cp) (abs_le.mp paid).2⟩


/-- Scale only once. The original unit table remains fixed while
the unnormalised Picard iterate, the broad intercept and the attained
interval are all measured in the same actual gain. -/
theorem selected_scaled {G : SpatialGaussianFamily A L}
    (g : ∀ l, G.SelectedLabelGeometry l)
    (N : ℕ) (K ν P₁ B : ℝ) (margin : 0 < ν) (readPrice : 0 ≤ P₁) (hB : 0 ≤ B)
    (count : ∀ l, (g l).count ≤ N)
    (size : ∀ l, ∀ z : «D».domain, ∀ j, ‖(g l).columns z.1 j‖ ≤ K)
    (buffer : ∀ l, ∀ z : «D».domain, Margin ((g l).columns z.1) ν)
    (reader : ∀ l, ∀ z : «D».domain, ‖(g l).read z.1‖ ≤ P₁)
    (one : ∀ l, ∀ z : «D».domain, (g l).guard z.1 = 1 ∧ (g l).mask z.1 = 1) :
    ∀ C : ℝ, broad N K ν P₁ B ≤ C →
    ∀ b > (0 : ℝ), ∀ (l : L) (z : «D».domain) (H : Cov), ‖H‖ ≤ b*B →
      (A z).selected 0 (b*C) H (G.labels z l).1 (G.labels z l).2 ∈
        Set.Icc b (b * (C*N + P₁*B/ν)) := by
  intro C cap b bp l z H price
  let H₀ := b⁻¹ • H
  have unit : ‖H₀‖ ≤ B := by
    dsimp only [H₀]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr bp)]
    exact (inv_mul_le_iff₀ bp).mpr price
  have prev := selected_interval g N K ν P₁ B margin readPrice hB
    count size buffer reader one C cap l z H₀ unit
  have eq : (A z).selected 0 (b*C) H (G.labels z l).1 (G.labels z l).2 =
      b * (A z).selected 0 C H₀ (G.labels z l).1 (G.labels z l).2 := by
    have exactH : H = b • H₀ := (smul_inv_smul₀ bp.ne' H).symm
    rw [(g l).selected_same,(g l).selected_same,exactH,map_smul]
    simp only [ite_true,smul_eq_mul]
    ring
  rw [eq]
  exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonneg_left prev.1 bp.le,
    mul_le_mul_of_nonneg_left prev.2 bp.le⟩


/-- Reindex by actual menu slots; there is no isometry between two
different installed metrics in this comparison. -/
theorem ledger_response {G : SpatialGaussianFamily A L} {l : L}
    (g : G.SelectedLabelGeometry l) {q : ℕ} (e : Fin q ≃ Fin g.count)
    (j : Fin q) (same : e j = g.label)
    (p : Desk Cov g.dim q) (z : X) (hz : z ∈ «D».domain)
    (col : ∀ t, columns p t = g.columns z (e t))
    (read : p.2.1 = g.read z) (mask : p.2.2.1 = g.mask z) (H : Cov) :
    reader j p H = g.response z H := by
  let id₀ := LinearIsometryEquiv.refl ℝ (E g.dim)
  have eq := mean_gram_coefficient_isometric_reindex (g.columns z) id₀ e
    (g.signed z (g.contains hz)) (g.read z H) j
  change inner ℝ (g.columns z (e j))
      ((matrixExponentialHessian (fun t ↦ g.columns z (e t)) 0).inverse (g.read z H)) =
      inner ℝ (g.columns z (e j))
      ((matrixExponentialHessian (g.columns z) 0).inverse (g.read z H)) at eq
  change p.2.2.1^2 * inner ℝ (columns p j)
    ((matrixExponentialHessian (columns p) 0).inverse (p.2.1 H)) = _
  rw [mask,read,funext col]
  refine (congrArg (fun t : ℝ ↦ g.mask z ^ 2 * t) eq).trans ?_
  change g.mask z ^ 2 * inner ℝ (g.columns z (e j))
    ((matrixExponentialHessian (g.columns z) 0).inverse (g.read z H)) = _
  rw [same] <;> rfl

/-- The actual selected histories can be different everywhere.
Use precisely the same pre-bought broad intensity on both.
The derivatives of the increment involve only the slow menu and
the increment of the target, at every width chosen later. -/
theorem same_sheet_difference {G : SpatialGaussianFamily A L} {l : L}
    (g : G.SelectedLabelGeometry l) (N J : ℕ) (K ν slow : ℝ) (hp : 0 < ν)
    (hs : 1 ≤ slow) {q : ℕ} (cap : q ≤ N) (e : Fin q ≃ Fin g.count)
    (j : Fin q) (same : e j = g.label)
    (Z : Set X) (inside : Z ⊆ «D».domain) (v : {r:ℝ // 0 < r})
    (raw : X → Desk Cov g.dim q)
    (smooth : ContDiffOn ℝ ∞ raw «D».domain)
    (bodyPrice : MapsTo raw «D».domain (body Cov g.dim q K ν))
    (jets : ∀ k : ℕ, 1 ≤ k → k ≤ J → ∀ x ∈ Z,
      (v:ℝ)^k * ‖iteratedFDeriv ℝ k raw x‖ ≤ slow)
    (col : ∀ z ∈ «D».domain, ∀ t, columns (raw z) t = g.columns z (e t))
    (read : ∀ z ∈ «D».domain, (raw z).2.1 = g.read z)
    (mask : ∀ z ∈ «D».domain, (raw z).2.2.1 = g.mask z)
    (a : ℕ) (C : ℝ) (H₁ H₂ : X → Cov) (B : ℝ)
    (cost : ForcingJet J v «D».domain Z (H₁-H₂) B) :
    let D₀ := (response_prices Cov g.dim N J K ν slow hp hs).choose
    ForcingJet J v «D».domain Z
      (g.extendedSelected a C H₁ - g.extendedSelected a C H₂) (2^J*D₀*B) := by
  intro D₀
  have p := (response_prices Cov g.dim N J K ν slow hp hs).choose_spec.2
    q cap j n «D».domain Z «D».openDomain inside v raw smooth bodyPrice jets
  refine evaluate_sheet «D».openDomain inside p cost ?_
  intro z hz
  change g.extendedSelected a C H₁ z - g.extendedSelected a C H₂ z =
    reader j (raw z) (H₁ z - H₂ z)
  rw [ledger_response g e j same (raw z) z hz (col z hz) (read z hz) (mask z hz)]
  simp only [SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
    SpatialGaussianFamily.SelectedLabelGeometry.extendedResponse,g.plateau z hz,
    one_smul,map_sub] <;> ring

end NamedGeometry
/-- Pay the density where the actual chart mask lives. No smoothness
of the density is needed off the open sheet; at points in the
support boundary the *inside* smooth germ is used. -/
theorem gated_price {n J : ℕ} {v : {r:ℝ // 0<r}} {U : Set (E n)}
    (op : IsOpen U) (α f : E n → ℝ) (H B : ℝ)
    (enclosed : tsupport α ⊆ U)
    (ap : ForcingJet J v univ univ α H)
    (fp : ForcingJet J v U (tsupport α) f B) :
    ForcingJet J v univ univ (fun x ↦ α x ^ 2 * f x) (2^J*(2^J*H*H)*B) := by
  have aj : ForcingJet J v U (tsupport α) α H :=
    ⟨ap.smooth.mono (subset_univ _),ap.budget.1.mono (subset_univ _),
      ap.budget.2.1,fun k hk z _ ↦ ap.budget.2.2 k hk z (mem_univ z)⟩
  have cut : ForcingJet J v U (tsupport α) (fun x ↦ α x ^ 2 * f x) (2^J*(2^J*H*H)*B) := by
    simpa only [pow_two,smul_eq_mul] using
      ForcingJet.product op enclosed (ForcingJet.product op enclosed aj aj) fp
  have off (z : E n) (hz : z ∉ tsupport α) :
      (fun x ↦ α x ^ 2 * f x) =ᶠ[𝓝 z] (0 : E n → ℝ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with x hx
    change α x = 0 at hx
    simp [hx]
  have smooth : ContDiffOn ℝ ∞ (fun x ↦ α x ^ 2 * f x) univ := by
    intro z _
    by_cases hz : z ∈ tsupport α
    · exact (cut.smooth.contDiffAt (op.mem_nhds (enclosed hz))).contDiffWithinAt
    · have zero : ContDiffAt ℝ ∞ (0 : E n → ℝ) z := contDiffAt_const
      exact (zero.congr_of_eventuallyEq (off z hz)).contDiffWithinAt
  refine ⟨smooth,smooth.of_le (by simp),cut.budget.2.1,?_⟩
  intro k hk z _
  by_cases hz : z ∈ tsupport α
  · exact cut.budget.2.2 k hk z hz
  · rw [((off z hz).iteratedFDeriv ℝ k).eq_of_nhds]
    exact ((ForcingJet.zero (N:=J) (ell:=v) (V:=ℝ) (U:=univ) (Z:=univ)).budget.2.2 k hk z
      (mem_univ z)).trans cut.budget.2.1

end FourthBroad
end CriticalEmbedding.Endpoint


