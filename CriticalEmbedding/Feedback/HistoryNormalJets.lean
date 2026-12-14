import CriticalEmbedding.Endpoint.MaterialTargetJets

/-! # Signed history coefficients at two different physical widths

The price below comes from integrating the individual native Gaussian
terms of the actual angular table. The estimates for differentiating
under the integral may depend on the table. None of their constants are
used in the price. The previous, sampling and normal widths are kept
separate throughout. -/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation GaussianPrimary
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

def normalEnvelopeMass (n : ℕ) (c : ℝ) : ℝ :=
  ∫ y : E n, Real.exp (-c*‖y‖^2)

theorem normalEnvelopeMass_nonneg (n : ℕ) (c : ℝ) : 0 ≤ normalEnvelopeMass n c :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

/-- The width factor is inserted before the norm of each actual jet.
All finite orders of integrability are used only for smoothness and
differentiation, while the price of the integral uses the Gaussian. -/
theorem normal_integrated_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {O : Set X} (op : IsOpen O) {f : X → X → V}
    (rows : ∀ m, Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ O volume f))
    (N : ℕ) (w : Pos) {s B c : ℝ} (hs : 0 < s) (hb : 0 ≤ B) (hc : 0 < c)
    (pay : ∀ x ∈ O, ∀ y, ∀ k ≤ N,
      (s*(w:ℝ)^k)*‖iteratedFDeriv ℝ k (f y) x‖ ≤ B * Real.exp (-c*‖y‖^2)) :
    ForcingJet N w O O (fun x => s • ∫ y, f y x) (B*normalEnvelopeMass n c) := by
  have reg := materialIntegral_smooth op rows
  obtain ⟨R⟩ := rows N
  refine ⟨reg.const_smul s,(reg.const_smul s).of_le (by simp),
    mul_nonneg hb (normalEnvelopeMass_nonneg ..),?_⟩
  intro k hk x hx
  have diff : ContDiffAt ℝ k (fun z => ∫ y, f y z) x :=
    (reg.contDiffAt (op.mem_nhds hx)).of_le (by simp)
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k (s • (fun z => ∫ y, f y z)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply diff,norm_smul,Real.norm_of_nonneg hs.le,
    R.integral_jet hk hx,mul_left_comm,← mul_assoc]
  let factor := s*(w:ℝ)^k
  have pos : 0 < factor := mul_pos hs (pow_pos w.property k)
  have upper : ∀ y, ‖iteratedFDeriv ℝ k (f y) x‖ ≤
      factor⁻¹ * (B * Real.exp (-c*‖y‖^2)) :=
    fun y => (le_inv_mul_iff₀ pos).mpr (pay x hx y k hk)
  have bound := norm_integral_le_of_norm_le
    (((integrable_floor_gaussian n hc).const_mul B).const_mul factor⁻¹)
    (ae_of_all _ upper)
  apply (mul_le_mul_of_nonneg_left bound pos.le).trans
  rw [integral_const_mul,integral_const_mul,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  exact le_rfl

#print axioms normal_integrated_jet

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance historyChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance historyChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

variable {k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
variable {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

/-- Count every actual width/offset split once per sheet. -/
def normalMomentCount (sheets j : ℕ) : ℕ :=
  ∑ q : Fin (j+1), sheets*(q.val+1)

def normalMomentPrice (n sheets j : ℕ) (B c : ℝ) : ℝ :=
  (normalMomentCount sheets j:ℝ)*(B*normalEnvelopeMass n c)

namespace SpatialGaussianFamily
variable (G : SpatialGaussianFamily A I) (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
variable (T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M)) (C : ℝ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (G.table pol).operator

/-- At grade j the earlier signed intensity has grade j - q.
The remaining q is shared by the width and signed offset derivatives. -/
def NativeHistoryBound (j N : ℕ) (w : Pos) (B c : ℝ) : Prop :=
  ∀ (q : Fin (j+1)) (a : I) (l : Fin (q.val+1)), ∀ x ∈ «D».domain, ∀ y, ∀ b ≤ N,
    ((w:ℝ)^j * (w:ℝ)^b) *
      ‖iteratedFDeriv ℝ b
        (G.nativeReading pol a (history (j-q.val)).2 l.val (q.val-l.val) y) x‖ ≤
          B * Real.exp (-c*‖y‖^2)

/-- No coefficient price is obtained by taking an extremum over a
chosen family. The only numerical inputs are a common pointwise bound,
the damping floor, and the actual number of native summands. -/
theorem native_diagonal_jet (j N : ℕ) (w : Pos)
    (data : ∀ (q : Fin (j+1)) (a : I), G.Coefficients a (history (j-q.val)).2)
    {B c : ℝ} (hb : 0 ≤ B) (hc : 0 < c) (raw : G.NativeHistoryBound pol T C j N w B c) :
    ForcingJet N w «D».domain «D».domain
      (fun z => (w:ℝ)^j • ∫ y, (G.table pol).diagonalIntegrand T C j y z)
      (normalMomentPrice n (Fintype.card I) j B c) := by
  let Term := (q : Fin (j+1)) × (I × Fin (q.val+1))
  let f := fun p : Term => G.nativeReading pol p.2.1 (history (j-p.1.val)).2
    p.2.2.val (p.1.val-p.2.2.val)
  have rows (p : Term) (m : ℕ) : Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩
      «D».domain volume (f p)) := by
    obtain ⟨_,_,buy⟩ := G.exists_nativeReading_rows pol p.2.1 _ (data p.1 p.2.1)
      p.2.2.val (p.1.val-p.2.2.val) m
    obtain ⟨R,_⟩ := buy ⟨1,one_pos⟩ le_rfl
    exact ⟨R⟩
  let piece := fun (p : Term) (z : X) => (w:ℝ)^j • ∫ y, f p y z
  have atom (p : Term) : ForcingJet N w «D».domain «D».domain (piece p)
      (B * normalEnvelopeMass n c) :=
    normal_integrated_jet «D».openDomain (rows p) N w (pow_pos w.property j)
      hb hc (raw p.1 p.2.1 p.2.2)
  have sum := ForcingJet.sum «D».openDomain Subset.rfl Finset.univ piece
    (fun _ => B * normalEnvelopeMass n c) (fun p _ => atom p)
  have count : Fintype.card Term = normalMomentCount (Fintype.card I) j := by
    simp only [Term,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,normalMomentCount]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count] at sum
  refine ForcingJet.congr «D».openDomain Subset.rfl sum ?_
  intro z hz
  have same (y : X) : (G.table pol).diagonalIntegrand T C j y z = ∑ p : Term, f p y z := by
    simp only [MaterialPrimaryTable.diagonalIntegrand,dite_eq_left hz,Term,Fintype.sum_sigma,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    exact G.operatorIntegrand_eq pol ⟨z,hz⟩ (history (j-q.val)).2 q.val y
  have integrable (p : Term) : Integrable (fun y => f p y z) volume :=
    (rows p 0).some.value_integrable hz
  change (w:ℝ)^j • (∫ y, (G.table pol).diagonalIntegrand T C j y z) = ∑ p, piece p z
  simp_rw [same]
  rw [integral_finsetSum _ (fun p _ => integrable p),Finset.smul_sum]

#print axioms native_diagonal_jet

private theorem history_rescale {V : Type*} [AddCommGroup V] [Module ℝ V]
    (w d : Pos) (j : ℕ) (a b : V) :
    (d:ℝ)^j • (a - b) = ((d:ℝ)/w)^j • ((w:ℝ)^j • a - (w:ℝ)^j • b) := by
  rw [← smul_sub,smul_smul,← mul_pow,div_mul_cancel₀ _ w.property.ne']

/-- The degree-zero term pays the original tensor once. The higher
grades gain the exact ratio of the new width to the previous width. -/
theorem normal_difference_jet (j N : ℕ) (w d v : Pos)
    (data : ∀ (q : Fin (j+1)) (a : I), G.Coefficients a (history (j-q.val)).2)
    {B c targetFee : ℝ} (hb : 0 ≤ B) (hc : 0 < c)
    (raw : G.NativeHistoryBound pol T C j N w B c)
    (target : ForcingJet N w «D».domain «D».domain
      (chartTensorField (site.chart i) T.val) targetFee) :
    ForcingJet N v «D».domain «D».domain
      (fun x => (d:ℝ)^j • «D».materialMeanDifference A table T C j x)
      ((max 1 ((v:ℝ)/w))^N * (((d:ℝ)/w)^j *
        (normalMomentPrice n (Fintype.card I) j B c +
          if j = 0 then ‖integerFeedbackStressRead «D».stress‖ * targetFee else 0))) := by
  let amount := if j = 0 then ‖integerFeedbackStressRead «D».stress‖ * targetFee else 0
  have charge : ForcingJet N w «D».domain «D».domain
      (fun x => (w:ℝ)^j • «D».gradeTarget T j x) amount := by
    cases j with
    | zero =>
      simpa only [amount,pow_zero,one_smul,ite_true] using
        «D».zeroGrade_forcingJet_of_chartTensor T N w targetFee target.smooth
          ⟨target.budget.2.1,target.budget.2.2⟩
    | succ b =>
      simpa only [amount,NormalMeanChart.gradeTarget,Nat.succ_ne_zero,ite_false,smul_zero,
        Pi.zero_def] using (ForcingJet.zero (V:=StrongDual ℝ S) (N:=N) (ell:=w)
          (U:=«D».domain) (Z:=«D».domain))
  have measured := G.native_diagonal_jet pol T C j N w data hb hc raw
  have sub := ForcingJet.sub «D».openDomain Subset.rfl measured charge
  have scaled := ForcingJet.scale «D».openDomain Subset.rfl (((d:ℝ)/w)^j) sub
  rw [abs_of_pos (pow_pos (div_pos d.property w.property) j)] at scaled
  have integrable := (G.exists_diagonal_rows pol T C j data N).1
  refine ForcingJet.congr «D».openDomain Subset.rfl
    (scaled.change_width (v:=v) (k:=N) le_rfl Subset.rfl Subset.rfl) ?_
  intro x hx
  simp only [Pi.smul_apply,Pi.sub_apply,
    (G.table pol).difference_eq_nativeIntegral volume T C j (G.table_native pol) integrable x hx]
  exact history_rescale w d j
    (∫ y, (G.table pol).diagonalIntegrand T C j y x ∂volume) («D».gradeTarget T j x)

#print axioms normal_difference_jet

/-- Every order is taken from the same finite triangular history. No
new table is selected when extracting the prefix for a lower grade. -/
theorem history_normal_jets (degree N : ℕ) (w d v : Pos)
    (data : ∀ (q : Fin (degree+1)) (a : I), G.Coefficients a (history (degree-q.val)).2)
    {B c targetFee : ℝ} (hb : 0 ≤ B) (hc : 0 < c)
    (raw : ∀ j ≤ degree, G.NativeHistoryBound pol T C j N w B c)
    (target : ForcingJet N w «D».domain «D».domain
      (chartTensorField (site.chart i) T.val) targetFee) :
    ∀ j ≤ degree, ForcingJet N v «D».domain «D».domain
      (fun x => (d:ℝ)^j • «D».materialMeanDifference A table T C j x)
      ((max 1 ((v:ℝ)/w))^N * (((d:ℝ)/w)^j *
        (normalMomentPrice n (Fintype.card I) j B c +
          if j = 0 then ‖integerFeedbackStressRead «D».stress‖ * targetFee else 0))) := by
  intro j hj
  refine G.normal_difference_jet pol T C j N w d v ?_ hb hc (raw j hj) target
  intro q a
  let p : Fin (degree+1) := ⟨degree-(j-q.val),by omega⟩
  have same : degree-p.val = j-q.val := by dsimp [p]; omega
  simpa only [same] using data p a

#print axioms history_normal_jets

end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
