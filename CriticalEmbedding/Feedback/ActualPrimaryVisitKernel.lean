import CriticalEmbedding.Feedback.ActualPrimaryKernelPrice
import CriticalEmbedding.Feedback.ActualPrimaryVisitPrice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- The radial and differential orders are the two independently
requested coordinates of the input rectangle. The weight uses the
original profile width, while the seed uses the smaller width. -/
abbrev RegisteredActualVisitMoments {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (seed : SchwartzMap X (V →L[ℝ] ℂ)) (P m : ℕ) (rawFee projectionFee : ℝ) : Prop :=
    let C := (2:ℝ)^m*rawFee*projectionFee/2
    (∀ p l : ℕ, p ≤ P → l ≤ m → SchwartzMap.seminorm ℝ p l seed ≤ 4^p*C) ∧
    ∀ rect : Finset (ℕ × ℕ), rect.sup Prod.fst ≤ P → rect.sup Prod.snd ≤ m →
      ∀ tests : Fin 2 → V, RegisteredFineReading rect tests seed (4^(rect.sup Prod.fst)*C)

private theorem visit_projected_jet {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (K : Submodule ℝ S) (c : X) (d : Pos) {O : Set X} (op : IsOpen O)
    (raw : X → S →L[ℝ] ℂ) (proj : X → S →L[ℝ] S)
    (seed : X → K →L[ℝ] ℂ) {m : ℕ} {rawFee projectionFee : ℝ}
    (source : ForcingJet m d O O raw rawFee)
    (moving : ForcingJet m d O O proj projectionFee) :
    let x := fun y : X => c+(d:ℝ) • y
    (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) →
    ForcingJet m ⟨1,one_pos⟩ (x ⁻¹' O) (x ⁻¹' O)
      (seed : X → K →L[ℝ] ℂ) ((2:ℝ)^m*rawFee*projectionFee/2) := by
  intro x read
  let compose := ContinuousLinearMap.compL ℝ S S ℂ
  have one : ‖compose‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    exact fun b => a.opNorm_comp_le b
  let half : (S →L[ℝ] ℂ) →L[ℝ] (K →L[ℝ] ℂ) :=
    (1/2:ℝ) • ((ContinuousLinearMap.compL ℝ K S ℂ).flip K.subtypeL)
  have small : ‖half‖ ≤ 1/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    change ‖(1/2:ℝ) • a q.val‖ ≤ 1/2*‖a‖*‖q‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.le_opNorm q.val) (by norm_num)
  have jet := ForcingJet.bilinear op Subset.rfl compose one source moving
  let C := (2:ℝ)^m*rawFee*projectionFee/2
  have invoice : ‖half‖*((2:ℝ)^m*rawFee*projectionFee) ≤ C := by
    apply (mul_le_mul_of_nonneg_right small jet.budget.2.1).trans
    unfold C
    exact le_of_eq (by ring)
  have projected := (ForcingJet.linear op Subset.rfl half jet).increase invoice
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  apply ForcingJet.congr (op.preimage sx) Subset.rfl (registeredKernelUnit c projected)
  intro y _
  apply ContinuousLinearMap.ext
  intro q
  change seed y q = (1/2:ℝ) • raw (x y) (proj (x y) q.val)
  rw [read,Complex.real_smul]
  push_cast
  ring

/-- Recover every requested Schwartz weight from the annular price.
The unweighted jet handles the origin and the zeroth seminorm. At other
points use the open annulus of radius one quarter of the translated norm
so that the change of profile width costs at most the fixed factor four. -/
theorem registered_actual_visit_kernel_reading {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (K : Submodule ℝ S) (c : X) (d d₂ : Pos) (width : (d₂:ℝ) ≤ 2*(d:ℝ))
    (U : Set X) (op : IsOpen U) (raw : X → S →L[ℝ] ℂ) (proj : X → S →L[ℝ] S)
    (seed : SchwartzMap X (K →L[ℝ] ℂ)) {P m : ℕ} {rawFee projectionFee : ℝ}
    (pay : ∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      ForcingJet m d O O raw (rawFee/R^p))
    (moving : ForcingJet m d U U proj projectionFee) :
    let x := fun y : X => c+(d:ℝ) • y
    tsupport (seed : X → K →L[ℝ] ℂ) ⊆ x ⁻¹' U →
    (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) →
    RegisteredActualVisitMoments seed P m rawFee projectionFee := by
  intro x support read
  let C := (2:ℝ)^m*rawFee*projectionFee/2
  have free : ForcingJet m d U U raw rawFee := by
    simpa only [pow_zero,div_one] using pay 0 (Nat.zero_le P) 1 one_pos U op Subset.rfl (Or.inl rfl)
  have plain := visit_projected_jet K c d op raw proj seed free moving read
  have nn : 0 ≤ C := plain.budget.2.1
  have nonneg (p : ℕ) : 0 ≤ (4:ℝ)^p*C := mul_nonneg (by positivity) nn
  have moment (p l : ℕ) (hp : p ≤ P) (hl : l ≤ m) :
      SchwartzMap.seminorm ℝ p l seed ≤ (4:ℝ)^p*C := by
    apply SchwartzMap.seminorm_le_bound ℝ p l seed (nonneg p)
    intro y
    change ‖y‖^p * ‖iteratedFDeriv ℝ l (seed : X → K →L[ℝ] ℂ) y‖ ≤ _
    by_cases hy : x y ∉ U
    · have off : (seed : X → K →L[ℝ] ℂ) =ᶠ[𝓝 y] (fun _ => (0 : K →L[ℝ] ℂ)) :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (support h))
      rw [(off.iteratedFDeriv ℝ l).eq_of_nhds]
      cases l with
      | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using nonneg p
      | succ l =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0 : K →L[ℝ] ℂ),Pi.zero_apply,
          norm_zero,mul_zero]
        exact nonneg p
    have inside : x y ∈ U := not_not.mp hy
    by_cases main : p = 0 ∨ ‖y‖ = 0
    · have cost := plain.budget.2.2 l hl y inside
      change (1:ℝ)^l * _ ≤ _ at cost
      rw [one_pow,one_mul] at cost
      have small : ‖y‖^p ≤ (4:ℝ)^p := by
        rcases main with zero | zero
        · rw [zero,pow_zero,pow_zero]
        · exact pow_le_pow_left₀ (norm_nonneg _) (by rw [zero]; norm_num) p
      exact mul_le_mul small cost (norm_nonneg _) (by positivity)
    have yp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun h => main (Or.inr h)))
    let R := ‖y‖/4
    have rp : 0 < R := by unfold R; positivity
    let O := U ∩ {z : X | R < ‖(d₂:ℝ)⁻¹ • (z-c)‖}
    have smooth : Continuous (fun z : X => ‖(d₂:ℝ)⁻¹ • (z-c)‖) :=
      ((continuous_id.sub continuous_const).const_smul ((d₂:ℝ)⁻¹)).norm
    have openO : IsOpen O := op.inter (isOpen_lt continuous_const smooth)
    have hit : x y ∈ O := by
      refine ⟨inside,?_⟩
      change R < ‖(d₂:ℝ)⁻¹ • (c+(d:ℝ) • y-c)‖
      rw [add_sub_cancel_left,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr d₂.2),abs_of_pos d.2]
      rw [← div_eq_inv_mul,lt_div_iff₀ d₂.2,mul_comm R]
      calc
        _ ≤ 2*(d:ℝ)*R := mul_le_mul_of_nonneg_right width rp.le
        _ = (d:ℝ)*‖y‖/2 := by unfold R; ring
        _ < _ := half_lt_self (mul_pos d.2 yp)
    have sub : O ⊆ U := inter_subset_left
    have source := pay p hp R rp O openO sub (Or.inr (fun _ hz => le_of_lt hz.2))
    have restrict : ForcingJet m d O O proj projectionFee :=
      ⟨moving.smooth.mono sub,(moving.smooth.mono sub).of_le (by simp),moving.budget.2.1,
        fun i hi z hz => moving.budget.2.2 i hi z (sub hz)⟩
    have paid := visit_projected_jet K c d openO raw proj seed source restrict read
    have cost := paid.budget.2.2 l hl y hit
    change (1:ℝ)^l * _ ≤ _ at cost
    rw [one_pow,one_mul] at cost
    apply (mul_le_mul_of_nonneg_left cost (pow_nonneg (norm_nonneg y) p)).trans
    have scale : ‖y‖^p = (4:ℝ)^p*R^p := by
      have four : 4*R = ‖y‖ := by unfold R; ring
      rw [← mul_pow,four]
    rw [scale]
    apply le_of_eq
    unfold C
    field_simp [rp.ne']
    <;> ring
  refine ⟨moment,?_⟩
  intro rect weights order tests
  have bounded (p l : ℕ) (h : (p,l) ∈ rect) :
      SchwartzMap.seminorm ℝ p l seed ≤ (4:ℝ)^(rect.sup Prod.fst)*C := by
    have hl : l ≤ m := (Finset.le_sup (f:=Prod.snd) h).trans order
    have hp : p ≤ rect.sup Prod.fst := Finset.le_sup (f:=Prod.fst) h
    exact (moment p l (hp.trans weights) hl).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hp) nn)
  unfold RegisteredFineReading
  intro evaluate re im
  refine ⟨nonneg _,?_,registered_postcomp_rectangle re seed rect (nonneg _) bounded,
    registered_postcomp_rectangle im seed rect (nonneg _) bounded⟩
  intro i
  have same : (rect.sup (schwartzSeminormFamily ℝ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) seed) =
      (rect.sup (schwartzSeminormFamily ℂ X ℂ)) (SchwartzMap.postcompCLM (evaluate i) seed) := by
    rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
    rfl
  rw [← same]
  exact registered_postcomp_rectangle (evaluate i) seed rect (nonneg _) bounded

#print axioms registered_actual_visit_kernel_reading

/-- The input paid by a return and the delayed physical increment use
the same two tests and the same requested rectangle. -/
theorem RegisteredFineReading.add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {rect : Finset (ℕ × ℕ)} {tests : Fin 2 → V} {F G : SchwartzMap X (V →L[ℝ] ℂ)}
    {a b : ℝ} (first : RegisteredFineReading rect tests F a)
    (second : RegisteredFineReading rect tests G b) :
    RegisteredFineReading rect tests (F+G) (a+b) := by
  unfold RegisteredFineReading
  intro evaluate re im
  refine ⟨add_nonneg first.1 second.1,?_,?_,?_⟩
  · intro i
    rw [map_add,mul_add]
    exact (map_add_le_add _ _ _).trans (add_le_add (first.2.1 i) (second.2.1 i))
  · rw [map_add,mul_add]
    exact (map_add_le_add _ _ _).trans (add_le_add first.2.2.1 second.2.2.1)
  · rw [map_add,mul_add]
    exact (map_add_le_add _ _ _).trans (add_le_add first.2.2.2 second.2.2.2)

#print axioms RegisteredFineReading.add

/-- The same two signed folded tensors as in the doubled slot, combined
before applying the moving kernel projection. -/
def registeredActualVisitRaw {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) (mask : X → ℝ)
    (F : X → RegisteredClockPair n) (z : X) : S →L[ℝ] ℂ :=
  let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
  let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let read := integerFeedbackStressRead j
  re (mask z • read (registeredClockForm (F z) (-(F z).1,(F z).2))) +
    im (mask z • read (registeredClockForm (F z) ((F z).2,(F z).1)))

/-- Only the increment pays the radial weight. Its product with the
later prefix includes the square of the increment exactly once. -/
def registeredActualVisitRawPrice {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) (m : ℕ) (C K T : ℝ) : ℝ :=
  let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
  let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let row := (2:ℝ)^m*C*(‖integerFeedbackStressRead j‖*((2:ℝ)^m*T*K+(2:ℝ)^m*K*T))
  ‖re‖*row + ‖im‖*row

private theorem visit_form_difference (a b c d : RegisteredClockPair n) :
    registeredClockForm b d - registeredClockForm a c =
      registeredClockForm (b-a) d + registeredClockForm a (d-c) := by
  simp only [registeredClockForm,show (b-a).1 = b.1-a.1 by rfl,
    show (b-a).2 = b.2-a.2 by rfl,show (d-c).1 = d.1-c.1 by rfl,
    show (d-c).2 = d.2-c.2 by rfl,map_sub,ContinuousLinearMap.sub_apply]
  module

/-- The polarized increment of the doubled carrier includes both
ordered cross terms. The calculation holds before the stress read,
so no symmetry of the uncontracted tensors is required. -/
theorem registered_actual_visit_raw_jet {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) (mask : X → ℝ)
    (A B change₀ : X → RegisteredClockPair n)
    {m : ℕ} {d : Pos} {O : Set X} {C K T : ℝ} (op : IsOpen O)
    (cut : ForcingJet m d O O mask C)
    (first : RegisteredClockJet m d O A K) (last : RegisteredClockJet m d O B K)
    (delta : RegisteredClockJet m d O change₀ T)
    (step : ∀ z ∈ O, change₀ z = B z-A z) :
    ForcingJet m d O O (registeredActualVisitRaw j mask B - registeredActualVisitRaw j mask A)
      (registeredActualVisitRawPrice j m C K T) := by
  let re := (ContinuousLinearMap.compL ℝ S ℝ ℂ) Complex.ofRealCLM
  let im := (ContinuousLinearMap.compL ℝ S ℝ ℂ) (Complex.I • Complex.ofRealCLM)
  let read := integerFeedbackStressRead j
  let row := (2:ℝ)^m*C*(‖read‖*((2:ℝ)^m*T*K+(2:ℝ)^m*K*T))
  have signed (J : RegisteredClockPair n → RegisteredClockPair n)
      (sub : ∀ a b, J (a-b) = J a-J b)
      (out : RegisteredClockJet m d O (fun z => J (B z)) K)
      (inc : RegisteredClockJet m d O (fun z => J (change₀ z)) T) :
      ForcingJet m d O O
        (fun z => mask z • read (registeredClockForm (B z) (J (B z))) -
          mask z • read (registeredClockForm (A z) (J (A z)))) row := by
    have left := registered_clock_form_jet m d O op change₀ (fun z => J (B z)) T K delta out
    have right := registered_clock_form_jet m d O op A (fun z => J (change₀ z)) K T first inc
    have both := ForcingJet.linear op Subset.rfl read (ForcingJet.add op Subset.rfl left right)
    apply ForcingJet.congr op Subset.rfl (ForcingJet.product op Subset.rfl cut both)
    intro z hz
    simp only [Function.comp_apply,Pi.add_apply]
    rw [← smul_sub,← map_sub,visit_form_difference,step z hz,sub]
  have neg (a b : RegisteredClockPair n) :
      (-(a-b).1,(a-b).2) = (-a.1,a.2)-(-b.1,b.2) := by
    apply Prod.ext
    · change -(a.1-b.1) = -a.1- -b.1
      abel
    · rfl
  have realRow := signed (fun a => (-a.1,a.2)) neg
    ⟨ForcingJet.neg op Subset.rfl last.1,last.2⟩
    ⟨ForcingJet.neg op Subset.rfl delta.1,delta.2⟩
  have imagRow := signed (fun a => (a.2,a.1)) (fun _ _ => rfl)
    ⟨last.2,last.1⟩ ⟨delta.2,delta.1⟩
  apply ForcingJet.congr op Subset.rfl
    (ForcingJet.add op Subset.rfl (ForcingJet.linear op Subset.rfl re realRow)
      (ForcingJet.linear op Subset.rfl im imagRow))
  intro z _
  simp only [registeredActualVisitRaw,Pi.sub_apply,Pi.add_apply,Function.comp_apply,
    re,im,read,map_sub]
  abel

#print axioms registered_actual_visit_raw_jet

/-- Uniform charge for one actual difference of prefixes. The two
prefixes use the unweighted price, and every requested radial order
is taken from the same inserted visit and the same kernel seed. -/
theorem registered_actual_visit_increment_reading {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] (K : Submodule ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (c : X) (d d₂ : Pos) (width : (d₂:ℝ) ≤ 2*(d:ℝ))
    (U : Set X) (op : IsOpen U) (mask : X → ℝ) (proj : X → S →L[ℝ] S)
    (A B change₀ : X → RegisteredClockPair n) (seed : SchwartzMap X (K →L[ℝ] ℂ))
    {P m : ℕ} {C F T projectionFee : ℝ}
    (cut : ForcingJet m d U U mask C)
    (moving : ForcingJet m d U U proj projectionFee)
    (first : RegisteredClockJet m d U A F) (last : RegisteredClockJet m d U B F)
    (step : ∀ z ∈ U, change₀ z = B z-A z)
    (visit : ∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      RegisteredClockJet m d O change₀ (T/R^p)) :
    let x := fun y : X => c+(d:ℝ) • y
    let raw := registeredActualVisitRaw j mask B - registeredActualVisitRaw j mask A
    tsupport (seed : X → K →L[ℝ] ℂ) ⊆ x ⁻¹' U →
    (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) →
    RegisteredActualVisitMoments seed P m (registeredActualVisitRawPrice j m C F T) projectionFee := by
  intro x raw support read
  refine registered_actual_visit_kernel_reading K c d d₂ width U op raw proj seed
    (P:=P) (rawFee:=registeredActualVisitRawPrice j m C F T) ?_ moving support read
  intro p hp R rp O openO sub away
  have lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : X → V} {fee : ℝ} (jet : ForcingJet m d U U f fee) :
      ForcingJet m d O O f fee :=
    ⟨jet.smooth.mono sub,(jet.smooth.mono sub).of_le (by simp),jet.budget.2.1,
      fun i hi z hz => jet.budget.2.2 i hi z (sub hz)⟩
  have bill := registered_actual_visit_raw_jet j mask A B change₀ (m:=m) (d:=d)
    (C:=C) (K:=F) (T:=T/R^p) openO (lower cut) ⟨lower first.1,lower first.2⟩
    ⟨lower last.1,lower last.2⟩ (visit p hp R rp O openO sub away) (fun z hz => step z (sub hz))
  apply bill.increase
  dsimp only [registeredActualVisitRawPrice]
  exact le_of_eq (by ring)

#print axioms registered_actual_visit_increment_reading

/-- Construct the source of an individual increment at the registered
center. Compact support follows from the original physical mask. -/
theorem registered_actual_visit_increment {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] (K : Submodule ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (c : X) (d d₂ : Pos) (width : (d₂:ℝ) ≤ 2*(d:ℝ))
    (U : Set X) (op : IsOpen U) (mask : X → ℝ) (proj : X → S →L[ℝ] S)
    (A B change₀ : X → RegisteredClockPair n)
    (compact : HasCompactSupport mask) (guard : tsupport mask ⊆ U)
    {P m : ℕ} {C F T projectionFee : ℝ}
    (cut : ForcingJet m d U U mask C)
    (moving : ForcingJet m d U U proj projectionFee)
    (first : RegisteredClockJet m d U A F) (last : RegisteredClockJet m d U B F)
    (step : ∀ z ∈ U, change₀ z = B z-A z)
    (visit : ∀ p ≤ P, ∀ R : ℝ, 0 < R → ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      RegisteredClockJet m d O change₀ (T/R^p)) :
    let x := fun y : X => c+(d:ℝ) • y
    let raw := registeredActualVisitRaw j mask B - registeredActualVisitRaw j mask A
    ∃ seed : SchwartzMap X (K →L[ℝ] ℂ),
      tsupport (seed : X → K →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport mask ∧
      (∀ y (q : K), seed y q = raw (x y) (proj (x y) q.val)/2) ∧
      RegisteredActualVisitMoments seed P m (registeredActualVisitRawPrice j m C F T) projectionFee ∧
      ∀ other : SchwartzMap X (K →L[ℝ] ℂ),
        (∀ y (q : K), other y q = raw (x y) (proj (x y) q.val)/2) → other = seed := by
  intro x raw
  let f : X → K →L[ℝ] ℂ := fun y =>
    (1/2:ℝ) • (((raw (x y)).comp (proj (x y))).comp K.subtypeL)
  have value (y : X) (q : K) : f y q = raw (x y) (proj (x y) q.val)/2 := by
    change (1/2:ℝ) • raw (x y) (proj (x y) q.val) = _
    rw [Complex.real_smul]
    push_cast
    ring
  have free : RegisteredClockJet m d U change₀ T := by
    simpa only [pow_zero,div_one] using visit 0 (Nat.zero_le P) 1 one_pos U op Subset.rfl (Or.inl rfl)
  have source := registered_actual_visit_raw_jet j mask A B change₀ op cut first last free step
  have jet := visit_projected_jet K c d op raw proj f source moving value
  have finite : IsCompact (x ⁻¹' tsupport mask) :=
    registered_harmonic_support_compact c d.2 mask compact
  have held : tsupport f ⊆ x ⁻¹' tsupport mask := by
    refine closure_minimal ?_ finite.isClosed
    intro y hy
    by_contra away
    have zero : mask (x y) = 0 := image_eq_zero_of_notMem_tsupport away
    apply hy
    apply ContinuousLinearMap.ext
    intro q
    rw [value]
    simp [raw,registeredActualVisitRaw,zero]
  have inside : tsupport f ⊆ x ⁻¹' U := fun _ hz => guard (held hz)
  have sx : Continuous x := continuous_const.add (continuous_id.const_smul (d:ℝ))
  have regular : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport f
    · exact jet.smooth.contDiffAt ((op.preimage sx).mem_nhds (inside hy))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)
  have fin : HasCompactSupport f := finite.of_isClosed_subset (isClosed_tsupport _) held
  let seed := fin.toSchwartzMap regular
  refine ⟨seed,held,value,registered_actual_visit_increment_reading K j c d d₂ width U op
    mask proj A B change₀ seed cut moving first last step visit inside value,?_⟩
  intro other same
  apply DFunLike.ext
  intro y
  apply ContinuousLinearMap.ext
  intro q
  exact (same y q).trans (value y q).symm

#print axioms registered_actual_visit_increment

/-- Summing the projected increments recovers the original prescribed
source. Both endpoint equalities need only hold on the physical support. -/
theorem registered_actual_visit_telescope {S : Type} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] (K : Submodule ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (c : X) (d : Pos)
    (mask : X → ℝ) (proj : X → S →L[ℝ] S)
    (L : ℕ) (A : ℕ → X → RegisteredClockPair n) (paid : X → RegisteredClockPair n)
    (start : ∀ z ∈ tsupport mask, A 0 z = 0) (finish : EqOn (A L) paid (tsupport mask))
    (visit : ℕ → SchwartzMap X (K →L[ℝ] ℂ)) (seed : SchwartzMap X (K →L[ℝ] ℂ)) :
    let x := fun y : X => c+(d:ℝ) • y
    let raw := registeredActualVisitRaw j mask
    (∀ i < L, ∀ y (q : K), visit i y q =
      (raw (A (i+1)) - raw (A i)) (x y) (proj (x y) q.val)/2) →
    (∀ y (q : K), seed y q = raw paid (x y) (proj (x y) q.val)/2) →
    ∀ y (q : K), (∑ i ∈ Finset.range L, visit i y q) = seed y q := by
  intro x raw step original y q
  let a := fun i => raw (A i) (x y) (proj (x y) q.val)/2
  have sum : (∑ i ∈ Finset.range L, visit i y q) = a L - a 0 := by
    calc
      _ = ∑ i ∈ Finset.range L, (a (i+1)-a i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [step i (Finset.mem_range.mp hi),Pi.sub_apply,ContinuousLinearMap.sub_apply,sub_div]
      _ = _ := Finset.sum_range_sub a L
  rw [sum,original]
  by_cases live : x y ∈ tsupport mask
  · have tail : raw (A L) (x y) = raw paid (x y) := by
      unfold raw registeredActualVisitRaw
      rw [finish live]
    have empty : raw (A 0) (x y) = 0 := by
      simp [raw,registeredActualVisitRaw,start _ live,registeredClockForm]
    unfold a
    rw [tail,empty,ContinuousLinearMap.zero_apply,zero_div,sub_zero]
  · have zero : mask (x y) = 0 := image_eq_zero_of_notMem_tsupport live
    simp [a,raw,registeredActualVisitRaw,zero]

#print axioms registered_actual_visit_telescope

/-- The final prefix is read with the physical integer table itself.
Outside the observer chart the common mask kills both formulas. -/
theorem registered_actual_visit_raw_eq_rows {M L : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,X) ∞ M] [BoundarylessManifold 𝓘(ℝ,X) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (T : MixedPhysicalSite (ℕ⊕ℕ) L n M) (W : MixedPhysicalWeight (ℕ⊕ℕ) n M)
    (named : W.label = sampledPrimaryLabel) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (i : Fin W.weight.count) (o : L) (mask : X → ℝ) (held : tsupport mask ⊆ (T.chart o).target) :
    let tab := WeightCarrierTable.integer W.weight W.label (T.phase o) (T.wavelength o)
    let clock := fun z => fullIntegerVelocityOperators tab (T.chart o) z (some i)
    let ka := W.carriers (T.phase o) (T.wavelength o)
    let label := Finsupp.single (Sum.inl i.val : ℕ⊕ℕ) (2:ℤ)
    let rows := quarticFoldedSourceRows j ka ka ka (T.chart o) (T.chart o) label 0 mask
    ∀ z q, registeredActualVisitRaw j mask clock z q =
      (rows.1 z q : ℂ) + Complex.I*(rows.2 z q : ℂ) := by
  intro tab clock ka label rows z q
  by_cases hz : z ∈ (T.chart o).target
  · have real := (registered_actual_double_rows T W W W named j i o mask z hz).1
    have imag := (registered_actual_double_rows T W W W named j i o mask z hz).2
    change rows.1 z = mask z • integerFeedbackStressRead j
      (registeredClockForm (clock z) (-(clock z).1,(clock z).2)) at real
    change rows.2 z = mask z • integerFeedbackStressRead j
      (registeredClockForm (clock z) ((clock z).2,(clock z).1)) at imag
    rw [real,imag] <;> rfl
  · have zero : mask z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (held h))
    simp [registeredActualVisitRaw,rows,quarticFoldedSourceRows,zero]

#print axioms registered_actual_visit_raw_eq_rows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
