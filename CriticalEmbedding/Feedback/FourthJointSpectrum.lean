import CriticalEmbedding.Feedback.FourthPrepaidObservation

/-! One budget for the entire folded nonzero spectrum of the raw fourth source. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeFourthDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeFourthChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» J Cut M : Type*} {S : Type*} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}



local notation "Label" => (κ →₀ ℤ)

/-- One and the same budget controls the full sum over any finite
collection of labels. Coincident sum/difference labels still appear twice. -/
theorem joint_gram_price {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (N : ℕ)
    (p : Option (Fin A.count) → ℝ) (q : Option (Fin B.count) → ℝ)
    (pp : ∀ i, 0 ≤ p i) (pq : ∀ j, 0 ≤ q j) (labels : Finset Label) :
    0 ≤ (∑ m ∈ labels, integerGramSourcePrice ka kb N p q m) ∧
      (∑ m ∈ labels, integerGramSourcePrice ka kb N p q m) ≤ (2*(2:ℝ)^N)*(∑ i,p i)*(∑ j,q j) := by
  let I := Option (Fin A.count) ⊕ Option (Fin B.count)
  let P : I → ℝ := Sum.elim p (fun _ ↦ 0)
  let Q : I → ℝ := Sum.elim (fun _ ↦ 0) q
  let label := jointVelocityLabels ka kb
  have p0 (i : I) : 0 ≤ P i := by cases i with | inl l => exact pp l | inr _ => exact le_rfl
  have q0 (i : I) : 0 ≤ Q i := by cases i with | inl _ => exact le_rfl | inr l => exact pq l
  have clip (t : ℝ) (ht : 0 ≤ t) (l : Label) :
      (∑ m ∈ labels, if l=m then t else 0) ≤ t := by
    by_cases hit : l ∈ labels
    · simp [Finset.sum_ite_eq,hit]
    · simp [Finset.sum_ite_eq,hit,ht]
  have one (i j : I) :
      (∑ m ∈ labels, ((if label i-label j=m then (2:ℝ)^N*P i*Q j else 0) +
        (if label i+label j=m then (2:ℝ)^N*P i*Q j else 0))) ≤
        (2*(2:ℝ)^N*P i)*Q j := by
    let t := (2:ℝ)^N*P i*Q j
    have ht : 0 ≤ t := mul_nonneg (mul_nonneg (by positivity) (p0 _)) (q0 _)
    rw [Finset.sum_add_distrib]
    exact (add_le_add (clip t ht _) (clip t ht _)).trans_eq (by dsimp [t]; ring)
  have lsum : ∑ i, P i = ∑ i, p i := by rw [Fintype.sum_sum_type]; simp [P]
  have rsum : ∑ i, Q i = ∑ i, q i := by rw [Fintype.sum_sum_type]; simp [Q]
  constructor
  · exact Finset.sum_nonneg fun m _ ↦ (integerGramSourcePrice_le_slot_mass ka kb N p q pp pq m).1
  · unfold integerGramSourcePrice forcingResonancePrice
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i, ∑ j, (2*(2:ℝ)^N*P i)*Q j := by
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ ↦ one i j
      _ = (∑ i, 2*(2:ℝ)^N*P i)*(∑ j,Q j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = _ := by rw [← Finset.mul_sum,lsum,rsum]

private theorem joint_gram_pays {A B : QuarticWeight n M}
    {pa : WeightCarrierTable A} {pb : WeightCarrierTable B} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (N : ℕ) (labels : Finset Label)
    (p : Option (Fin A.count) → ℝ) (q : Option (Fin B.count) → ℝ)
    (p0 : ∀ l, 0 ≤ p l) (q0 : ∀ l, 0 ≤ q l) {h δ τ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {R T : ForcingSeedRate} {a b : ℕ} (u : R.Pays h δ τ a (∑ i,p i)) (v : T.Pays h δ τ b (∑ j,q j)) :
    (seedGramRate N R T).Pays h δ τ (a+b) (∑ m ∈ labels, integerGramSourcePrice ka kb N p q m) := by
  let two : ℝ≥0 := 2*(2:ℝ≥0)^N
  have c : (ForcingSeedRate.fixed two).Pays h δ τ 0 (2*(2:ℝ)^N) :=
    ForcingSeedRate.fixed_pays (by positivity) (by simp [two])
  have acc := ((c.mul hh hδ u).mul hh hδ v)
  have raw := joint_gram_price ka kb N p q p0 q0 labels
  simpa only [Nat.zero_add,seedGramRate,two] using acc.down raw.1 raw.2

theorem joint_fourth_pays {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C} (ka : LiftedWeightCarriers pa Label)
    (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (N : ℕ) (labels : Finset Label)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    {h δ τ : ℝ} (hh : 0 < h) (small : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    {U V W : ForcingSeedRate} (ua : (∀ l, 0 ≤ a l) ∧ U.Pays h δ τ 0 (∑ l,a l))
    (vb : (∀ l, 0 ≤ b l) ∧ V.Pays h δ τ 1 (∑ l,b l))
    (wc : (∀ l, 0 ≤ c l) ∧ W.Pays h δ τ 2 (∑ l,c l)) :
    (quarticGramSeedRate N U V W 2).Pays h δ τ 2 (∑ m ∈ labels, quarticSourcePrice ka kb kc N a b c m 2) := by
  have ac := joint_gram_pays ka kc N labels a c ua.1 wc.1 hh hδ ua.2 wc.2
  have ca := joint_gram_pays kc ka N labels c a wc.1 ua.1 hh hδ wc.2 ua.2
  have bb := joint_gram_pays kb kb N labels b b vb.1 vb.1 hh hδ vb.2 vb.2
  change (quarticGramSeedRate N U V W 2).Pays h δ τ 2
    (∑ m ∈ labels, (integerGramSourcePrice ka kc N a c m + integerGramSourcePrice kc ka N c a m
      + integerGramSourcePrice kb kb N b b m))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have ac' : (seedGramRate N U W).Pays h δ τ 2 _ := ac
  exact (ac'.add hh small hδ hτ ca).add hh small hδ hτ bb


theorem one_sided_orbit_cost (labels : Finset Label)
    (one : ∀ m ∈ labels, -m ∉ labels) (Q : Label → ℝ) :
    (∑ m ∈ labels, (Q m + Q (-m))) =
      ∑ m ∈ labels ∪ labels.image (fun a ↦ -a), Q m := by
  classical
  have dis : Disjoint labels (labels.image (fun a ↦ -a)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hj
    exact one m hm hi
  rw [Finset.sum_union dis, Finset.sum_add_distrib,
    Finset.sum_image (fun a _ b _ eqn ↦ neg_injective eqn)]


/-- Owner chart equals observation chart, so no chart-transition or
separate coefficient-loss factor is needed. -/
private theorem folded_same_chart
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {A B C : QuarticWeight n M} {pa : WeightCarrierTable A}
    {pb : WeightCarrierTable B} {pc : WeightCarrierTable C}
    (ka : LiftedWeightCarriers pa Label) (kb : LiftedWeightCarriers pb Label) (kc : LiftedWeightCarriers pc Label)
    (ob : OpenPartialHomeomorph M X) (N : ℕ) (ell : Pos) (O Z : Set X)
    (ho : IsOpen O) (hz : Z ⊆ O) (dest : O ⊆ ob.target) (mask : X → ℝ) {P : ℝ}
    (cut : ForcingJet N ell O Z mask P)
    (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ) (c : Option (Fin C.count) → ℝ)
    (ja : FullVelocityJetTable pa ob N ell O Z a) (jb : FullVelocityJetTable pb ob N ell O Z b)
    (jc : FullVelocityJetTable pc ob N ell O Z c)
    (m : Label) :
    let Q := fun d ↦ quarticSourcePrice ka kb kc N a b c d 2
    let p := (2:ℝ)^N * P * (‖integerFeedbackStressRead j‖ * (Q m + Q (-m)))
    let Y₀ := quarticFoldedSourceRows j ka kb kc ob ob m 2 mask
    ForcingJet N ell O Z Y₀.1 p ∧ ForcingJet N ell O Z Y₀.2 p := by
  intro Q p Y₀
  have pos := quarticIntegerBinary_jet ka kb kc ob N ell O Z ho hz a b c m 2 ja (fun _ ↦ jb) (fun _ ↦ jc)
  have neg := quarticIntegerBinary_jet ka kb kc ob N ell O Z ho hz a b c (-m) 2 ja (fun _ ↦ jb) (fun _ ↦ jc)
  let R := (ob : M → X) ∘ (ob.symm : X → M)
  have idO : EqOn R id O := fun _ h ↦ ob.right_inv (dest h)
  have same (x : X) (hx : x ∈ O) : fderiv ℝ R x = ContinuousLinearMap.id ℝ X :=
    by rw [(idO.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq,fderiv_id]
  have left := ForcingJet.product ho hz cut (ForcingJet.linear ho hz (integerFeedbackStressRead j)
    (ForcingJet.add ho hz pos.1 neg.1))
  have right := ForcingJet.product ho hz cut (ForcingJet.linear ho hz (integerFeedbackStressRead j)
    (ForcingJet.sub ho hz neg.2 pos.2))
  rw [add_comm (quarticSourcePrice ka kb kc N a b c (-m) 2) (quarticSourcePrice ka kb kc N a b c m 2)] at right
  unfold R at same idO
  refine ⟨ForcingJet.congr ho hz left ?_,ForcingJet.congr ho hz right ?_⟩
  · intro y hy
    dsimp only [Y₀,quarticFoldedSourceRows]
    rw [same y hy,idO hy] <;> rfl
  · intro y hy
    dsimp only [Y₀,quarticFoldedSourceRows]
    rw [same y hy,idO hy] <;> rfl

private theorem shrink_table
    {W : QuarticWeight n M} {p : WeightCarrierTable W}
    {ob : OpenPartialHomeomorph M X} {N : ℕ} {ell : Pos} {O Z U : Set X} {a : Option (Fin W.count) → ℝ}
    (sub : U ⊆ O) (jet : FullVelocityJetTable p ob N ell O Z a) :
    FullVelocityJetTable p ob N ell U Z a := by
  intro i
  exact ⟨⟨(jet i).1.smooth.mono sub,(jet i).1.budget.1.mono sub,(jet i).1.budget.2⟩,
    ⟨(jet i).2.smooth.mono sub,(jet i).2.budget.1.mono sub,(jet i).2.budget.2⟩⟩


variable [DecidableEq «ι»]

def foldedOperator (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (N : ℕ) : ℝ :=
  (2:ℝ)^N*(carrierObservationCutoffPrice L.atlas N:ℝ)*‖integerFeedbackStressRead j‖

/-- Select three windows once.  The same open set, observed slot fees,
and universal label prices work for *every* finite nonzero orbit section. -/
theorem observed_joint_spectrum
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U V Z : Weight)
    (i : «ι») (z : X) (N : ℕ) (ell : Pos) (A B C : ForcingSeedRate)
    {τ : ℝ} (ht : 0 ≤ τ)
    (centers : «ι» → X) (d : Pos) (number : Fin n → ℤ) (small : (d:ℝ) ≤ 1) (fit : (ell:ℝ) ≤ d)
    (body : z ∈ physicalGridSourceBody L.atlas L.center L.scale centers d i number)
    (first : L.observedVelocityWindow U i N ell A τ 0 z)
    (second : L.observedVelocityWindow V i N ell B τ 1 z)
    (third : L.observedVelocityWindow Z i N ell C τ 2 z) :
    let e := L.chart i
    let k := fun W : Weight ↦ W.carriers (L.phase i) (L.wavelength i)
    let χ := physicalGridMask L.atlas L.center L.scale centers d i number ∘ (e.symm : X → M)
    let rows := fun m ↦ quarticFoldedSourceRows j (k U) (k V) (k Z) e e m 2 χ
    let fee := quarticGramSeedRate N A B C 2
    ∃ O : Set X, ∃ price : Label → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ e.target ∧
      (∀ m, ForcingJet N ell O {z} (rows m).1 (price m) ∧ ForcingJet N ell O {z} (rows m).2 (price m)) ∧
      ∀ labels : Finset Label, (∀ m ∈ labels, -m ∉ labels) →
        (∑ m ∈ labels, price m) ≤ foldedOperator j L N * fee.value L.amplitude L.δ τ 2 := by
  intro e k χ rows fee
  obtain ⟨O₁,a,o₁,h₁,t₁,ja,ma⟩ := first
  obtain ⟨O₂,b,o₂,h₂,t₂,jb,mb⟩ := second
  obtain ⟨O₃,c,o₃,h₃,t₃,jc,mc⟩ := third
  let O := O₁ ∩ O₂ ∩ O₃
  have op : IsOpen O := (o₁.inter o₂).inter o₃
  have hit : z ∈ O := ⟨⟨h₁,h₂⟩,h₃⟩
  have aim : O ⊆ e.target := fun _ h ↦ t₁ h.1.1
  let Q := fun m ↦ quarticSourcePrice (k U) (k V) (k Z) N a b c m 2
  let K := (carrierObservationCutoffPrice L.atlas N:ℝ)
  let price := fun m ↦ (2:ℝ)^N * K * (‖integerFeedbackStressRead j‖ * (Q m + Q (-m)))
  refine ⟨O,price,op,hit,aim,?_,?_⟩
  · intro m
    have cut := (carrierObservationCutoffPrice_spec L N centers d small i number ell fit O op aim z hit body τ).1
    exact folded_same_chart j (k U) (k V) (k Z) e N ell O {z} op (Set.singleton_subset_iff.mpr hit) aim χ cut
      a b c (shrink_table (show O ⊆ O₁ from fun _ h ↦ h.1.1) ja)
      (shrink_table (show O ⊆ O₂ from fun _ h ↦ h.1.2) jb)
      (shrink_table (show O ⊆ O₃ from fun _ h ↦ h.2) jc) m
  intro labels one
  have source := joint_fourth_pays (k U) (k V) (k Z) N (labels ∪ labels.image (fun m ↦ -m))
    a b c L.positive L.small (Real.rpow_pos_of_pos L.positive L.exponent) ht
    ⟨fun l ↦ (ja l).1.budget.2.1,ma⟩ ⟨fun l ↦ (jb l).1.budget.2.1,mb⟩ ⟨fun l ↦ (jc l).1.budget.2.1,mc⟩
  have nn : 0 ≤ foldedOperator j L N :=
    mul_nonneg (mul_nonneg (by positivity) (carrierObservationCutoffPrice L.atlas N).2) (norm_nonneg (integerFeedbackStressRead j))
  calc
    _ = foldedOperator j L N * (∑ m ∈ labels, (Q m + Q (-m))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      unfold price foldedOperator K
      ring
    _ ≤ _ := by rw [one_sided_orbit_cost labels one]; exact mul_le_mul_of_nonneg_left source.bound nn


private theorem joint_fee_at_gain (N : ℕ) (A B C : ForcingSeedRate)
    {h δ τ E₀ b : ℝ} (hh : 0 < h) (small : h ≤ 1) (width : δ = h^(E₀+2*b))
    (ac : ((A.loss:ℝ)+(C.loss:ℝ))*τ ≤ E₀/160)
    (bb : ((B.loss:ℝ)+(B.loss:ℝ))*τ ≤ E₀/160) :
    let fee := quarticGramSeedRate N A B C 2
    (signedGain E₀ h)⁻¹ * fee.value h δ τ 2 ≤ (fee.coefficient:ℝ)*h^(E₀/40-6*b) := by
  intro fee
  have cap : (fee.loss:ℝ)*τ ≤ E₀/160 := by
    change ((max (max (0+A.loss+C.loss) (0+C.loss+A.loss)) (0+B.loss+B.loss):ℝ≥0):ℝ)*τ ≤ _
    simp only [zero_add,add_comm C.loss A.loss,max_self]
    rcases le_total (A.loss+C.loss) (B.loss+B.loss) with left | right
    · rw [max_eq_right left, NNReal.coe_add]; exact bb
    · rw [max_eq_left right, NNReal.coe_add]; exact ac
  have amp : signedGain E₀ h = h^(E₀*(-3:ℝ)+(-(E₀/32))) := by
    unfold signedGain
    rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  have inverse : (signedGain E₀ h)⁻¹ = h^(-(E₀*(-3:ℝ)+(-(E₀/32)))) :=
    (congrArg Inv.inv amp).trans (Real.rpow_neg hh.le _).symm
  have width' : δ^(-3*(2:ℝ)/2) = h^((E₀+2*b)*(-3:ℝ)) := by
    rw [width,show (-3*(2:ℝ)/2) = -3 by norm_num,← Real.rpow_mul hh.le]
  change _ * ((fee.coefficient:ℝ)*h^(-(fee.loss:ℝ)*τ)*δ^(-3*(2:ℝ)/2)) ≤ _
  calc
    _ = (fee.coefficient:ℝ) *
        ((h^(-(E₀*(-3:ℝ)+(-(E₀/32)))) * h^(-(fee.loss:ℝ)*τ)) * h^((E₀+2*b)*(-3:ℝ))) := by
      rw [inverse,width']
      ring
    _ ≤ _ := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh small
        (by linarith only [cap])) fee.coefficient.2

/-- All nonzero carrier pairs of the same second and third choices. The
exponent is relative to the fourth gain, not a bound on a solved residual. -/
theorem observed_joint_at_gain
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U V Z : Weight)
    (i : «ι») (z : X) (N : ℕ) (ell : Pos) (A B C : ForcingSeedRate)
    {τ E₀ b : ℝ} (ht : 0 ≤ τ) (width : L.δ = L.amplitude^(E₀+2*b))
    (ac : ((A.loss:ℝ)+(C.loss:ℝ))*τ ≤ E₀/160)
    (bb : ((B.loss:ℝ)+(B.loss:ℝ))*τ ≤ E₀/160)
    (centers : «ι» → X) (d : Pos) (number : Fin n → ℤ) (small : (d:ℝ) ≤ 1) (fit : (ell:ℝ) ≤ d)
    (body : z ∈ physicalGridSourceBody L.atlas L.center L.scale centers d i number)
    (first : L.observedVelocityWindow U i N ell A τ 0 z)
    (second : L.observedVelocityWindow V i N ell B τ 1 z)
    (third : L.observedVelocityWindow Z i N ell C τ 2 z) :
    let e := L.chart i
    let k := fun W : Weight ↦ W.carriers (L.phase i) (L.wavelength i)
    let χ := physicalGridMask L.atlas L.center L.scale centers d i number ∘ (e.symm : X → M)
    let rows := fun m ↦ quarticFoldedSourceRows j (k U) (k V) (k Z) e e m 2 χ
    let fee := quarticGramSeedRate N A B C 2
    let g := signedGain E₀ L.amplitude
    ∃ O : Set X, ∃ price : Label → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ e.target ∧
      (∀ m, ForcingJet N ell O {z} (g⁻¹ • (rows m).1) (price m) ∧
          ForcingJet N ell O {z} (g⁻¹ • (rows m).2) (price m)) ∧
      ∀ labels : Finset Label, (∀ m ∈ labels, -m ∉ labels) →
        (∑ m ∈ labels, price m) ≤ (foldedOperator j L N * fee.coefficient)*L.amplitude^(E₀/40-6*b) := by
  intro e k χ rows fee g
  obtain ⟨O,p,op,hit,aim,prices,all⟩ :=
    observed_joint_spectrum j L U V Z i z N ell A B C ht centers d number small fit body first second third
  have gp : 0 < g := by
    have : 0 < L.amplitude := L.positive
    unfold g signedGain
    positivity
  have nn : 0 ≤ foldedOperator j L N :=
    mul_nonneg (mul_nonneg (by positivity) (carrierObservationCutoffPrice L.atlas N).2) (norm_nonneg (integerFeedbackStressRead j))
  have hz : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr hit
  refine ⟨O,fun m ↦ |g⁻¹| * p m,op,hit,aim,?_,?_⟩
  · intro m
    exact ⟨ForcingJet.scale op hz g⁻¹ (prices m).1,ForcingJet.scale op hz g⁻¹ (prices m).2⟩
  intro labels one
  rw [← Finset.mul_sum,abs_of_pos (inv_pos.mpr gp)]
  apply (mul_le_mul_of_nonneg_left (all labels one) (inv_nonneg.mpr gp.le)).trans
  rw [mul_left_comm, mul_assoc (foldedOperator j L N) (fee.coefficient:ℝ)]
  exact mul_le_mul_of_nonneg_left (joint_fee_at_gain N A B C L.positive L.small width ac bb) nn


section Actual
variable {T F Cut₂ : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq Cut₂]

/-- The projected tableau lives on *one* open patch with the same
second and third stage outputs, including their actual means. Outside
the degree-four observed words the coefficient vanishes as a germ. -/
theorem selected_joint_at_gain
    (j : T ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    {L : Site} {U : Weight} {cover : MixedPrimaryCover L U}
    {R₀ R₁ : MixedInverseRates} {c₀ c₁ : MixedStageRates} {n₀ n₁ d₀ d₁ : ℕ}
    (s : MixedStageInput (Cut:=Cut) (q:=q) j dual basis L R₀ c₀ n₀ d₀ U U U 0 cover)
    (t : MixedStageInput (Cut:=Cut₂) (q:=q) j dual basis L R₁ c₁ n₁ d₁ U (s.output j dual basis) U 1 cover)
    (i : «ι») (z : X) (N : ℕ) (ell : Pos) (A B C : ForcingSeedRate)
    {τ E₀ b : ℝ} (ht : 0 ≤ τ) (width : L.δ = L.amplitude^(E₀+2*b))
    (ac : ((A.loss:ℝ)+(C.loss:ℝ))*τ ≤ E₀/160)
    (bb : ((B.loss:ℝ)+(B.loss:ℝ))*τ ≤ E₀/160)
    (centers : «ι» → X) (d : Pos) (number : Fin n → ℤ) (small : (d:ℝ) ≤ 1) (fit : (ell:ℝ) ≤ d)
    (body : z ∈ physicalGridSourceBody L.atlas L.center L.scale centers d i number)
    (first : L.observedVelocityWindow U i N ell A τ 0 z)
    (second : L.observedVelocityWindow (s.output j dual basis) i N ell B τ 1 z)
    (third : L.observedVelocityWindow (t.output j dual basis) i N ell C τ 2 z) :
    let e := L.chart i
    let P := integerObservedPrimaries L.chart cover.source cover.body cover.primary i z
    let k := fun W : Weight ↦ W.carriers (L.phase i) (L.wavelength i)
    let χ := physicalGridMask L.atlas L.center L.scale centers d i number ∘ (e.symm : X → M)
    let rows := fun m ↦ quarticFoldedSourceRows j (k U) (k (s.output j dual basis))
      (k (t.output j dual basis)) e e m 2 χ
    let fee := quarticGramSeedRate N A B C 2
    let g := signedGain E₀ L.amplitude
    ∃ O : Set X, ∃ price : Label → ℝ, IsOpen O ∧ z ∈ O ∧ O ⊆ e.target ∧
      (∀ m, ForcingJet N ell O {z} (g⁻¹ • (rows m).1) (price m) ∧
          ForcingJet N ell O {z} (g⁻¹ • (rows m).2) (price m)) ∧
      (∀ m, ∀ radius : ℝ, 0 ≤ radius → radius ≤ (ell:ℝ) →
          IntegerReturnInput O {z} (physicalGridSourceBody L.atlas L.center L.scale centers d i number)
            radius N (price m) (g⁻¹ • rows m)) ∧
      (∀ m, m ∉ integerPrimaryWords P 4 → ∀ y ∈ O, (rows m).1 y = 0 ∧ (rows m).2 y = 0) ∧
      ∀ labels : Finset Label, (∀ m ∈ labels, -m ∉ labels) →
        (∑ m ∈ labels, price m) ≤ (foldedOperator j L N * fee.coefficient)*L.amplitude^(E₀/40-6*b) := by
  intro e P k χ rows fee g
  let V := s.output j dual basis
  let Z := t.output j dual basis
  obtain ⟨O,p,op,hit,aim,prices,all⟩ := observed_joint_at_gain j L U V Z i z N ell A B C ht
    width ac bb centers d number small fit body first second third
  obtain ⟨O₀,opened,center,carry⟩ :=
    exists_primary_patch_at_observation L.chart cover.source cover.body cover.closed i z (aim hit)
  let Ω := O ∩ O₀
  have op' : IsOpen Ω := op.inter opened
  have inside : Ω ⊆ e.target := fun _ h ↦ aim h.1
  refine ⟨Ω,p,op',⟨hit,center⟩,inside,?_,?_,?_,all⟩
  · intro m
    have sub : Ω ⊆ O := Set.inter_subset_left
    exact ⟨⟨(prices m).1.smooth.mono sub,(prices m).1.budget.1.mono sub,(prices m).1.budget.2⟩,
      ⟨(prices m).2.smooth.mono sub,(prices m).2.budget.1.mono sub,(prices m).2.budget.2⟩⟩
  · intro m radius pos smaller
    have sub : Ω ⊆ O := Set.inter_subset_left
    refine ⟨(prices m).1.smooth.mono sub,(prices m).2.smooth.mono sub,?_,?_⟩
    · intro y hy out
      have zero : χ y = 0 := by
        by_contra nonzero
        apply out
        exact ⟨e.symm y,subset_tsupport _ nonzero,e.right_inv (inside hy)⟩
      change g⁻¹ • (rows m).1 y = 0 ∧ g⁻¹ • (rows m).2 y = 0
      simp only [rows,quarticFoldedSourceRows,zero,zero_smul,smul_zero,and_self]
    · intro l hl y hy
      have pow := pow_le_pow_left₀ pos smaller l
      exact ⟨(mul_le_mul_of_nonneg_right pow (norm_nonneg _)).trans ((prices m).1.budget.2.2 l hl y hy),
        (mul_le_mul_of_nonneg_right pow (norm_nonneg _)).trans ((prices m).2.budget.2.2 l hl y hy)⟩
  have supply := quartic_velocity_words_of_physical_returns (k U) (k V) (k Z) L.chart cover.source
    cover.body cover.primary i z Ω (fun y hy ↦ carry y hy.2) cover.realBody cover.imagBody cover.label
    (s.uses_source j dual basis i Ω op' inside) (t.uses_source j dual basis i Ω op' inside)
  intro m outside y hy
  have words (u v : X) : IntegerTableOn P 4 (L.forcing U V Z 2 i u v y) :=
    (((physicalGram_integerTableOn (k U) (k Z) P 1 3 e y u v
      (supply.1 y hy u) (supply.2.2 y hy v)).add
      (physicalGram_integerTableOn (k Z) (k U) P 3 1 e y u v
      (supply.2.2 y hy u) (supply.1 y hy v))).add
      (physicalGram_integerTableOn (k V) (k V) P 2 2 e y u v
      (supply.2.1 y hy u) (supply.2.1 y hy v))).neg
  let H := fun a ↦ quarticIntegerBinary (k U) (k V) (k Z) e y a 2
  have off (a : Label) (ha : a ∉ integerPrimaryWords P 4) : (H a).1 = 0 ∧ (H a).2 = 0 := by
    constructor
    · ext u v
      exact (quarticIntegerBinary_apply (k U) (k V) (k Z) e y u v a 2).1.trans (words u v a ha).1
    · ext u v
      exact (quarticIntegerBinary_apply (k U) (k V) (k Z) e y u v a 2).2.trans (words u v a ha).2
  obtain ⟨p₀,q₀⟩ := off m outside
  obtain ⟨p₁,q₁⟩ := off (-m) (fun yes ↦ outside (by simpa using integerPrimaryWords_neg yes))
  dsimp only [H,V,Z] at p₀ q₀ p₁ q₁
  dsimp only [rows,quarticFoldedSourceRows,Function.comp_apply]
  have zeroComp (J₀ : X →L[ℝ] X) : (0 : ChartForm X).bilinearComp J₀ J₀ = 0 := by
    ext u v; rfl
  simp only [e.right_inv (inside hy),p₀,q₀,p₁,q₁,zero_add,sub_self,zeroComp,map_zero,smul_zero,and_self]
end Actual

#print axioms joint_fourth_pays
#print axioms observed_joint_spectrum
#print axioms observed_joint_at_gain
#print axioms selected_joint_at_gain
end CriticalEmbedding.Convergence.FourthPolarization
