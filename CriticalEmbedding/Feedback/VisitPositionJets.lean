import CriticalEmbedding.Feedback.ClockVisits
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Convergence Convergence.Smoothing
open CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 26000

private abbrev visitMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev visitMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev visitMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] visitMapNorm visitMapSeminorm visitMapSpace

private abbrev visitMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev visitMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := visitMapNorm A B
  infer_instance

attribute [local instance 2300] visitMapOpNorm visitMapTopology

private abbrev visitDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] visitDualSeminorm

private abbrev visitFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev visitFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] visitFormNorm visitFormSeminorm

private abbrev visitFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] visitFormSpace


section RegisteredVisitGram
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

/-- A single spatial derivative costs one whole input width.
Any smaller output width, including half the input width, is free. -/
theorem registered_visit_position_derivative
    {m J : ℕ} {ell w : Pos} {O : Set X} {f : X → Y} {speed : ℝ}
    (op : IsOpen O) (order : m+1 ≤ J) (narrow : (w:ℝ) ≤ ell)
    (pos : ForcingJet J ell O O f ((ell:ℝ)*speed)) :
    ForcingJet m w O O (fderiv ℝ f) speed := by
  have nn : 0 ≤ speed := by
    apply le_of_mul_le_mul_left _ ell.property
    rw [mul_zero]
    exact pos.budget.2.1
  apply ForcingJet.derivative op pos.smooth nn
  intro j hj x hx
  apply le_of_mul_le_mul_left _ ell.property
  have small := pow_le_pow_left₀ w.property.le narrow j
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (norm_nonneg _))
    ell.property.le).trans ?_
  rw [← mul_assoc,← pow_succ']
  exact pos.budget.2.2 (j+1) ((Nat.succ_le_succ hj).trans order) x hx

/-- Retain both ordered products before reading the stress. The
coefficient of the large factor is linear in the velocity difference. -/
theorem registered_visit_clock_difference
    {m : ℕ} {w : Pos} {O : Set X} (op : IsOpen O)
    (A B : X → RegisteredClockPair n) {b r : ℝ}
    (base : RegisteredClockJet m w O A b)
    (tail : RegisteredClockJet m w O (B-A) r) :
    ForcingJet m w O O (fun y => registeredClockForm (B y) (B y) -
      registeredClockForm (A y) (A y)) (2^m*((2*b+r)*r)) := by
  have sum : RegisteredClockJet m w O (A+(B-A)) (b+r) :=
    ⟨ForcingJet.add op Subset.rfl base.1 tail.1,ForcingJet.add op Subset.rfl base.2 tail.2⟩
  rw [show A+(B-A) = B by abel] at sum
  have jet := ForcingJet.add op Subset.rfl
    (registered_clock_form_jet m w O op (B-A) B r (b+r) tail sum)
    (registered_clock_form_jet m w O op A (B-A) b r base tail)
  rw [show (2:ℝ)^m*r*(b+r) + 2^m*b*r = 2^m*((2*b+r)*r) by ring] at jet
  apply ForcingJet.congr op Subset.rfl jet
  intro y _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ)*(inner ℝ ((B y).1 u) ((B y).1 v) + inner ℝ ((B y).2 u) ((B y).2 v)) -
    (1/2:ℝ)*(inner ℝ ((A y).1 u) ((A y).1 v) + inner ℝ ((A y).2 u) ((A y).2 v)) =
    (1/2:ℝ)*(inner ℝ ((B y).1 u - (A y).1 u) ((B y).1 v) +
      inner ℝ ((B y).2 u - (A y).2 u) ((B y).2 v)) +
    (1/2:ℝ)*(inner ℝ ((A y).1 u) ((B y).1 v - (A y).1 v) +
      inner ℝ ((A y).2 u) ((B y).2 v - (A y).2 v))
  rw [inner_sub_left,inner_sub_left,inner_sub_right,inner_sub_right]
  ring

/-- The two unrotated differentials of the real installed fields. -/
def registeredVisitVelocity (ob : OpenPartialHomeomorph M X) (F H : M → Y) :
    X → RegisteredClockPair n :=
  fun z => (fderiv ℝ (F ∘ (ob.symm : X → M)) z, fderiv ℝ (H ∘ (ob.symm : X → M)) z)

theorem registered_visit_chart_form
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F H : M → Y)
    (sf : ContDiffOn ℝ ∞ (F ∘ (ob.symm : X → M)) ob.target)
    (sh : ContDiffOn ℝ ∞ (H ∘ (ob.symm : X → M)) ob.target)
    (y : X) (hy : y ∈ ob.target) :
    chartTensorField ob (physicalHermitianMeanTensor F H).val y =
      registeredClockForm (registeredVisitVelocity ob F H y) (registeredVisitVelocity ob F H y) := by
  have same (P : M → Y) (sp : ContDiffOn ℝ ∞ (P ∘ (ob.symm : X → M)) ob.target)
      (u : X) : weightChartVelocity ob P y u = fderiv ℝ (P ∘ (ob.symm : X → M)) y u := by
    have repr : MDifferentiableAt IM 𝓘(ℝ,Y) (P ∘ (ob.symm : X → M)) y :=
      ((sp.contDiffAt (ob.open_target.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
    have chart := (contMDiffAt_of_mem_maximalAtlas hob (ob.map_target hy)).mdifferentiableAt (by simp)
    have md : MDifferentiableAt IM 𝓘(ℝ,Y) P (ob.symm y) := by
      apply (repr.comp_of_eq (ob.symm y) chart (ob.right_inv hy)).congr_of_eventuallyEq
      filter_upwards [ob.open_source.mem_nhds (ob.map_target hy)] with x hx
      change P x = P (ob.symm (ob x))
      rw [ob.left_inv hx]
    exact (fderiv_chart_repr_apply P ob hob hy md u).symm
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity ob F y u) (weightChartVelocity ob F y v) +
      inner ℝ (weightChartVelocity ob H y u) (weightChartVelocity ob H y v)) = _
  rw [same F sf u,same F sf v,same H sh u,same H sh v]
  <;> rfl

/-- True chart Gram difference, for one slot or for sums assembled
before taking the Gram. No smoothness of the demodulating phase is used. -/
theorem registered_visit_gram_of_positions
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (F H A B : M → Y) {m J : ℕ} {ell w : Pos} {b r : ℝ}
    (order : m+1 ≤ J) (narrow : (w:ℝ) ≤ ell)
    (base : ForcingJet J ell ob.target ob.target (A ∘ (ob.symm : X → M)) ((ell:ℝ)*b) ∧
      ForcingJet J ell ob.target ob.target (B ∘ (ob.symm : X → M)) ((ell:ℝ)*b))
    (tail : ForcingJet J ell ob.target ob.target ((F-A) ∘ (ob.symm : X → M)) ((ell:ℝ)*r) ∧
      ForcingJet J ell ob.target ob.target ((H-B) ∘ (ob.symm : X → M)) ((ell:ℝ)*r)) :
    RegisteredClockJet m w ob.target
      (registeredVisitVelocity ob F H - registeredVisitVelocity ob A B) r ∧
    ForcingJet m w ob.target ob.target
      (chartTensorField ob (physicalHermitianMeanTensor F H).val -
        chartTensorField ob (physicalHermitianMeanTensor A B).val) (2^m*((2*b+r)*r)) := by
  have op := ob.open_target
  have read (f a : X → Y)
      (p : ForcingJet J ell ob.target ob.target a ((ell:ℝ)*b))
      (q : ForcingJet J ell ob.target ob.target (f-a) ((ell:ℝ)*r)) :
      ContDiffOn ℝ ∞ f ob.target ∧
      ForcingJet m w ob.target ob.target (fderiv ℝ f - fderiv ℝ a) r := by
    have reg := q.smooth.add p.smooth
    change ContDiffOn ℝ ∞ (f-a+a) ob.target at reg
    rw [sub_add_cancel] at reg
    refine ⟨reg,ForcingJet.congr op Subset.rfl
      (registered_visit_position_derivative op order narrow q) ?_⟩
    intro y hy
    exact (fderiv_sub ((reg.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
      ((p.smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))).symm
  have re := read (F ∘ (ob.symm : X → M)) (A ∘ (ob.symm : X → M)) base.1 tail.1
  have im := read (H ∘ (ob.symm : X → M)) (B ∘ (ob.symm : X → M)) base.2 tail.2
  have first : RegisteredClockJet m w ob.target (registeredVisitVelocity ob A B) b :=
    ⟨registered_visit_position_derivative op order narrow base.1,
      registered_visit_position_derivative op order narrow base.2⟩
  have rest : RegisteredClockJet m w ob.target
      (registeredVisitVelocity ob F H - registeredVisitVelocity ob A B) r := ⟨re.2,im.2⟩
  refine ⟨rest,ForcingJet.congr op Subset.rfl (registered_visit_clock_difference op
    (registeredVisitVelocity ob A B) (registeredVisitVelocity ob F H) first rest) ?_⟩
  intro y hy
  rw [Pi.sub_apply,registered_visit_chart_form ob hob F H re.1 im.1 y hy,
    registered_visit_chart_form ob hob A B base.1.smooth base.2.smooth y hy]

#print axioms registered_visit_gram_of_positions

#print axioms registered_visit_position_derivative
#print axioms registered_visit_clock_difference
#print axioms registered_visit_chart_form
theorem registered_velocity_at_slot (W : QuarticWeight n M)
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M) (i : Fin W.count)
    (sf : ContDiffOn ℝ ∞ (W.realField i ∘ (ob.symm : X → M)) ob.target)
    (sh : ContDiffOn ℝ ∞ (W.imagField i ∘ (ob.symm : X → M)) ob.target)
    (y : X) (hy : y ∈ ob.target) :
    bandVelocity W i ob y = registeredVisitVelocity ob (W.realField i) (W.imagField i) y := by
  have same (P : M → Y) (sp : ContDiffOn ℝ ∞ (P ∘ (ob.symm : X → M)) ob.target)
      (u : X) : weightChartVelocity ob P y u = fderiv ℝ (P ∘ (ob.symm : X → M)) y u := by
    have repr : MDifferentiableAt IM 𝓘(ℝ,Y) (P ∘ (ob.symm : X → M)) y :=
      ((sp.contDiffAt (ob.open_target.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
    have chart := (contMDiffAt_of_mem_maximalAtlas hob (ob.map_target hy)).mdifferentiableAt (by simp)
    have md : MDifferentiableAt IM 𝓘(ℝ,Y) P (ob.symm y) := by
      apply (repr.comp_of_eq (ob.symm y) chart (ob.right_inv hy)).congr_of_eventuallyEq
      filter_upwards [ob.open_source.mem_nhds (ob.map_target hy)] with x hx
      change P x = P (ob.symm (ob x))
      rw [ob.left_inv hx]
    exact (fderiv_chart_repr_apply P ob hob hy md u).symm
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    exact same (W.realField i) sf v
  · apply ContinuousLinearMap.ext
    intro v
    exact same (W.imagField i) sh v

#print axioms registered_velocity_at_slot

theorem visit_zero_value {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : X → H} {w : Pos} {G : Set X} {x : X} {a : ℝ}
    (hx : x ∈ G) (paid : ForcingJet 0 w G G A a) : ‖A x‖ ≤ a := by
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.budget.2.2 0 le_rfl x hx

#print axioms visit_zero_value

private theorem velocity_displacement_bound {J : ℕ} {ell : Pos} {O : Set X} {b r : ℝ}
    (op : IsOpen O) (order : 1 ≤ J) (A F : X → Y)
    (high : ForcingJet J ell O O A ((ell:ℝ)*b))
    (gap : ForcingJet J ell O O (F-A) ((ell:ℝ)*r)) :
    ContDiffOn ℝ ∞ F O ∧ ∀ x ∈ O, ‖fderiv ℝ A x‖ ≤ b ∧
      ‖fderiv ℝ F x - fderiv ℝ A x‖ ≤ r := by
  have smooth : ContDiffOn ℝ ∞ (F-A+A) O := gap.smooth.add high.smooth
  rw [sub_add_cancel] at smooth
  refine ⟨smooth,?_⟩
  intro x hx
  have first : ForcingJet 0 ell O O (fderiv ℝ A) b :=
    registered_visit_position_derivative op order le_rfl high
  have rest : ForcingJet 0 ell O O (fderiv ℝ (F-A)) r :=
    registered_visit_position_derivative op order le_rfl gap
  have dx := (smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have da := (high.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  rw [← fderiv_sub dx da]
  exact ⟨visit_zero_value hx first,visit_zero_value hx rest⟩

theorem registered_velocity_pair_prices {W U : QuarticWeight n M}
    (ob : OpenPartialHomeomorph M X) (hob : ob ∈ maximalAtlas IM ∞ M)
    (j : Fin W.count) (l : Fin U.count)
    {J : ℕ} {ell : Pos} {b r : ℝ} (order : 1 ≤ J)
    (base : ForcingJet J ell ob.target ob.target (W.realField j ∘ (ob.symm : X → M)) ((ell:ℝ)*b) ∧
      ForcingJet J ell ob.target ob.target (W.imagField j ∘ (ob.symm : X → M)) ((ell:ℝ)*b))
    (tail : ForcingJet J ell ob.target ob.target
        ((U.realField l-W.realField j) ∘ (ob.symm : X → M)) ((ell:ℝ)*r) ∧
      ForcingJet J ell ob.target ob.target
        ((U.imagField l-W.imagField j) ∘ (ob.symm : X → M)) ((ell:ℝ)*r)) :
    ∀ x ∈ ob.target,
      registeredPackSize (bandVelocity W j ob x) ≤ b ∧
      registeredPackSize (bandVelocity U l ob x - bandVelocity W j ob x) ≤ r := by
  have real := velocity_displacement_bound ob.open_target order
    (W.realField j ∘ (ob.symm : X → M)) (U.realField l ∘ (ob.symm : X → M)) base.1 tail.1
  have imag := velocity_displacement_bound ob.open_target order
    (W.imagField j ∘ (ob.symm : X → M)) (U.imagField l ∘ (ob.symm : X → M)) base.2 tail.2
  intro x hx
  have dq := real.2 x hx
  have dp := imag.2 x hx
  rw [registered_velocity_at_slot W ob hob j base.1.smooth base.2.smooth x hx,
    registered_velocity_at_slot U ob hob l real.1 imag.1 x hx]
  exact ⟨max_le dq.1 dp.1,max_le dq.2 dp.2⟩

#print axioms registered_velocity_pair_prices

end RegisteredVisitGram

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
