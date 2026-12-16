import CriticalEmbedding.Convergence.PhysicalReachedNormalTransport

/-! The positive derivatives of the original material row pay the synthesis
map, even when the divided second form has no early uniform value bound. -/

noncomputable section
open Set Filter Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1 Smoothing
variable {n : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
open Module Endpoint.PrimaryGaussianTransport NewBatch09

open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget GlobalEmbedding.Continuation
open scoped ComplexOrder
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
namespace ReachedNormal
private abbrev positiveMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev positiveMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev positiveMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] positiveMapNorm positiveMapSeminorm positiveMapSpace

private abbrev positiveMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev positiveMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := positiveMapNorm A B
  infer_instance

attribute [local instance 2300] positiveMapOpNorm positiveMapTopology

private abbrev positiveDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] positiveDualSeminorm

private abbrev positiveFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev positiveFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] positiveFormNorm positiveFormSeminorm

private abbrev positiveFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] positiveFormSpace
open SignedPencils.P04 GlobalEmbedding.Upgrade NewBatch01 NewBatch06
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {q : ℕ}
local notation "Q" => E q

local notation "Riesz" => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv

/-- A change of normal bases need not be orthogonal. The metric sections
of the two rows agree whenever the two right hand sides cut out the same
affine subset of the symmetric tensor space. -/
private theorem metric_section_same_fibre (h : S ≃L[ℝ] StrongDual ℝ S)
    (pos : ∀ v : S, v ≠ 0 → 0 < h v v)
    {B D₁ : S →L[ℝ] Q} (hb : Surjective B) (hd : Surjective D₁)
    (a b : Q) (same : ∀ v, B v = a ↔ D₁ v = b) :
    metricRowRightInverse h B a = metricRowRightInverse h D₁ b := by
  let r := metricRowRightInverse h B a
  let s := metricRowRightInverse h D₁ b
  have br : B r = a := metricRowRightInverse_rightInverse h pos B hb a
  have ds : D₁ s = b := metricRowRightInverse_rightInverse h pos D₁ hd b
  have bzero : B (r-s) = 0 := by rw [map_sub,br,(same s).mpr ds,sub_self]
  have dzero : D₁ (r-s) = 0 := by rw [map_sub,(same r).mp br,ds,sub_self]
  have erase (A : S →L[ℝ] Q) (t : Q) (z : A (r-s) = 0) :
      h (metricRowRightInverse h A t) (r-s) = 0 := by
    let β := (metricRowGram h A).inverse t
    change h (h.symm (metricRowTranspose A β)) (r-s) = 0
    rw [h.apply_symm_apply]
    change β (A (r-s)) = 0
    rw [z,map_zero]
  have hr : h r (r-s) = 0 := erase B a bzero
  have hs : h s (r-s) = 0 := erase D₁ b dzero
  change r = s
  by_contra bad
  have hit := pos (r-s) (sub_ne_zero.mpr bad)
  rw [map_sub h r s] at hit
  change 0 < h r (r-s) - h s (r-s) at hit
  rw [hr,hs,sub_self] at hit
  exact (lt_irrefl (0:ℝ)) hit

/-- A constant change of row coordinates, depending only on the mark.
It preserves the exact equations at all points of the open cell. -/
theorem row_gauge_section (h : S ≃L[ℝ] StrongDual ℝ S)
    (pos : ∀ v : S, v ≠ 0 → 0 < h v v)
    (B : S →L[ℝ] Q) (onto : Surjective B) (C : Q →L[ℝ] Q) (iso : Bijective C) :
    metricRowRightInverse h B = (metricRowRightInverse h (C.comp B)).comp C ∧
    metricKernelProjection h B = metricKernelProjection h (C.comp B) := by
  have solve : metricRowRightInverse h B = (metricRowRightInverse h (C.comp B)).comp C := by
    apply ContinuousLinearMap.ext
    intro v
    exact metric_section_same_fibre h pos onto (show Surjective (C.comp B) from iso.2.comp onto)
      v (C v) (fun w ↦ iso.1.eq_iff.symm)
  refine ⟨solve,?_⟩
  apply ContinuousLinearMap.ext
  intro s
  change s - metricRowRightInverse h B (B s) = s - metricRowRightInverse h (C.comp B) (C (B s))
  exact congrArg (fun f : Q →L[ℝ] S ↦ s - f (B s)) solve

/-- Orthogonal minimality, proved directly for the repository's section. -/
private theorem riesz_fibre_bound (B : S →L[ℝ] Q) (onto : Surjective B) (x : S) :
    ‖metricRowRightInverse Riesz B (B x)‖ ≤ ‖x‖ := by
  let R := metricRowRightInverse Riesz B
  let z := R (B x)
  have right : B z = B x :=
    metricRowRightInverse_rightInverse Riesz (fun _ hv ↦ real_inner_self_pos.mpr hv) B onto _
  have orth : inner ℝ z (x-z) = 0 := by
    let β := (metricRowGram Riesz B).inverse (B x)
    change (Riesz) ((Riesz).symm (metricRowTranspose B β)) (x-z) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change β (B (x-z)) = 0
    rw [map_sub,right,sub_self,map_zero]
  change ‖z‖ ≤ ‖x‖
  by_cases zero : z = 0
  · rw [zero,norm_zero]
    exact norm_nonneg _
  have eq : inner ℝ z x = inner ℝ z z := sub_eq_zero.mp (by simpa only [inner_sub_right] using orth)
  apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr zero)).mp
  calc
    ‖z‖*‖z‖ = inner ℝ z x := by rw [eq,real_inner_self_eq_norm_sq,pow_two]
    _ ≤ ‖z‖*‖x‖ := real_inner_le_norm _ _

/-- At each mark, normalize the row using the image of its canonical
section. Only the conorm is used. In particular no price for the
undivided entries of the row at the mark is needed. -/
theorem exists_row_gauge (B : S →L[ℝ] E q) (onto : Surjective B) {r : ℝ}
    (bound : ‖metricRowRightInverse Riesz B‖ ≤ r) :
    ∃ C : Q →L[ℝ] Q, Bijective C ∧ ‖C‖ ≤ r ∧ ‖C.comp B‖ ≤ 1 ∧
      ‖metricRowRightInverse Riesz (C.comp B)‖ ≤ 1 := by
  classical
  let R := metricRowRightInverse Riesz B
  have right : LeftInverse B R :=
    metricRowRightInverse_rightInverse Riesz (fun _ hv ↦ real_inner_self_pos.mpr hv) B onto
  let U := R.toLinearMap.range
  have size : finrank ℝ U = q :=
    (LinearMap.finrank_range_of_inj (f := R.toLinearMap) right.injective).trans finrank_euclideanSpace_fin
  let J : U ≃ₗᵢ[ℝ] Q := ((stdOrthonormalBasis ℝ U).reindex (finCongr size)).repr
  let D₁ : Q →L[ℝ] U := R.toLinearMap.rangeRestrict.toContinuousLinearMap
  let C := J.toContinuousLinearEquiv.toContinuousLinearMap.comp D₁
  have iso : Bijective C := by
    constructor
    · intro v w eq
      have same : D₁ v = D₁ w := J.injective eq
      exact right.injective (congrArg (fun x : U ↦ (x : S)) same)
    · intro w
      obtain ⟨y,rfl⟩ := J.surjective w
      obtain ⟨v,hv⟩ := y.property
      exact ⟨v,congrArg J (show D₁ v = y from Subtype.ext hv)⟩
  have isometry (v : Q) : ‖C v‖ = ‖R v‖ := J.norm_map (D₁ v)
  refine ⟨C,iso,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans bound)
    intro x
    rw [isometry]
    exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [ContinuousLinearMap.comp_apply,isometry,one_mul]
    exact riesz_fibre_bound B onto x
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    obtain ⟨v,rfl⟩ := iso.2 y
    have same : R v = metricRowRightInverse Riesz (C.comp B) (C v) :=
      DFunLike.congr_fun (row_gauge_section Riesz (fun _ hv ↦ real_inner_self_pos.mpr hv) B onto C iso).1 v
    rw [← same,isometry,one_mul]

#print axioms row_gauge_section
#print axioms exists_row_gauge

private theorem section_left (B : S →L[ℝ] Q) (surj : Surjective B) :
    let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv B
    LeftInverse R.adjoint B.adjoint := by
  intro R
  have right : B.comp R = ContinuousLinearMap.id ℝ Q := by
    apply ContinuousLinearMap.ext
    intro x
    exact metricRowRightInverse_rightInverse _ (fun _ h ↦ real_inner_self_pos.mpr h) B surj x
  have left := congrArg (fun T : Q →L[ℝ] Q ↦ T.adjoint) right
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at left
  exact fun x ↦ DFunLike.congr_fun left x

private theorem bounded_section_jets (N : ℕ) (M R_B : ℝ)
    (hm : 0 ≤ M) (hright : 0 ≤ R_B) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos) (Ω Z : Set X) (B : E n → S →L[ℝ] E q),
    IsOpen Ω → Z ⊆ Ω → (∀ x ∈ Ω, Surjective (B x)) →
    (∀ x ∈ Z, ‖metricRowRightInverse Riesz (B x)‖ ≤ R_B) →
    ForcingJet N b Ω Z B M →
    ForcingJet N b Ω Z (fun x ↦ metricRowRightInverse Riesz (B x)) P := by
  let c := ((1+R_B)⁻¹)^2
  let P := (2:ℝ)^N*M*GlobalEmbedding.Continuation.slowInverseMajorant c⁻¹ ((2:ℝ)^N*M^2) N
  have hc₀ : 0 < 1+R_B := by linarith
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr hc₀)
  have hp : 0 ≤ P := mul_nonneg (mul_nonneg (by positivity) hm)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) N)
  refine ⟨P,hp,?_⟩
  intro b Ω Z B op inside onto inversePrice row
  let A := fun x ↦ (B x).adjoint
  let R := fun x ↦ metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
  let adj : (S →L[ℝ] Q) →L[ℝ] (Q →L[ℝ] S) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := S) (F := Q)).toContinuousLinearEquiv.toContinuousLinearMap
  have sa : ContDiffOn ℝ ∞ A Ω := adj.contDiff.comp_contDiffOn row.smooth
  have inj (x : X) (hx : x ∈ Ω) : Injective (A x) := (section_left (B x) (onto x hx)).injective
  have floor (x : X) (hx : x ∈ Z) (v : Q) : c*‖v‖^2 ≤ ‖A x v‖^2 := by
    have left := section_left (B x) (onto x (inside hx)) v
    have rb : ‖(R x).adjoint‖ ≤ R_B := (ContinuousLinearMap.adjoint.norm_map (R x)).le.trans (inversePrice x hx)
    have bound : ‖v‖ ≤ (1+R_B)*‖A x v‖ := calc
      _ = ‖(R x).adjoint (A x v)‖ := (congrArg norm left).symm
      _ ≤ ‖(R x).adjoint‖*‖A x v‖ := (R x).adjoint.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (rb.trans (by linarith)) (norm_nonneg _)
    have lower : (1+R_B)⁻¹*‖v‖ ≤ ‖A x v‖ := (inv_mul_le_iff₀ hc₀).2 bound
    calc
      _ = ((1+R_B)⁻¹*‖v‖)^2 := by dsimp only [c]; ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc₀.le) (norm_nonneg _)) lower 2
  obtain ⟨sr,prices⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets_on_samples
    A Ω Z op inside sa inj N b c M b.property hc hm floor
    (GlobalEmbedding.Continuation.actual_adjoint_slow_jets B N b M Z row.budget.2.2)
  have gram : ForcingJet N b Ω Z (fun x ↦ freeGramRightInverse (A x)) P :=
    ⟨sr,sr.of_le (by simp),hp,prices⟩
  have inverse : ForcingJet N b Ω Z R P := ForcingJet.congr op inside gram
    (fun x hx ↦ metricRowRightInverse_riesz_eq_freeGram (B x) (onto x hx))
  exact inverse

/-- The preconditioner C is constant as a function of the evaluation
point and is used only to estimate a jet at its marked point. It need
not be selected continuously in the marks. -/
theorem positive_order_section_jets (N : ℕ) (M R_B : ℝ)
    (hm : 0 ≤ M) (hright : 0 ≤ R_B) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos) (Ω : Set X) (x : E n) (B : E n → S →L[ℝ] E q),
    IsOpen Ω → x ∈ Ω → (∀ y ∈ Ω, Surjective (B y)) →
    ‖metricRowRightInverse Riesz (B x)‖ ≤ R_B →
    ContDiffOn ℝ ∞ B Ω →
    (∀ k, 1 ≤ k → k ≤ N → (b:ℝ)^k*‖iteratedFDeriv ℝ k B x‖ ≤ M) →
    ForcingJet N b Ω {x} (fun y ↦ metricRowRightInverse Riesz (B y)) P := by
  let M₁ := 1+R_B*M
  have hM₁ : 0 ≤ M₁ := add_nonneg zero_le_one (mul_nonneg hright hm)
  obtain ⟨P,hP,buy⟩ := bounded_section_jets (n:=n) (q:=q) (S:=S) N M₁ 1 hM₁ zero_le_one
  refine ⟨(2:ℝ)^N*P*R_B,by positivity,?_⟩
  intro b Ω x B op hx onto bound smooth paid
  obtain ⟨C,iso,hC,front,back⟩ := exists_row_gauge (B x) (onto x hx) bound
  let lift : (S →L[ℝ] Q) →L[ℝ] S →L[ℝ] Q := (ContinuousLinearMap.compL ℝ S Q Q) C
  have hlift : ‖lift‖ ≤ R_B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hright
    intro A
    exact (C.opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  let D₁ := fun y ↦ C.comp (B y)
  have reg : ContDiffOn ℝ ∞ D₁ Ω := lift.contDiff.comp_contDiffOn smooth
  have ontoD (y : X) (hy : y ∈ Ω) : Surjective (D₁ y) := iso.2.comp (onto y hy)
  have inside : ({x} : Set X) ⊆ Ω := singleton_subset_iff.mpr hx
  have rows : ForcingJet N b Ω {x} D₁ M₁ := by
    refine ⟨reg,reg.of_le (by simp),hM₁,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    by_cases zero : k = 0
    · rw [zero,pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact front.trans (le_add_of_nonneg_right (mul_nonneg hright hm))
    have atMark := (smooth.contDiffAt (op.mem_nhds hx)).of_le (show (k:ℕ∞ω) ≤ ∞ by simp)
    change (b:ℝ)^k * ‖iteratedFDeriv ℝ k (lift ∘ B) x‖ ≤ M₁
    rw [lift.iteratedFDeriv_comp_left atMark le_rfl]
    calc
      _ ≤ (b:ℝ)^k*(R_B*‖iteratedFDeriv ℝ k B x‖) :=
        mul_le_mul_of_nonneg_left ((lift.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right hlift (norm_nonneg _))) (pow_nonneg b.property.le _)
      _ = R_B*((b:ℝ)^k*‖iteratedFDeriv ℝ k B x‖) := by ring
      _ ≤ R_B*M := mul_le_mul_of_nonneg_left (paid k (by omega) hk) hright
      _ ≤ M₁ := le_add_of_nonneg_left zero_le_one
  have joint := buy b Ω {x} D₁ op inside ontoD
    (fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact back) rows
  have cjet : ForcingJet N b Ω {x} (fun _ ↦ C) R_B := (ForcingJet.const C).increase hC
  have price := ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ Q Q S)
    (ContinuousLinearMap.norm_compL_le ℝ Q Q S) joint cjet
  apply ForcingJet.congr op inside price
  intro y hy
  exact (row_gauge_section Riesz (fun _ hv ↦ real_inner_self_pos.mpr hv) (B y) (onto y hy) C iso).1

/-- Empty sample sets require genuine smoothness on Ω but incur no jet
cost. Otherwise the same inverse is recovered from every marked gauge. -/
theorem positive_section_on_samples (N : ℕ) (M R_B : ℝ)
    (hm : 0 ≤ M) (hright : 0 ≤ R_B) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos) (Ω Z : Set X) (B : E n → S →L[ℝ] E q),
    IsOpen Ω → Z ⊆ Ω → (∀ y ∈ Ω, Surjective (B y)) →
    (∀ x ∈ Z, ‖metricRowRightInverse Riesz (B x)‖ ≤ R_B) →
    ContDiffOn ℝ ∞ B Ω →
    (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (b:ℝ)^k*‖iteratedFDeriv ℝ k B x‖ ≤ M) →
    ForcingJet N b Ω Z (fun y ↦ metricRowRightInverse Riesz (B y)) P := by
  obtain ⟨P,hP,point⟩ := positive_order_section_jets (n:=n) (q:=q) (S:=S) N M R_B hm hright
  refine ⟨P,hP,?_⟩
  intro b Ω Z B op inside onto inverse smooth price
  obtain ⟨_,_,empty⟩ := bounded_section_jets (n:=n) (q:=q) (S:=S) N 0 R_B le_rfl hright
  have base := empty b Ω ∅ B op (empty_subset Ω) onto
    (fun _ hx ↦ False.elim hx)
    ⟨smooth,smooth.of_le (by simp),le_rfl,fun _ _ _ hx ↦ False.elim hx⟩
  refine ⟨base.smooth,base.budget.1,hP,?_⟩
  intro k hk x hx
  have atMark := point b Ω x B op (inside hx) onto (inverse x hx) smooth
    (fun j jl jh ↦ price j jl jh x hx)
  exact atMark.budget.2.2 k hk x (by simp)

#print axioms positive_section_on_samples
#print axioms positive_order_section_jets

/-- Pay the assembly operator on strictly positive orders. No norm
estimate on the zeroth-order material row enters here. -/
theorem material_positive (j : S ≃ₗ[ℝ] SymmetricSquare X)
    {μ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ} {b : Pos} {«G» : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {Ω Z : Set X}
    (geo : PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen Ω) (inside : Z ⊆ Ω) (d : ℕ) (hd₀ : 1 ≤ d) (hd : d ≤ N) (x : X) (hx : x ∈ Z) :
    (b:ℝ)^d * ‖iteratedFDeriv ℝ d (physicalMaterialShapeRow j μ «G» frame strength) x‖ ≤
      ‖Coefficients.ReachedShape.assembleShapeRows q j‖ * (R₀ * (b:ℝ)) := by
  classical
  let A := Coefficients.ReachedShape.assembleShapeRows q j
  let row := fun i : Fin q ↦ normalizedNormalShapeRow μ «G» (physicalShapeColumns frame strength i)
  let H := fun y (i : Fin q) ↦ row i y
  have reg : ContDiffOn ℝ ∞ H Ω := contDiffOn_pi.mpr geo.components
  have rt : ContDiffAt ℝ d H x := (reg.contDiffAt (op.mem_nhds (inside hx))).of_le (by simp)
  have all : ‖iteratedFDeriv ℝ d H x‖ ≤ ∑ i, ‖iteratedFDeriv ℝ d (row i) x‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    let pr : (Fin q → (X →L[ℝ] X →L[ℝ] ℝ)) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.proj i
    have read : (iteratedFDeriv ℝ d H x v) i = iteratedFDeriv ℝ d (row i) x v := by
      change pr.compContinuousMultilinearMap (iteratedFDeriv ℝ d H x) v =
        iteratedFDeriv ℝ d (pr ∘ H) x v
      rw [pr.iteratedFDeriv_comp_left rt le_rfl]
    rw [read]
    exact ((iteratedFDeriv ℝ d (row i) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ d (row l) x‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (by positivity))
  change (b : ℝ)^d * ‖iteratedFDeriv ℝ d (A ∘ H) x‖ ≤ ‖A‖ * (R₀ * (b:ℝ))
  rw [A.iteratedFDeriv_comp_left rt le_rfl]
  calc
    _ ≤ (b : ℝ)^d * (‖A‖ * ∑ i, ‖iteratedFDeriv ℝ d (row i) x‖) :=
      mul_le_mul_of_nonneg_left ((A.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left all (norm_nonneg A))) (pow_nonneg b.property.le _)
    _ = ‖A‖ * ∑ i, (b : ℝ)^d * ‖iteratedFDeriv ℝ d (row i) x‖ := by rw [← Finset.mul_sum]; ring
    _ ≤ ‖A‖ * (R₀ * (b : ℝ)) := mul_le_mul_of_nonneg_left (geo.rows d hd₀ hd x hx) (norm_nonneg A)

private theorem positiveFixedPrice {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : U →L[ℝ] V) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {m : ℕ} {d : Pos} {O Z : Set X}, IsOpen O → Z ⊆ O →
      ∀ {f : X → U} {p : ℝ}, ForcingJet m d O Z f p → ForcingJet m d O Z (fun x => T (f x)) (c*p) := by
  refine ⟨‖T‖, norm_nonneg T, ?_⟩
  intro m d O Z op inside f p h
  exact ForcingJet.linear op inside T h

private theorem positiveComposeJet
    {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (op : IsOpen Ω) (inside : Z ⊆ Ω)
    {f : X → (V →L[ℝ] W)} {g : X → (U →L[ℝ] V)} {c d : ℝ}
    (hf : ForcingJet N b Ω Z f c) (hg : ForcingJet N b Ω Z g d) :
    ForcingJet N b Ω Z (fun x => (f x).comp (g x)) ((2 : ℝ)^N * c * d) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ U V W)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hf hg

/-- The actual source already pays all the data needed by the normal
receiver. In particular no price for the divided second fundamental
form (and no choice of a different frame) is needed. -/
theorem exists_positive_source_lift
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (R₀ R_B F₀ E₀ : ℝ)
    (hr : 0 ≤ R₀) (hi : 0 ≤ R_B) (hf : 0 ≤ F₀) (he : 0 ≤ E₀) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (b : Pos), (b:ℝ) ≤ 1 → ∀ (μ cG G₀ : ℝ) («G» : E n → Y)
      (frame : X → E q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (Ω Z : Set X),
      IsOpen Ω → Z ⊆ Ω →
      PhysicalSourceRowGeometry j μ «G» frame strength Ω Z b b N cG G₀ R₀ R_B F₀ E₀ →
      ForcingJet N b Ω Z (normalSynthesisMap j μ «G» frame strength) P := by
  let M := ‖Coefficients.ReachedShape.assembleShapeRows q j‖*R₀
  have hm : 0 ≤ M := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows q j)) hr
  obtain ⟨U,hU,buy⟩ := positive_section_on_samples (n:=n) (q:=q) (S:=S) N M R_B hm hi
  let sharp := (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L : (Q →L[ℝ] S) →L[ℝ] (StrongDual ℝ S →L[ℝ] Q) :=
    ((ContinuousLinearMap.compL ℝ (StrongDual ℝ S) (StrongDual ℝ Q) Q) sharp).comp
      (ContinuousLinearMap.compL ℝ Q S ℝ).flip
  obtain ⟨cL,hcL,payL⟩ := positiveFixedPrice (n := n)
    (U := Q →L[ℝ] S) (V := StrongDual ℝ S →L[ℝ] Q) L
  refine ⟨(2:ℝ)^N*F₀*((2:ℝ)^N*E₀*(cL*U)),mul_nonneg (mul_nonneg (by positivity) hf)
    (mul_nonneg (mul_nonneg (by positivity) he) (mul_nonneg hcL hU)),?_⟩
  intro b hb μ cG G₀ «G» frame strength Ω Z op inside geo
  let B := physicalMaterialShapeRow j μ «G» frame strength
  have delta (k : ℕ) (h : 1 ≤ k) (hk : k ≤ N) (y : X) (hy : y ∈ Z) :
      (b:ℝ)^k*‖iteratedFDeriv ℝ k B y‖ ≤ M :=
    (material_positive j geo op inside k h hk y hy).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr hb) (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows q j)))
  have inverse := buy b Ω Z B op inside geo.onto geo.inverse geo.rowSmooth delta
  have raised := payL op inside inverse
  have frames : ForcingJet N b Ω Z frame F₀ :=
    ⟨geo.frameSmooth,geo.frameSmooth.of_le (by simp),hf,fun d hd x hx ↦ (geo.frameJets d hd x hx).1⟩
  have held : ForcingJet N b Ω Z strength E₀ :=
    ⟨geo.strengthSmooth,geo.strengthSmooth.of_le (by simp),he,fun d hd x hx ↦ (geo.frameJets d hd x hx).2⟩
  have packed := positiveComposeJet op inside held raised
  exact positiveComposeJet op inside frames packed

/-- Read the projection and its derivative in the same paid material chart.
The first derivative of the row has an undivided fee because both widths of
the purchased carrier are b. -/
theorem exists_paid_material_projection_jets
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ v : S, v ≠ 0 → 0 < met v v) (J : ℕ) (R₀ R_B : ℝ) (hr : 0 ≤ R₀) :
    ∃ P D : ℝ, 0 ≤ P ∧ 0 ≤ D ∧ ∀ (b : Pos), (b:ℝ) ≤ 1 →
      ∀ (μ cG G₀ F₀ E₀ : ℝ) («G» : X → Y)
        (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (O Z : Set X),
      IsOpen O → Z ⊆ O →
      PhysicalSourceRowGeometry j μ «G» frame strength O Z b b (J+1) cG G₀ R₀ R_B F₀ E₀ →
      let B := physicalMaterialShapeRow j μ «G» frame strength
      let proj := fun x ↦ metricKernelProjection met (B x)
      ForcingJet J b O Z proj P ∧ ForcingJet J b O Z (fderiv ℝ proj) D := by
  let rate := ‖Coefficients.ReachedShape.assembleShapeRows q j‖*R₀
  have rn := mul_nonneg (norm_nonneg (Coefficients.ReachedShape.assembleShapeRows q j)) hr
  obtain ⟨p,d,pn,dn,paid⟩ := exists_metricKernelProjection_field_and_derivative_price
    (n:=n) (W:=Q) met positive R_B rate rn J
  refine ⟨p,d,pn,dn,?_⟩
  intro b unit μ cG G₀ F₀ E₀ «G» frame strength O Z ho hz geo B proj
  have derivative : ForcingJet J b O Z (fderiv ℝ B) rate := by
    apply ForcingJet.derivative ho geo.rowSmooth rn
    intro k hk x hx
    have original := material_positive j geo ho hz (k+1) (by omega) (by omega) x hx
    apply (mul_le_mul_right₀ b.property).mp
    calc
      _ = (b:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) B x‖ := by rw [pow_succ]; ring
      _ ≤ _ := by simpa only [rate,mul_assoc] using original
  refine paid b O Z B ho hz unit geo.onto geo.rowSmooth ?_ derivative
  intro x hx
  refine ⟨metricRowRightInverse Riesz (B x),?_,geo.inverse x hx⟩
  exact ContinuousLinearMap.ext (metricRowRightInverse_rightInverse Riesz
    (fun v hv ↦ real_inner_self_pos.mpr hv) (B x) (geo.onto x (hz hx)))

#print axioms exists_paid_material_projection_jets

#print axioms material_positive
#print axioms exists_positive_source_lift
end ReachedNormal
end CriticalEmbedding.Convergence
end
