import CriticalEmbedding.Convergence.PhysicalCarrierGeometry
import CriticalEmbedding.Installation.TerminalShapeBudget
import CriticalEmbedding.ThirdBatch09.SmoothedComparisonShapeFloor

/-!
# Reading the terminal shape estimate as rows of the next reference

The terminal budget controls one vector-valued bilinear tensor. Pairing
that tensor with a normal coordinate vector gives the scalar bilinear
form used by the carrier. The polar and the diagonal gains here are
those of the original terminal window.
-/

noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper
open scoped ContDiff BigOperators Topology

namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.DonorGramJets (nativeScale)
open NewBatch09 Smoothing Correction.Phase1

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

section NormalHessianEstimates
variable {V H₀ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

local notation "ValueMap" => V →L[ℝ] H₀
local notation "ValueHessian" => V →L[ℝ] V →L[ℝ] H₀
local notation "ScalarMap" => V →L[ℝ] ℝ
local notation "ScalarHessian" => V →L[ℝ] V →L[ℝ] ℝ

private local instance valueMapNorm : NormedAddCommGroup ValueMap := inferInstance
private local instance valueMapSpace : NormedSpace ℝ ValueMap := inferInstance
private local instance valueHessianNorm : NormedAddCommGroup ValueHessian :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance valueHessianSpace : NormedSpace ℝ ValueHessian := inferInstance
private local instance scalarMapNorm : NormedAddCommGroup ScalarMap := inferInstance
private local instance scalarMapSpace : NormedSpace ℝ ScalarMap := inferInstance
private local instance scalarHessianNorm : NormedAddCommGroup ScalarHessian :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance scalarHessianSpace : NormedSpace ℝ ScalarHessian := inferInstance
private local instance hessianReaderNorm : NormedAddCommGroup (ValueHessian →L[ℝ] ScalarHessian) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance hessianReaderSpace : NormedSpace ℝ (ValueHessian →L[ℝ] ScalarHessian) :=
  inferInstance
private local instance hessianPairNorm : NormedAddCommGroup (H₀ →L[ℝ] ValueHessian →L[ℝ] ScalarHessian) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem abstractHessianReadNorm (v : H₀) :
    ‖normalHessianPair («X» := V) v‖ ≤ ‖v‖ := by
  exact ((normalHessianPair («X» := V) (H := H₀)).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) (norm_normalHessianPair_le_one («X» := V) (H := H₀)))

private theorem abstractHessianNormSub (T U : ValueHessian) (v : H₀) :
    ‖normalHessianPair v T - normalHessianPair v U‖ ≤ ‖T-U‖*‖v‖ := by
  let L := normalHessianPair («X» := V) v
  change ‖L T - L U‖ ≤ ‖T-U‖*‖v‖
  rw [← L.map_sub, mul_comm ‖T-U‖]
  exact (L.le_opNorm (T-U)).trans
    (mul_le_mul_of_nonneg_right (abstractHessianReadNorm (V := V) v) (norm_nonneg _))

private theorem abstractHessianReadJets {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : H₀) (hv : ‖v‖ ≤ 1) (t : Z → ValueHessian) (read : Z → ScalarHessian)
    {O K : Set Z} (opened : IsOpen O) (inside : K ⊆ O) (J : ℕ) (price : ℝ)
    (paid : JetBudget J nativeScale O K t price)
    (equal : EqOn read (fun z ↦ normalHessianPair v (t z)) O) :
    JetBudget J nativeScale O K read price := by
  let L := normalHessianPair («X» := V) v
  have cost : ‖L‖ ≤ 1 := (abstractHessianReadNorm (V := V) v).trans hv
  have regular : ContDiffOn ℝ J (L ∘ t) O := L.contDiff.comp_contDiffOn paid.1
  refine ⟨regular.congr (fun _ h ↦ equal h),paid.2.1,?_⟩
  intro k hk z hz
  have order : (k : ℕ∞ω) ≤ J := by exact_mod_cast hk
  have debit := L.norm_iteratedFDeriv_comp_left (paid.1.contDiffAt (opened.mem_nhds (inside hz))) order
  have germ : read =ᶠ[𝓝 z] L ∘ t := equal.eventuallyEq_of_mem (opened.mem_nhds (inside hz))
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (mul_le_mul_of_nonneg_left
    (debit.trans (mul_le_of_le_one_left (norm_nonneg _) cost)) (pow_nonneg nativeScale.property.le _)).trans
    (paid.2.2 k hk z hz)

private theorem abstractHessianFamilyFloor [ProperSpace H₀]
    (models : Set ValueHessian) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun pair : V×V ↦ T pair.1 pair.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ ∀ T ∈ models, ∀ v : H₀, α*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  let P := normalHessianPair («X» := V) (H := H₀)
  let score := fun z : ValueHessian×H₀ ↦ ‖P z.2 z.1‖
  let S := models ×ˢ Metric.sphere (0 : H₀) 1
  have hs : IsCompact S := compact.prod (isCompact_sphere _ _)
  have smooth : Continuous score :=
    ((P.continuous.comp continuous_snd).clm_apply continuous_fst).norm
  have positive (z : ValueHessian×H₀) (hz : z ∈ S) : 0 < score z := by
    change 0 < ‖P z.2 z.1‖
    apply norm_pos_iff.mpr
    intro zero
    have all : (⊤ : Submodule ℝ H₀) ≤ (innerSL ℝ z.2).ker := by
      rw [← span z.1 hz.1]
      apply Submodule.span_le.mpr
      rintro _ ⟨ab,rfl⟩
      exact congrArg (fun T : ScalarHessian ↦ T ab.1 ab.2) zero
    have hpair : inner ℝ z.2 z.2 = 0 := all (Submodule.mem_top : z.2 ∈ (⊤ : Submodule ℝ H₀))
    have unit : ‖z.2‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    rw [inner_self_eq_zero.mp hpair,norm_zero] at unit
    exact zero_ne_one unit
  obtain ⟨α,ha,floor⟩ := hs.exists_forall_le' smooth.continuousOn positive
  refine ⟨α,ha,?_⟩
  intro T hT v
  by_cases hv : v = 0
  · rw [hv,norm_zero,mul_zero]
    exact norm_nonneg _
  let u := ‖v‖⁻¹ • v
  have unit : ‖u‖ = 1 := norm_smul_inv_norm hv
  have h : α ≤ ‖P u T‖ := floor (T,u) ⟨hT,by simpa only [Metric.mem_sphere,dist_zero_right] using unit⟩
  have normv := norm_pos_iff.mpr hv
  have read : P u T = ‖v‖⁻¹ • (P v T) := by
    change (P (‖v‖⁻¹ • v)) T = _
    rw [map_smul,ContinuousLinearMap.smul_apply]
  have scaled : ‖P u T‖ = ‖P v T‖ / ‖v‖ := by
    rw [read,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr normv),div_eq_inv_mul]
  exact (le_div_iff₀ normv).mp (h.trans_eq scaled)

end NormalHessianEstimates

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev rowMapSeminorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : SeminormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev rowMapNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

private abbrev rowMapSpace (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (V →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := V) (F := W)

attribute [local instance 2300] rowMapNorm rowMapSeminorm rowMapSpace

private abbrev rowMapOpNorm (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : Norm (V →L[ℝ] W) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := V) (F := W)

attribute [local instance 2300] rowMapOpNorm

private abbrev rowDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] rowDualSeminorm

private abbrev rowFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev rowFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] rowFormNorm rowFormSeminorm

private abbrev rowFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] rowFormSpace

private abbrev rowStressReaderOpNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] :
    Norm ((V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ)
    (E := V →L[ℝ] V →L[ℝ] ℝ) (F := StrongDual ℝ S)

attribute [local instance 2400] rowStressReaderOpNorm

variable {n p q d : ℕ}
local notation "X" => E n
local notation "Y" => E p
local notation "Q" => E q
local notation "Form" => X →L[ℝ] X →L[ℝ] ℝ
local notation "Tensor" => X →L[ℝ] X →L[ℝ] Q

/-- The diagonal strength at the held terminal value of C. -/
def terminalHeldStrength (f : OldFrame n p q) (C : ℝ) (y : X) : Q →L[ℝ] Q :=
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  ∑ i, (innerSL ℝ (e i)).smulRight (f.gain C i y • e i)

theorem terminalHeldStrength_basis (f : OldFrame n p q) (C : ℝ) (y : X) (i : Fin q) :
    let e := EuclideanSpace.basisFun (Fin q) ℝ
    terminalHeldStrength f C y (e i) = f.gain C i y • e i := by
  classical
  intro e
  unfold terminalHeldStrength
  rw [_root_.sum_apply,Finset.sum_eq_single i]
  · change inner ℝ (e i) (e i) • (f.gain C i y • e i) = _
    rw [real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,one_smul]
  · intro j _ hji
    change inner ℝ (e j) (e i) • (f.gain C j y • e j) = (0 : Q)
    rw [e.orthonormal.inner_eq_zero hji,zero_smul]
  · simp

/-- The old reader's adjoint column is exactly the held strength followed
by the original isometric frame. -/
theorem terminal_old_reader_column (f : OldFrame n p q) (C : ℝ) (y : X) (i : Fin q) :
    let e := EuclideanSpace.basisFun (Fin q) ℝ
    (f.reader C y).adjoint (e i) = f.frame y (terminalHeldStrength f C y (e i)) := by
  classical
  intro e
  rw [terminalHeldStrength_basis,map_smul]
  apply ext_inner_right ℝ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left,OldFrame.reader,_root_.sum_apply,inner_sum,
    Finset.sum_eq_single i]
  · change inner ℝ (e i) (inner ℝ (f.frame y (e i)) z • (f.gain C i y • e i)) =
      inner ℝ (f.gain C i y • f.frame y (e i)) z
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,
      one_pow,real_inner_smul_left]
    ring
  · intro j _ hji
    change inner ℝ (e i) (inner ℝ (f.frame y (e j)) z • (f.gain C j y • e j)) = 0
    rw [real_inner_smul_right,real_inner_smul_right,e.orthonormal.inner_eq_zero hji.symm]
    ring
  · simp

variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy]
local notation "Win" => Window Reg Label Donor Copy n d p

def terminalShapeModel (w : Win) (f : OldFrame n p q) (y : X) : Tensor :=
  f.model w.C w.point y + readTensor (f.reader w.C y) (packetAcceleration w.main w.center w.scale y)

def terminalCarrierReader (w : Win) (f : OldFrame n p q) :=
  terminalReader w.old (w.μ⁻¹ • w.Z) w.μ (f.reader w.C)

/-- The transported reader factors through the normal space of the updated
graph. This identity uses the range of the actual polar operator. -/
theorem terminalCarrierReader_comp_normalProjection (w : Win) (f : OldFrame n p q)
    (hμ : 0 < w.μ) (y : X) : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y := by
  let N := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  let T := GlobalEmbedding.NormalPolar.actualPolarOperator N.starProjection
    (firstJetNormal (fderiv ℝ w.old y)).starProjection
  have range : N.starProjection.comp T = T := by
    apply ContinuousLinearMap.ext
    intro z
    apply Submodule.starProjection_eq_self_iff.mpr
    dsimp only [T]
    rw [GlobalEmbedding.NormalPolar.actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have self : N.starProjection.adjoint = N.starProjection :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection N)
  have pull := congrArg (fun B : Y →L[ℝ] Y ↦ B.adjoint) range
  rw [ContinuousLinearMap.adjoint_comp,self] at pull
  have update : w.old+w.μ • (w.μ⁻¹ • w.Z) = w.old+w.Z := by
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  let read (G : X → Y) : Y →L[ℝ] Q :=
    (f.reader w.C y).comp (GlobalEmbedding.NormalPolar.actualPolarOperator
      (firstJetNormal (fderiv ℝ G y)).starProjection (firstJetNormal (fderiv ℝ w.old y)).starProjection).adjoint
  have same : terminalCarrierReader w f y = (f.reader w.C y).comp T.adjoint :=
    congrArg read update
  rw [same]
  apply ContinuousLinearMap.ext
  intro z
  exact congrArg (f.reader w.C y) (congrArg (fun B : Y →L[ℝ] Y ↦ B z) pull)

/-- The terminal comparison is the reference of the following convergence
step. Its frame excludes the diagonal, which is supplied separately. -/
def terminalCarrierFrame (w : Win) (f : OldFrame n p q) :=
  carrierTransportedFrame w.old (w.old+w.Z) (fun y ↦ (f.frame y).toContinuousLinearMap)

def terminalCarrierColumn (w : Win) (f : OldFrame n p q) (i : Fin q) (y : X) : Y :=
  terminalCarrierFrame w f y (terminalHeldStrength f w.C y (EuclideanSpace.single i (1 : ℝ)))

theorem terminalCarrier_reader_column (w : Win) (f : OldFrame n p q) (hμ : 0 < w.μ)
    (i : Fin q) (y : X) :
    (terminalCarrierReader w f y).adjoint (EuclideanSpace.single i (1 : ℝ)) =
      terminalCarrierColumn w f i y := by
  classical
  have update : w.old+w.μ • (w.μ⁻¹ • w.Z) = w.old+w.Z := by
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  let direction : Q := EuclideanSpace.single i (1 : ℝ)
  let polar (G : X → Y) : Y →L[ℝ] Y :=
    GlobalEmbedding.NormalPolar.actualPolarOperator (firstJetNormal (fderiv ℝ G y)).starProjection
      (firstJetNormal (fderiv ℝ w.old y)).starProjection
  have column : (f.reader w.C y).adjoint direction =
      f.frame y (terminalHeldStrength f w.C y direction) := by
    simpa only [direction,EuclideanSpace.basisFun_apply] using terminal_old_reader_column f w.C y i
  calc
    _ = polar (w.old+w.μ • (w.μ⁻¹ • w.Z)) ((f.reader w.C y).adjoint direction) := by
      unfold terminalCarrierReader terminalReader
      rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint] <;> rfl
    _ = polar (w.old+w.Z) ((f.reader w.C y).adjoint direction) :=
      congrArg (fun G : X → Y ↦ polar G ((f.reader w.C y).adjoint direction)) update
    _ = _ := congrArg (polar (w.old+w.Z)) column

private theorem terminal_basis_row_reading (w : Win) (f : OldFrame n p q) (hμ : 0 < w.μ)
    (y : X) (absorbs : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y)
    (i : Fin q) :
    normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i) y =
      normalHessianPair ((EuclideanSpace.basisFun (Fin q) ℝ) i) (shapeResidual w f y + terminalShapeModel w f y) := by
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let L := terminalCarrierReader w f y
  let G := w.old+w.Z
  let T := w.μ⁻¹ • readTensor L (fderiv ℝ (fderiv ℝ G) y)
  have assemble : shapeResidual w f y + terminalShapeModel w f y = T := by
    change (T - terminalShapeModel w f y) + terminalShapeModel w f y = T
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change (T a b - terminalShapeModel w f y a b) + terminalShapeModel w f y a b = T a b
    exact sub_add_cancel (T a b) (terminalShapeModel w f y a b)
  rw [assemble]
  ext a b
  let K := fderiv ℝ (fderiv ℝ G) y a b
  let P := (firstJetNormal (fderiv ℝ G y)).starProjection
  have absorb : L (P K) = L K := congrArg (fun B : Y →L[ℝ] Q ↦ B K) absorbs
  change w.μ⁻¹ * inner ℝ (terminalCarrierColumn w f i y) (P K) = inner ℝ (e i) (w.μ⁻¹ • L K)
  rw [← terminalCarrier_reader_column w f hμ i y,ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_right]
  simp only [e,EuclideanSpace.basisFun_apply]
  exact congrArg (fun z : Q ↦ w.μ⁻¹*inner ℝ (EuclideanSpace.single i (1:ℝ)) z) absorb

theorem terminal_shape_residual_add_model_eq_updated_normal (w : Win) (f : OldFrame n p q)
    (hμ : 0 < w.μ) (y : X) :
    shapeResidual w f y + terminalShapeModel w f y =
      readTensor (terminalCarrierReader w f y) (w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y) := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  let z := fderiv ℝ (fderiv ℝ (w.old+w.Z)) y a b
  let N := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  have absorb : terminalCarrierReader w f y (N.starProjection z) = terminalCarrierReader w f y z :=
    congrArg (fun B : Y →L[ℝ] Q ↦ B z) (terminalCarrierReader_comp_normalProjection w f hμ y)
  change (w.μ⁻¹ • terminalCarrierReader w f y z - terminalShapeModel w f y a b) +
    terminalShapeModel w f y a b = terminalCarrierReader w f y (w.μ⁻¹ • N.starProjection z)
  rw [sub_add_cancel, map_smul, absorb]

private local instance termMapYNorm : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
private local instance termMapYSpace : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
private local instance termMapQNorm : NormedAddCommGroup (X →L[ℝ] Q) := inferInstance
private local instance termMapQSpace : NormedSpace ℝ (X →L[ℝ] Q) := inferInstance
private local instance termHessYNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance termHessYSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
private local instance termHessQNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Q) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance termHessQSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Q) := inferInstance
private local instance termMidNorm : NormedAddCommGroup ((X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Q)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance termMidSpace : NormedSpace ℝ ((X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Q)) := inferInstance
private local instance termHessOpNorm : NormedAddCommGroup ((X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] Q)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance termHessOpSpace : NormedSpace ℝ ((X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] Q)) := inferInstance
private local instance termComp1Norm : NormedAddCommGroup ((Y →L[ℝ] Q) →L[ℝ] (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Q)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance termComp2Norm : NormedAddCommGroup (((X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Q)) →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] Q)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance termBilinNorm : NormedAddCommGroup ((Y →L[ℝ] Q) →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] Q)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem terminal_read_tensor_jets {J : ℕ} {O Z : Set X} {readerFee tensorFee : ℝ}
    {L : X → (Y →L[ℝ] Q)} {H : X → (X →L[ℝ] X →L[ℝ] Y)}
    (opened : IsOpen O) (inside : Z ⊆ O)
    (reader : JetBudget J nativeScale O Z L readerFee) (tensor : JetBudget J nativeScale O Z H tensorFee) :
    JetBudget J nativeScale O Z (fun y ↦ readTensor (L y) (H y)) ((2:ℝ)^J*readerFee*tensorFee) := by
  let first := ContinuousLinearMap.compL ℝ X Y Q
  let second := ContinuousLinearMap.compL ℝ X (X →L[ℝ] Y) (X →L[ℝ] Q)
  have normOne : ‖second.comp first‖ ≤ 1 := (second.opNorm_comp_le first).trans <|
    (mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ X (X →L[ℝ] Y) (X →L[ℝ] Q))
      (ContinuousLinearMap.norm_compL_le ℝ X Y Q) first.opNorm_nonneg zero_le_one).trans_eq (one_mul _)
  exact JetBudget.bilinear opened inside (second.comp first) normOne reader tensor

/-- The reader of the performed graph and its normalized ambient second form
pay the full terminal model on the room where their jets were measured. -/
theorem terminal_shape_model_jet_of_updated_normal (w : Win) (f : OldFrame n p q)
    {J : ℕ} {O Z : Set X} {readerFee normalFee residualFee : ℝ}
    (opened : IsOpen O) (inside : Z ⊆ O) (hμ : 0 < w.μ)
    (reader : JetBudget J nativeScale O Z (terminalCarrierReader w f) readerFee)
    (normal : JetBudget J nativeScale O Z (fun y ↦ w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y) normalFee)
    (residual : JetBudget J nativeScale O Z (shapeResidual w f) residualFee) :
    JetBudget J nativeScale O Z (terminalShapeModel w f) ((2:ℝ)^J*readerFee*normalFee+residualFee) := by
  let read := fun y ↦ readTensor (terminalCarrierReader w f y) (w.μ⁻¹ • nativeSecondFormArray (w.old+w.Z) y)
  have measured : JetBudget J nativeScale O Z read ((2:ℝ)^J*readerFee*normalFee) :=
    terminal_read_tensor_jets opened inside reader normal
  have same : terminalShapeModel w f = read + (-1:ℝ) • shapeResidual w f := by
    funext y
    ext a b i
    have h0 := congrArg (fun T : X →L[ℝ] X →L[ℝ] Q => T a b i)
      (terminal_shape_residual_add_model_eq_updated_normal w f hμ y)
    simp only [read, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linarith
  rw [same]
  simpa only [abs_neg,abs_one,one_mul] using
    JetBudget.add opened inside measured (JetBudget.const_smul opened inside (-1:ℝ) residual)

/-- The bought main-packet Hessian and its error have the same price before
the window is chosen. Their difference is the actual oscillatory acceleration. -/
theorem exists_terminal_packet_model_jet_price (J : ℕ) (φ : Label → X → ℝ)
    (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U) (hist : ShapePrices) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (initial : MainPacket.Event Label d → ℝ) (w : Win) (f : OldFrame n p q),
      ∀ history : ShapeInputs J K U initial hist w f, w.main.phase = φ → ∀ oldPrice : ℝ,
      JetBudget J nativeScale w.domain w.observations (f.model w.C w.point) oldPrice →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) (oldPrice+fee) := by
  obtain ⟨B,hB,buy⟩ := exists_packet_hessian_prices (pReg := Reg) (pF := d) (pD := p)
    J φ K U hK hU hKU hφ hist.mainMask hist.mainTransport hist.mainAccel
    hist.mainMask.coe_nonneg hist.mainTransport.coe_nonneg hist.mainAccel.coe_nonneg
  refine ⟨(2:ℝ)^J*(hist.reader:ℝ)*(2*B),by positivity,?_⟩
  intro initial w f history phase oldPrice old
  have valid := history.valid
  have width : (w.scale:ℝ) ≤ w.t := by
    rw [history.ratio]
    exact (le_div_iff₀ history.previousWidth.property).2
      (mul_le_of_le_one_right w.scale.property.le history.width_le_one)
  obtain ⟨error,hessian,_⟩ := buy w.main w.mainPrices w.center w.scale w.domain w.observations w.t
    phase valid.openDomain valid.observed valid.material valid.compactMaterial width
    valid.t_nonneg valid.t_le valid.regularMain history.mainBound
  let H := fun y ↦ fderiv ℝ (fderiv ℝ (w.main.position w.center w.scale)) y
  let A := packetAcceleration w.main w.center w.scale
  have diff : JetBudget J nativeScale w.domain w.observations (H-A) B :=
    error.le (mul_le_of_le_one_right hB.le valid.t_le)
  have raw := JetBudget.add valid.openDomain valid.observed hessian
    (JetBudget.const_smul valid.openDomain valid.observed (-1:ℝ) diff)
  have accel : JetBudget J nativeScale w.domain w.observations A (2*B) := by
    have hfun : H + (-1 : ℝ) • (H - A) = A := by
      funext y
      ext a b i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hprice : B + |(-1 : ℝ)| * B = 2 * B := by
      rw [abs_neg, abs_one, one_mul, two_mul]
    rw [← hfun, ← hprice]
    exact raw
  have read := terminal_read_tensor_jets valid.openDomain valid.observed history.oldReading accel
  exact JetBudget.add valid.openDomain valid.observed old read

/-- A normal reader sends the projected Hessian to its raw reading.
The synthesis of its adjoint columns is the contraction of this same
vector tensor in arbitrary coefficient direction v. -/
theorem terminal_shape_synthesis_eq (w : Win) (f : OldFrame n p q) (hμ : 0 < w.μ)
    (y : X) (absorbs : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) (v : Q) :
    normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v =
      normalHessianPair v (shapeResidual w f y + terminalShapeModel w f y) := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  let T := shapeResidual w f y + terminalShapeModel w f y
  rw [normalRowSynthesis_apply]
  simp_rw [terminal_basis_row_reading w f hμ y absorbs]
  have expand : ∑ i, v i • e i = v := e.sum_repr v
  exact (show (∑ i, v i • normalHessianPair (e i) T) =
      (normalHessianPair («X» := X) (H := Q)).flip T (∑ i, v i • e i) by
        rw [map_sum]; simp only [map_smul] <;> rfl).trans (congrArg _ expand)

/-- The price is the actual four-part terminal error. The floor input is
for its explicit model and packet acceleration. The output is the floor
of the realized graph for the next block. -/
theorem terminal_shape_floor_of_model (w : Win) (f : OldFrame n p q) (J : ℕ)
    (hμ : 0 < w.μ) (K₀ K_C α : ℝ)
    (residual : JetBudget J nativeScale w.domain w.observations (shapeResidual w f)
      (K₀/w.C ^ 2 + K_C*(w.eOld+w.t+w.μ)))
    (absorbs : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
      fun y _ ↦ terminalCarrierReader_comp_normalProjection w f hμ y)
    (observed : w.observations ⊆ w.domain)
    (model : ∀ y ∈ w.observations, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w f y)‖) :
    ∀ y ∈ w.observations, ∀ v : Q, (α-(K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ)))*‖v‖ ≤
      ‖normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v‖ := by
  intro y hy v
  let E₀ := K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ)
  have bound : ‖shapeResidual w f y‖ ≤ E₀ := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using residual.2.2 0 (Nat.zero_le _) y hy
  let T := terminalShapeModel w f y
  let L := normalHessianPair («X» := X) v
  have debit : ‖L T-L (shapeResidual w f y+T)‖ ≤ E₀*‖v‖ := by
    calc
      _ = ‖L (shapeResidual w f y+T)-L T‖ := norm_sub_rev (L T) (L (shapeResidual w f y+T))
      _ ≤ ‖shapeResidual w f y+T-T‖*‖v‖ := abstractHessianNormSub (V := X) (H₀ := Q) _ _ v
      _ ≤ _ := by
        have cancel : shapeResidual w f y+T-T = shapeResidual w f y := by
          apply ContinuousLinearMap.ext
          intro a
          apply ContinuousLinearMap.ext
          intro b
          exact add_sub_cancel_right (shapeResidual w f y a b) (T a b)
        rw [cancel]
        exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)
  have tri := norm_le_norm_sub_add (L T) (L (shapeResidual w f y+T))
  have lower : α*‖v‖ ≤ ‖L T‖ := model y hy v
  rw [terminal_shape_synthesis_eq w f hμ y (absorbs y (observed hy)) v]
  change (α-E₀)*‖v‖ ≤ ‖L (shapeResidual w f y+T)‖
  linarith only [tri,debit,lower,sub_mul α E₀ ‖v‖]

/-- A compact set of model tensors can be fixed before the held
strength or the terminal window is selected. Split simple-tensor
evaluations spanning the entire coordinate space give the common floor. -/
theorem exists_shape_model_family_floor (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun pair : X×X ↦ T pair.1 pair.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ ∀ T ∈ models, ∀ v : Q, α*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  exact abstractHessianFamilyFloor (V := X) (H₀ := Q) models compact span

/-- Transport both the vector-valued form and its testing vector through
the same output isometry. The resulting scalar bilinear form is unchanged. -/
theorem normalHessianPair_output_isometry (U : Q ≃ₗᵢ[ℝ] Q) (v : Q) (T : Tensor) :
    normalHessianPair (U v) (readTensor U.toContinuousLinearEquiv.toContinuousLinearMap T) =
      normalHessianPair v T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  exact U.inner_map_map v (T x y)

section StressFits

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- A compact set of surjective nominal stress operators pays a common
lower bound for the dual test. The set can include every mark in the
selected finite menu. -/
private theorem exists_nominal_stress_dual_floor (rows : Set (S →L[ℝ] Q))
    (compact : IsCompact rows) (onto : ∀ B ∈ rows, Surjective B) :
    ∃ α > (0:ℝ), ∀ B ∈ rows, ∀ v : Q, α*‖v‖ ≤ ‖(innerSL ℝ v).comp B‖ := by
  let test := fun z : (S →L[ℝ] Q) × Q ↦ ‖(innerSL ℝ z.2).comp z.1‖
  have continuousTest : Continuous test :=
    (((ContinuousLinearMap.compL ℝ S Q ℝ).continuous.comp
      ((innerSL ℝ (E := Q)).continuous.comp continuous_snd)).clm_apply continuous_fst).norm
  have positive : ∀ z ∈ rows ×ˢ Metric.sphere (0 : Q) 1, 0 < test z := by
    rintro ⟨B,v⟩ hz
    obtain ⟨s,hs⟩ := onto B hz.1 v
    have unit : ‖v‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    apply norm_pos_iff.mpr
    intro zero
    have val := congrArg (fun L : StrongDual ℝ S ↦ L s) zero
    change inner ℝ v (B s) = 0 at val
    rw [hs,real_inner_self_eq_norm_sq,unit] at val
    norm_num at val
  obtain ⟨α,ha,lower⟩ := (compact.prod (isCompact_sphere (0 : Q) 1)).exists_forall_le'
    continuousTest.continuousOn positive
  refine ⟨α,ha,?_⟩
  intro B hB v
  by_cases hz : v = 0
  · simpa only [hz,norm_zero,mul_zero] using (norm_nonneg ((innerSL ℝ (0 : Q)).comp B))
  let u := ‖v‖⁻¹ • v
  have unit : ‖u‖ = 1 := norm_smul_inv_norm hz
  have bound := lower (B,u) ⟨hB,by simpa only [Metric.mem_sphere,dist_zero_right] using unit⟩
  change α ≤ ‖(innerSL ℝ u).comp B‖ at bound
  have scale : (innerSL ℝ u).comp B = ‖v‖⁻¹ • (innerSL ℝ v).comp B := by
    apply ContinuousLinearMap.ext
    intro s
    exact real_inner_smul_left v (B s) _
  have pos := norm_pos_iff.mpr hz
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),← div_eq_inv_mul] at bound
  exact (le_div_iff₀ pos).mp bound

/-- Read a scalar bilinear form on a stress after pairing the original
vector-valued tensor with its testing vector. Only the basis-coordinate
identity of the actual stress reader is needed. -/
private theorem normalHessianPair_stress_coordinates
    (R : Form →L[ℝ] StrongDual ℝ S) (A : S →L[ℝ] Q) (T : Tensor)
    (coordinate : ∀ s i, (A s) i =
      R (normalHessianPair ((EuclideanSpace.basisFun (Fin q) ℝ) i) T) s) (v : Q) :
    (innerSL ℝ v).comp A = R (normalHessianPair v T) := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand (z : Q) : inner ℝ v z = ∑ i, v i*z i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply] <;> ring
  have tensor : normalHessianPair v T = ∑ i, v i • normalHessianPair (e i) T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    change inner ℝ v (T x y) = ∑ i, v i*inner ℝ (e i) (T x y)
    simpa only [e,EuclideanSpace.basisFun_inner] using expand (T x y)
  apply ContinuousLinearMap.ext
  intro s
  change inner ℝ v (A s) = _
  rw [expand,tensor,map_sum] <;>
    simp only [map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    e,coordinate,smul_eq_mul]

/-- Transfer the dual lower bound purchased for the nominal operator to
the actual tensor with that same constant and the observed output isometry. -/
theorem terminal_shape_floor_of_isometric_stress_fit (α : ℝ) (ha : 0 < α)
    (R : Form →L[ℝ] StrongDual ℝ S) :
    0 < α/(1+‖R‖) ∧ ∀ (T : Tensor) (A nominal : S →L[ℝ] Q) (U : Q ≃ₗᵢ[ℝ] Q),
      (∀ s i, (A s) i = R (normalHessianPair ((EuclideanSpace.basisFun (Fin q) ℝ) i) T) s) →
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp A = nominal →
      (∀ z : Q, α*‖z‖ ≤ ‖(innerSL ℝ z).comp nominal‖) →
      ∀ v : Q, (α/(1+‖R‖))*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  have pos : 0 < 1+‖R‖ := by positivity
  refine ⟨div_pos ha pos,?_⟩
  intro T A nominal U coord fit floor v
  subst nominal
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  have read : (innerSL ℝ (U v)).comp (L.comp A) = R (normalHessianPair (U v) (readTensor L T)) := by
    rw [normalHessianPair_output_isometry U v T,← normalHessianPair_stress_coordinates R A T coord v]
    apply ContinuousLinearMap.ext
    intro s
    exact U.inner_map_map v (A s)
  have bound := floor (U v)
  change α*‖U v‖ ≤ ‖(innerSL ℝ (U v)).comp (L.comp A)‖ at bound
  rw [U.norm_map,read,normalHessianPair_output_isometry U v T] at bound
  have op : ‖R (normalHessianPair v T)‖ ≤ ‖R‖ * ‖normalHessianPair v T‖ :=
    R.le_opNorm (normalHessianPair v T)
  have paid := bound.trans op
  calc
    (α/(1+‖R‖))*‖v‖ = (α*‖v‖)/(1+‖R‖) := by ring
    _ ≤ ‖normalHessianPair v T‖ := (div_le_iff₀ pos).mpr (by nlinarith only [paid,norm_nonneg (normalHessianPair v T)])

/-- A stress operator within the stated norm error retains the nominal
dual lower bound minus that error. -/
theorem terminal_stress_dual_floor_of_error (α fitError : ℝ) (A nominal : S →L[ℝ] Q)
    (fit : ‖A-nominal‖ ≤ fitError)
    (floor : ∀ z : Q, α*‖z‖ ≤ ‖(innerSL ℝ z).comp nominal‖) (z : Q) :
    (α-fitError)*‖z‖ ≤ ‖(innerSL ℝ z).comp A‖ := by
  let ξ := innerSL ℝ z
  have error : ‖nominal-A‖ ≤ fitError := by
    rw [norm_sub_rev]
    exact fit
  have debit : ‖ξ.comp (nominal-A)‖ ≤ ‖z‖*fitError := (ξ.opNorm_comp_le _).trans (by
    rw [show ‖ξ‖ = ‖z‖ from innerSL_apply_norm ℝ z]
    exact mul_le_mul_of_nonneg_left error (norm_nonneg _))
  have split : ξ.comp nominal = ξ.comp (nominal-A) + ξ.comp A := by
    apply ContinuousLinearMap.ext
    intro s
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,map_sub,sub_add_cancel]
  have tri := norm_add_le (ξ.comp (nominal-A)) (ξ.comp A)
  rw [← split] at tri
  have paid : α*‖z‖ ≤ ‖ξ.comp nominal‖ := floor z
  change (α-fitError)*‖z‖ ≤ ‖ξ.comp A‖
  nlinarith only [paid,tri,debit]

/-- Choose the allowable stress error and the retained dual lower bound
together, before selecting a nominal operator or a nearby operator. -/
theorem exists_terminal_stress_error_floor (rows : Set (S →L[ℝ] Q))
    (compact : IsCompact rows) (onto : ∀ B ∈ rows, Surjective B) :
    ∃ α > (0 : ℝ), ∀ nominal ∈ rows, ∀ B : S →L[ℝ] Q, ‖B-nominal‖ ≤ α →
      ∀ z : Q, α*‖z‖ ≤ ‖(innerSL ℝ z).comp B‖ := by
  obtain ⟨t,ht,floor⟩ := exists_nominal_stress_dual_floor rows compact onto
  refine ⟨t/2,half_pos ht,?_⟩
  intro nominal member B close z
  have paid := terminal_stress_dual_floor_of_error t (t/2) B nominal close (floor nominal member) z
  rwa [show t-t/2 = t/2 by ring] at paid

/-- Price a full terminal tensor from its actual stress read, using the
exact output isometry at the observed mark. All constants precede the
tensor, the mark and the choice of isometry. -/
theorem exists_terminal_shape_floor_of_isometric_stress_fit
    (R : Form →L[ℝ] StrongDual ℝ S) (rows : Set (S →L[ℝ] Q))
    (compact : IsCompact rows) (onto : ∀ B ∈ rows, Surjective B) :
    ∃ α > (0:ℝ), 0 < α/(1+‖R‖) ∧ ∀ (T : Tensor) (A : S →L[ℝ] Q) (U : Q ≃ₗᵢ[ℝ] Q),
      (∀ s i, (A s) i = R (normalHessianPair ((EuclideanSpace.basisFun (Fin q) ℝ) i) T) s) →
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp A ∈ rows →
      ∀ v : Q, (α/(1+‖R‖))*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  obtain ⟨α,ha,floor⟩ := exists_nominal_stress_dual_floor rows compact onto
  obtain ⟨positive,transfer⟩ := terminal_shape_floor_of_isometric_stress_fit (q := q) α ha R
  exact ⟨α,ha,positive,fun T A U coord fit ↦ transfer T A _ U coord rfl (floor _ fit)⟩

end StressFits

/-- Choose the held gain before the history-dependent coefficient.
After K_C is known there is one reserve for the realized old discrepancy,
the terminal width ratio and the terminal slope. -/
theorem exists_terminal_shape_error_reserve {K₀ α : ℝ} (hK₀ : 0 < K₀) (ha : 0 < α) :
    ∃ Cmin : ℝ, 1 ≤ Cmin ∧ ∀ C ≥ Cmin, ∀ K_C : ℝ, 0 < K_C →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (e t μ : ℝ), e+t+μ ≤ δ → K₀/C ^ 2+K_C*(e+t+μ) ≤ α/2 := by
  let Cmin := max 1 (4*K₀/α)
  refine ⟨Cmin,le_max_left _ _,?_⟩
  intro C hC K_C hKC
  have h1 : 1 ≤ C := (le_max_left _ _).trans hC
  have hpow : 0 < C ^ 2 := by positivity
  have target : 4*K₀ ≤ C*α := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hC)
  have hsq : C ≤ C ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (zero_le_one.trans h1)]
  have price : K₀/C ^ 2 ≤ α/4 := (div_le_iff₀ hpow).mpr (by
    nlinarith only [target,mul_le_mul_of_nonneg_right hsq ha.le])
  refine ⟨α/(4*K_C),by positivity,?_⟩
  intro e t μ h
  have hslow := (le_div_iff₀ (by positivity : 0 < 4*K_C)).mp h
  nlinarith only [price,hslow]

/-- Native coordinates of the actual terminal graph are identified
through its true chart germ. The germ need not contain the chart center. -/
theorem terminal_native_shape_identity (w : Win) (f : OldFrame n p q)
    (physicalOld physicalNew : X → Y) {O : Set X} (hO : IsOpen O)
    (hμ : 0 < w.μ) (old : EqOn w.old (nativePosition physicalOld w.center w.scale) O)
    (installed : ∀ y ∈ O, physicalNew =ᶠ[𝓝 (w.point y)]
      NativeShapePhysicalization.physicalUpdate physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) :
    let Fstar := nativePosition physicalNew w.center w.scale
    (∀ y ∈ O, fderiv ℝ Fstar y = fderiv ℝ (w.old+w.Z) y) ∧
    (∀ i : Fin q, EqOn (normalizedNormalShapeRow w.μ Fstar (terminalCarrierColumn w f i))
      (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i)) O) ∧
    ∀ y ∈ O, normalRowSynthesis w.μ Fstar (terminalCarrierColumn w f) y =
      normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y := by
  intro Fstar
  have cancel : w.μ • (w.μ⁻¹ • w.Z) = w.Z := by rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  have jets (y : X) (hy : y ∈ O) := NativeShapePhysicalization.native_shape_germ
    physicalNew physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ y (installed y hy)
  have localEq (y : X) (hy : y ∈ O) :
      nativePosition physicalOld w.center w.scale + w.μ • (w.μ⁻¹ • w.Z) =ᶠ[𝓝 y] w.old+w.Z := by
    rw [cancel]
    exact (old.symm.eventuallyEq_of_mem (hO.mem_nhds hy)).add Filter.EventuallyEq.rfl
  have df (y : X) (hy : y ∈ O) : fderiv ℝ Fstar y = fderiv ℝ (w.old+w.Z) y :=
    (jets y hy).1.trans (localEq y hy).fderiv_eq
  have hess (y : X) (hy : y ∈ O) : fderiv ℝ (fderiv ℝ Fstar) y = fderiv ℝ (fderiv ℝ (w.old+w.Z)) y :=
    (jets y hy).2.trans ((localEq y hy).fderiv (𝕜 := ℝ)).fderiv_eq
  have eq (i : Fin q) : EqOn (normalizedNormalShapeRow w.μ Fstar (terminalCarrierColumn w f i))
      (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i)) O := by
    intro y hy
    simp only [normalizedNormalShapeRow,nativeSecondFormArray,df y hy,hess y hy]
  refine ⟨df,eq,?_⟩
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  simp only [normalRowSynthesis_apply,fun i ↦ eq i hy]

/-- The installed reference inherits its first-derivative table from the old
reference and its scaled displacement on the same physical chart germ. -/
theorem terminal_installed_first_jets_of_history {J : ℕ} {hist : ShapePrices} {K U : Set X}
    {initial : MainPacket.Event Label d → ℝ} {w : Win} {f : OldFrame n p q}
    (history : ShapeInputs J K U initial hist w f) {O : Set X} (hopen : IsOpen O)
    (inside : O ⊆ w.domain) (F : X → Y)
    (installed : ∀ y ∈ O, F =ᶠ[𝓝 (w.point y)] NativeShapePhysicalization.physicalUpdate
      history.physicalOld (w.μ⁻¹ • w.Z) w.center w.scale w.μ) :
    JetBudget (J+1) nativeScale O O (fderiv ℝ (nativePosition F w.center w.scale))
      (2*(hist.firsts : ℝ)) := by
  let u := w.μ⁻¹ • w.Z
  have ho := history.valid.openDomain
  have oldSmooth : ContDiffOn ℝ ∞ (fderiv ℝ w.old) w.domain :=
    history.nativeOldSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have dispSmooth : ContDiffOn ℝ ∞ (fderiv ℝ u) w.domain :=
    history.displacementSmooth.fderiv_of_isOpen ho (m := ∞) (by simp)
  have old : JetBudget (J+1) nativeScale w.domain w.domain (fderiv ℝ w.old) hist.firsts :=
    ⟨oldSmooth.of_le (by simp),history.firstOld⟩
  have disp : JetBudget (J+1) nativeScale w.domain w.domain (fderiv ℝ u) hist.firsts :=
    ⟨dispSmooth.of_le (by simp),history.firstDisplacement⟩
  have joined := JetBudget.add ho Set.Subset.rfl old (JetBudget.const_smul ho Set.Subset.rfl w.μ disp)
  have update : w.old+w.μ • u = w.old+w.Z := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ history.valid.μ_pos.ne',one_smul]
  have native := terminal_native_shape_identity w f history.physicalOld F hopen
    history.valid.μ_pos (history.oldNative.mono inside) installed
  have same : EqOn (fderiv ℝ (nativePosition F w.center w.scale))
      (fderiv ℝ w.old + w.μ • fderiv ℝ u) O := by
    intro x hx
    rw [native.1 x hx,←update]
    have df := (history.nativeOldSmooth.contDiffAt (ho.mem_nhds (inside hx))).differentiableAt (by simp)
    have du := (history.displacementSmooth.contDiffAt (ho.mem_nhds (inside hx))).differentiableAt (by simp)
    exact (df.hasFDerivAt.add (du.hasFDerivAt.const_smul w.μ)).fderiv
  refine ⟨(joined.1.mono inside).congr (fun _ hx ↦ same hx),by positivity,?_⟩
  intro k hk x hx
  rw [((same.eventuallyEq_of_mem (hopen.mem_nhds hx)).iteratedFDeriv ℝ k).eq_of_nhds]
  have bound := joined.2.2 k hk x (inside hx)
  rw [abs_of_pos history.valid.μ_pos] at bound
  have cost := mul_le_of_le_one_left hist.firsts.property history.valid.μ_le
  rw [two_mul]
  exact bound.trans (add_le_add le_rfl cost)

/-- The realized terminal row tensor budget gives a genuine smooth
upper table when the terminal model is priced on the same observations.
The model term includes its instantaneous packet acceleration. -/
theorem terminal_old_row_jets (w : Win) (f : OldFrame n p q) (J : ℕ)
    (hμ : 0 < w.μ) (openO : IsOpen w.domain) (observed : w.observations ⊆ w.domain)
    (K₀ K_C S : ℝ) (residual : JetBudget J nativeScale w.domain w.observations (shapeResidual w f)
      (K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ)))
    (model : JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) S)
    (absorbs : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
      fun y _ ↦ terminalCarrierReader_comp_normalProjection w f hμ y) :
    ∀ i : Fin q, JetBudget J nativeScale w.domain w.observations
      (normalizedNormalShapeRow w.μ (w.old+w.Z) (terminalCarrierColumn w f i))
      ((K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ))+S) := by
  classical
  intro i
  let v := EuclideanSpace.basisFun (Fin q) ℝ i
  have hv : ‖v‖ ≤ 1 := ((EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one i).le
  let T := shapeResidual w f+terminalShapeModel w f
  have total : JetBudget J nativeScale w.domain w.observations T
      ((K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ))+S) := JetBudget.add openO observed residual model
  exact abstractHessianReadJets (V := X) (H₀ := Q) v hv T _ openO observed J _ total
    (fun y hy ↦ terminal_basis_row_reading w f hμ y (absorbs y hy) i)

/-- For a fixed realized terminal model compactness prices its own finite
jets. Uniformity over windows requires a uniform model budget over them. -/
theorem exists_terminal_model_jet_price (w : Win) (f : OldFrame n p q) (J : ℕ)
    (openO : IsOpen w.domain) (observed : w.observations ⊆ w.domain)
    (compact : IsCompact w.observations) (smooth : ContDiffOn ℝ ∞ (terminalShapeModel w f) w.domain) :
    ∃ S : ℝ, JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) S := by
  obtain ⟨S,hS,table⟩ := exists_compact_coefficient_jet_price (fun _ : Unit ↦ w.observations)
    (fun _ ↦ compact) (fun _ ↦ terminalShapeModel w f)
    (fun _ _ hy ↦ smooth.contDiffAt (openO.mem_nhds (observed hy))) 0 J
  refine ⟨S,smooth.of_le (by simp),hS,?_⟩
  intro j hj y hy
  simpa only [nativeScale,one_pow,one_mul,Nat.add_zero] using table () j hj y hy

/-- The complete terminalReader price pays every column, including both
derivative and value in the low guard and all the jets of the actual
strengthened column. -/
theorem terminal_carrier_column_budget (w : Win) (f : OldFrame n p q) (J : ℕ)
    (hμ : 0 < w.μ) (openO : IsOpen w.domain) (observed : w.observations ⊆ w.domain) {S : ℝ}
    (reader : JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) S) :
    ∀ i : Fin q, JetBudget J nativeScale w.domain w.observations (terminalCarrierColumn w f i) S := by
  classical
  intro i
  let e := EuclideanSpace.basisFun (Fin q) ℝ i
  let adj : (Y →L[ℝ] Q) ≃ₗᵢ[ℝ] (Q →L[ℝ] Y) := ContinuousLinearMap.adjoint
  let ev : (Q →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y e
  let L := ev.comp adj.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro B
    rw [one_mul]
    change ‖adj B e‖ ≤ ‖B‖
    have unit : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one i
    simpa only [unit,adj.norm_map,mul_one] using (adj B).le_opNorm e
  have eq : terminalCarrierColumn w f i = L ∘ terminalCarrierReader w f := by
    funext y
    change terminalCarrierColumn w f i y = (terminalCarrierReader w f y).adjoint e
    simpa only [e,EuclideanSpace.basisFun_apply] using (terminalCarrier_reader_column w f hμ i y).symm
  rw [eq]
  refine ⟨L.contDiff.comp_contDiffOn reader.1,reader.2.1,?_⟩
  intro j hj y hy
  rw [L.iteratedFDeriv_comp_left (reader.1.contDiffAt (openO.mem_nhds (observed hy))) (by exact_mod_cast hj)]
  exact (mul_le_mul_of_nonneg_left
    ((L.norm_compContinuousMultilinearMap_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
    (pow_nonneg nativeScale.property.le _)).trans (reader.2.2 j hj y hy)

theorem terminal_carrier_column_normal (w : Win) (f : OldFrame n p q) (hμ : 0 < w.μ)
    (y : X) (absorbs : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) (i : Fin q) :
    terminalCarrierColumn w f i y ∈ firstJetNormal (fderiv ℝ (w.old+w.Z) y) := by
  let U := firstJetNormal (fderiv ℝ (w.old+w.Z) y)
  let L := terminalCarrierReader w f y
  have self : U.starProjection.adjoint = U.starProjection :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_starProjection U)
  have pull := congrArg (fun B : Y →L[ℝ] Q ↦ B.adjoint) absorbs
  change (L.comp U.starProjection).adjoint = L.adjoint at pull
  rw [ContinuousLinearMap.adjoint_comp,self] at pull
  rw [← terminalCarrier_reader_column w f hμ i y]
  exact Submodule.starProjection_eq_self_iff.mp
    (congrArg (fun B : Q →L[ℝ] Y ↦ B (EuclideanSpace.single i (1 : ℝ))) pull)

section FourPart
open Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.NativeCircleJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

variable {Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {Fib : E n → Type*} [∀ y, NormedAddCommGroup (Fib y)] [∀ y, InnerProductSpace ℝ (Fib y)]
  [∀ y, CompleteSpace (Fib y)]

private def terminalAccelerationTerm (ξ : X →L[ℝ] ℝ) (a : ℝ) (u : Y) : X →L[ℝ] X →L[ℝ] Y :=
  ξ.smulRight (ξ.smulRight (a • u))

/-- The installed four-part acceleration as a continuous bilinear map. -/
def terminalInstalledAcceleration (T : TerminalFourierData Reg Res Mode X Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (read : (x : X) → Fib x →ₗᵢ[ℝ] Y) (axis : Ax → X → Y)
    (c : X) (s : {r : ℝ // 0 < r}) (y : X) : X →L[ℝ] X →L[ℝ] Y :=
  let x := c+(s:ℝ) • y
  (∑ j : ↥data.residual,
    let φ := T.read (T.residualRow j)
    terminalAccelerationTerm (fderiv ℝ φ x) (data.residualMask j x) (read x
      (trigWave Finset.univ TerminalFourierData.harmonicOrder (T.cosAccel j x) (T.sinAccel j x)
        (fun k ↦ (k:ℝ)*(φ x/(s:ℝ)))))) +
  ∑ m : Installation.TerminalMetricBudget.InstalledPacket.MasterEntry data,
    let φ := T.read (T.masterRow (m.2.2.1,m.2.2.2))
    terminalAccelerationTerm (fderiv ℝ φ x)
      (data.cutoff m.2.1 x * Real.cos (φ x/(s:ℝ)) * (-(data.masterAmplitude*data.code m.1 m.2.2.1)))
      (axis m.1 x)

theorem terminalInstalledAcceleration_apply (T : TerminalFourierData Reg Res Mode X Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (read : (x : X) → Fib x →ₗᵢ[ℝ] Y) (axis : Ax → X → Y)
    (c : X) (s : {r : ℝ // 0 < r}) (y v z : X) :
    terminalInstalledAcceleration T data read axis c s y v z =
      installedAcceleration T data read axis c s y v z := by
  classical
  simp only [terminalInstalledAcceleration,installedAcceleration,terminalAccelerationTerm,
    ContinuousLinearMap.add_apply,_root_.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_smul,mul_assoc]

/-- Vary only the slow weights and ratios of the same four-part material. -/
abbrev terminalObservationData (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ) :
    SlowDebit.FourPartData Ord Res Ax Mode Site X :=
  { base with
    ordinaryWeight := weight
    pulseAmplitude := pulseAmp
    pulseEnergy := pulseE
    ordinaryRatio := rOrd
    pulseRatio := rPulse
    terminalRatio := rTerm }

/-- The reader, residual and row margin are purchased before the slow fields or ratios.
The window's total error also controls its amplitude by validity. -/
theorem exists_four_part_terminal_row_floor_of_model_floor (J : ℕ) (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (α : ℝ) (ha : 0 < α) (admissible : Tensor → Prop)
    (modelFloor : ∀ H, admissible H → ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ShapeInputs J K Ω initial history w f → w.eOld+w.t+w.μ ≤ δ →
      ((∀ y ∈ w.domain, packetAcceleration w.main w.center w.scale y =
          terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) →
        ∀ y ∈ w.observations, admissible (f.model C w.point y+readTensor (f.reader C y)
          (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y))) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) ∧
      ∀ y ∈ w.observations, ∀ v : E q, (α/2)*‖v‖ ≤
        ‖normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v‖ := by
  obtain ⟨K₀,hK₀,buy⟩ := Installation.TerminalShapeBudget.InstalledPacket.exists_four_part_terminal_shape_budget_uniform_ratios_with_reader.{_,_,_,_,_,_,_,_,_,0}
    (q := q) (κ := Donor) (G := Copy) J T base initial K Ω hK hΩ hKΩ hφ hψ hi
  obtain ⟨Cmin,hmin,after⟩ := exists_terminal_shape_error_reserve hK₀ ha
  refine ⟨K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hKC,readerPrice,hreader,actual⟩ := buy C (hmin.trans hC) history
  obtain ⟨δ,hδ,pay⟩ := after C hC K_C hKC
  refine ⟨K_C,hKC,min η δ,lt_min hη hδ,readerPrice,hreader,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w f A a b Q₁ axis ρ phase Tact energy realized sizes first sameC amplitude unit inputs budget modeled
  have small : w.μ ≤ η := by
    have total := budget.trans (min_le_left η δ)
    linarith only [total,inputs.valid.oldError_nonneg,inputs.valid.t_nonneg]
  obtain ⟨reader,residual,accel,_,_,_⟩ := actual weight pulseAmp pulseE rOrd rPulse rTerm w f A a b Q₁ axis ρ phase energy realized sizes first sameC
    amplitude small unit inputs
  have resid : JetBudget J nativeScale w.domain w.observations (shapeResidual w f)
      (K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ)) := by rwa [sameC]
  have realizedAcceleration (y : X) (hy : y ∈ w.domain) : packetAcceleration w.main w.center w.scale y =
      terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    exact (accel y hy v z).trans
      (terminalInstalledAcceleration_apply Tact data Q₁ axis w.center w.scale y v z).symm
  have contains (y : X) (hy : y ∈ w.observations) : admissible (terminalShapeModel w f y) := by
    simpa only [terminalShapeModel,sameC,realizedAcceleration y (inputs.valid.observed hy)] using
      modeled realizedAcceleration y hy
  have floor := terminal_shape_floor_of_model w f J inputs.valid.μ_pos K₀ K_C α resid
    (absorbs := fun y _ ↦ terminalCarrierReader_comp_normalProjection w f inputs.valid.μ_pos y)
    (observed := inputs.valid.observed) (model := fun y hy ↦ modelFloor _ (contains y hy))
  refine ⟨reader,residual,fun y _ ↦ terminalCarrierReader_comp_normalProjection w f inputs.valid.μ_pos y,?_⟩
  intro y hy v
  have paid := pay w.eOld w.t w.μ (budget.trans (min_le_right η δ))
  rw [← sameC] at paid
  exact (mul_le_mul_of_nonneg_right (by linarith only [paid] : α/2 ≤ α-(K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ)))
    (norm_nonneg _)).trans (floor y hy v)

/-- Purchase the row estimate from a compact spanning family of terminal tensors. -/
theorem exists_four_part_terminal_row_floor_uniform_ratios (J : ℕ) (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ (∀ H ∈ models, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ShapeInputs J K Ω initial history w f → w.eOld+w.t+w.μ ≤ δ →
      ((∀ y ∈ w.domain, packetAcceleration w.main w.center w.scale y =
          terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) →
        ∀ y ∈ w.observations, f.model C w.point y+readTensor (f.reader C y)
          (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) ∈ models) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) ∧
      ∀ y ∈ w.observations, ∀ v : E q, (α/2)*‖v‖ ≤
        ‖normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v‖ := by
  obtain ⟨α,ha,modelFloor⟩ := exists_shape_model_family_floor models compact span
  exact ⟨α,ha,modelFloor,exists_four_part_terminal_row_floor_of_model_floor (q := q) (Donor := Donor) (Copy := Copy)
    J T base initial K Ω hK hΩ hKΩ hφ hψ hi α ha (· ∈ models) modelFloor⟩

/-- Apply the terminal budget to the very four-part installation. The
algebraic test is on the held old model plus the installed four-slot
acceleration. The lower bound is charged once against both together. -/
theorem exists_four_part_terminal_row_floor_with_reader (J : ℕ) (T : TerminalFourierData Reg Res Mode X Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label data) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ (∀ H ∈ models, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ η : ℝ, 0 < η ∧ ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → w.μ ≤ η → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ShapeInputs J K Ω initial history w f → w.eOld+w.t+w.μ ≤ δ →
      (∀ y ∈ w.observations, f.model C w.point y+readTensor (f.reader C y)
        (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) ∈ models) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) ∧
      ∀ y ∈ w.observations, ∀ v : E q, (α/2)*‖v‖ ≤
        ‖normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v‖ := by
  obtain ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,purchase⟩ :=
    exists_four_part_terminal_row_floor_uniform_ratios (q := q) (Donor := Donor) (Copy := Copy)
      J T data initial K Ω hK hΩ hKΩ hφ hψ hi models compact span
  refine ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨K_C,hKC,δ,hδ,readerPrice,hreader,actual⟩ := purchase C hC history
  refine ⟨δ,hδ,K_C,hKC,δ,hδ,readerPrice,hreader,?_⟩
  intro w f A a b Q₁ axis ratio phase Tact energy realized sizes first sameC amplitude _ unit inputs budget modeled
  exact actual data.ordinaryWeight data.pulseAmplitude data.pulseEnergy data.ordinaryRatio data.pulseRatio
    data.terminalRatio w f A a b Q₁ axis ratio phase energy realized sizes first sameC amplitude unit inputs budget
    (fun _ ↦ modeled)

/-- The row estimate obtained by projecting the same terminal purchase. -/
theorem exists_four_part_terminal_row_floor (J : ℕ) (T : TerminalFourierData Reg Res Mode X Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label data) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ (∀ H ∈ models, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ η : ℝ, 0 < η ∧ ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → w.μ ≤ η → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ShapeInputs J K Ω initial history w f → w.eOld+w.t+w.μ ≤ δ →
      (∀ y ∈ w.observations, f.model C w.point y+readTensor (f.reader C y)
        (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) ∈ models) →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      (∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y) ∧
      ∀ y ∈ w.observations, ∀ v : E q, (α/2)*‖v‖ ≤
        ‖normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v‖ := by
  obtain ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,purchase⟩ :=
    exists_four_part_terminal_row_floor_with_reader (q := q) (Donor := Donor) (Copy := Copy)
      J T data initial K Ω hK hΩ hKΩ hφ hψ hi models compact span
  refine ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hKC,δ,hδ,_,_,actual⟩ := purchase C hC history
  refine ⟨η,hη,K_C,hKC,δ,hδ,?_⟩
  intro w f A a b Q₁ axis ρ phase Tact energy realized sizes first sameC amplitude small unit inputs budget modeled
  exact (actual w f A a b Q₁ axis ρ phase energy realized sizes first sameC amplitude small unit inputs budget modeled).2

end FourPart

section Smoothing
variable {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»]
local notation "Iₘ" => 𝓘(ℝ,E n)
local notation "Amb" => E (criticalDim n)
local notation "Iₐ" => 𝓘(ℝ,Amb)
local notation "Wₜ" => Window Reg Label Donor Copy n d (criticalDim n)

/-- The smoothed map and its transported normal rows on the actual observation window. -/
abbrev TerminalSmoothedRowConclusion (A : BufferedScalarAtlas «ι» n M)
    (w : Wₜ) (f : OldFrame n (criticalDim n) q) (α : ℝ) (i : «ι») (c : «ι» → X)
    (O : Set X) (Fstar W : M → Amb) : Prop :=
  ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius → ∀ «D» : SymmetricTensorSection (I := Iₘ) (M := M),
  let pair := smoothedCorrectionPair m ((w.scale : ℝ)*b) A.part A.chart A.cutoff W «D»
  let Fbar := installedPosition Fstar pair.1 ((w.scale : ℝ)*w.μ)
  let B := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) w.scale
  let N := comparisonNormalColumns (A.chart i) (c i) w.scale w.μ Fstar Fbar (terminalCarrierColumn w f)
  (∀ x, Function.Injective (mfderiv Iₘ Iₐ Fbar x)) ∧ ∀ y ∈ O,
    (∀ v : E q, (α/4)*‖v‖ ≤ ‖normalRowSynthesis w.μ B N y v‖) ∧
      Function.Injective (normalRowEntryMap w.μ B N y)

/-- The comparison estimate on one chart of the smoothed physical graph. -/
abbrev TerminalSmoothedRowObservation (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (w : Wₜ) (f : OldFrame n (criticalDim n) q) (α ρ R : ℝ) (i : «ι») (c : «ι» → X)
    (O : Set X) (oldChart : X → Amb) : Prop :=
  ∀ (Fstar W : M → Amb) (hF : ContMDiff Iₘ Iₐ ∞ Fstar) (hW : ContMDiff Iₘ Iₐ ∞ W),
  (∀ y ∈ O, Fstar ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
    NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
  (∀ x v, |originalResidual g Fstar x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
  ‖A.lowPosition c w.scale W hW‖ ≤ ρ →
  (∀ y ∈ O, let U := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) w.scale
    ‖iteratedFDeriv ℝ 2 U y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 U y‖ ≤ R) →
  TerminalSmoothedRowConclusion A w f α i c O Fstar W

/-- The comparison statement when the terminal history has already paid for the
second and third derivatives of its own installed chart. -/
abbrev TerminalHistorySmoothedRowObservation (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (w : Wₜ) (f : OldFrame n (criticalDim n) q) (α ρ : ℝ) (i : «ι») (c : «ι» → X)
    (O : Set X) (oldChart : X → Amb) : Prop :=
  ∀ (Fstar W : M → Amb) (hF : ContMDiff Iₘ Iₐ ∞ Fstar) (hW : ContMDiff Iₘ Iₐ ∞ W),
  (∀ y ∈ O, Fstar ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
    NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
  (∀ x v, |originalResidual g Fstar x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
  ‖A.lowPosition c w.scale W hW‖ ≤ ρ →
  TerminalSmoothedRowConclusion A w f α i c O Fstar W

/-- Transport the measured row lower bound and its reader jets to the same smoothed comparison. -/
theorem exists_terminal_smoothed_shape_floor_of_rows (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (R α : ℝ) (ha : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (w : Wₜ) (f : OldFrame n (criticalDim n) q) (J : ℕ), 1 ≤ J →
      IsOpen w.domain → w.observations ⊆ w.domain → (w.scale : ℝ) ≤ 1 → ∀ hμ : 0 < w.μ, w.μ ≤ 1 →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      (∀ y ∈ w.observations, ∀ v : E q, (α/2)*‖v‖ ≤
        ‖normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y v‖) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ (O : Set X), IsOpen O →
      O ⊆ w.observations → O ⊆ A.observationSet c w.scale i → ∀ (oldChart : X → Amb),
      EqOn w.old (nativePosition oldChart w.center w.scale) O →
      TerminalSmoothedRowObservation A g w f α ρ R i c O oldChart := by
  obtain ⟨ρ,hρ,hρ1,guard⟩ := exists_physical_comparison_row_floor A g q R (α/2) (half_pos ha)
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro w f J order openO obs hs hp hp1 reader terminal i c center O hopen
    inside buffered oldChart source Fstar W hF hW installed half low high m b hb radius «D» pair Fbar B N
  let U := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) w.scale
  have native := terminal_native_shape_identity w f oldChart (Fstar ∘ ((A.chart i).symm : X → M))
    hopen hp source installed
  have df (y : X) (hy : y ∈ O) : fderiv ℝ U y = fderiv ℝ (w.old+w.Z) y := by
    simpa only [U,center] using native.1 y hy
  have lower (y : X) (hy : y ∈ O) (v : E q) : (α/2)*‖v‖ ≤
      ‖normalRowSynthesis w.μ U (terminalCarrierColumn w f) y v‖ := by
    have htrue : normalRowSynthesis w.μ U (terminalCarrierColumn w f) y =
        normalRowSynthesis w.μ (w.old+w.Z) (terminalCarrierColumn w f) y := by
      simpa only [U,center] using native.2.2 y hy
    rw [htrue]
    exact terminal y (inside hy) v
  have column (j : Fin q) (y : X) (hy : y ∈ O) :
      DifferentiableAt ℝ (terminalCarrierColumn w f j) y ∧
        terminalCarrierColumn w f j y ∈ firstJetNormal (fderiv ℝ U y) ∧
        ‖terminalCarrierColumn w f j y‖ ≤ R ∧ ‖fderiv ℝ (terminalCarrierColumn w f j) y‖ ≤ R := by
    have h := terminal_carrier_column_budget w f J hp openO obs reader j
    have hd := ((h.1.contDiffAt (openO.mem_nhds (obs (inside hy)))).of_le
      (show (1 : ℕ∞ω) ≤ J by exact_mod_cast order)).differentiableAt (by norm_num)
    rw [df y hy]
    exact ⟨hd,terminal_carrier_column_normal w f hp y (terminalCarrierReader_comp_normalProjection w f hp y) j,
      by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using h.2.2 0 (Nat.zero_le _) y (inside hy),
      by simpa only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_one] using h.2.2 1 order y (inside hy)⟩
  have bound := guard c w.scale hs w.μ hp hp1 Fstar W hF hW half low m b hb radius «D»
  refine ⟨bound.1,?_⟩
  intro y hy
  simpa only [show α/2/2 = α/4 by ring] using
    bound.2 i O hopen buffered high (terminalCarrierColumn w f) column lower y hy

/-- Obtain the measured row lower bound from the model and the terminal residual. -/
theorem exists_terminal_smoothed_shape_floor (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (R α : ℝ) (ha : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (w : Wₜ) (f : OldFrame n (criticalDim n) q) (J : ℕ), 1 ≤ J →
      IsOpen w.domain → w.observations ⊆ w.domain → (w.scale : ℝ) ≤ 1 → ∀ hμ : 0 < w.μ, w.μ ≤ 1 →
      ∀ (K₀ K_C : ℝ), K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ) ≤ α/2 →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/w.C ^ 2+K_C*(w.eOld+w.t+w.μ)) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      ∀ (absorb : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
        fun y _ ↦ terminalCarrierReader_comp_normalProjection w f hμ y),
      (∀ y ∈ w.observations, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v (terminalShapeModel w f y)‖) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ (O : Set X), IsOpen O →
      O ⊆ w.observations → O ⊆ A.observationSet c w.scale i → ∀ (oldChart : X → Amb),
      EqOn w.old (nativePosition oldChart w.center w.scale) O →
      ∀ (Fstar W : M → Amb) (hF : ContMDiff Iₘ Iₐ ∞ Fstar) (hW : ContMDiff Iₘ Iₐ ∞ W),
      (∀ y ∈ O, Fstar ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g Fstar x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      ‖A.lowPosition c w.scale W hW‖ ≤ ρ →
      (∀ y ∈ O, let U := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) w.scale
        ‖iteratedFDeriv ℝ 2 U y‖ ≤ R ∧ ‖iteratedFDeriv ℝ 3 U y‖ ≤ R) →
      ∀ (m : ℕ) (b : ℝ), 0 < b → 2*b ≤ A.radius → ∀ «D» : SymmetricTensorSection (I := Iₘ) (M := M),
      let pair := smoothedCorrectionPair m ((w.scale : ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition Fstar pair.1 ((w.scale : ℝ)*w.μ)
      let B := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) w.scale
      let N := comparisonNormalColumns (A.chart i) (c i) w.scale w.μ Fstar Fbar (terminalCarrierColumn w f)
      (∀ x, Function.Injective (mfderiv Iₘ Iₐ Fbar x)) ∧ ∀ y ∈ O,
        (∀ v : E q, (α/4)*‖v‖ ≤ ‖normalRowSynthesis w.μ B N y v‖) ∧
          Function.Injective (normalRowEntryMap w.μ B N y) := by
  obtain ⟨ρ,hρ,hρ1,guard⟩ := exists_terminal_smoothed_shape_floor_of_rows (q := q)
    (Reg := Reg) (Label := Label) (Donor := Donor) (Copy := Copy) (d := d) A g R α ha
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro w f J order openO obs hs hp hp1 K₀ K_C paid res reader absorb model
  refine guard w f J order openO obs hs hp hp1 reader ?_
  have lower := terminal_shape_floor_of_model w f J hp K₀ K_C α res absorb obs model
  intro y hy v
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [paid] : α/2 ≤ α-(K₀/w.C^2+K_C*(w.eOld+w.t+w.μ))) (norm_nonneg _)).trans (lower y hy v)

section InstalledSmoothing

open Reference CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.NativeCircleJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket

variable {Ord Res Ax Mode Site : Type*} [Fintype Reg]
  {Fib : E n → Type*} [∀ y, NormedAddCommGroup (Fib y)] [∀ y, InnerProductSpace ℝ (Fib y)]
  [∀ y, CompleteSpace (Fib y)]

/-- The comparison radius, residual allowance and reader price precede the
ordinary weights, pulse fields and three ratios of the installation. -/
theorem exists_four_part_terminal_smoothed_shape_floor_of_model_floor
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (J : ℕ) (hJ : 1 ≤ J) (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (α : ℝ) (ha : 0 < α) (admissible : Tensor → Prop)
    (modelFloor : ∀ H, admissible H → ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ inputs : ShapeInputs J K Ω initial history w f, w.eOld+w.t+w.μ ≤ δ →
      ((∀ y ∈ w.domain, packetAcceleration w.main w.center w.scale y =
          terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) →
        ∀ y ∈ w.observations, admissible (f.model C w.point y+readTensor (f.reader C y)
          (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y))) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
        O ⊆ w.observations → O ⊆ atlas.observationSet c w.scale i →
        TerminalHistorySmoothedRowObservation atlas g w f α radius i c O inputs.physicalOld := by
  obtain ⟨K₀,hK₀,Cmin,hmin,purchase⟩ :=
    exists_four_part_terminal_row_floor_of_model_floor (q := q) (Donor := Donor) (Copy := Copy)
      J T base initial K Ω hK hΩ hKΩ hφ hψ hi α ha admissible modelFloor
  refine ⟨K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨K_C,hKC,δ,hδ,readerPrice,hreader,actual⟩ := purchase C hC history
  obtain ⟨radius,hr,hr1,guard⟩ := exists_terminal_smoothed_shape_floor_of_rows
    (Reg := Reg) (Label := Installation.TerminalMetricBudget.InstalledPacket.Label base)
    (Donor := Donor) (Copy := Copy) (q := q) (d := criticalDim n) atlas g (max (2*(history.firsts : ℝ)) readerPrice) α ha
  refine ⟨K_C,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w f A a b Q₁ axis ratio phase Tact energy realized sizes first sameC amplitude unit inputs budget modeled
  obtain ⟨reader,residual,_,lower⟩ := actual weight pulseAmp pulseE rOrd rPulse rTerm w f A a b Q₁ axis ratio phase
    energy realized sizes first sameC amplitude unit inputs budget modeled
  refine ⟨reader,residual,?_⟩
  intro i c center O hopen inside buffered
  have compared := guard w f J hJ inputs.valid.openDomain inputs.valid.observed inputs.valid.scale_le
    inputs.valid.μ_pos inputs.valid.μ_le (reader.le (le_max_right ..)) lower
    i c center O hopen inside buffered inputs.physicalOld (inputs.oldNative.mono (inside.trans inputs.valid.observed))
  intro Fstar W hF hW installed half low
  have table := terminal_installed_first_jets_of_history inputs hopen (inside.trans inputs.valid.observed)
    (Fstar ∘ ((atlas.chart i).symm : X → M)) installed
  refine compared Fstar W hF hW installed half low ?_
  intro y hy
  have d2 := table.2.2 1 (by omega) y hy
  have d3 := table.2.2 2 (by omega) y hy
  simp only [nativeScale,one_pow,one_mul,norm_iteratedFDeriv_fderiv] at d2 d3
  simpa only [center] using And.intro (d2.trans (le_max_left (2*(history.firsts : ℝ)) readerPrice))
    (d3.trans (le_max_left (2*(history.firsts : ℝ)) readerPrice))

/-- Buy the four-part reader and smoothing radius with the original stress
lower bound and the allowed norm error of the installed stress operator. -/
theorem exists_four_part_terminal_smoothed_shape_floor_of_stress_error
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {Piece : Type*} {Mark : Piece → Type*}
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (J : ℕ) (hJ : 1 ≤ J) (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (R : Form →L[ℝ] StrongDual ℝ S) (read : Tensor → S →L[ℝ] Q)
    (coordinate : ∀ H s i, (read H s) i =
      R (normalHessianPair ((EuclideanSpace.basisFun (Fin q) ℝ) i) H) s)
    (core : ∀ l, Set (Mark l)) (nominal : ∀ l, Mark l → S →L[ℝ] Q)
    (α fitError : ℝ) (hα : 0 < α)
    (floor : ∀ l x, x ∈ core l → ∀ B : S →L[ℝ] Q, ‖B-nominal l x‖ ≤ fitError →
      ∀ z : Q, α*‖z‖ ≤ ‖(innerSL ℝ z).comp B‖) :
    let κ := α/(1+‖R‖)
    0 < κ ∧
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ inputs : ShapeInputs J K Ω initial history w f, w.eOld+w.t+w.μ ≤ δ →
      ((∀ y ∈ w.domain, packetAcceleration w.main w.center w.scale y =
          terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) →
        ∀ y ∈ w.observations, ∃ (l : Piece) (x : Mark l) (U : Q ≃ₗᵢ[ℝ] Q),
          x ∈ core l ∧ ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (read (f.model C w.point y+readTensor (f.reader C y)
            (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y))) - nominal l x‖ ≤ fitError) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
        O ⊆ w.observations → O ⊆ atlas.observationSet c w.scale i →
        TerminalHistorySmoothedRowObservation atlas g w f κ radius i c O inputs.physicalOld := by
  intro κ
  obtain ⟨hκ,lower⟩ := terminal_shape_floor_of_isometric_stress_fit (q := q) α hα R
  let fits := fun H : Tensor ↦ ∃ (l : Piece) (x : Mark l) (U : Q ≃ₗᵢ[ℝ] Q),
    x ∈ core l ∧ ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp (read H) - nominal l x‖ ≤ fitError
  refine ⟨hκ,?_⟩
  apply exists_four_part_terminal_smoothed_shape_floor_of_model_floor (q := q) (Donor := Donor)
    (Copy := Copy) atlas g J hJ T base initial K Ω hK hΩ hKΩ hφ hψ hi κ hκ fits
  intro H matched
  obtain ⟨l,x,U,hx,fit⟩ := matched
  exact lower H (read H) _ U (coordinate H) rfl (floor l x hx _ fit)

/-- Use the compact nominal stress operators selected before the window.
At an observed mark only the original tensor's read in its named output
coordinates needs to land in the nominal family. -/
theorem exists_four_part_terminal_smoothed_shape_floor_of_isometric_stress_fit
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*} [∀ l, TopologicalSpace (Mark l)]
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (J : ℕ) (hJ : 1 ≤ J) (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (R : Form →L[ℝ] StrongDual ℝ S) (read : Tensor → S →L[ℝ] Q)
    (coordinate : ∀ H s i, (read H s) i =
      R (normalHessianPair ((EuclideanSpace.basisFun (Fin q) ℝ) i) H) s)
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (onto : ∀ l x, x ∈ core l → Surjective (nominal l x)) :
    ∃ α > (0:ℝ), let κ := α/(1+‖R‖)
    0 < κ ∧
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ inputs : ShapeInputs J K Ω initial history w f, w.eOld+w.t+w.μ ≤ δ →
      ((∀ y ∈ w.domain, packetAcceleration w.main w.center w.scale y =
          terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) →
        ∀ y ∈ w.observations, ∃ (l : Piece) (x : Mark l) (U : Q ≃ₗᵢ[ℝ] Q),
          x ∈ core l ∧ U.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (read (f.model C w.point y+readTensor (f.reader C y)
            (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y))) = nominal l x) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
        O ⊆ w.observations → O ⊆ atlas.observationSet c w.scale i →
        TerminalHistorySmoothedRowObservation atlas g w f κ radius i c O inputs.physicalOld := by
  classical
  let rows : Set (S →L[ℝ] Q) := ⋃ l, (nominal l) '' core l
  have compactRows : IsCompact rows := isCompact_iUnion fun l ↦ (compact l).image_of_continuousOn (regular l)
  have ontoRows : ∀ B ∈ rows, Surjective B := by
    intro B hB
    obtain ⟨l,x,hx,rfl⟩ := Set.mem_iUnion.mp hB
    exact onto l x hx
  obtain ⟨α,ha,floor⟩ := exists_terminal_stress_error_floor rows compactRows ontoRows
  obtain ⟨hκ,K₀,hK₀,Cmin,hmin,buy⟩ := exists_four_part_terminal_smoothed_shape_floor_of_stress_error
    (q := q) (Donor := Donor) (Copy := Copy) atlas g J hJ T base initial K Ω hK hΩ hKΩ hφ hψ hi
    R read coordinate core nominal α α ha (fun l x hx ↦ floor _ (Set.mem_iUnion.mpr ⟨l,x,hx,rfl⟩))
  refine ⟨α,ha,hκ,K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨KC,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,actual⟩ := buy C hC history
  refine ⟨KC,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,?_⟩
  intro weight pulseAmp pulseE rOrd rPulse rTerm data w f A a b Q₁ axis ratio phase Tact
    energy realized sizes first sameC amplitude unit inputs budget matched
  apply actual weight pulseAmp pulseE rOrd rPulse rTerm w f A a b Q₁ axis ratio phase
    energy realized sizes first sameC amplitude unit inputs budget
  intro accel y hy
  obtain ⟨l,x,U,hx,fit⟩ := matched accel y hy
  refine ⟨l,x,U,hx,?_⟩
  change ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp (read (f.model C w.point y +
    readTensor (f.reader C y) (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y))) -
    nominal l x‖ ≤ α
  rw [fit, sub_self, norm_zero]
  exact ha.le

/-- Purchase the comparison radius from a compact spanning family of terminal tensors. -/
theorem exists_four_part_terminal_smoothed_shape_floor_uniform_ratios
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (J : ℕ) (hJ : 1 ≤ J) (T : TerminalFourierData Reg Res Mode X Fib)
    (base : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label base) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T base i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T base e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ (∀ H ∈ models, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ (weight : Ord → X → ℝ) (pulseAmp pulseE : X → ℝ) (rOrd : Ord → ℝ) (rPulse rTerm : ℝ),
      let data := terminalObservationData base weight pulseAmp pulseE rOrd rPulse rTerm
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ inputs : ShapeInputs J K Ω initial history w f, w.eOld+w.t+w.μ ≤ δ →
      ((∀ y ∈ w.domain, packetAcceleration w.main w.center w.scale y =
          terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) →
        ∀ y ∈ w.observations, f.model C w.point y+readTensor (f.reader C y)
          (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) ∈ models) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
        O ⊆ w.observations → O ⊆ atlas.observationSet c w.scale i →
        TerminalHistorySmoothedRowObservation atlas g w f α radius i c O inputs.physicalOld := by
  obtain ⟨α,ha,modelFloor⟩ := exists_shape_model_family_floor models compact span
  exact ⟨α,ha,modelFloor,exists_four_part_terminal_smoothed_shape_floor_of_model_floor (q := q) (Donor := Donor) (Copy := Copy)
    atlas g J hJ T base initial K Ω hK hΩ hKΩ hφ hψ hi α ha (· ∈ models) modelFloor⟩

/-- The same four-part installation pays its reader and supplies the normal-row margin
for the chosen physical smoothing. The comparison radius precedes the window. -/
theorem exists_four_part_terminal_smoothed_shape_floor_of_history
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (J : ℕ) (hJ : 1 ≤ J) (T : TerminalFourierData Reg Res Mode X Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label data) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ (∀ H ∈ models, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ η : ℝ, 0 < η ∧ ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → w.μ ≤ η → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ inputs : ShapeInputs J K Ω initial history w f, w.eOld+w.t+w.μ ≤ δ →
      (∀ y ∈ w.observations, f.model C w.point y+readTensor (f.reader C y)
        (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) ∈ models) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
        O ⊆ w.observations → O ⊆ atlas.observationSet c w.scale i →
        TerminalHistorySmoothedRowObservation atlas g w f α radius i c O inputs.physicalOld := by
  obtain ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,purchase⟩ :=
    exists_four_part_terminal_smoothed_shape_floor_uniform_ratios (q := q) (Donor := Donor) (Copy := Copy)
      atlas g J hJ T data initial K Ω hK hΩ hKΩ hφ hψ hi models compact span
  refine ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨K_C,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,actual⟩ := purchase C hC history
  refine ⟨δ,hδ,K_C,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,?_⟩
  intro w f A a b Q₁ axis ratio phase Tact energy realized sizes first sameC amplitude _ unit inputs budget modeled
  exact actual data.ordinaryWeight data.pulseAmplitude data.pulseEnergy data.ordinaryRatio data.pulseRatio
    data.terminalRatio w f A a b Q₁ axis ratio phase energy realized sizes first sameC amplitude unit inputs budget
    (fun _ ↦ modeled)

/-- Preserve the chart-bound interface using the same purchase with its reference jets already paid. -/
theorem exists_four_part_terminal_smoothed_shape_floor
    (atlas : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M) (Rref : ℝ)
    (J : ℕ) (hJ : 1 ≤ J) (T : TerminalFourierData Reg Res Mode X Fib)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site X)
    (initial : MainPacket.Event (Installation.TerminalMetricBudget.InstalledPacket.Label data) (criticalDim n) → ℝ) (K Ω : Set X)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (materialPhase T data i) Ω)
    (hψ : ∀ e, ContDiffOn ℝ ∞ (materialEventPhase T data e) Ω) (hi : ∀ e, 0 ≤ initial e)
    (models : Set Tensor) (compact : IsCompact models)
    (span : ∀ H ∈ models, Submodule.span ℝ (Set.range (fun t : X×X ↦ H t.1 t.2)) = ⊤) :
    ∃ α : ℝ, 0 < α ∧ (∀ H ∈ models, ∀ v : E q, α*‖v‖ ≤ ‖normalHessianPair v H‖) ∧
      ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ Cmin : ℝ, 1 ≤ Cmin ∧
      ∀ C ≥ Cmin, ∀ history : ShapePrices, ∃ η : ℝ, 0 < η ∧ ∃ K_C : ℝ, 0 < K_C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ readerPrice : ℝ, 0 < readerPrice ∧
      ∃ radius : ℝ, 0 < radius ∧ radius ≤ 1 ∧
      ∀ (w : Window Reg (Installation.TerminalMetricBudget.InstalledPacket.Label data) Donor Copy n (criticalDim n) (criticalDim n))
      (f : OldFrame n (criticalDim n) q) (A : ℝ)
      (a b : Res → (x : X) → Fin 2 → Fib x) (Q₁ : (x : X) → Fib x →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Ax → X → E (criticalDim n)) (ρ : Ax → X → ℝ) (phase : Ax → X → ℝ),
      let Tact := {T with cosAccel := a,sinAccel := b}
      T.PreservesEnergy a b → w.main = packet Tact data Q₁ axis → w.receiverSize = receivingScale data axis ρ →
      w.receiverFirst = receivingFirst data (fun i ↦ fderiv ℝ (phase i)) → w.C = C →
      w.μ = A*data.terminalRatio → w.μ ≤ η → (∀ y ∈ w.domain, ∀ i : ↥data.axes, ‖axis i (w.point y)‖ = 1) →
      ∀ inputs : ShapeInputs J K Ω initial history w f, w.eOld+w.t+w.μ ≤ δ →
      (∀ y ∈ w.observations, f.model C w.point y+readTensor (f.reader C y)
        (terminalInstalledAcceleration Tact data Q₁ axis w.center w.scale y) ∈ models) →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) readerPrice ∧
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) (K₀/C ^ 2+K_C*(w.eOld+w.t+w.μ)) ∧
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ O : Set X, IsOpen O →
        O ⊆ w.observations → O ⊆ atlas.observationSet c w.scale i →
        TerminalSmoothedRowObservation atlas g w f α radius Rref i c O inputs.physicalOld := by
  obtain ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,purchase⟩ :=
    exists_four_part_terminal_smoothed_shape_floor_of_history (q := q) (Donor := Donor) (Copy := Copy)
      atlas g J hJ T data initial K Ω hK hΩ hKΩ hφ hψ hi models compact span
  refine ⟨α,ha,modelFloor,K₀,hK₀,Cmin,hmin,?_⟩
  intro C hC history
  obtain ⟨η,hη,K_C,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,actual⟩ := purchase C hC history
  refine ⟨η,hη,K_C,hKC,δ,hδ,readerPrice,hreader,radius,hr,hr1,?_⟩
  intro w f A a b Q₁ axis ratio phase Tact energy realized sizes first sameC amplitude small unit inputs budget modeled
  obtain ⟨reader,residual,compare⟩ := actual w f A a b Q₁ axis ratio phase energy realized sizes first sameC
    amplitude small unit inputs budget modeled
  refine ⟨reader,residual,?_⟩
  intro i c center O hopen inside buffered Fstar W hF hW installed half low _
  exact compare i c center O hopen inside buffered Fstar W hF hW installed half low

end InstalledSmoothing

end Smoothing

#print axioms terminalCarrierReader_comp_normalProjection
#print axioms exists_four_part_terminal_row_floor_with_reader
#print axioms exists_terminal_smoothed_shape_floor_of_rows
#print axioms exists_four_part_terminal_smoothed_shape_floor
#print axioms terminal_installed_first_jets_of_history
#print axioms exists_four_part_terminal_smoothed_shape_floor_of_history
#print axioms exists_four_part_terminal_row_floor_uniform_ratios
#print axioms exists_four_part_terminal_smoothed_shape_floor_uniform_ratios
#print axioms exists_four_part_terminal_smoothed_shape_floor_of_model_floor
#print axioms exists_four_part_terminal_row_floor_of_model_floor
#print axioms normalHessianPair_output_isometry
#print axioms exists_terminal_shape_floor_of_isometric_stress_fit
#print axioms terminal_shape_floor_of_isometric_stress_fit
#print axioms terminal_stress_dual_floor_of_error
#print axioms exists_terminal_stress_error_floor
#print axioms exists_four_part_terminal_smoothed_shape_floor_of_stress_error
#print axioms exists_four_part_terminal_smoothed_shape_floor_of_isometric_stress_fit
#print axioms exists_terminal_packet_model_jet_price
#print axioms terminal_shape_residual_add_model_eq_updated_normal
#print axioms terminal_shape_model_jet_of_updated_normal

end CriticalEmbedding.Convergence
end


