import CriticalEmbedding.Installation.TerminalShapeSamplingEstimates
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank

/-! Uniform dual and tensor bounds for the selected packet coordinates. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

section AppliedMeanChart

private local instance nominalCovectorNorm {n : ℕ} : NormedAddCommGroup (Eu n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nominalCovectorSpace {n : ℕ} : NormedSpace ℝ (Eu n →L[ℝ] ℝ) := inferInstance
private local instance nominalFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (Eu n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nominalFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (Eu n)) :=
  inferInstance
private local instance nominalReaderNorm {n : ℕ} :
    NormedAddCommGroup (ChartForm (Eu n) →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.toNormedAddCommGroup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]

variable {«ι» : Type*} [Fintype «ι»] {J steps : ℕ}
variable {Ord Res Ax Mode Site Reg Donor Copy : Type*} [Fintype Reg] [Fintype Donor] [Fintype Copy]
variable {W : E n → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

private theorem native_compact_nominal_dual_floor
    {I : Type*} [Finite I] {P : I → Type*} [∀ i, TopologicalSpace (P i)]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (K : ∀ i, Set (P i)) (compact : ∀ i, IsCompact (K i))
    (row : ∀ i, P i → S →L[ℝ] Eu q) (continuousRow : ∀ i, ContinuousOn (row i) (K i))
    (onto : ∀ i x, x∈K i → Surjective (row i x)) :
    ∃ α : ℝ, 0<α ∧ ∀ i x, x∈K i → ∀ A : S →L[ℝ] Eu q, ‖A-row i x‖≤α → ∀ v : Eu q, α*‖v‖ ≤ ‖(innerSL ℝ v).comp A‖ := by
  classical
  let rows : Set (S →L[ℝ] Eu q) := ⋃ i, (row i) '' K i
  have hc : IsCompact rows := isCompact_iUnion fun i ↦ (compact i).image_of_continuousOn (continuousRow i)
  let test := fun z : (S →L[ℝ] Eu q) × Eu q ↦ ‖(innerSL ℝ z.2).comp z.1‖
  let compose := ContinuousLinearMap.compL ℝ S (Eu q) ℝ
  have innerContinuous : Continuous (fun z : (S →L[ℝ] Eu q) × Eu q ↦ innerSL ℝ z.2) := (innerSL ℝ (E:=Eu q)).continuous.comp continuous_snd
  have cont : Continuous test := ((compose.continuous.comp innerContinuous).clm_apply continuous_fst).norm
  have positive (z : (S →L[ℝ] Eu q) × Eu q) (hz : z∈rows ×ˢ Metric.sphere (0:Eu q) 1) : 0<test z := by
    obtain ⟨A,v⟩ := z
    obtain ⟨i,x,hx,he⟩ := Set.mem_iUnion.mp hz.1
    change row i x = A at he
    have hA : Surjective A := by rw [← he]; exact onto i x hx
    obtain ⟨s,hs⟩ := hA v
    have unit : ‖v‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz.2
    apply norm_pos_iff.mpr
    intro zero
    have ev := congrArg (fun L : StrongDual ℝ S ↦ L s) zero
    change inner ℝ v (A s)=0 at ev
    rw [hs,real_inner_self_eq_norm_sq,unit] at ev
    norm_num at ev
  obtain ⟨t,ht,lower⟩ := (hc.prod (isCompact_sphere (0:Eu q) 1)).exists_forall_le' cont.continuousOn positive
  refine ⟨t/2,half_pos ht,?_⟩
  intro i x hx A gap v
  let B := row i x
  have paid : t*‖v‖ ≤ ‖(innerSL ℝ v).comp B‖ := by
    by_cases hv : v=0
    · simpa only [hv,norm_zero,mul_zero] using (norm_nonneg ((innerSL ℝ (0:Eu q)).comp B))
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖=1 := norm_smul_inv_norm hv
    have hb : B∈rows := Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩
    have h := lower (B,u) ⟨hb,by simpa only [Metric.mem_sphere,dist_zero_right] using hu⟩
    change t ≤ ‖(innerSL ℝ u).comp B‖ at h
    have scale : (innerSL ℝ u).comp B = ‖v‖⁻¹ • (innerSL ℝ v).comp B := by
      ext s
      exact real_inner_smul_left v (B s) _
    have nv := norm_pos_iff.mpr hv
    rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nv),←div_eq_inv_mul] at h
    exact (le_div_iff₀ nv).mp h
  let ξ := innerSL ℝ v
  have normGap : ‖B-A‖≤t/2 := by rw [norm_sub_rev]; exact gap
  have delta : ‖ξ.comp (B-A)‖≤‖v‖*(t/2) := (ξ.opNorm_comp_le _).trans (by
    rw [show ‖ξ‖=‖v‖ from innerSL_apply_norm ℝ v]
    exact mul_le_mul_of_nonneg_left normGap (norm_nonneg _))
  have split : ξ.comp B=ξ.comp (B-A)+ξ.comp A := by
    apply ContinuousLinearMap.ext
    intro s
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_sub,sub_add_cancel]
  have tri := norm_add_le (ξ.comp (B-A)) (ξ.comp A)
  rw [←split] at tri
  change t*‖v‖ ≤ ‖ξ.comp B‖ at paid
  change t/2*‖v‖ ≤ ‖ξ.comp A‖
  nlinarith only [paid,tri,delta]

private theorem terminal_model_stress_pairing
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (T : HeldShapeTensor n q) (v : Eu q) :
    (innerSL ℝ v).comp (terminalTensorStressRead j T) =
      integerFeedbackStressRead j (normalHessianPair v T) := by
  classical
  let e := EuclideanSpace.basisFun (Fin q) ℝ
  have expand (z : Eu q) : inner ℝ v z = ∑ i, v i * z i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply] <;> ring
  have tensor : normalHessianPair v T = ∑ i, v i • normalHessianPair (e i) T := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    change inner ℝ v (T x y) = ∑ i, v i * inner ℝ (e i) (T x y)
    simpa only [e, EuclideanSpace.basisFun_inner] using expand (T x y)
  apply ContinuousLinearMap.ext
  intro u
  change inner ℝ v (terminalTensorStressRead j T u) = _
  rw [expand, tensor, map_sum] <;>
    simp only [map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      e, terminalTensorStressRead_coordinate, smul_eq_mul]

private theorem terminal_tensor_floor_from_full_stress
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (α : ℝ) (hα : 0 < α) :
    let κ := α / (1 + ‖integerFeedbackStressRead j‖)
    0 < κ ∧ ∀ T : HeldShapeTensor n q,
      (∀ v : Eu q, α * ‖v‖ ≤ ‖(innerSL ℝ v).comp (terminalTensorStressRead j T)‖) →
      ∀ v : Eu q, κ * ‖v‖ ≤ ‖normalHessianPair v T‖ := by
  intro κ
  let R := integerFeedbackStressRead j
  have positive : 0 < 1 + ‖R‖ := by positivity
  refine ⟨div_pos hα positive, ?_⟩
  intro T floor v
  have bound := floor v
  rw [terminal_model_stress_pairing j T v] at bound
  have h := bound.trans (R.le_opNorm (normalHessianPair v T))
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (show ‖R‖ ≤ 1 + ‖R‖ by linarith) (norm_nonneg _))
  calc
    κ * ‖v‖ = (α * ‖v‖) / (1 + ‖R‖) := by dsimp only [κ, R]; ring
    _ ≤ ‖normalHessianPair v T‖ := (div_le_iff₀ positive).mpr (by simpa only [mul_comm (1 + ‖R‖)] using h')

/-- The fixed paid/weak output split used by the complete packet. -/
def native_packet_order_split {h m r : ℕ}
    (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
    Eu h ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m ⊕ Unit) × Eu r) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (labels.trans (Equiv.sumAssoc (Fin m) Unit (Fin r)).symm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp (p:=2) (𝕜:=ℝ)
      (α:=fun _ : (Fin m ⊕ Unit) ⊕ Fin r => ℝ))

/-- The exact named output isometry, retaining the original weak bases. -/
def native_named_packet_change {h m r N : ℕ}
    (olds news : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (W : Submodule ℝ (Eu N))
    (oldB newB : Eu r ≃ₗᵢ[ℝ] W) : Eu h ≃ₗᵢ[ℝ] Eu h :=
  ((native_packet_order_split olds).trans (LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m ⊕ Unit)))
    (oldB.trans newB.symm))).trans (native_packet_order_split news).symm

open CriticalEmbedding.Coefficients.NativeStress in
/-- The same complete packet in two named normal coordinates differs by
one Euclidean output isometry. This isometry is fixed before the two
component operators and every stress on which they are evaluated. -/
theorem native_complete_packet_output_isometry {N m h r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (oldNames newNames : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r))
    (W : Submodule ℝ (Eu N)) (oldB newB : Eu r ≃ₗᵢ[ℝ] W) :
    ∃ U : Eu h ≃ₗᵢ[ℝ] Eu h, (∀ (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) (t : V),
      U ((EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator oldNames oldB G R t)) =
        (EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator newNames newB G R t)) ∧
      U=native_named_packet_change oldNames newNames W oldB newB := by
  classical
  let read (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) :
      Eu h ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m ⊕ Unit) × Eu r) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (labels.trans (Equiv.sumAssoc (Fin m) Unit (Fin r)).symm)).trans
      (PiLp.sumPiLpEquivProdLpPiLp (p := 2) (𝕜 := ℝ)
        (α := fun _ : (Fin m ⊕ Unit) ⊕ Fin r => ℝ))
  let middle := LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m ⊕ Unit))) (oldB.trans newB.symm)
  refine ⟨((read oldNames).trans middle).trans (read newNames).symm, ?_,rfl⟩
  intro G R t
  let out (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : Eu r ≃ₗᵢ[ℝ] W) :=
    (EuclideanSpace.equiv (Fin h) ℝ).symm (completePacketOperator labels b G R t)
  let u := read oldNames (out oldNames oldB)
  let v := read newNames (out newNames newB)
  have normal (labels : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : Eu r ≃ₗᵢ[ℝ] W) :
      (read labels (out labels b)).snd = b.symm (R t) := by
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    funext k
    change out labels b (labels.symm (.inr (.inr k))) = _
    change _ = (b.symm (R t)) k
    rw [← EuclideanSpace.basisFun_inner _ _ (b.symm (R t)) k]
    simpa [out, completePacketOperator, labels.apply_symm_apply] using
      (b.symm.inner_map_map (b ((EuclideanSpace.basisFun (Fin r) ℝ) k)) (R t)).symm
  apply (read newNames).injective
  change read newNames ((read newNames).symm (middle u)) = v
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply (EuclideanSpace.equiv (Fin m ⊕ Unit) ℝ).injective
    funext k
    rcases k with k | ⟨⟩
    · change out oldNames oldB (oldNames.symm (.inl k)) =
        out newNames newB (newNames.symm (.inl k))
      simp [out, completePacketOperator]
    · change out oldNames oldB (oldNames.symm (.inr (.inl ()))) =
        out newNames newB (newNames.symm (.inr (.inl ())))
      simp [out, completePacketOperator]
  · change newB.symm (oldB u.snd) = v.snd
    dsimp only [u, v]
    rw [normal oldNames oldB, normal newNames newB, oldB.apply_symm_apply]

#print axioms native_complete_packet_output_isometry

private theorem terminal_dual_floor_of_output_isometry
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (α : ℝ) (nominal actual : S →L[ℝ] Eu q)
    (U : Eu q ≃ₗᵢ[ℝ] Eu q)
    (pay : ∀ A : S →L[ℝ] Eu q, ‖A - nominal‖ ≤ α →
      ∀ w : Eu q, α * ‖w‖ ≤ ‖(innerSL ℝ w).comp A‖)
    (fit : ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp actual - nominal‖ ≤ α) :
    ∀ v : Eu q, α * ‖v‖ ≤ ‖(innerSL ℝ v).comp actual‖ := by
  intro v
  have bound := pay _ fit (U v)
  have same : (innerSL ℝ (U v)).comp
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp actual) =
      (innerSL ℝ v).comp actual := by
    apply ContinuousLinearMap.ext
    intro z
    change inner ℝ (U v) (U (actual z)) = inner ℝ v (actual z)
    exact U.inner_map_map v (actual z)
  simpa only [U.norm_map, same] using bound

theorem surjective_nominal_tensor_floor_in_output_coordinates
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q)
    (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (onto : ∀ l x, x∈core l → Surjective (nominal l x)) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧ ∀ l x, x∈core l →
      ∀ (T : HeldShapeTensor n q) (U : Eu q ≃ₗᵢ[ℝ] Eu q),
      ‖U.toContinuousLinearEquiv.toContinuousLinearMap.comp (terminalTensorStressRead j T)
        - nominal l x‖≤α →
      ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  classical
  obtain ⟨α,hα,payDual⟩ := native_compact_nominal_dual_floor core compact nominal regular onto
  obtain ⟨hκ,payTensor⟩ := terminal_tensor_floor_from_full_stress (q:=q) j α hα
  refine ⟨α,hα,α/(1+‖integerFeedbackStressRead j‖),hκ,?_⟩
  intro l x hx T U fit
  exact payTensor T (terminal_dual_floor_of_output_isometry α
    (nominal l x) (terminalTensorStressRead j T) U (payDual l x hx) fit)

theorem selected_nominal_tensor_floor
    {Piece : Type*} [Finite Piece] {Mark : Piece → Type*}
    [∀ l, TopologicalSpace (Mark l)] (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (core : ∀ l, Set (Mark l)) (compact : ∀ l, IsCompact (core l))
    (nominal : ∀ l, Mark l → S →L[ℝ] Eu q) (regular : ∀ l, ContinuousOn (nominal l) (core l))
    (pivot : Piece → S →L[ℝ] Eu q) (pivotOnto : ∀ l, Surjective (pivot l))
    (selected : ∀ l x, x∈core l → (GlobalEmbedding.Upgrade.rankQBlockA (pivot l) (nominal l x)).IsInvertible) :
    ∃ α : ℝ, 0<α ∧ ∃ κ : ℝ, 0<κ ∧ ∀ l x, x∈core l → ∀ T : HeldShapeTensor n q,
      ‖terminalTensorStressRead j T - nominal l x‖≤α →
      ∀ v : Eu q, κ*‖v‖ ≤ ‖normalHessianPair v T‖ := by
  classical
  have onto (l : Piece) (x : Mark l) (hx : x∈core l) : Surjective (nominal l x) := by
    have top : (pivot l).range=⊤ := LinearMap.range_eq_top.mpr (pivotOnto l)
    have rank := GlobalEmbedding.Upgrade.rankQSchur_finrank_range (pivot l) (nominal l x) (selected l x hx)
    have full : Module.finrank ℝ (pivot l).range=Module.finrank ℝ (Eu q) := by rw [top]; simp
    rw [full] at rank
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact (Submodule.finrank_le _).antisymm (by omega)
  obtain ⟨α,hα,payDual⟩ := native_compact_nominal_dual_floor core compact nominal regular onto
  obtain ⟨hκ,payTensor⟩ := terminal_tensor_floor_from_full_stress (q:=q) j α hα
  refine ⟨α,hα,α/(1+‖integerFeedbackStressRead j‖),hκ,?_⟩
  intro l x hx T close
  exact payTensor T (payDual l x hx (terminalTensorStressRead j T) close)


end AppliedMeanChart

#print axioms native_packet_order_split
#print axioms native_named_packet_change
#print axioms surjective_nominal_tensor_floor_in_output_coordinates
#print axioms selected_nominal_tensor_floor

end CriticalEmbedding.Installation.TerminalSampledShape
