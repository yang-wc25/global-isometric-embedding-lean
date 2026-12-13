import CriticalEmbedding.Feedback.FundedFrameRange
import CriticalEmbedding.Feedback.FundedSumNormal

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Installation.PolarGap Smoothing
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1 Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology Classical

section FundedShapeSlots
set_option quotPrecheck false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

variable {n q : ℕ} {S : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Slots" => (Fin n × Fin n)

/-- Ordered components with the sup norm. The decoder is fixed by the
stress identification before choosing the site, room or order. -/
def fundedShapeRead (j : S ≃ₗ[ℝ] SymmetricSquare X) : StrongDual ℝ S →L[ℝ] (Slots → ℝ) :=
  ContinuousLinearMap.pi (fun i : Slots ↦ ContinuousLinearMap.apply ℝ ℝ
    (j.symm (symmetricSquareProduct X (nativeSlotBasis n i.1) (nativeSlotBasis n i.2))))

def fundedShapeDecode (j : S ≃ₗ[ℝ] SymmetricSquare X) : (Slots → ℝ) →L[ℝ] StrongDual ℝ S :=
  (fundedShapeRead j).toLinearMap.leftInverse.toContinuousLinearMap

def fundedShapePrice (j : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ) : ℝ :=
  B * ‖fundedShapeDecode j‖

/-- A frozen test on an ambient vector. Neither the shape nor its
normal projection is differentiated in this test. -/
def fundedShapeSlot (σ : ℝ) (G : X → Y) (z : X) (i : Slots) : StrongDual ℝ Y :=
  innerSL ℝ (σ⁻¹ • (firstJetNormal (fderiv ℝ G z)).starProjection
    (fderiv ℝ (fderiv ℝ G) z (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)))

theorem fundedShapeSlot_apply (σ : ℝ) (G : X → Y) (z : X) (i : Slots) (w : Y) :
    fundedShapeSlot σ G z i w =
      σ⁻¹ * inner ℝ (fderiv ℝ (fderiv ℝ G) z (nativeSlotBasis n i.1) (nativeSlotBasis n i.2))
        ((firstJetNormal (fderiv ℝ G z)).starProjection w) := by
  let H := fderiv ℝ (fderiv ℝ G) z (nativeSlotBasis n i.1) (nativeSlotBasis n i.2)
  let K := firstJetNormal (fderiv ℝ G z)
  change inner ℝ (σ⁻¹ • K.starProjection H) w = σ⁻¹ * inner ℝ H (K.starProjection w)
  rw [real_inner_smul_left,K.inner_starProjection_left_eq_right]

/-- One certificate is valid for all jets, including both orders of the
return formula and both initial and subsequent derivative tests. -/
structure FundedShapeBound (P : Y →L[ℝ] Y) (slot : Slots → StrongDual ℝ Y) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ w : Y, ‖P w‖ ≤ C * ‖fun i ↦ slot i w‖

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
  {F : M → Y} {e : OpenPartialHomeomorph M X} {σ : ℝ}
local notation "Fc" => (F ∘ (e.symm : X → M))

private theorem funded_shape_decode_read (N : NormalMeanChart S q F e σ) (φ : StrongDual ℝ S) :
    fundedShapeDecode N.stress (fundedShapeRead N.stress φ) = φ := by
  let A := fundedShapeRead N.stress
  have inj : Function.Injective A := by
    intro a b h
    apply N.nativeSlotMap_injective
    funext i
    exact congrFun h i
  exact LinearMap.leftInverse_apply_of_inj (f:=A.toLinearMap) (LinearMap.ker_eq_bot.mpr inj) φ

/-- The exact factorization of the true normal projection uses only the
forward frame, the Riesz isometry and the installed right inverse. -/
theorem funded_shape_reconstruct (N : NormalMeanChart S q F e σ)
    {z : X} (hz : z ∈ N.domain) (dim : q+n = criticalDim n)
    (imm : Injective (fderiv ℝ Fc z)) (w : Y) :
    let R := metricRowRightInverse (N.metric z) (N.row z)
    let φ := fundedShapeDecode N.stress (fun i ↦ fundedShapeSlot σ Fc z i w)
    (firstJetNormal (fderiv ℝ Fc z)).starProjection w =
      N.frame z ((InnerProductSpace.toDual ℝ (E q)).symm (φ.comp R)) := by
  intro R φ
  let K := firstJetNormal (fderiv ℝ Fc z)
  have mem : K.starProjection w ∈ (N.frame z).range := by
    rw [N.funded_frame_range hz dim imm]
    exact Submodule.starProjection_apply_mem K w
  obtain ⟨b,hb⟩ := mem
  change N.frame z b = K.starProjection w at hb
  let d := InnerProductSpace.toDual ℝ (E q) b
  have slots : (fun i ↦ fundedShapeSlot σ Fc z i w) = fundedShapeRead N.stress (d.comp (N.row z)) := by
    funext i
    let u := nativeSlotBasis n i.1
    let v := nativeSlotBasis n i.2
    let H := fderiv ℝ (fderiv ℝ Fc) z u v
    change inner ℝ (σ⁻¹ • K.starProjection H) w =
      inner ℝ b (N.row z (N.stress.symm (symmetricSquareProduct X u v)))
    have off : inner ℝ (w - K.starProjection w) (K.starProjection H) = 0 :=
      Submodule.starProjection_inner_eq_zero w _ (Submodule.starProjection_apply_mem K H)
    rw [inner_sub_left,sub_eq_zero] at off
    have shape : N.row z (N.stress.symm (symmetricSquareProduct X u v)) =
        σ⁻¹ • (N.frame z).adjoint (K.starProjection H) := N.shape z hz u v
    have swap : inner ℝ (K.starProjection H) w = inner ℝ w (K.starProjection H) := real_inner_comm _ _
    rw [shape,real_inner_smul_left,real_inner_smul_right,(N.frame z).adjoint_inner_right,hb,swap,off]
  have eq : φ.comp R = d := by
    dsimp only [φ]
    rw [slots,funded_shape_decode_read N]
    apply ContinuousLinearMap.ext
    intro t
    change d (N.row z (R t)) = d t
    exact congrArg d (metricRowRightInverse_rightInverse (N.metric z) (N.positive z hz)
      (N.row z) (N.onto z hz) t)
  rw [eq]
  dsimp only [d]
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact hb.symm

theorem funded_shape_bound (N : NormalMeanChart S q F e σ)
    {z : X} (hz : z ∈ N.domain) (dim : q+n = criticalDim n)
    (imm : Injective (fderiv ℝ Fc z)) {B : ℝ} (frame : ‖N.frame z‖ ≤ 1)
    (inverse : ‖metricRowRightInverse (N.metric z) (N.row z)‖ ≤ B) :
    FundedShapeBound (firstJetNormal (fderiv ℝ Fc z)).starProjection
      (fundedShapeSlot σ Fc z) (fundedShapePrice N.stress B) := by
  let R := metricRowRightInverse (N.metric z) (N.row z)
  have hB : 0 ≤ B := (norm_nonneg R).trans inverse
  refine ⟨mul_nonneg hB (norm_nonneg _),?_⟩
  intro w
  let raw := fun i ↦ fundedShapeSlot σ Fc z i w
  let L := fundedShapeDecode N.stress
  let v := (InnerProductSpace.toDual ℝ (E q)).symm ((L raw).comp R)
  calc
    _ = ‖N.frame z v‖ := congrArg norm (funded_shape_reconstruct N hz dim imm w)
    _ ≤ ‖N.frame z‖ * ‖v‖ := (N.frame z).le_opNorm v
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right frame (norm_nonneg _)
    _ = ‖(L raw).comp R‖ := by
      rw [one_mul]
      exact (InnerProductSpace.toDual ℝ (E q)).symm.norm_map _
    _ ≤ ‖L raw‖ * ‖R‖ := (L raw).opNorm_comp_le R
    _ ≤ (‖L‖*‖raw‖)*B := mul_le_mul (L.le_opNorm _) inverse (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = B * ‖L‖ * ‖raw‖ := by ring

#print axioms funded_shape_reconstruct
#print axioms funded_shape_bound

namespace FundedShapeBound
variable {P : Y →L[ℝ] Y} {slot : Slots → StrongDual ℝ Y} {C t a : ℝ}
  {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {k : ℕ}

/-- No division by the threshold, the weight or the geometric price.
The empty slot set and zero thresholds are allowed. -/
theorem pay (h : FundedShapeBound P slot C) (w : Y) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (paid : ∀ i, a * C * ‖slot i w‖ ≤ t) : a * ‖P w‖ ≤ t := by
  let r := fun i ↦ slot i w
  have nonneg := mul_nonneg ha h.nonneg
  have allSlots : ‖(a * C) • r‖ ≤ t := by
    apply (pi_norm_le_iff_of_nonneg ht).2
    intro i
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg nonneg]
    exact paid i
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nonneg,mul_assoc] at allSlots
  exact (mul_le_mul_of_nonneg_left (h.bound w) ha).trans allSlots

theorem linear (h : FundedShapeBound P slot C) (J : U →L[ℝ] Y) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (excess : t < a * ‖P.comp J‖) :
    ∃ i, t < a * C * ‖(slot i).comp J‖ := by
  by_contra! quiet
  have paid : ‖a • (P.comp J)‖ ≤ t := by
    apply ContinuousLinearMap.opNorm_le_bound _ ht
    intro v
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    apply h.pay (J v) ha (mul_nonneg ht (norm_nonneg v))
    intro i
    calc
      _ ≤ a * C * (‖(slot i).comp J‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (((slot i).comp J).le_opNorm v) (mul_nonneg ha h.nonneg)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (quiet i) (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at paid
  exact excess.not_ge paid

theorem multilinear (h : FundedShapeBound P slot C)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ U) Y) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (excess : t < a * ‖P.compContinuousMultilinearMap J‖) :
    ∃ i, t < a * C * ‖(slot i).compContinuousMultilinearMap J‖ := by
  by_contra! quiet
  have paid : ‖a • (P.compContinuousMultilinearMap J)‖ ≤ t := by
    apply ContinuousMultilinearMap.opNorm_le_bound ht
    intro v
    rw [ContinuousMultilinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    have nn : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)
    apply h.pay (J v) ha (mul_nonneg ht nn)
    intro i
    calc
      _ ≤ a * C * (‖(slot i).compContinuousMultilinearMap J‖ * ∏ j, ‖v j‖) :=
        mul_le_mul_of_nonneg_left (((slot i).compContinuousMultilinearMap J).le_opNorm v)
          (mul_nonneg ha h.nonneg)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (quiet i) nn
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at paid
  exact excess.not_ge paid

/-- In particular the test is an ordinary scalar derivative on the
same moving field. The two slot indices are held fixed in the derivative. -/
theorem jet (h : FundedShapeBound P slot C) {R : U → Y} {z : U}
    (reg : ContDiffAt ℝ k R z) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (excess : t < a * ‖P.compContinuousMultilinearMap (iteratedFDeriv ℝ k R z)‖) :
    ∃ i, t < a * C * ‖iteratedFDeriv ℝ k (slot i ∘ R) z‖ := by
  obtain ⟨i,hi⟩ := h.multilinear (iteratedFDeriv ℝ k R z) ha ht excess
  refine ⟨i,?_⟩
  rw [(slot i).iteratedFDeriv_comp_left reg le_rfl]
  exact hi

/-- An operator-valued jet also admits a witness, with the same price.
The tensor argument b and all derivative directions are actual vectors. -/
theorem operator (h : FundedShapeBound P slot C)
    (J : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ U) (V →L[ℝ] Y))
    (ha : 0 ≤ a) (ht : 0 ≤ t) (excess : t < a *
      ‖((ContinuousLinearMap.compL ℝ V Y Y) P).compContinuousMultilinearMap J‖) :
    ∃ i, ∃ v : Fin k → U, ∃ b : V,
      t * (∏ j, ‖v j‖) * ‖b‖ < a * C * ‖slot i (J v b)‖ := by
  by_contra! quiet
  let L := ((ContinuousLinearMap.compL ℝ V Y Y) P).compContinuousMultilinearMap J
  have paid : ‖a • L‖ ≤ t := by
    apply ContinuousMultilinearMap.opNorm_le_bound ht
    intro v
    have nn : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ht nn)
    intro b
    change ‖a • P (J v b)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact h.pay _ ha (mul_nonneg (mul_nonneg ht nn) (norm_nonneg b)) (fun i ↦ quiet i v b)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha] at paid
  exact excess.not_ge paid


/-- In a true operator jet the test can be differentiated as a scalar
function, holding the input vector and the shape slot fixed. -/
theorem operator_jet (h : FundedShapeBound P slot C)
    {A : U → V →L[ℝ] Y} {z : U} (reg : ContDiffAt ℝ k A z)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (excess : t < a *
      ‖((ContinuousLinearMap.compL ℝ V Y Y) P).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k A z)‖) :
    ∃ i, ∃ v : Fin k → U, ∃ b : V, t * (∏ j, ‖v j‖) * ‖b‖ <
      a * C * ‖iteratedFDeriv ℝ k (fun y ↦ slot i (A y b)) z v‖ := by
  obtain ⟨i,v,b,hi⟩ := h.operator (iteratedFDeriv ℝ k A z) ha ht excess
  refine ⟨i,v,b,?_⟩
  let L := (slot i).comp (ContinuousLinearMap.apply ℝ Y b)
  change _ < a * C * ‖iteratedFDeriv ℝ k (L ∘ A) z v‖
  rw [L.iteratedFDeriv_comp_left reg le_rfl]
  exact hi

#print axioms linear
#print axioms multilinear
#print axioms jet
#print axioms operator
#print axioms operator_jet
end FundedShapeBound

local notation "IM" => 𝓘(ℝ,X)
variable {κ idx Room : Type*} [Fintype idx] [Fintype Room] [T2Space M] [CompactSpace M]
  (site : MixedPhysicalSite κ idx n M) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))

/-- Every active chart provides a detector for the observer's actual
normal projection. The choice is simultaneous in jet, scale and threshold. -/
theorem funded_owner_shape_bound (j : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target)
    (l : Room) (live : (site.chart a).symm z ∈ tsupport (part l)) :
    let p := owner l ((site.chart a).symm z)
    p ∈ (N l).domain ∧
    FundedShapeBound
      (firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z)).starProjection
      (fundedShapeSlot site.slope (site.G ∘ ((owner l).symm : X → M)) p) (fundedShapePrice j B) := by
  intro p
  let ob := site.chart a
  let x := ob.symm z
  let d := owner l
  have hp : p ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨x,live,rfl⟩)
  refine ⟨hp,?_⟩
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have obs := Installation.chart_firstJetNormal_eq site.G ob (maximal a) z hz
    ((smooth x).mdifferentiableAt (by simp))
  have own := Installation.chart_firstJetNormal_eq site.G d (maximal (chart l)) p ((N l).inside hp)
    ((smooth (d.symm p)).mdifferentiableAt (by simp))
  have back : d.symm p = x := d.left_inv (src l live)
  rw [back] at own
  have same : firstJetNormal (fderiv ℝ (site.G ∘ (ob.symm : X → M)) z) =
      firstJetNormal (fderiv ℝ (site.G ∘ (d.symm : X → M)) p) := obs.trans own.symm
  rw [same,← stress l]
  exact funded_shape_bound (NormalMeanChart.fundedDivided site (chart l) (N l))
    (z:=p) hp dim (funded_divided_chart_injective site imm (chart l) p ((N l).inside hp))
    (frame l p hp) (inverse l p hp)

#print axioms funded_owner_shape_bound

theorem funded_active_shape_bound (j : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ)
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (total : ∀ x : M, ∑ l, part l x = 1)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (a : idx) (z : X) (hz : z ∈ site.obs a) :
    ∃ l, part l ((site.chart a).symm z) ≠ 0 ∧
      let p := owner l ((site.chart a).symm z)
      p ∈ (N l).domain ∧
      FundedShapeBound
        (firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z)).starProjection
        (fundedShapeSlot site.slope (site.G ∘ ((owner l).symm : X → M)) p) (fundedShapePrice j B) := by
  let x := (site.chart a).symm z
  have live : ∃ l : Room, part l x ≠ 0 := by
    by_contra! off
    have vanish : ∑ l, part l x = 0 := Finset.sum_eq_zero (fun l _ ↦ off l)
    exact one_ne_zero ((total x).symm.trans vanish)
  obtain ⟨l,hl⟩ := live
  have hit : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  exact ⟨l,hl,funded_owner_shape_bound site chart part N j B dim imm src mapped stress frame inverse
    a z hit l (subset_tsupport _ hl)⟩

#print axioms funded_active_shape_bound
end FundedShapeSlots
end CriticalEmbedding.Convergence
end
