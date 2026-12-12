import CriticalEmbedding.SignedPencils.P03.CanonicalMaterialCubicCone
import CriticalEmbedding.Coefficients.NormalBlockConjugacy
import CriticalEmbedding.Foundations.Phase1.WeightedPhysicalReading
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection
import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling
import CriticalEmbedding.SignedPencils.P04.NativeSampledStressWindow
import Upgrade.RankQSchurRank
import Upgrade.RankQSchurDifferential

/-! Transfer the actual normal block through changes of angular and stress
coordinates. The two changes need not preserve either inner product. The
operator and its entire variation family are conjugated together. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical InnerProductSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section OriginalPencil

variable {X E V S N : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

variable (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance originalMixedFormsGroup : AddCommGroup W :=
  Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E) (j : S ≃ₗ[ℝ] SymmetricSquare V) (shape : S →L[ℝ] N)

local notation "Coord" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "encode" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "mixed" => mixedStressRieszPencil j shape

/-- Decode the functional on the original kernel, pull it to the actual
shape kernel, and apply the latter kernel's own Riesz inverse. -/
def originalMixedOutputEquiv (r : C.ker ≃ₗ[ℝ] shape.ker) : Coord ≃L[ℝ] shape.ker :=
  ((encode).symm.trans
    ((r.arrowCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearMap.toContinuousLinearMap.trans
        (InnerProductSpace.toDual ℝ shape.ker).symm.toContinuousLinearEquiv.toLinearEquiv))).toContinuousLinearEquiv

theorem originalMixedOutputEquiv_dual (r : C.ker ≃ₗ[ℝ] shape.ker) (y : Coord) :
    (InnerProductSpace.toDual ℝ shape.ker) (originalMixedOutputEquiv W C shape r y)=
      ((r.arrowCongr (LinearEquiv.refl ℝ ℝ)) ((encode).symm y)).toContinuousLinearMap := by
  exact (InnerProductSpace.toDual ℝ shape.ker).apply_symm_apply _

theorem originalMixedOutputEquiv_pair (r : C.ker ≃ₗ[ℝ] shape.ker) (y : Coord) (Q : shape.ker) :
    ⟪originalMixedOutputEquiv W C shape r y,Q⟫_ℝ=(encode).symm y (r.symm Q) := by
  have identity := DFunLike.congr_fun (originalMixedOutputEquiv_dual W C shape r y) Q
  exact identity

variable (l : X ≃ₗ[ℝ] StrongDual ℝ V) (r : C.ker ≃ₗ[ℝ] shape.ker)

/-- This hypothesis records all three arguments of the original tensor.
It is the actual chart identity consumed by the transfer. -/
def OriginalMixedPencilIdentity : Prop :=
  ∀ a b Q,pencilAt W C a b Q=mixedStressCovector j (l a) (l b) (r Q).val

/-- At any pair of directions, the decoded operator agrees with the
physical Riesz operator precisely when the original three-argument
pairing agrees on every kernel vector. No compatibility of the two
coordinate equivalences is assumed in this characterization. -/
theorem original_mixed_operator_iff (a b : X) :
    mixed (l a) (l b) = originalMixedOutputEquiv W C shape r (encode (pencilAt W C a b)) ↔
    ∀ Q, pencilAt W C a b Q = mixedStressCovector j (l a) (l b) (r Q).val := by
  have physical (Q : shape.ker) :
      (InnerProductSpace.toDual ℝ shape.ker) (mixed (l a) (l b)) Q =
        mixedStressCovector j (l a) (l b) Q.val := by
    change (InnerProductSpace.toDual ℝ shape.ker)
      ((InnerProductSpace.toDual ℝ shape.ker).symm (mixedStressPencil j shape (l a) (l b))) Q = _
    rw [(InnerProductSpace.toDual ℝ shape.ker).apply_symm_apply]
    rfl
  have decoded (Q : C.ker) :
      (InnerProductSpace.toDual ℝ shape.ker)
        (originalMixedOutputEquiv W C shape r (encode (pencilAt W C a b))) (r Q) = pencilAt W C a b Q := by
    rw [originalMixedOutputEquiv_dual]
    change (encode).symm (encode (pencilAt W C a b)) (r.symm (r Q)) = _
    rw [(encode).symm_apply_apply,r.symm_apply_apply]
  constructor
  · intro eq Q
    exact (decoded Q).symm.trans ((congrArg
      (fun v : shape.ker ↦ (InnerProductSpace.toDual ℝ shape.ker) v (r Q)) eq.symm).trans
        (physical (r Q)))
  · intro equal
    apply (InnerProductSpace.toDual ℝ shape.ker).injective
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨Q,rfl⟩ := r.surjective y
    exact (physical (r Q)).trans ((equal Q).symm.trans (decoded Q).symm)

theorem originalMixedPencilIdentity_iff :
    OriginalMixedPencilIdentity W C j shape l r ↔
      ∀ a b, mixed (l a) (l b) = originalMixedOutputEquiv W C shape r (encode (pencilAt W C a b)) :=
  ⟨fun p a b ↦ (original_mixed_operator_iff W C j shape l r a b).mpr (p a b),
   fun h a b ↦ (original_mixed_operator_iff W C j shape l r a b).mp (h a b)⟩

variable (pair : OriginalMixedPencilIdentity W C j shape l r)
include pair

/-- The two Riesz-valued pencils are conjugate under the decoded dual
map, rather than under the stress map itself. -/
theorem original_mixed_operator (a b : X) :
    mixed (l a) (l b)=originalMixedOutputEquiv W C shape r (encode (pencilAt W C a b)) := by
  apply (InnerProductSpace.toDual ℝ shape.ker).injective
  apply ContinuousLinearMap.ext
  intro Q
  calc
    (InnerProductSpace.toDual ℝ shape.ker) (mixed (l a) (l b)) Q =
        mixedStressCovector j (l a) (l b) Q.val := by
      change (InnerProductSpace.toDual ℝ shape.ker)
        ((InnerProductSpace.toDual ℝ shape.ker).symm
          (mixedStressPencil j shape (l a) (l b))) Q=_
      rw [(InnerProductSpace.toDual ℝ shape.ker).apply_symm_apply]
      rfl
    _ = pencilAt W C a b (r.symm Q) := by
      simpa only [r.apply_symm_apply] using (pair a b (r.symm Q)).symm
    _ = (InnerProductSpace.toDual ℝ shape.ker)
        (originalMixedOutputEquiv W C shape r (encode (pencilAt W C a b))) Q := by
      rw [originalMixedOutputEquiv_dual]
      change pencilAt W C a b (r.symm Q)=(encode).symm (encode (pencilAt W C a b)) (r.symm Q)
      rw [(encode).symm_apply_apply]

/-- Every right kernel vector is transported by the same angular map. -/
theorem original_mixed_right_iff (u v : X) :
    l v∈(mixedStressPencil j shape (l u)).ker ↔ v∈rightAt W C u := by
  constructor
  · intro h
    change pencilAt W C u v=0
    apply LinearMap.ext
    intro Q
    have hz := DFunLike.congr_fun (show mixedStressPencil j shape (l u) (l v)=0 from h) (r Q)
    change mixedStressCovector j (l u) (l v) (r Q).val=0 at hz
    exact (pair u v Q).trans hz
  · intro h
    change mixedStressPencil j shape (l u) (l v)=0
    apply ContinuousLinearMap.ext
    intro Q
    obtain ⟨Q,rfl⟩ := r.surjective Q
    change mixedStressCovector j (l u) (l v) (r Q).val=0
    rw [←pair u v Q]
    exact DFunLike.congr_fun (show pencilAt W C u v=0 from h) Q

/-- The actual right spaces, including dimension zero, are linearly
equivalent. No basis or orientation has been chosen. -/
def originalMixedRightEquiv (u : X) :
    rightAt W C u ≃ₗ[ℝ] (mixedStressPencil j shape (l u)).ker where
  toFun v := ⟨l v,(original_mixed_right_iff W C j shape l r pair u v).mpr v.property⟩
  invFun v := ⟨l.symm v,(original_mixed_right_iff W C j shape l r pair u (l.symm v)).mp
    (by simpa only [l.apply_symm_apply] using v.property)⟩
  left_inv v := Subtype.ext (l.symm_apply_apply v)
  right_inv v := Subtype.ext (l.apply_symm_apply v)
  map_add' v w := Subtype.ext (l.map_add v w)
  map_smul' a v := Subtype.ext (l.map_smul a v)

theorem original_mixed_kernel_finrank (u : X) :
    finrank ℝ (mixedStressPencil j shape (l u)).ker=finrank ℝ (rightAt W C u) :=
  (originalMixedRightEquiv W C j shape l r pair u).symm.finrank_eq

/-- Left annihilation is evaluated against all actual covectors. -/
theorem original_mixed_left_iff (u : X) (Q : C.ker) :
    (∀ v : StrongDual ℝ V,mixedStressCovector j (l u) v (r Q).val=0) ↔
      Q∈leftAt W C u := by
  constructor
  · intro h
    change (kernelForm W C).flip u Q=0
    apply LinearMap.ext
    intro v
    exact (pair u v Q).trans (h (l v))
  · intro h v
    obtain ⟨v,rfl⟩ := l.surjective v
    rw [←pair u v Q]
    exact DFunLike.congr_fun (show (kernelForm W C).flip u Q=0 from h) v

/-- A signed diagonal is the same original tensor evaluation. -/
theorem original_mixed_signed_iff (u : X) (Q : C.ker) (sign : ℝ) :
    0<sign*mixedStressCovector j (l u) (l u) (r Q).val ↔
      0<sign*kernelForm W C Q u u := by
  rw [←pair u u Q]
  rfl

/-- Preserve the already chosen right rows, without selecting a new
frame for the target kernel. -/
theorem original_mixed_right_rows {I : Type*} (u : X) (rows : I → X)
    (inside : ∀ i,rows i∈rightAt W C u) (independent : LinearIndependent ℝ rows) :
    (∀ i,l (rows i)∈(mixedStressPencil j shape (l u)).ker) ∧
      LinearIndependent ℝ (fun i => l (rows i)) := by
  refine ⟨fun i => (original_mixed_right_iff W C j shape l r pair u (rows i)).mpr (inside i),?_⟩
  exact independent.map' l.toLinearMap (LinearMap.ker_eq_bot.mpr l.injective)

/-- The original left stresses remain independent in the actual ambient
stress space and annihilate the entire actual right domain. -/
theorem original_mixed_left_rows {I : Type*} (u : X) (rows : I → C.ker)
    (inside : ∀ i,rows i∈leftAt W C u) (independent : LinearIndependent ℝ rows) :
    (∀ i,(r (rows i)).val∈shape.ker ∧
      ∀ v : StrongDual ℝ V,mixedStressCovector j (l u) v (r (rows i)).val=0) ∧
      LinearIndependent ℝ (fun i => (r (rows i)).val) := by
  refine ⟨fun i => ⟨(r (rows i)).property,
    (original_mixed_left_iff W C j shape l r pair u (rows i)).mpr (inside i)⟩,?_⟩
  let map := shape.ker.subtype.comp r.toLinearMap
  have inj : Injective map := shape.ker.subtype_injective.comp r.injective
  exact independent.map' map (LinearMap.ker_eq_bot.mpr inj)

/-- The same permitted angular plane pays the true normal block of
the actual mixed-stress pencil. -/
theorem original_schur_mixed_normal_on
    (square : finrank ℝ C.ker=finrank ℝ X) (T : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W T C u)) :
    Surjective ((rankQNormalBlock (mixed (l u))).comp
      ((mixed).comp (l.toContinuousLinearEquiv.toContinuousLinearMap.comp T.subtypeL))) := by
  letI : AddCommGroup C.ker := Module.addCommMonoidToAddCommGroup ℝ
  let lc := l.toContinuousLinearEquiv
  let K := cubicKernelCoordinatesEquiv C.ker
  let read : CubicKernelCoordinates C.ker ≃ₗ[ℝ] Module.Dual ℝ (CubicKernelCoordinates C.ker) :=
    (InnerProductSpace.toDual ℝ (CubicKernelCoordinates C.ker)).toContinuousLinearEquiv.toLinearEquiv.trans
      LinearMap.toContinuousLinearMap.symm
  let decode := read.trans (K.symm.arrowCongr (LinearEquiv.refl ℝ ℝ))
  let e := (decode.trans encode).toContinuousLinearEquiv.trans (originalMixedOutputEquiv W C shape r)
  let A := materialKernelRieszPencil W C
  have agrees (a b : X) : mixed (l a) (l b) = e (A a b) := by
    have same : decode (A a b) = pencilAt W C a b := by
      apply LinearMap.ext
      intro Q
      change ⟪A a b,K Q⟫_ℝ = kernelForm W C Q a b
      exact materialKernelRieszPencil_inner W C a b Q
    change mixed (l a) (l b) = originalMixedOutputEquiv W C shape r (encode (decode (A a b)))
    rw [same]
    exact original_mixed_operator W C j shape l r pair a b
  exact angular_normal_of_conjugacy (A u) (mixed (l u)) (A.comp T.subtypeL)
    ((mixed).comp (lc.toContinuousLinearMap.comp T.subtypeL)) lc e
    (agrees u) (fun p v => agrees (p : X) v) ((materialKernelRieszPencil_normal W C T u).mpr onto)

/-- In particular the full actual angular family is normally onto.
The witness is the image of a direction in the original allowed plane. -/
theorem original_schur_mixed_normal
    (square : finrank ℝ C.ker=finrank ℝ X) (T : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W T C u)) :
    Surjective ((rankQNormalBlock (mixed (l u))).comp mixed) := by
  have restrict := original_schur_mixed_normal_on W C j shape l r pair square T u onto
  intro Q
  obtain ⟨v,hv⟩ := restrict Q
  exact ⟨l (v:X),hv⟩

/-- The ordinary or high nullity, signed original stress, all nominated
right and left rows, and the actual normal derivative are transferred
together at this one material mark. -/
theorem original_mixed_group_geometry
    (square : finrank ℝ C.ker=finrank ℝ X) (T : Submodule ℝ X) (u : X)
    (onto : Surjective (intrinsicTerminalSchur W T C u))
    {k : ℕ} (rank : finrank ℝ (rightAt W C u)=k)
    (stress : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C stress u u)
    (right : Fin 2 → X) (right_in : ∀ i,right i∈rightAt W C u)
    (right_ind : LinearIndependent ℝ right)
    (left : Fin k → C.ker) (left_in : ∀ i,left i∈leftAt W C u)
    (left_ind : LinearIndependent ℝ left) :
    finrank ℝ (mixedStressPencil j shape (l u)).ker=k ∧
      0<sign*mixedStressCovector j (l u) (l u) (r stress).val ∧
      (∀ i,mixedStressPencil j shape (l u) (l (right i))=0) ∧
      (∀ i,(r (left i)).val∈shape.ker ∧
        ∀ v,mixedStressCovector j (l u) v (r (left i)).val=0) ∧
      LinearIndependent ℝ (fun i => l (right i)) ∧
      LinearIndependent ℝ (fun i => (r (left i)).val) ∧
      Surjective ((rankQNormalBlock (mixed (l u))).comp mixed) := by
  obtain ⟨right_zero,right_frame⟩ := original_mixed_right_rows W C j shape l r pair u right right_in right_ind
  obtain ⟨left_zero,left_frame⟩ := original_mixed_left_rows W C j shape l r pair u left left_in left_ind
  exact ⟨(original_mixed_kernel_finrank W C j shape l r pair u).trans rank,
    (original_mixed_signed_iff W C j shape l r pair u stress sign).mpr positive,
    right_zero,left_zero,right_frame,left_frame,
    original_schur_mixed_normal W C j shape l r pair square T u onto⟩

end OriginalPencil

section InstalledKernelJets

open CriticalEmbedding.SignedPencils.P04
open scoped ContDiff Topology

variable {X S N «ι» : Type*} [Fintype «ι»] [DecidableEq «ι»]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]

variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (metric : S ≃L[ℝ] StrongDual ℝ S)
  (e : Basis «ι» ℝ X) (C : S →L[ℝ] N)

/-- The installed tables use the same physical kernel stresses for both jets. -/
theorem fullShapeJetTableFor_kernel_congr {κ : Type*}
    («D» D' : X →L[ℝ] S →L[ℝ] N) (same : ∀ v (q : C.ker), «D» v q = D' v q)
    (u b : StrongDual ℝ X) (Q : κ → S) (left : ∀ k, Q k ∈ C.ker) :
    fullShapeJetTableFor j metric e (C,«D») u b Q = fullShapeJetTableFor j metric e (C,D') u b Q := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i k
  exact congrArg (metricRowCoefficient metric C (mixedStressCovector j u b))
    (same (e i) ⟨Q k,left k⟩)

private theorem transferInstalledKernelJet («D» D' : X →L[ℝ] S →L[ℝ] N)
    (same : ∀ v (q : C.ker), «D» v q = D' v q) (stress : S) (sign : ℝ)
    (success : InstalledCubicSuccess j metric e C «D» stress sign) :
    InstalledCubicSuccess j metric e C D' stress sign := by
  obtain ⟨u,b,Q,onto,cor,pos,rad,left,bi,qi,schur,rank,a,forms⟩ := success
  have tab (h : Fin 2) := fullShapeJetTableFor_kernel_congr j metric e C «D» D' same u (b h) Q
    (fun k => (left k).1)
  refine ⟨u,b,Q,onto,cor,pos,rad,left,bi,qi,schur,?_,a,?_⟩
  · simpa only [← tab 0,← tab 1] using rank
  · simpa only [← tab 0,← tab 1] using forms

theorem installedCubicSuccess_kernel_congr («D» D' : X →L[ℝ] S →L[ℝ] N)
    (same : ∀ v (q : C.ker), «D» v q = D' v q) (stress : S) (sign : ℝ) :
    InstalledCubicSuccess j metric e C «D» stress sign ↔ InstalledCubicSuccess j metric e C D' stress sign :=
  ⟨transferInstalledKernelJet j metric e C «D» D' same stress sign,
    transferInstalledKernelJet j metric e C D' «D» (fun v q => (same v q).symm) stress sign⟩

def installedStressProjection : S →L[ℝ] S :=
  ContinuousLinearMap.id ℝ S - (metricRowRightInverse metric C).comp C

theorem installedStressProjection_mem (positive : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (onto : Surjective C) (q : S) : installedStressProjection metric C q ∈ C.ker := by
  change C (q - metricRowRightInverse metric C (C q)) = 0
  rw [map_sub,metricRowRightInverse_rightInverse metric positive C onto,sub_self]

theorem installedStressProjection_fixed (q : C.ker) : installedStressProjection metric C q = q := by
  change (q:S) - metricRowRightInverse metric C (C q) = q
  rw [show C q = 0 from q.property,map_zero,sub_zero]

def installedProjectedJet («D» : X →L[ℝ] S →L[ℝ] N) : X →L[ℝ] S →L[ℝ] N :=
  ((ContinuousLinearMap.compL ℝ S S N).flip (installedStressProjection metric C)).comp «D»

theorem installedCubicSuccess_projectedJet («D» : X →L[ℝ] S →L[ℝ] N) (stress : S) (sign : ℝ) :
    InstalledCubicSuccess j metric e C (installedProjectedJet metric C «D») stress sign ↔
      InstalledCubicSuccess j metric e C «D» stress sign := by
  apply installedCubicSuccess_kernel_congr
  intro v q
  exact congrArg («D» v) (installedStressProjection_fixed metric C q)

/-- Both terms in the comparison use their own shape. The first price is
only on the current kernel. The second records the change of projection. -/
theorem installedProjectedJet_bound (C₀ : S →L[ℝ] N) («D» D₀ : X →L[ℝ] S →L[ℝ] N)
    (positive : ∀ q : S, q ≠ 0 → 0 < metric q q) (onto : Surjective C)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (pay : ∀ v (q : C.ker), ‖«D» v q - D₀ v q‖ ≤ δ * ‖v‖ * ‖(q:S)‖) :
    ‖installedProjectedJet metric C «D» - installedProjectedJet metric C₀ D₀‖ ≤
      δ * ‖installedStressProjection metric C‖ +
        ‖D₀‖ * ‖installedStressProjection metric C - installedStressProjection metric C₀‖ := by
  let P := installedStressProjection metric C
  let P₀ := installedStressProjection metric C₀
  let K := δ * ‖P‖ + ‖D₀‖ * ‖P-P₀‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _))
  intro q
  have h₁ := pay v ⟨P q,installedStressProjection_mem metric C positive onto q⟩
  have h₂ := (D₀ v).le_opNorm ((P-P₀) q)
  have hg : D₀ v (P q) - D₀ v (P₀ q) = D₀ v ((P-P₀) q) := (map_sub (D₀ v) _ _).symm
  change ‖«D» v (P q) - D₀ v (P₀ q)‖ ≤ K * ‖v‖ * ‖q‖
  calc
    _ ≤ ‖«D» v (P q) - D₀ v (P q)‖ + ‖D₀ v (P q) - D₀ v (P₀ q)‖ := by
      simpa only [dist_eq_norm] using dist_triangle («D» v (P q)) (D₀ v (P q)) (D₀ v (P₀ q))
    _ ≤ δ * ‖v‖ * (‖P‖ * ‖q‖) + (‖D₀‖ * ‖v‖) * (‖P-P₀‖ * ‖q‖) := by
      rw [hg]
      exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (P.le_opNorm q) (by positivity)))
        (h₂.trans (mul_le_mul (D₀.le_opNorm v) ((P-P₀).le_opNorm q) (norm_nonneg _)
          (by positivity)))
    _ = _ := by dsimp [K]; ring

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem installedProjectedJet_smoothAt (shape : Y → S →L[ℝ] N)
    (jet : Y → X →L[ℝ] S →L[ℝ] N) (positive : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (y : Y) (onto : Surjective (shape y)) (hC : ContDiffAt ℝ ∞ shape y)
    (hD : ContDiffAt ℝ ∞ jet y) :
    ContDiffAt ℝ ∞ (fun x => installedProjectedJet metric (shape x) (jet x)) y := by
  have hR := (metricRowRightInverse_smooth metric positive (shape y) onto).comp y hC
  have hP : ContDiffAt ℝ ∞ (fun x => installedStressProjection metric (shape x)) y :=
    contDiffAt_const.sub (hR.clm_comp hC)
  let L := (ContinuousLinearMap.compL ℝ S S N).flip
  exact (L.contDiff.contDiffAt.comp y hP).clm_comp hD

/-- The guard is pulled back through the new representative on its open
surjective stratum. The original point, shape and projected jet are retained. -/
theorem installedProjectedJet_open_guard
    (shape : Y → S →L[ℝ] N) (jet : Y → X →L[ℝ] S →L[ℝ] N)
    (positive : ∀ q : S, q ≠ 0 → 0 < metric q q)
    (W : Set Y) (hW : IsOpen W) (onto : ∀ y ∈ W, Surjective (shape y))
    (hC : ContDiffOn ℝ ∞ shape W) (hD : ContDiffOn ℝ ∞ jet W)
    (O : Set (Y × (S →L[ℝ] N) × (X →L[ℝ] S →L[ℝ] N))) (hO : IsOpen O) :
    IsOpen (W ∩ (fun y => (y,shape y,installedProjectedJet metric (shape y) (jet y))) ⁻¹' O) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy,hz⟩
  have hCy := hC.contDiffAt (hW.mem_nhds hy)
  have hDy := hD.contDiffAt (hW.mem_nhds hy)
  have hcanon := installedProjectedJet_smoothAt metric shape jet positive y (onto y hy) hCy hDy
  apply Filter.inter_mem (hW.mem_nhds hy)
  exact (continuousAt_id.prodMk (hCy.continuousAt.prodMk hcanon.continuousAt)).tendsto
    (hO.mem_nhds hz)

end InstalledKernelJets

section NativeCellJets

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 MeasureTheory Measure Manifold Bundle Filter
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1200000
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {V S N A P K «ι» κ : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [Fintype «ι»] [DecidableEq «ι»] [Fintype κ] [DecidableEq κ]
local notation "Shape" => (S →L[ℝ] N)
local notation "Jet" => (V →L[ℝ] S →L[ℝ] N)
local notation "RawCell" => (A × (Shape × Jet))

/-- Oblique projection along the nominated range section onto the actual kernel. -/
def cellKernelProjection (Ci C : Shape) : S →L[ℝ] S :=
  (rankQKernelGraph Ci C).comp (rankQKernelProjection Ci)

private theorem cellKernelProjection_smooth (Ci C : Shape) (pivot : (rankQBlockA Ci C).IsInvertible) :
    ContDiffAt ℝ ∞ (cellKernelProjection Ci) C := by
  have inv := pivot.contDiffAt_map_inverse.comp C (rankQBlockA_contDiff Ci).contDiffAt
  have graph : ContDiffAt ℝ ∞ (rankQKernelGraph Ci) C := by
    unfold rankQKernelGraph
    exact contDiffAt_const.sub (contDiffAt_const.clm_comp (inv.clm_comp (rankQBlockN_contDiff Ci).contDiffAt))
  exact graph.clm_comp contDiffAt_const

private theorem cellKernelProjection_mem (Ci C : Shape) (onto : Surjective Ci)
    (pivot : (rankQBlockA Ci C).IsInvertible) (z : S) : cellKernelProjection Ci C z ∈ C.ker := by
  apply (rankQKernelGraph_mem_ker_iff Ci C pivot (rankQKernelProjection Ci z)).mpr
  have orth : Ci.rangeᗮ=⊥ := by simp [show Ci.range=⊤ from LinearMap.range_eq_top.mpr onto]
  apply Subtype.ext
  have member := orth.le (rankQSchur Ci C (rankQKernelProjection Ci z)).property
  simpa using member

def centeredCellJet (Ci : Shape) (Di : Jet) (C : Shape) («D» : Jet) : Jet :=
  Di + ((ContinuousLinearMap.compL ℝ S S N).flip (cellKernelProjection Ci C)).comp («D»-Di)

private theorem centeredCellJet_on_kernel (Ci : Shape) (Di : Jet) (C : Shape) («D» : Jet)
    (pivot : (rankQBlockA Ci C).IsInvertible) (v : V) (q : C.ker) :
    centeredCellJet Ci Di C «D» v q = «D» v q := by
  have idq := rankQKernelGraph_projection_of_mem_ker Ci C pivot q q.property
  change Di v q + («D» v (rankQKernelGraph Ci C (rankQKernelProjection Ci q)) -
    Di v (rankQKernelGraph Ci C (rankQKernelProjection Ci q))) = «D» v q
  rw [idq]
  abel

theorem centeredCellJet_bound (Ci : Shape) (Di : Jet) (C : Shape) («D» : Jet)
    (onto : Surjective Ci) (pivot : (rankQBlockA Ci C).IsInvertible)
    (δ : ℝ) (hδ : 0≤δ) (pay : ∀ v (q : C.ker),‖«D» v q-Di v q‖ ≤ δ*‖v‖*‖(q:S)‖) :
    ‖centeredCellJet Ci Di C «D»-Di‖ ≤ δ*‖cellKernelProjection Ci C‖ := by
  let projK := cellKernelProjection Ci C
  have eq : centeredCellJet Ci Di C «D»-Di=((ContinuousLinearMap.compL ℝ S S N).flip projK).comp («D»-Di) := by
    unfold centeredCellJet
    abel
  rw [eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg projK))
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖«D» v (projK z) - Di v (projK z)‖ ≤ δ*‖projK‖*‖v‖*‖z‖
  calc
    _ ≤ δ*‖v‖*‖projK z‖ := pay v ⟨projK z,cellKernelProjection_mem Ci C onto pivot z⟩
    _ ≤ δ*‖v‖*(‖projK‖*‖z‖) := mul_le_mul_of_nonneg_left (projK.le_opNorm z) (by positivity)
    _ = _ := by ring

def cellPivotDomain (Ci : Shape) : Set Shape :=
  {C | (rankQBlockA Ci C).IsInvertible ∧ ‖cellKernelProjection Ci C‖ < ‖cellKernelProjection Ci Ci‖+1}

private theorem cellPivotDomain_open (Ci : Shape) : IsOpen (cellPivotDomain Ci) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro C ⟨pivot,small⟩
  have invert := (rankQBlockA_contDiff Ci).continuous.continuousAt.tendsto pivot.eventually_nhds
  have norm := (cellKernelProjection_smooth Ci C pivot).continuousAt.norm.tendsto (Iio_mem_nhds small)
  exact Filter.inter_mem invert norm

private theorem cellPivotDomain_center (Ci : Shape) : Ci∈cellPivotDomain Ci := by
  constructor
  · rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ Ci.range,rfl⟩
  · linarith

private def cellJetMap (Ci : Shape) (Di : Jet) (v : RawCell) : RawCell :=
  (v.1,(v.2.1,centeredCellJet Ci Di v.2.1 v.2.2))

set_option backward.isDefEq.respectTransparency false in
private theorem cellJetMap_smooth (Ci : Shape) (Di : Jet) (v : RawCell)
    (hp : (rankQBlockA Ci v.2.1).IsInvertible) : ContDiffAt ℝ ∞ (cellJetMap Ci Di) v := by
  have shape : ContDiffAt ℝ ∞ (fun w : RawCell => w.2.1) v := contDiffAt_fst.comp v contDiffAt_snd
  have jet : ContDiffAt ℝ ∞ (fun w : RawCell => w.2.2) v := contDiffAt_snd.comp v contDiffAt_snd
  have proj := (cellKernelProjection_smooth Ci v.2.1 hp).comp v shape
  let post : (S →L[ℝ] S) →L[ℝ] (Shape →L[ℝ] Shape) := (ContinuousLinearMap.compL ℝ S S N).flip
  have postSmooth := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := S →L[ℝ] S)
    (F := Shape →L[ℝ] Shape) (n := ∞) post
  have hpj : ContDiffAt ℝ ∞ (fun w : RawCell => post (cellKernelProjection Ci w.2.1)) v :=
    postSmooth.contDiffAt.comp v proj
  have hd : ContDiffAt ℝ ∞ (fun _ : RawCell => Di) v := contDiffAt_const
  have delta : ContDiffAt ℝ ∞ (fun w : RawCell => w.2.2-Di) v := jet.sub hd
  have rep : ContDiffAt ℝ ∞ (fun w : RawCell => centeredCellJet Ci Di w.2.1 w.2.2) v :=
    hd.add (hpj.clm_comp delta)
  exact contDiffAt_fst.prodMk (shape.prodMk rep)

private def cellTimeMap {Z : Type*} (Ci : Shape) (Di : Jet) (w : RawCell×Z) : RawCell×Z :=
  (cellJetMap Ci Di w.1,w.2)

private theorem cellTimeMap_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Ci : Shape) (Di : Jet) (t : RawCell×Z) (pivot : (rankQBlockA Ci t.1.2.1).IsInvertible) :
    ContDiffAt ℝ ∞ (cellTimeMap Ci Di) t :=
  ((cellJetMap_smooth Ci Di t.1 pivot).comp t contDiffAt_fst).prodMk contDiffAt_snd

/-- Keep the inverse angle, source coordinates and sampling constants of the nominated cell.
Its joint guard is the open pivot domain intersected with the inverse image of the old guard. -/
def kernelJetCell {r : ℕ} (c : NativeMarkedCell r A P V S N «ι») (Ci : Shape) (Di : Jet) :
    NativeMarkedCell r A P V S N «ι» :=
  {c with
    angle := c.angle ∘ cellTimeMap Ci Di
    sectionPoint := c.sectionPoint ∘ cellJetMap Ci Di
    guard := {t | t.1.2.1∈cellPivotDomain Ci ∧ cellTimeMap Ci Di t ∈ c.guard}
    right := c.right ∘ cellTimeMap Ci Di
    left := c.left ∘ cellTimeMap Ci Di
    hessian := c.hessian ∘ cellTimeMap Ci Di}

theorem kernelJetCell_guard {r : ℕ} (c : NativeMarkedCell r A P V S N «ι») (Ci : Shape) (Di : Jet)
    (opened : IsOpen c.guard) (smooth : c.smoothOnGuard) :
    IsOpen (kernelJetCell c Ci Di).guard ∧ (kernelJetCell c Ci Di).smoothOnGuard := by
  let F := cellTimeMap (A := A) (Z := NativeMarkSource r c.d) Ci Di
  have «near» (t : RawCell×NativeMarkSource r c.d) (ht : t∈(kernelJetCell c Ci Di).guard) :
      ContDiffAt ℝ ∞ F t := cellTimeMap_smooth Ci Di t ht.1.1
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have shape : ContinuousAt (fun z : RawCell×NativeMarkSource r c.d => z.1.2.1) t :=
      continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp continuous_fst.continuousAt)
    exact Filter.inter_mem (shape.tendsto ((cellPivotDomain_open Ci).mem_nhds ht.1))
      ((«near» t ht).continuousAt.tendsto (opened.mem_nhds ht.2))
  · obtain ⟨sr,sl,sh,sa⟩ := smooth
    dsimp only [NativeMarkedCell.smoothOnGuard, kernelJetCell]
    refine ⟨fun i t ht => ?_,fun i t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
    · exact (((sr i).contDiffAt (opened.mem_nhds ht.2)).comp t («near» t ht)).contDiffWithinAt
    · exact (((sl i).contDiffAt (opened.mem_nhds ht.2)).comp t («near» t ht)).contDiffWithinAt
    · exact ((sh.contDiffAt (opened.mem_nhds ht.2)).comp t («near» t ht)).contDiffWithinAt
    · exact ((sa.contDiffAt (opened.mem_nhds ht.2)).comp t («near» t ht)).contDiffWithinAt

private theorem cell_native_pair_eq
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (Ci C : Shape) (Di «D» : Jet) (hp : (rankQBlockA Ci C).IsInvertible)
    (u : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (left : ∀ i,Q i∈C.ker) :
    nativePhysicalPair j metric e C «D» u b Q =
      nativePhysicalPair j metric e C (centeredCellJet Ci Di C «D») u b Q := by
  let tab := fun (J : Jet) (i : Fin 2) => fullShapeJetTable j metric e (C,J) u (b i) Q
  have same : tab «D»=tab (centeredCellJet Ci Di C «D») := by
    funext i
    exact fullShapeJetTableFor_kernel_congr j metric e C «D» _ (fun v q => (centeredCellJet_on_kernel Ci Di C «D» hp v q).symm) u (b i) Q left
  exact congrArg (fun T : Fin 2 → Matrix «ι» (Fin 2) ℝ × Matrix «ι» (Fin 2) ℝ =>
    (openedRightTable (fun i => (T i).1),openedRightTable (fun i => (T i).2))) same

private theorem cell_native_sample
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (Ci C : Shape) (Di «D» : Jet) (hp : (rankQBlockA Ci C).IsInvertible)
    (u : StrongDual ℝ V) (b : Fin 2 → StrongDual ℝ V) (Q : Fin 2 → S) (H : Matrix «ι» «ι» ℂ)
    (sample : NativePhysicalSampleAt j metric e C (centeredCellJet Ci Di C «D») u b Q H) :
    NativePhysicalSampleAt j metric e C «D» u b Q H := by
  obtain ⟨right,left,sym,interp,pos,comp,gram,irr⟩ := sample
  have eq := cell_native_pair_eq j metric e Ci C Di «D» hp u b Q (fun i => (left i).1)
  dsimp only [NativePhysicalSampleAt]
  rw [eq]
  exact ⟨right,left,sym,interp,pos,comp,gram,irr⟩

/-- Every sample on the pulled-back joint guard uses the two original kernel columns.
The source point and all restricted weighted Haar measures agree at every scale. -/
theorem kernelJetCell_works {r : ℕ} (c : NativeMarkedCell r A P V S N «ι»)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (Ci : Shape) (Di : Jet) (s : NativeCubicCenter r j metric e Ci Di P K κ)
    (μ : Measure (NativeMarkSource r c.d)) (L : Set (NativeMarkSource r c.d))
    (v : RawCell) (inDomain : v.2.1∈cellPivotDomain Ci)
    (old : c.works j metric e s μ L (v.1,(v.2.1,centeredCellJet Ci Di v.2.1 v.2.2))) :
    (kernelJetCell c Ci Di).works j metric e s μ L v := by
  let T := cellJetMap (A := A) Ci Di
  let F := cellTimeMap (A := A) (Z := NativeMarkSource r c.d) Ci Di
  let w : RawCell×NativeMarkSource r c.d := (v,c.sectionPoint (T v))
  let u (t : RawCell×NativeMarkSource r c.d) := s.chart (1,c.angle (F t))
  obtain ⟨mem,sectionSmooth,inv,dim,ker,pos,ratio,rs,ls,corr,angleSmooth,allSample,allInv,law⟩ := old
  have ss : ContDiffAt ℝ ∞ (c.sectionPoint ∘ T) v := sectionSmooth.comp v
    (show ContDiffAt ℝ ∞ T v from cellJetMap_smooth Ci Di v inDomain.1)
  have oldAngle : ContDiffAt ℝ ∞ c.angle (F w) := angleSmooth
  have aa : ContDiffAt ℝ ∞ (c.angle ∘ F) w := oldAngle.comp w
    (show ContDiffAt ℝ ∞ F w from cellTimeMap_smooth Ci Di w inDomain.1)
  refine ⟨⟨inDomain,mem⟩,ss,
    inv,dim,ker,pos,ratio,rs,ls,?_,aa,?_,?_,?_⟩
  · have same := cell_native_pair_eq j metric e Ci v.2.1 Di v.2.2 inDomain.1 (u w)
      (c.right (F w)) (c.left (F w)) (fun i => (ls i).1)
    exact (congrArg (fun pair : Matrix «ι» (Fin 2) ℂ × Matrix «ι» (Fin 2) ℂ =>
      OpenedScalarCorrection e (u w) (c.hessian (F w)) pair.1 pair.2) same).mpr corr
  · intro t ht
    obtain ⟨sample,smooth⟩ := allSample (F t) ht.2
    exact ⟨cell_native_sample j metric e Ci t.1.2.1 Di t.1.2.2 ht.1.1 (u t)
      (c.right (F t)) (c.left (F t)) (c.hessian (F t)) sample,
      smooth.comp t (cellTimeMap_smooth Ci Di t ht.1.1)⟩
  · intro t ht
    exact allInv (F t) ht.2
  · intro a positive cap
    obtain ⟨stays,price⟩ := law a positive cap
    exact ⟨fun z hz => ⟨inDomain,stays hz⟩,price⟩

/-- At each center first choose the true pivot and the full-space price, then the
smaller physical tolerance. No control of the incoming jet on a complementary
space is required. -/
theorem native_cell_kernel_jet_reserve {r : ℕ} (c : NativeMarkedCell r A P V S N «ι»)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (x : A) (Ci : Shape) (Di : Jet) (s : NativeCubicCenter r j metric e Ci Di P K κ)
    (μ : Measure (NativeMarkSource r c.d)) (L : Set (NativeMarkSource r c.d))
    (ρ : ℝ) (hρ : 0<ρ)
    (reserve : ∀ v∈Metric.ball (x,(Ci,Di)) ρ,c.works j metric e s μ L v) :
    ∃ η : ℝ,0<η ∧ ∀ (p : A) (C : Shape) («D» : Jet),dist p x ≤ η → ‖C-Ci‖≤η →
      (∀ z (q : C.ker), ‖«D» z q-Di z q‖ ≤ η*‖z‖*‖(q:S)‖) →
      (kernelJetCell c Ci Di).works j metric e s μ L (p,(C,«D»)) := by
  let K₀ := ‖cellKernelProjection Ci Ci‖+1
  have price : 0<K₀ := by dsimp [K₀]; positivity
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp ((cellPivotDomain_open Ci).mem_nhds (cellPivotDomain_center Ci))
  let η := min (min b ρ) (ρ/K₀)/2
  have positive : 0<η := half_pos (lt_min (lt_min hb hρ) (div_pos hρ price))
  have small : η<min (min b ρ) (ρ/K₀) := half_lt_self (lt_min (lt_min hb hρ) (div_pos hρ price))
  have toB : η<b := small.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have toR : η<ρ := small.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have product : η*K₀<ρ := (lt_div_iff₀ price).mp (small.trans_le (min_le_right _ _))
  refine ⟨η,positive,?_⟩
  intro p C «D» hp hC paid
  have reaches : C∈cellPivotDomain Ci := hball (Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hC.trans_lt toB))
  have bound := centeredCellJet_bound Ci Di C «D» s.onto reaches.1 η positive.le paid
  have dprice : ‖centeredCellJet Ci Di C «D»-Di‖<ρ :=
    bound.trans_lt ((mul_le_mul_of_nonneg_left reaches.2.le positive.le).trans_lt product)
  apply kernelJetCell_works c j metric e Ci Di s μ L (p,(C,«D»)) reaches
  apply reserve
  apply Metric.mem_ball.mpr
  change max (dist p x) (max (dist C Ci) (dist (centeredCellJet Ci Di C «D») Di))<ρ
  exact max_lt (hp.trans_lt toR) (max_lt (by simpa only [dist_eq_norm] using hC.trans_lt toR)
    ((dist_eq_norm (centeredCellJet Ci Di C «D») Di).trans_lt dprice))

/-- Shrink each nominated cell before taking a finite subcover. The common tolerance
controls the material variable, the shape, and the derivative restricted to the current
shape kernel. Haar source, compact support and all frame data remain those of the cell. -/
theorem compact_native_kernel_jet_sampling {r : ℕ} (hr : 4≤r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q≠0 → 0<metric q q) (e : Basis «ι» ℝ V)
    (hdim : finrank ℝ S=finrank ℝ N+finrank ℝ V)
    (B : Set A) (compact : IsCompact B) (C₀ : A → Shape) (D₀ : A → Jet)
    (hC : ContinuousOn C₀ B) (hD : ContinuousOn D₀ B)
    {PV KV : B → Type*} [∀ x,NormedAddCommGroup (PV x)] [∀ x,NormedSpace ℝ (PV x)]
    [∀ x,FiniteDimensional ℝ (PV x)] [∀ x,NormedAddCommGroup (KV x)] [∀ x,NormedSpace ℝ (KV x)]
    [∀ x,FiniteDimensional ℝ (KV x)]
    (s : ∀ x : B,NativeCubicCenter r j metric e (C₀ x) (D₀ x) (PV x) (KV x) κ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d,Measure (NativeMarkSource r d)) (haar : ∀ x d,(μ x d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource r d)) (hL : ∀ x d,IsCompact (L x d)) :
    ∃ centers : Finset B, ∃ cell : (i : centers) → NativeMarkedCell r A (PV i.val) V S N «ι»,
    ∃ U : centers → Set B, ∃ ρ : ℝ,0<ρ ∧ (∀ x : B,∃ i,x∈U i) ∧
      ∀ i,IsOpen (U i) ∧ i.val∈U i ∧ ρ≤(cell i).scale ∧ 0<(cell i).constant ∧
        IsOpen (cell i).guard ∧ (cell i).smoothOnGuard ∧
        ∀ x∈U i,∀ (p : A) (C : Shape) («D» : Jet),dist p (x:A)≤ρ → ‖C-C₀ x‖≤ρ →
          (∀ v (q : C.ker),‖«D» v q-D₀ x v q‖≤ρ*‖v‖*‖(q:S)‖) →
          (cell i).works j metric e (s i.val) (μ i.val (cell i).d) (L i.val (cell i).d) (p,(C,«D»)) := by
  classical
  letI : CompactSpace B := isCompact_iff_compactSpace.mp compact
  choose c cap price guard smooth δ hδ works using fun x : B =>
    exists_smooth_native_marked_cell hr j metric hm e hdim (C₀ x) (D₀ x) (s x) g x.val base hbase
      (μ x) (haar x) (L x) (hL x)
  choose η hη keep using fun x : B => native_cell_kernel_jet_reserve (c x) j metric e (x:A) (C₀ x) (D₀ x)
    (s x) (μ x (c x).d) (L x (c x).d) (δ x) (hδ x) (works x)
  let nom (x : B) : RawCell := ((x:A),(C₀ x,D₀ x))
  have continuous : Continuous nom := continuous_subtype_val.prodMk
    ((continuousOn_iff_continuous_restrict.mp hC).prodMk (continuousOn_iff_continuous_restrict.mp hD))
  let W (x : B) := nom ⁻¹' Metric.ball (nom x) (η x/2)
  have opened (x : B) : IsOpen (W x) := Metric.isOpen_ball.preimage continuous
  have center (x : B) : x∈W x := Metric.mem_ball_self (half_pos (hη x))
  have cover : (Set.univ : Set B) ⊆ ⋃ x : B,W x := fun x _ => mem_iUnion.mpr ⟨x,center x⟩
  obtain ⟨t,finiteCover⟩ := isCompact_univ.elim_finite_subcover W opened cover
  let floor (x : B) := min (η x/2) (c x).scale
  obtain ⟨ρ,hρ,common⟩ := positive_floor_on_finset floor (fun x => lt_min (half_pos (hη x)) (cap x)) t
  refine ⟨t,fun i => kernelJetCell (c i.val) (C₀ i.val) (D₀ i.val),fun i => W i.val,ρ,hρ,?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (finiteCover (mem_univ x))
    obtain ⟨inT,hit⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,inT⟩,hit⟩
  · intro i
    have small := common i.val i.property
    have half : ρ≤η i.val/2 := small.trans (min_le_left _ _)
    obtain ⟨og,sg⟩ := kernelJetCell_guard (c i.val) (C₀ i.val) (D₀ i.val) (guard i.val) (smooth i.val)
    refine ⟨opened _,center _,small.trans (min_le_right _ _),price _,og,sg,?_⟩
    intro x hx p C «D» pNear cNear paid
    have within := Metric.mem_ball.mp hx
    change max (dist (x:A) (i.val:A)) (max (dist (C₀ x) (C₀ i.val)) (dist (D₀ x) (D₀ i.val))) < η i.val/2 at within
    have loc := max_lt_iff.mp within
    have components := max_lt_iff.mp loc.2
    have shapes : ‖C₀ x-C₀ i.val‖<η i.val/2 := by simpa only [dist_eq_norm] using components.1
    have jets : ‖D₀ x-D₀ i.val‖<η i.val/2 :=
      (dist_eq_norm (D₀ x) (D₀ i.val)).symm.trans_lt components.2
    apply keep i.val p C «D»
    · exact (dist_triangle p (x:A) (i.val:A)).trans (by linarith [loc.1])
    · have triangle : ‖C-C₀ i.val‖≤‖C-C₀ x‖+‖C₀ x-C₀ i.val‖ := by
        simpa only [dist_eq_norm] using dist_triangle C (C₀ x) (C₀ i.val)
      linarith
    · intro v q
      have nominal : ‖D₀ x v q-D₀ i.val v q‖ ≤ ‖D₀ x-D₀ i.val‖*‖v‖*‖(q:S)‖ :=
        (((D₀ x-D₀ i.val) v).le_opNorm (q:S)).trans
          (mul_le_mul_of_nonneg_right ((D₀ x-D₀ i.val).le_opNorm v) (norm_nonneg _))
      have total : ρ + ‖D₀ x-D₀ i.val‖ ≤ η i.val := by linarith
      calc
        _ ≤ ‖«D» v q-D₀ x v q‖+‖D₀ x v q-D₀ i.val v q‖ := by
          simpa only [dist_eq_norm] using dist_triangle («D» v q) (D₀ x v q) (D₀ i.val v q)
        _ ≤ ρ*‖v‖*‖(q:S)‖+‖D₀ x-D₀ i.val‖*‖v‖*‖(q:S)‖ := add_le_add (paid v q) nominal
        _ = (ρ+‖D₀ x-D₀ i.val‖)*‖v‖*‖(q:S)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right total (norm_nonneg _)) (norm_nonneg _)

end NativeCellJets

#print axioms kernelJetCell_works
#print axioms native_cell_kernel_jet_reserve
#print axioms compact_native_kernel_jet_sampling

#print axioms original_mixed_operator_iff
#print axioms originalMixedPencilIdentity_iff
#print axioms original_mixed_operator
#print axioms original_schur_mixed_normal_on
#print axioms original_mixed_kernel_finrank
#print axioms original_schur_mixed_normal
#print axioms original_mixed_group_geometry

section OutputCovariance
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 MeasureTheory Measure Manifold Bundle Filter
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {V S N «ι» : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
  [Fintype «ι»] [DecidableEq «ι»]

theorem reindexed_shape_kernel (C : S →L[ℝ] N) (T : N ≃L[ℝ] N) :
    (T.toContinuousLinearMap.comp C).ker = C.ker := by
  ext q
  change T (C q) = 0 ↔ C q = 0
  constructor
  · intro h
    exact T.injective (h.trans T.map_zero.symm)
  · intro h
    rw [h,map_zero]

theorem same_shape_kernel_right (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C C' : S →L[ℝ] N) (same : C'.ker = C.ker) (u : StrongDual ℝ V) :
    (mixedStressPencil j C' u).ker = (mixedStressPencil j C u).ker := by
  ext b
  rw [mem_mixedStressPencil_ker_iff,mem_mixedStressPencil_ker_iff,same]

private def angularOnKernel (j : S ≃ₗ[ℝ] SymmetricSquare V) (K : Submodule ℝ S) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] K :=
  let pull := (ContinuousLinearMap.compL ℝ K S ℝ).flip K.subtypeL
  let sharp := (InnerProductSpace.toDual ℝ K).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ (StrongDual ℝ V) (StrongDual ℝ S) K)
    (sharp.comp pull)).comp (ambientMixedAngularPencil j)

private theorem angularOnKernel_shape (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] N) :
    angularOnKernel j C.ker = mixedStressRieszPencil j C := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro b
  apply (InnerProductSpace.toDual ℝ C.ker).injective
  apply ContinuousLinearMap.ext
  intro q
  change (InnerProductSpace.toDual ℝ C.ker) ((InnerProductSpace.toDual ℝ C.ker).symm
      (mixedStressPencil j C u b)) q =
    (InnerProductSpace.toDual ℝ C.ker) ((InnerProductSpace.toDual ℝ C.ker).symm
      (mixedStressPencil j C u b)) q
  rfl

private def normalOntoOnKernel (j : S ≃ₗ[ℝ] SymmetricSquare V) (u : StrongDual ℝ V)
    (K : Submodule ℝ S) : Prop :=
  Surjective ((rankQNormalBlock (angularOnKernel j K u)).comp (angularOnKernel j K))

theorem same_shape_kernel_normal (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C C' : S →L[ℝ] N) (same : C'.ker = C.ker) (u : StrongDual ℝ V)
    (onto : Surjective ((rankQNormalBlock (mixedStressRieszPencil j C u)).comp (mixedStressRieszPencil j C))) :
    Surjective ((rankQNormalBlock (mixedStressRieszPencil j C' u)).comp (mixedStressRieszPencil j C')) := by
  let good (K : Submodule ℝ S) (L : StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] K) : Prop :=
    Surjective ((rankQNormalBlock (L u)).comp L)
  have old : normalOntoOnKernel j u C.ker :=
    (congrArg (good C.ker) (angularOnKernel_shape j C)).mpr onto

  have current : normalOntoOnKernel j u C'.ker := (congrArg (normalOntoOnKernel j u) same).mpr old

  exact (congrArg (good C'.ker) (angularOnKernel_shape j C')).mp current

/-- The covector representing the same mixed functional on the original
stress space transforms by the inverse output map. -/
theorem metricRowCoefficient_output_change (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S,q ≠ 0 → 0 < metric q q)
    (C : S →L[ℝ] N) (onto : Surjective C) (T : N ≃L[ℝ] N) (u b : StrongDual ℝ V)
    (right : mixedStressPencil j C u b = 0) :
    metricRowCoefficient metric (T.toContinuousLinearMap.comp C) (mixedStressCovector j u b) =
      (metricRowCoefficient metric C (mixedStressCovector j u b)).comp T.symm.toContinuousLinearMap := by
  let C' := T.toContinuousLinearMap.comp C
  let row := metricRowCoefficient metric C (mixedStressCovector j u b)
  have orig : row.comp C = mixedStressCovector j u b :=
    (mixedStressCovector_coefficient_iff j C onto metric hm u b right row).mpr rfl
  have right' : b ∈ (mixedStressPencil j C' u).ker :=
    (same_shape_kernel_right j C C' (reindexed_shape_kernel C T) u).ge right
  apply Eq.symm
  apply (mixedStressCovector_coefficient_iff j C' (T.surjective.comp onto) metric hm u b right' _).mp
  apply ContinuousLinearMap.ext
  intro q
  change row (T.symm (T (C q))) = mixedStressCovector j u b q
  rw [T.symm_apply_apply]
  exact DFunLike.congr_fun orig q

def outputChangedJet (T : N →L[ℝ] N) («D» : V →L[ℝ] S →L[ℝ] N) : V →L[ℝ] S →L[ℝ] N :=
  ((ContinuousLinearMap.compL ℝ S N N) T).comp «D»

theorem fullShapeJetTableFor_output_change {κ : Type*}
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V) (C : S →L[ℝ] N)
    (onto : Surjective C) («D» : V →L[ℝ] S →L[ℝ] N) (T : N ≃L[ℝ] N)
    (u b : StrongDual ℝ V) (right : mixedStressPencil j C u b = 0) (Q : κ → S) :
    fullShapeJetTableFor j metric e
      (T.toContinuousLinearMap.comp C,outputChangedJet T.toContinuousLinearMap «D») u b Q =
      fullShapeJetTableFor j metric e (C,«D») u b Q := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i k
  change metricRowCoefficient metric (T.toContinuousLinearMap.comp C) (mixedStressCovector j u b)
    (T («D» (e i) (Q k))) = _
  rw [metricRowCoefficient_output_change j metric hm C onto T u b right]
  exact congrArg (metricRowCoefficient metric C (mixedStressCovector j u b))
    (T.symm_apply_apply («D» (e i) (Q k)))

private theorem installed_success_forward (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S,q ≠ 0 → 0 < metric q q)
    (e : Basis «ι» ℝ V) (C : S →L[ℝ] N) («D» : V →L[ℝ] S →L[ℝ] N) (T : N ≃L[ℝ] N)
    (σ : S) (sign : ℝ) (success : InstalledCubicSuccess j metric e C «D» σ sign) :
    InstalledCubicSuccess j metric e (T.toContinuousLinearMap.comp C)
      (outputChangedJet T.toContinuousLinearMap «D») σ sign := by
  obtain ⟨u,b,Q,onto,corank,pos,right,left,bi,qi,normal,rank,a,forms⟩ := success
  let C' := T.toContinuousLinearMap.comp C
  have K : C'.ker = C.ker := reindexed_shape_kernel C T
  have k := same_shape_kernel_right j C C' K u
  have tab (i : Fin 2) := fullShapeJetTableFor_output_change j metric hm e C onto «D» T u (b i) (right i) Q
  refine ⟨u,b,Q,T.surjective.comp onto,?_,pos,?_,?_,bi,qi,same_shape_kernel_normal j C C' K u normal,?_,a,?_⟩
  · change finrank ℝ (mixedStressPencil j C' u).ker = 96
    rw [k,corank]
  · intro i
    change b i ∈ (mixedStressPencil j C' u).ker
    rw [k]
    exact right i
  · intro i
    exact ⟨K.ge (left i).1,(left i).2⟩
  · simpa only [tab 0,tab 1] using rank
  · simpa only [tab 0,tab 1] using forms

theorem installedCubicSuccess_output_change (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (metric : S ≃L[ℝ] StrongDual ℝ S) (hm : ∀ q : S,q ≠ 0 → 0 < metric q q)
    (e : Basis «ι» ℝ V) (C : S →L[ℝ] N) («D» : V →L[ℝ] S →L[ℝ] N)
    (T : N ≃L[ℝ] N) (σ : S) (sign : ℝ) :
    InstalledCubicSuccess j metric e (T.toContinuousLinearMap.comp C)
      (outputChangedJet T.toContinuousLinearMap «D») σ sign ↔ InstalledCubicSuccess j metric e C «D» σ sign := by
  refine ⟨?_,installed_success_forward j metric hm e C «D» T σ sign⟩
  intro success
  have back := installed_success_forward j metric hm e _ _ T.symm σ sign success
  have Cback : T.symm.toContinuousLinearMap.comp (T.toContinuousLinearMap.comp C) = C := by
    apply ContinuousLinearMap.ext
    intro q
    exact T.symm_apply_apply _
  have Dback : outputChangedJet T.symm.toContinuousLinearMap (outputChangedJet T.toContinuousLinearMap «D») = «D» := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro q
    exact T.symm_apply_apply _
  rwa [Cback,Dback] at back

/-- The compact operator-norm family of all orthogonal endomorphisms. -/
def orthogonalOutputActions (N : Type*) [NormedAddCommGroup N] [NormedSpace ℝ N] :
    Set (N →L[ℝ] N) := {T | ∀ v,‖T v‖ = ‖v‖}

theorem isCompact_orthogonalOutputActions :
    IsCompact (orthogonalOutputActions N) := by
  have closed : IsClosed (orthogonalOutputActions N) := by
    have sets : orthogonalOutputActions N =
        ⋂ v : N,{T : N →L[ℝ] N | ‖T v‖ = ‖v‖} := by
      ext T
      simp only [orthogonalOutputActions,mem_setOf_eq,mem_iInter]
    rw [sets]
    apply isClosed_iInter
    intro v
    exact isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const
  apply (isCompact_closedBall (0 : N →L[ℝ] N) 1).of_isClosed_subset closed
  intro T hT
  have hn := T.opNorm_le_bound (show (0:ℝ) ≤ 1 from zero_le_one) (fun v => by
    rw [show ‖T v‖ = ‖v‖ from hT v,one_mul])
  simpa only [Metric.mem_closedBall,dist_zero_right] using hn

private def orthogonalActionEquiv (T : N →L[ℝ] N) (hT : T ∈ orthogonalOutputActions N) : N ≃L[ℝ] N :=
  let U : N →ₗᵢ[ℝ] N := ⟨T.toLinearMap,hT⟩
  (LinearIsometryEquiv.ofSurjective U
    ((LinearMap.injective_iff_surjective (f:=T.toLinearMap)).mp U.injective)).toContinuousLinearEquiv

private theorem orthogonalActionEquiv_map (T : N →L[ℝ] N) (hT : T ∈ orthogonalOutputActions N) :
    (orthogonalActionEquiv T hT).toContinuousLinearMap = T := by
  apply ContinuousLinearMap.ext
  intro v
  rfl

variable {A M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

def outputOrbitShape (C : A → S →L[ℝ] N) (z : A × (N →L[ℝ] N)) : S →L[ℝ] N :=
  z.2.comp (C z.1)

def outputOrbitJet («D» : A → V →L[ℝ] S →L[ℝ] N) (z : A × (N →L[ℝ] N)) : V →L[ℝ] S →L[ℝ] N :=
  outputChangedJet z.2 («D» z.1)

def outputOrbitStress (C : A → S →L[ℝ] N) (τ : ∀ x,(C x).ker)
    (z : A × (N →L[ℝ] N)) : (outputOrbitShape C z).ker :=
  ⟨τ z.1,by change z.2 (C z.1 (τ z.1)) = 0; rw [show C z.1 (τ z.1) = 0 from (τ z.1).property,map_zero]⟩

/-- The radius and cells are elected on the whole family before an output
frame is selected. The physical stress, its sign, the Haar measures and
the compact integration supports are pulled back from the material marks. -/
theorem compact_orthogonal_output_sampling
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (hm : ∀ q : S,q ≠ 0 → 0 < metric q q) (e : Basis «ι» ℝ V)
    (hdim : finrank ℝ S = finrank ℝ N + finrank ℝ V) (B : Set A) (hB : IsCompact B)
    (C : A → S →L[ℝ] N) («D» : A → V →L[ℝ] S →L[ℝ] N)
    (hc : ContinuousOn C B) (hd : ContinuousOn «D» B)
    (τ : ∀ x,(C x).ker) (sg : A → ℝ)
    (ht : ContinuousOn (fun x => (τ x : S)) B) (hs : ContinuousOn sg B)
    (elect : ∀ x ∈ B,InstalledCubicSuccess j metric e (C x) («D» x) (τ x) (sg x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,V) ∞ V (TangentSpace 𝓘(ℝ,V) : M → Type _))
    (base : A → M) (hbase : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,V) ∞ base)
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (haar : ∀ x d,(μ x d).IsAddHaarMeasure)
    (L : B → ∀ d,Set (NativeMarkSource 96 d)) (hL : ∀ x d,IsCompact (L x d)) :
    SmoothNativeSignedSamplingCover j metric e (B ×ˢ orthogonalOutputActions N)
      (outputOrbitShape C) (outputOrbitJet «D») (outputOrbitStress C τ)
      (fun z => sg z.1)
      (fun z => μ ⟨z.val.1,z.property.1⟩)
      (fun z => L ⟨z.val.1,z.property.1⟩) := by
  let H := B ×ˢ orthogonalOutputActions N
  have proj : MapsTo (Prod.fst : A × (N →L[ℝ] N) → A) H B := fun _ h => h.1
  have hc' : ContinuousOn (outputOrbitShape C) H :=
    continuous_snd.continuousOn.clm_comp (hc.comp continuous_fst.continuousOn proj)
  have hd' : ContinuousOn (outputOrbitJet «D») H := by
    have post : Continuous (fun z : A × (N →L[ℝ] N) => (ContinuousLinearMap.compL ℝ S N N) z.2) :=
      (ContinuousLinearMap.compL ℝ S N N).continuous.comp continuous_snd
    exact post.continuousOn.clm_comp (hd.comp continuous_fst.continuousOn proj)
  have all (z : A × (N →L[ℝ] N)) (hz : z ∈ H) :
      InstalledCubicSuccess j metric e (outputOrbitShape C z) (outputOrbitJet «D» z)
        (outputOrbitStress C τ z) (sg z.1) := by
    have win := installed_success_forward j metric hm e (C z.1) («D» z.1)
      (orthogonalActionEquiv z.2 hz.2) (τ z.1) (sg z.1) (elect z.1 hz.1)
    change InstalledCubicSuccess j metric e (z.2.comp (C z.1)) (outputChangedJet z.2 («D» z.1)) (τ z.1 : S) (sg z.1)
    simpa only [orthogonalActionEquiv_map] using win
  exact compact_smooth_native_sampled_stress_cover j metric hm e hdim H
    (hB.prod isCompact_orthogonalOutputActions) (outputOrbitShape C) (outputOrbitJet «D») hc' hd'
    (outputOrbitStress C τ) (fun z => sg z.1) (ht.comp continuous_fst.continuousOn proj)
    (hs.comp continuous_fst.continuousOn proj) all g (fun z => base z.1)
    (hbase.comp (ContinuousLinearMap.fst ℝ A (N →L[ℝ] N)).contDiff.contMDiff) (fun z => μ ⟨z.val.1,z.property.1⟩)
    (fun z d => haar ⟨z.val.1,z.property.1⟩ d) (fun z => L ⟨z.val.1,z.property.1⟩)
    (fun z d => hL ⟨z.val.1,z.property.1⟩ d)

local notation "Shape" => S →L[ℝ] N
local notation "Jet" => V →L[ℝ] S →L[ℝ] N
local notation "Cov" => StrongDual ℝ V

/-- Keep the delivered physical cells at an explicit common tolerance. -/
def actualSmoothSamplingAt (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S)
    (e : Basis «ι» ℝ V) (B : Set A) (C₀ : A → Shape) (D₀ : A → Jet) (τ : ∀ x, (C₀ x).ker) (sg : A → ℝ)
    (μ : B → ∀ d, Measure (NativeMarkSource 96 d)) (L : B → ∀ d, Set (NativeMarkSource 96 d)) (ρ : ℝ) : Prop :=
    ∃ l : B → StrongDual ℝ Cov, ∃ s : ∀ x : B, NativeCubicCenter 96 j metric e (C₀ x) (D₀ x) (l x).ker (l x).ker (Fin 96),
      (∀ x : B, (s x).stress = τ x ∧ (s x).sign = sg x) ∧
      ∃ centers : Finset B, ∃ c : (i : centers) → NativeMarkedCell 96 A (l i.val).ker V S N «ι»,
      ∃ U : centers → Set B, 0 < ρ ∧ (∀ z : B, ∃ i, z ∈ U i) ∧
        ∀ i, IsOpen (U i) ∧ i.val ∈ U i ∧ ρ ≤ (c i).scale ∧ 0 < (c i).constant ∧ IsOpen (c i).guard ∧
        (c i).smoothOnGuard ∧ ∀ z ∈ U i, ∀ p : A, dist p (z:A) ≤ ρ → ∀ C : Shape, ‖C-C₀ z‖ ≤ ρ → ∀ «D» : Jet, ‖«D»-D₀ z‖ ≤ ρ →
        ∀ σ : S, ‖σ-(τ z:S)‖ ≤ ρ → ∀ a : ℝ, |a-sg z| ≤ ρ →
          (c i).works j metric e (s i.val) (μ i.val (c i).d) (L i.val (c i).d) (p,(C,«D»)) ∧
            ∀ scale : ℝ, 0 ≤ scale → scale ≤ ρ → ∀ t ∈ L i.val (c i).d,
              ρ < (c i).sampledStress j (s i.val).chart (p,(C,«D»)) σ a scale t

theorem smoothNativeSamplingAt_smaller
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (B : Set A) (C : A → Shape) («D» : A → Jet) (τ : ∀ x,(C x).ker) (sg : A → ℝ)
    (μ : B → ∀ d,Measure (NativeMarkSource 96 d)) (L : B → ∀ d,Set (NativeMarkSource 96 d))
    (cover : SmoothNativeSignedSamplingCover j metric e B C «D» τ sg μ L) :
    ∃ R>0,∀ ρ,0<ρ → ρ≤R → actualSmoothSamplingAt j metric e B C «D» τ sg μ L ρ := by
  obtain ⟨l,s,marks,centers,c,U,R,pos,fits,room⟩ := cover
  refine ⟨R,pos,?_⟩
  intro ρ positive le
  refine ⟨l,s,marks,centers,c,U,positive,fits,?_⟩
  intro i
  obtain ⟨opened,atCenter,scale,constant,guard,smooth,test⟩ := room i
  refine ⟨opened,atCenter,le.trans scale,constant,guard,smooth,?_⟩
  intro z hz p hp C' hc D' hd σ ht a ha
  obtain ⟨works,reading⟩ := test z hz p (hp.trans le) C' (hc.trans le)
    D' (hd.trans le) σ (ht.trans le) a (ha.trans le)
  exact ⟨works,fun t ht₀ htr q hq => le.trans_lt (reading t ht₀ (htr.trans le) q hq)⟩

/-- A finite set of material patches and signs uses one physical radius,
with the original same-center measures and supports on each patch. -/
theorem finite_smooth_sampling_common_radius {ι₀ : Type*} [Fintype ι₀]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (metric : S ≃L[ℝ] StrongDual ℝ S) (e : Basis «ι» ℝ V)
    (B : ι₀ → Set A) (C : ι₀ → A → Shape) («D» : ι₀ → A → Jet)
    (τ : ∀ i x,(C i x).ker) (sg : ι₀ → A → ℝ)
    (μ : ∀ i,B i → ∀ d,Measure (NativeMarkSource 96 d))
    (L : ∀ i,B i → ∀ d,Set (NativeMarkSource 96 d))
    (covers : ∀ i,SmoothNativeSignedSamplingCover j metric e (B i) (C i) («D» i) (τ i) (sg i) (μ i) (L i)) :
    ∃ ρ>0,∀ i,actualSmoothSamplingAt j metric e (B i) (C i) («D» i) (τ i) (sg i) (μ i) (L i) ρ := by
  classical
  choose R pos small using fun i => smoothNativeSamplingAt_smaller j metric e (B i) (C i) («D» i)
    (τ i) (sg i) (μ i) (L i) (covers i)
  obtain ⟨ρ,hρ,le⟩ := positive_floor_on_finset R pos Finset.univ
  exact ⟨ρ,hρ,fun i => small i ρ hρ (le i (Finset.mem_univ i))⟩

end OutputCovariance

#print axioms fullShapeJetTableFor_output_change
#print axioms installedCubicSuccess_output_change
#print axioms compact_orthogonal_output_sampling

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
