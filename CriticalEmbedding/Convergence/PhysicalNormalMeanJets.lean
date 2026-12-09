import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Endpoint.MeanKernelCompatibility
import CriticalEmbedding.NewBatch09.Normal.InImageVelocityBudgets
import CriticalEmbedding.NewBatch09.Normal.StrengthenedFrameShape

/-! Slow derivatives of the actual placed zero mode. The chart's frame
already contains its physical strengths. The weighted estimates below
use that frame itself and the identity as the auxiliary strength. The
source covector annihilates the actual row kernel. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal TensorProduct
namespace CriticalEmbedding.Convergence
open Endpoint Installation NewBatch09 Installation.NativeAccelerationJets Smoothing Correction.Phase1 CriticalEmbedding.Phase1

variable {n k : ℕ} {M S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "V" => E k
local notation "IM" => 𝓘(ℝ,X)
local notation "Form" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "Pos" => {x : ℝ // 0 < x}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Both original tangent slots read the same stress covector. -/
def normalMeanStressForm (j : S ≃ₗ[ℝ] SymmetricSquare X) (w : StrongDual ℝ S) : Form :=
  (TensorProduct.curry ((w.toLinearMap.comp j.symm.toLinearMap).comp
    (symmetricSquareQuotient X))).toContinuousBilinearMap

def normalMeanStressReader (j : S ≃ₗ[ℝ] SymmetricSquare X) : StrongDual ℝ S →L[ℝ] Form :=
  LinearMap.toContinuousLinearMap {
    toFun := normalMeanStressForm j
    map_add' := fun f g ↦ by ext x y; rfl
    map_smul' := fun r f ↦ by ext x y; rfl }

namespace RealizedNormalMean
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable (D : NormalMeanChart S k F e σ)
local notation "Fc" => (F ∘ (e.symm : X → M))
local notation "cols" => (fun (i : Fin k) (x : X) ↦ D.frame x (EuclideanSpace.single i 1))
local notation "entry" => normalRowEntryMap σ Fc cols

/-- The in-image solver cancels the negative of C's original forcing.
For withPrimaryDifference the two minus signs give the positive cut
times the original material difference. -/
def signedForm (z : X) : Form := -(normalMeanStressReader D.stress (D.forcing z))

theorem signedForm_apply (z v w : X) :
    signedForm D z v w = -D.forcing z (D.stress.symm (symmetricSquareProduct X v w)) := rfl

theorem signedForm_smooth : ContDiffOn ℝ ∞ (signedForm D) D.domain :=
  ((normalMeanStressReader D.stress).contDiff.comp_contDiffOn D.forcingSmooth).neg

private theorem row_component_eq (z : X) (hz : z ∈ D.domain) (v t : X) (i : Fin k) :
    (D.row z (D.stress.symm (symmetricSquareProduct X v t))) i =
      normalizedNormalShapeRow σ Fc (cols i) z v t := by
  let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ V
  have value := normalizedNormalShapeRow_frame_apply σ Fc D.frame ident i z v t
  change normalizedNormalShapeRow σ Fc (cols i) z v t =
    (((ContinuousLinearMap.id ℝ V).adjoint) ((D.frame z).adjoint (nativeSecondFormArray Fc z v t))) i / σ at value
  rw [D.shape z hz v t,value]
  simp only [ContinuousLinearMap.adjoint_id]
  change σ⁻¹*(((D.frame z).adjoint (nativeSecondFormArray Fc z v t)) i) = _
  rw [div_eq_mul_inv,mul_comm]

/-- Each bilinear shape row is smooth on the chart's domain because its
values on fixed tangent directions are components of the smooth stress row. -/
theorem normalizedShapeRow_smooth (i : Fin k) :
    ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols i)) D.domain := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro t
  let q := D.stress.symm (symmetricSquareProduct X u t)
  have read : ContDiffOn ℝ ∞ (fun z ↦ D.row z q) D.domain :=
    D.rowSmooth.clm_apply contDiffOn_const
  exact ((EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.comp_contDiffOn read).congr
    (fun z hz ↦ (row_component_eq D z hz u t i).symm)

theorem synthesis_pair (z : X) (hz : z ∈ D.domain) (b : V) (v t : X) :
    normalRowSynthesis σ Fc cols z b v t = inner ℝ b (D.row z (D.stress.symm (symmetricSquareProduct X v t))) := by
  rw [normalRowSynthesis_apply,PiLp.inner_apply]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Real.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun t : ℝ ↦ b i*t) (row_component_eq D z hz v t i).symm

/-- Identify the actual Riesz coefficient using its two-slot equation
and the true entry-map lower bound. This identity does not divide a
previously established strain identity by the multiplier. -/
theorem position_eq_inImage (z : X) (hz : z ∈ D.domain)
    (ann : ∀ q ∈ (D.row z).ker, D.forcing z q = 0) (injective : Injective (entry z)) :
    D.position z = inImageNormalDisplacement σ Fc cols (signedForm D) z := by
  let b := (InnerProductSpace.toDual ℝ V).symm (D.coefficient z)
  have tensor : (2:ℝ) • normalRowSynthesis σ Fc cols z b = signedForm D z := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro t
    change 2*normalRowSynthesis σ Fc cols z b v t = signedForm D z v t
    rw [synthesis_pair D z hz,signedForm_apply]
    let q := D.stress.symm (symmetricSquareProduct X v t)
    have read : inner ℝ b (D.row z q) = D.coefficient z (D.row z q) :=
      InnerProductSpace.toDual_symm_apply
    rw [read]
    change 2*((-1/2:ℝ)*metricRowCoefficient (D.metric z) (D.row z) (D.forcing z) (D.row z q)) = -(D.forcing z q)
    rw [D.recovered_of_annihilates hz q ann]
    ring
  have eq : (2:ℝ) • entry z b = bilinearEntries n (signedForm D z) := by
    change (2:ℝ) • bilinearEntries n (normalRowSynthesis σ Fc cols z b) = _
    rw [← map_smul,tensor]
  have member : bilinearEntries n (signedForm D z) ∈ (entry z).range := by
    refine ⟨(2:ℝ) • b,?_⟩
    rw [map_smul,eq]
  have coef : b = inImageNormalCoefficient σ Fc cols (signedForm D) z :=
    halfFrameCoefficient_unique (entry z) (bilinearEntries n (signedForm D z)) injective member eq
  change D.frame z b = ∑ i : Fin k,(inImageNormalCoefficient σ Fc cols (signedForm D) z i) • cols i z
  rw [← coef]
  have basisEq := congrArg (D.frame z) ((EuclideanSpace.basisFun (Fin k) ℝ).sum_repr b)
  simpa only [map_sum,map_smul,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using basisEq.symm

/-- The same grade belongs to every row, to the full localized
material forcing and to the strength-bearing frame. -/
structure SourcePrices (J : ℕ) (v : Pos) where
  upper : ℝ
  lower : ℝ
  forcing : ℝ
  frame : ℝ
  row : Fin k → ℝ
  positive : 0 < lower
  shape : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols i)) D.domain :=
    normalizedShapeRow_smooth D
  classBound : ∀ x ∈ D.domain, entry x ∈ FirstJetClass.firstJets upper lower
  rowJets : ∀ i, WeightedJetBound (J+1) v D.domain (normalizedNormalShapeRow σ Fc (cols i)) (row i)
  forcingJets : WeightedJetBound (J+1) v D.domain (signedForm D) forcing
  frameJets : JetBudget (J+1) v D.domain D.domain D.frame frame

/-- The cost returned by the NB09 in-image operation before taking
the native derivative and before paying the observing chart. -/
def SourcePrices.positionPrice {J : ℕ} {v : Pos} (cost : SourcePrices D J v) : ℝ :=
  2^(J+1)*(2^(J+1)*cost.frame*1)*
    halfCoefficientJetBudget (J+1) cost.lower (‖bilinearEntries n‖*∑ i,cost.row i)
      (‖bilinearEntries n‖*cost.forcing)

theorem id_strength_budget (O : Set X) (J : ℕ) (v : Pos) :
    JetBudget J v O O (fun _ : X ↦ ContinuousLinearMap.id ℝ V) 1 := by
  refine ⟨contDiffOn_const,zero_le_one,?_⟩
  intro t ht z hz
  cases t with
  | zero => simpa [norm_iteratedFDeriv_zero] using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1)
  | succ t =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero t) (ContinuousLinearMap.id ℝ V),Pi.zero_apply,norm_zero,mul_zero]
    exact zero_le_one

/-- The same actually placed global normal field has v-weighted
velocity jets at P/v. Its zeroth source row and forcing row are
included in the NB09 bound. -/
theorem placed_native_velocity {J : ℕ} {v : Pos} (cost : SourcePrices D J v) (P : QuarticMeanField n M)
    (ann : ∀ z ∈ D.domain, ∀ q ∈ (D.row z).ker, D.forcing z q = 0)
    (germ : ∀ z ∈ D.domain, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] D.position) :
    ForcingJet J v D.domain D.domain (fderiv ℝ (P.field ∘ (e.symm : X → M))) (cost.positionPrice D/(v:ℝ)) := by
  let N := inImageNormalDisplacement σ Fc cols (signedForm D)
  let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ V
  have tables := inImage_frame_velocity_selfGram_jetBudgets σ Fc D.frame ident (signedForm D)
    D.openDomain J v cost.upper cost.lower cost.forcing cost.frame 1 cost.row cost.positive
    (normalizedShapeRow_smooth D) (signedForm_smooth D) cost.classBound cost.rowJets cost.forcingJets cost.frameJets
    (id_strength_budget (k := k) D.domain (J+1) v)
  have same (z : X) (hz : z ∈ D.domain) : P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] N :=
    (germ z hz).trans ((D.openDomain.mem_nhds hz).mono fun y hy ↦
      position_eq_inImage D y hy (ann y hy) (UniformPolar.injective_of_lower (entry y) cost.lower cost.positive (cost.classBound y hy).2))
  have place : ContDiffOn ℝ ∞ (P.field ∘ (e.symm : X → M)) D.domain := D.smooth_position.congr
    (fun z hz ↦ (germ z hz).eq_of_nhds)
  have old : JetBudget J v D.domain D.domain (fderiv ℝ N) (cost.positionPrice D/(v:ℝ)) := tables.2.1
  have smoothVel := ((contDiffOn_infty_iff_fderiv_of_isOpen D.openDomain).mp place).2
  refine ⟨smoothVel,smoothVel.of_le (by simp),old.2.1,?_⟩
  intro t ht z hz
  rw [(((same z hz).fderiv (𝕜 := ℝ)).iteratedFDeriv ℝ t).eq_of_nhds]
  exact old.2.2 t ht z hz

/-- Keep the part of the stress covector read by the row, on the same chart
and compact support as the original forcing. -/
def rowPartChart : NormalMeanChart S k F e σ :=
  { D with
    forcing := fun z ↦ D.forcing z - (D.forcing z).comp (metricKernelProjection (D.metric z) (D.row z))
    forcingSmooth := D.forcingSmooth.sub (D.forcingSmooth.clm_comp
      (contDiffOn_metricKernelProjection D.metric D.row D.metricSmooth D.rowSmooth D.positive D.onto))
    vanishes := fun z hz off ↦ by simp [D.vanishes z hz off] }

theorem rowPartChart_annihilates {z : X} (s : S) (hs : s ∈ (D.row z).ker) :
    (rowPartChart D).forcing z s = 0 := by
  change D.forcing z s - D.forcing z (metricKernelProjection (D.metric z) (D.row z) s) = 0
  rw [metricKernelProjection_of_mem _ _ _ hs,sub_self]

theorem rowPartChart_position (z : X) (hz : z ∈ D.domain) :
    (rowPartChart D).position z = D.position z := by
  let R := metricRowRightInverse (D.metric z) (D.row z)
  have fixed (v : V) : metricKernelProjection (D.metric z) (D.row z) (R v) = 0 := by
    change R v - R (D.row z (R v)) = 0
    rw [metricRowRightInverse_rightInverse (D.metric z) (D.positive z hz) (D.row z) (D.onto z hz) v,sub_self]
  have coeff : metricRowCoefficient (D.metric z) (D.row z) ((rowPartChart D).forcing z) =
      metricRowCoefficient (D.metric z) (D.row z) (D.forcing z) := by
    ext v
    change D.forcing z (R v) - D.forcing z (metricKernelProjection (D.metric z) (D.row z) (R v)) = D.forcing z (R v)
    rw [fixed,map_zero,sub_zero]
  exact congrArg (fun c : StrongDual ℝ V ↦ D.frame z ((InnerProductSpace.toDual ℝ V).symm ((-1/2:ℝ) • c))) coeff

/-- The original covector and the metric kernel projection need derivative
prices only on the original compact support. Their composition gives the
signed row-space forcing on the whole solving domain. -/
theorem rowPart_signedForm_jets {N : ℕ} {v : Pos} {A B : ℝ}
    (source : WeightedJetBound N v D.support D.forcing A)
    (projection : WeightedJetBound N v D.support (fun z ↦ metricKernelProjection (D.metric z) (D.row z)) B) :
    WeightedJetBound N v D.domain (signedForm (rowPartChart D))
      (‖normalMeanStressReader D.stress‖*(A+2^N*A*B)) := by
  let kernelProjection := fun z ↦ metricKernelProjection (D.metric z) (D.row z)
  have projectionSmooth : ContDiffOn ℝ ∞ kernelProjection D.domain :=
    contDiffOn_metricKernelProjection D.metric D.row D.metricSmooth D.rowSmooth D.positive D.onto
  have fJet : ForcingJet N v D.domain D.support D.forcing A :=
    ⟨D.forcingSmooth,D.forcingSmooth.of_le (by simp),source⟩
  have pJet : ForcingJet N v D.domain D.support kernelProjection B :=
    ⟨projectionSmooth,projectionSmooth.of_le (by simp),projection⟩
  have composite := ForcingJet.bilinear D.openDomain D.buffered (ContinuousLinearMap.compL ℝ S S ℝ)
    (ContinuousLinearMap.norm_compL_le ℝ S S ℝ) fJet pJet
  have signed : ForcingJet N v D.domain D.support (signedForm (rowPartChart D))
      (‖normalMeanStressReader D.stress‖*(A+2^N*A*B)) :=
    ForcingJet.neg D.openDomain D.buffered (ForcingJet.linear D.openDomain D.buffered
      (normalMeanStressReader D.stress) (ForcingJet.sub D.openDomain D.buffered fJet composite))
  refine ⟨signed.budget.2.1,?_⟩
  intro t ht z hz
  by_cases hit : z ∈ D.support
  · exact signed.budget.2.2 t ht z hit
  · have zero : signedForm (rowPartChart D) =ᶠ[𝓝 z] (0 : X → Form) := by
      filter_upwards [D.openDomain.mem_nhds hz,D.compact.isClosed.isOpen_compl.mem_nhds hit] with y hy off
      change -(normalMeanStressReader D.stress ((rowPartChart D).forcing y)) = 0
      rw [(rowPartChart D).vanishes y hy off,map_zero,neg_zero]
    rw [(zero.iteratedFDeriv ℝ t).eq_of_nhds]
    exact ((ForcingJet.zero (n := n) (V := Form) (N := N) (ell := v) (U := D.domain)
      (Z := D.domain)).budget.2.2 t ht z hz).trans signed.budget.2.1

/-- Pay the velocity of the already placed field even when its original
forcing has a nonzero component on the true kernel. -/
theorem placed_rowPart_native_velocity {J : ℕ} {v : Pos} {upper lower frame A B : ℝ}
    (row : Fin k → ℝ) (positive : 0 < lower)
    (guard : ∀ z ∈ D.domain, entry z ∈ FirstJetClass.firstJets upper lower)
    (rows : ∀ i, WeightedJetBound (J+1) v D.domain (normalizedNormalShapeRow σ Fc (cols i)) (row i))
    (columns : JetBudget (J+1) v D.domain D.domain D.frame frame)
    (source : WeightedJetBound (J+1) v D.support D.forcing A)
    (projection : WeightedJetBound (J+1) v D.support (fun z ↦ metricKernelProjection (D.metric z) (D.row z)) B)
    (P : QuarticMeanField n M)
    (germ : ∀ z ∈ D.domain, P.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] D.position) :
    let fee := ‖normalMeanStressReader D.stress‖*(A+2^(J+1)*A*B)
    ForcingJet J v D.domain D.domain (fderiv ℝ (P.field ∘ (e.symm : X → M)))
      ((2^(J+1)*(2^(J+1)*frame*1)*halfCoefficientJetBudget (J+1) lower
        (‖bilinearEntries n‖*∑ i,row i) (‖bilinearEntries n‖*fee))/(v:ℝ)) := by
  intro fee
  let C := rowPartChart D
  let cost : SourcePrices C J v :=
    { upper := upper, lower := lower, forcing := fee, frame := frame, row := row, positive := positive,
      classBound := guard, rowJets := rows, frameJets := columns,
      forcingJets := rowPart_signedForm_jets D source projection }
  apply placed_native_velocity C cost P (fun z _ s hs ↦ rowPartChart_annihilates D (z := z) s hs)
  intro z hz
  exact (germ z hz).trans ((D.openDomain.mem_nhds hz).mono fun y hy ↦ (rowPartChart_position D y hy).symm)

end RealizedNormalMean

section Material
variable {S₀ : Type} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} (D : NormalMeanChart S₀ k F e σ)

namespace RealizedNormalMean

theorem signedForm_primaryDifference (w : X → StrongDual ℝ S₀) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ w D.domain) (hc : ContDiffOn ℝ ∞ cut D.domain)
    (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0) (z v t : X) :
    signedForm (D.withPrimaryDifference w cut hw hc outside) z v t =
      cut z*w z (D.stress.symm (symmetricSquareProduct X v t)) := by
  change -(-(cut z*w z (D.stress.symm (symmetricSquareProduct X v t)))) = _
  exact neg_neg _

end RealizedNormalMean

/-- Leibniz and the fixed two-slot stress reader charge the uncut
material difference and the actual cutoff at the same native radius. -/
theorem normalMean_cut_difference_budget {N : ℕ} {v : Pos} (w : X → StrongDual ℝ S₀) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ w D.domain) (hc : ContDiffOn ℝ ∞ cut D.domain)
    (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0) {A B : ℝ}
    (mask : WeightedJetBound N v D.domain cut A) (diff : WeightedJetBound N v D.domain w B) :
    WeightedJetBound N v D.domain
      (RealizedNormalMean.signedForm (D.withPrimaryDifference w cut hw hc outside))
      ((2:ℝ)^N*A*(‖normalMeanStressReader D.stress‖*B)) := by
  have left : ForcingJet N v D.domain D.domain cut A := ⟨hc,hc.of_le (by simp),mask⟩
  have right : ForcingJet N v D.domain D.domain w B := ⟨hw,hw.of_le (by simp),diff⟩
  have table := ForcingJet.product D.openDomain Subset.rfl left
    (ForcingJet.linear D.openDomain Subset.rfl (normalMeanStressReader D.stress) right)
  have same : RealizedNormalMean.signedForm (D.withPrimaryDifference w cut hw hc outside) =
      fun z ↦ cut z • (normalMeanStressReader D.stress) (w z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro t
    exact RealizedNormalMean.signedForm_primaryDifference D w cut hw hc outside z u t
  rw [same]
  exact table.budget.2

/-- Construct the NB09 receipt without supplying the signed two-slot
forcing as an independent table. The price records the genuine source
cut, stress reader and uncut difference at order J+1. -/
def normalMeanSourcePrices_of_primaryDifference {J : ℕ} {v : Pos}
    (w : X → StrongDual ℝ S₀) (cut : X → ℝ) (hw : ContDiffOn ℝ ∞ w D.domain)
    (hc : ContDiffOn ℝ ∞ cut D.domain) (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0)
    (upper lower A B frame : ℝ) (row : Fin k → ℝ) (positive : 0 < lower)
    (shape : ∀ i : Fin k, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ (F ∘ (e.symm : X → M))
      (fun x ↦ D.frame x (EuclideanSpace.single i 1))) D.domain := RealizedNormalMean.normalizedShapeRow_smooth D)
    (guard : ∀ z ∈ D.domain, normalRowEntryMap σ (F ∘ (e.symm : X → M))
      (fun i x ↦ D.frame x (EuclideanSpace.single i 1)) z ∈ FirstJetClass.firstJets upper lower)
    (rows : ∀ i : Fin k, WeightedJetBound (J+1) v D.domain (normalizedNormalShapeRow σ
      (F ∘ (e.symm : X → M)) (fun x ↦ D.frame x (EuclideanSpace.single i 1))) (row i))
    (mask : WeightedJetBound (J+1) v D.domain cut A)
    (difference : WeightedJetBound (J+1) v D.domain w B)
    (columns : JetBudget (J+1) v D.domain D.domain D.frame frame) :
    RealizedNormalMean.SourcePrices (D.withPrimaryDifference w cut hw hc outside) J v where
  upper := upper
  lower := lower
  forcing := (2:ℝ)^(J+1)*A*(‖normalMeanStressReader D.stress‖*B)
  frame := frame
  row := row
  positive := positive
  shape := RealizedNormalMean.normalizedShapeRow_smooth D
  classBound := guard
  rowJets := rows
  forcingJets := normalMean_cut_difference_budget D w cut hw hc outside mask difference
  frameJets := columns

end Material

section ActualSource
variable {S₀ : Type} [NormedAddCommGroup S₀] [NormedSpace ℝ S₀] [FiniteDimensional ℝ S₀]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ} (D : NormalMeanChart S₀ k F e σ)
variable {Ω : Type*} [MeasurableSpace Ω] [T2Space M]

/-- One invocation of the original primary-mean placement supplies
its support, global strain, and the native derivative estimates for
every order at which its original material sources have been paid. -/
theorem exists_continuousPrimaryMean_with_native_velocity
    (chart : e ∈ IsManifold.maximalAtlas IM ∞ M) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hσ : σ ≠ 0)
    (A : (z : D.domain) → PhysicalMeanCover D z.1 z.2 Ω) (primary : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (a : ℕ) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ (D.materialMeanDifference A primary T C a) D.domain)
    (hc : ContDiffOn ℝ ∞ cut D.domain) (outside : ∀ z ∈ D.domain, z ∉ D.support → cut z = 0) :
    let w := D.materialMeanDifference A primary T C a
    let H := D.withPrimaryDifference w cut hw hc outside
    let row := fun u t z ↦ -(cut z*w z (D.stress.symm (symmetricSquareProduct X u t)))
    ∃ V₀ : QuarticMeanField n M, tsupport V₀.field ⊆ e.symm '' D.support ∧
      (∀ z ∈ D.domain, V₀.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] H.position) ∧
      NormalMeanReading F e σ V₀ D.domain row ∧
      (∀ z ∈ D.domain, ∀ u t : X, quarticPacketComponent e u t (linearStrain (I := IM) σ F V₀.field) z =
        row u t z) ∧
      ∀ (J : ℕ) (v : Pos) (cost : RealizedNormalMean.SourcePrices H J v),
        ForcingJet J v D.domain D.domain (fderiv ℝ (V₀.field ∘ (e.symm : X → M))) (cost.positionPrice H/(v:ℝ)) := by
  intro w H row
  obtain ⟨V₀,supp,germ,reading,strain⟩ :=
    D.exists_placed_continuousPrimaryMean chart smooth hσ A primary T C a cut hw hc outside
  refine ⟨V₀,supp,germ,reading,strain,?_⟩
  intro J v cost
  apply RealizedNormalMean.placed_native_velocity H cost V₀ _ germ
  intro z hz q hq
  change -(cut z*D.materialMeanDifference A primary T C a z q) = 0
  rw [D.materialMeanDifference_kills_kernel A primary T C a z hz q hq,mul_zero,neg_zero]

end ActualSource

section Observation
variable {κ ι : Type*} [Fintype ι] [DecidableEq κ] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ ι n M

/-- Same chart transition tariff as for every actually installed
nonzero mode. It is fixed from the finite atlas before the summands. -/
def normalMeanChartPrice (L : Site) (J : ℕ) : ℝ≥0 :=
  returnedVelocityChartPrice (L.atlas.returnedVelocityTransition L.window L.closed L.inside J) J

/-- All positive derivatives of the placed field are zero off its
closed physical body, including at unrelated observation charts. -/
theorem placedNormalMean_zero_off (L : Site) (V₀ : QuarticMeanField n M) (b : ι)
    (z : X) (hz : z ∈ L.obs b) (off : (L.chart b).symm z ∉ tsupport V₀.field) (t : ℕ) :
    iteratedFDeriv ℝ (t+1) (V₀.field ∘ ((L.chart b).symm : X → M)) z = 0 := by
  let ob := L.chart b
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
  have zero : V₀.field ∘ (ob.symm : X → M) =ᶠ[𝓝 z] fun _ : X ↦ (0:Y) :=
    (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target))
  rw [(zero.iteratedFDeriv ℝ (t+1)).eq_of_nhds,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero t) (0:Y),Pi.zero_apply]

/-- Transport dV as a covector with ambient values once. At an
observation outside this summand's physical support, use its zero
germ. The owner may differ for every summand and observer. -/
theorem placedNormalMean_observed {J : ℕ} {v : Pos} (L : Site) (owner : ι)
    (D : NormalMeanChart S k L.G (L.chart owner) L.slope) (V₀ : QuarticMeanField n M)
    (hv : (v:ℝ) ≤ 1) (inWindow : (L.chart owner).symm '' D.support ⊆ L.window owner)
    (supp : tsupport V₀.field ⊆ (L.chart owner).symm '' D.support) {p : ℝ}
    (native : ForcingJet J v D.domain D.domain (fderiv ℝ (V₀.field ∘ ((L.chart owner).symm : X → M))) p)
    (b : ι) (z : X) (hz : z ∈ L.obs b) (t : ℕ) (ht : t ≤ J) :
    (v:ℝ)^t*‖iteratedFDeriv ℝ (t+1) (V₀.field ∘ ((L.chart b).symm : X → M)) z‖ ≤
      (normalMeanChartPrice L J:ℝ)*p := by
  let e := L.chart owner
  let ob := L.chart b
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
  by_cases hit : ob.symm z ∈ e.symm '' D.support
  · obtain ⟨x,hx,same⟩ := hit
    have xd := D.buffered hx
    have xt := D.inside xd
    have hs : ob.symm z ∈ e.source := same ▸ e.map_target xt
    let R := (e : M → X) ∘ (ob.symm : X → M)
    have rx : R z = x := by change e (ob.symm z) = x; rw [← same]; exact e.right_inv xt
    let U := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
    have opU : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have reg : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn
      (nativeChart_mem_maximalAtlas (L.atlas.smoothChart owner) _ _) (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
    let O := U ∩ R ⁻¹' D.domain
    have openO : IsOpen O := reg.continuousOn.isOpen_inter_preimage opU D.openDomain
    have mem : z ∈ O := ⟨⟨target,hs⟩,rx.symm ▸ xd⟩
    let old := V₀.field ∘ (e.symm : X → M)
    let T := L.atlas.returnedVelocityTransition L.window L.closed L.inside J
    have transition := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside J
    have transported := native.velocity_pullback hv openO D.openDomain mem R (reg.mono Set.inter_subset_left)
      (show MapsTo R O D.domain from fun y hy ↦ hy.2) mem.2 T (by exact_mod_cast transition.1)
      (fun k hk hk' ↦ transition.2 L.center L.scale L.smallScale owner b z hz (inWindow ⟨x,hx,same⟩) k hk (by omega))
    have deriv : EqOn (fderiv ℝ (V₀.field ∘ (ob.symm : X → M)))
        (fun y ↦ (fderiv ℝ old (R y)).comp (fderiv ℝ R y)) O := by
      intro y hy
      have loc : V₀.field ∘ (ob.symm : X → M) =ᶠ[𝓝 y] old ∘ R :=
        (openO.mem_nhds hy).mono fun u hu ↦ by simp only [old,R,Function.comp_apply,e.left_inv hu.1.2]
      have smooth := V₀.smooth.contMDiffAt.comp (R y) (contMDiffAt_symm_of_mem_maximalAtlas
        (nativeChart_mem_maximalAtlas (L.atlas.smoothChart owner) _ _) (D.inside hy.2))
      exact loc.fderiv_eq.trans (fderiv_comp y (smooth.contDiffAt.differentiableAt (by simp))
        ((reg.contDiffAt (opU.mem_nhds hy.1)).differentiableAt (by simp)))
    have bound := (transported.congr openO (Set.singleton_subset_iff.2 mem) deriv).budget.2.2 t ht z (by simp)
    rw [norm_iteratedFDeriv_fderiv] at bound
    exact bound
  · have off : ob.symm z ∉ tsupport V₀.field := fun h ↦ hit (supp h)
    rw [placedNormalMean_zero_off L V₀ b z hz off t,norm_zero,mul_zero]
    exact mul_nonneg (normalMeanChartPrice L J).2 native.budget.2.1

end Observation

section Rates

/-- Summing the source position prices at the coarse radius consumes
one half-power of the finer residual scale when taking the velocity.
For degree one the position exponent is -1, and for degree two it is
-5/2. All chart tariffs belong in the sum before division. -/
theorem normalMean_source_prices_pay {ι : Type*} [Fintype ι] (rate : ForcingSeedRate) (degree : ℕ)
    {h δ v τ : ℝ} (hh : 0 < h) (hd : 0 < δ) (hv : 0 < v) (wider : Real.sqrt δ ≤ v)
    (p : ι → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (cost : ∑ i,p i ≤ (rate.coefficient:ℝ)*h^(-(rate.loss:ℝ)*τ)*δ^((1-3*(degree:ℝ))/2)) :
    rate.Pays h δ τ degree (∑ i,p i/v) := by
  have base := rate.value_nonneg hh.le hd.le τ degree
  have exponent : (1-3*(degree:ℝ))/2 = -3*(degree:ℝ)/2 + 1/2 := by ring
  have identity : (rate.coefficient:ℝ)*h^(-(rate.loss:ℝ)*τ)*δ^((1-3*(degree:ℝ))/2) =
      rate.value h δ τ degree*Real.sqrt δ := by
    rw [exponent,Real.rpow_add hd,Real.sqrt_eq_rpow]
    unfold ForcingSeedRate.value
    ring
  refine ⟨Finset.sum_nonneg (fun i _ ↦ div_nonneg (nonneg _) hv.le),?_⟩
  rw [← Finset.sum_div]
  exact (div_le_iff₀ hv).2 (cost.trans (identity.le.trans (mul_le_mul_of_nonneg_left wider base)))

end Rates

section Grid
variable {κ ι J₀ A₀ B₀ : Type*} {q : ℕ} [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup A₀] [InnerProductSpace ℝ A₀] [FiniteDimensional ℝ A₀]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [Fintype J₀] [DecidableEq J₀]
  [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ ι n M
variable (j : A₀ ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J₀ ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis J₀ ℝ B₀) (site : MixedPhysicalSite κ ι n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
  (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
local notation "L" => site.withMaterialPhases phase wave
local notation "Q" => rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m
local notation "P" => nativeGridFeedbackParameters (κ := κ) (ι := ι) (q := q) (M := M) j β basis r m
  (fun i : Fin 3 ↦ (rawRates i).buffered) Q (nativeGridCountRate ι n)
local notation "τ" => (P.β+P.η)
local notation "grade" => quarticFeedbackBase m (nativeGridFeedbackDepth n r)
local notation "v₀" => (⟨Real.sqrt (site.amplitude^(blockExponent r)),
  Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)

/-- A closed geometric body can be priced before evaluating the
global field built from it. In particular an empty body costs zero
at every observation regardless of its declared row prices. -/
noncomputable def normalMeanOccupiedPrice (body : Set M) (x : M) (p : ℝ) : ℝ := by
  classical
  exact if x ∈ body then p else 0

/-- Discharge the slow-mean field of the existing stage with finite
NB09 source prices. Each summand keeps its true owner, rank, support,
global field and native position germ. The sole scalar budget is on
rows, material differences and strength-bearing frames before taking
the derivative. -/
theorem materialGridMeanJets_of_normalSources (i : Fin 3) {count : ℕ} (means : Fin count → QuarticMeanField n M)
    (owner : Fin count → ι) (rank : Fin count → ℕ)
    (D : ∀ u, NormalMeanChart S (rank u) L.G (L.chart (owner u)) L.slope)
    (width : site.exponent = blockExponent r+2*P.β)
    (window : ∀ u, (L.chart (owner u)).symm '' (D u).support ⊆ L.window (owner u))
    (supp : ∀ u, tsupport (means u).field ⊆ (L.chart (owner u)).symm '' (D u).support)
    (ann : ∀ u z, z ∈ (D u).domain → ∀ x ∈ ((D u).row z).ker, (D u).forcing z x = 0)
    (germ : ∀ u z, z ∈ (D u).domain → (means u).field ∘ ((L.chart (owner u)).symm : X → M) =ᶠ[𝓝 z] (D u).position)
    (raw : ∀ (l : Fin 2), l.castSucc = i → ∀ u, RealizedNormalMean.SourcePrices (D u) (grade i+2) v₀)
    (total : ∀ (l : Fin 2) (hl : l.castSucc = i) (b : ι) (z : X), z ∈ L.obs b →
      ∑ u,normalMeanOccupiedPrice ((L.chart (owner u)).symm '' (D u).support) ((L.chart b).symm z)
        ((normalMeanChartPrice L (grade i+2):ℝ)*(raw l hl u).positionPrice (D u)) ≤
        ((rawCost.mean l).coefficient:ℝ)*site.amplitude^(-((rawCost.mean l).loss:ℝ)*τ)*
          L.δ^((1-3*((l.val+1:ℕ):ℝ))/2)) :
    MaterialGridMeanJets (q := q) j β basis site phase wave r m rawRates rawCost i means := by
  classical
  intro l hl b z hz
  let cost := raw l hl
  let tar : ℝ := normalMeanChartPrice L (grade i+2)
  let body := fun u ↦ (L.chart (owner u)).symm '' (D u).support
  let x := (L.chart b).symm z
  let p := fun u ↦ normalMeanOccupiedPrice (body u) x (tar*(cost u).positionPrice (D u))
  have table (u) := RealizedNormalMean.placed_native_velocity (D u) (cost u) (means u) (ann u) (germ u)
  have pv : 0 < (v₀:ℝ) := v₀.property
  have ppos (u) : 0 ≤ p u := by
    have num : 0 ≤ (cost u).positionPrice (D u) := by
      have hp := (table u).budget.2.1
      have out := (le_div_iff₀ pv).1 hp
      simpa only [zero_mul] using out
    by_cases hit : x ∈ body u
    · simpa only [p,normalMeanOccupiedPrice,if_pos hit] using mul_nonneg (normalMeanChartPrice L (grade i+2)).2 num
    · simp only [p,normalMeanOccupiedPrice,if_neg hit,le_rfl]
  have hd : 0 < L.δ := Real.rpow_pos_of_pos site.positive _
  have wider : Real.sqrt L.δ ≤ (v₀:ℝ) := by
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    change blockExponent r ≤ site.exponent
    rw [width]
    linarith only [P.beta_pos]
  have hsmall : (v₀:ℝ) ≤ 1 := by
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le)).trans (by norm_num)
  refine ⟨fun u ↦ p u/(v₀:ℝ),normalMean_source_prices_pay _ (l.val+1) site.positive hd pv wider p ppos (total l hl b z hz),?_⟩
  intro u t ht
  by_cases hit : x ∈ body u
  · have jet := placedNormalMean_observed L (owner u) (D u) (means u) hsmall (window u) (supp u) (table u) b z hz t ht
    exact jet.trans_eq (by simp only [p,normalMeanOccupiedPrice,if_pos hit,tar]; ring)
  · have off : (L.chart b).symm z ∉ tsupport (means u).field := fun h ↦ hit (supp u h)
    rw [placedNormalMean_zero_off L (means u) b z hz off t,norm_zero,mul_zero]
    simp only [p,normalMeanOccupiedPrice,if_neg hit,zero_div,le_rfl]

end Grid

#print axioms RealizedNormalMean.rowPartChart_annihilates
#print axioms RealizedNormalMean.rowPartChart_position
#print axioms RealizedNormalMean.rowPart_signedForm_jets
#print axioms RealizedNormalMean.placed_rowPart_native_velocity

end CriticalEmbedding.Convergence
end
