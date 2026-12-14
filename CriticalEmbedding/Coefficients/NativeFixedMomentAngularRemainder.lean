import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Endpoint.AngularTaylorCubature
import CriticalEmbedding.Endpoint.AngularGaussianSourceRows

/-! Mixed material derivatives and the angular Taylor remainder of the same original moment rule. -/

noncomputable section
open Set Function Filter CriticalEmbedding.Convergence.Smoothing
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

section OriginalAngularMaterialPrices

open Endpoint MeasureTheory Metric

variable {Space Angle : Type} {Host Output : Type*}
  [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [NormedAddCommGroup Angle] [NormedSpace ℝ Angle]
  [NormedAddCommGroup Host] [NormedSpace ℝ Host]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output]

/-- The outer raw family pays the angular order. The material map is
differentiated only through the stated observer order. -/
theorem original_frozen_angular_composite_price
    (raw : Host×Angle → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host)
    (z : Space) (a : Angle) (angularOrder materialOrder : ℕ)
    {scale fee hostFee : ℝ} (positive : 0 < scale) (one : 1≤hostFee)
    (outer : ∀ l≤materialOrder,
      ‖iteratedFDeriv ℝ (angularOrder+l) raw (host z,a)‖≤fee)
    (inner : ∀ l,1≤l→l≤materialOrder→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    scale^materialOrder * ‖iteratedFDeriv ℝ materialOrder
      (fun x => originalOffsetDifferential raw angularOrder (host x,a)) z‖ ≤
        (materialOrder.factorial:ℝ)*fee*hostFee^materialOrder := by
  let differentiated := originalOffsetDifferential raw angularOrder
  let section₁ := fun p : Host => differentiated (p,a)
  have smoothDifferentiated : ContDiff ℝ ∞ differentiated :=
    originalOffsetDifferential_regular raw regular angularOrder
  have smoothSection : ContDiff ℝ ∞ section₁ :=
    smoothDifferentiated.comp (contDiff_id.prodMk contDiff_const)
  have sectionPrice (l : ℕ) (hl : l≤materialOrder) :
      ‖iteratedFDeriv ℝ l section₁ (host z)‖≤fee := by
    let inclusion := ContinuousLinearMap.inl ℝ Host Angle
    have normInclusion : ‖inclusion‖≤1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simp [inclusion])
    have affine (p : Host) : ((0:Host),a)+inclusion p=(p,a) := by simp [inclusion]
    have identity := material_affine_slice_jet differentiated smoothDifferentiated
      ((0:Host),a) inclusion (host z) l
    simp only [affine] at identity
    change ‖iteratedFDeriv ℝ l (fun p => differentiated (p,a)) (host z)‖≤fee
    rw [identity]
    have restrict := (iteratedFDeriv ℝ l differentiated (host z,a)).norm_compContinuousLinearMap_le
      (fun _ : Fin l => inclusion)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at restrict
    exact (restrict.trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) normInclusion))).trans
        ((originalOffsetDifferential_bound raw regular angularOrder l (host z,a)).trans (outer l hl))
  exact ground_composite_jet section₁ host z materialOrder materialOrder le_rfl
    smoothSection smooth positive one sectionPrice inner

/-- The original material observer jet as a function of the independent
angular variable. No angle or positive moment weight is differentiated
in the material variable. -/
def originalMaterialAngularJet (raw : Host×Angle → Output) (host : Space → Host)
    (z : Space) (order : ℕ) (a : Angle) : Space [×order]→L[ℝ] Output :=
  iteratedFDeriv ℝ order (fun x => raw (host x,a)) z

theorem originalMaterialAngularJet_smooth
    (raw : Host×Angle → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host) (z : Space) (order : ℕ) :
    ContDiff ℝ ∞ (originalMaterialAngularJet raw host z order) := by
  let swapped : Angle×Space → Output := fun p => raw (host p.2,p.1)
  have reg : ContDiff ℝ ∞ swapped :=
    regular.comp ((smooth.comp contDiff_snd).prodMk contDiff_fst)
  exact (originalOffsetDifferential_regular swapped reg order).comp
    (contDiff_id.prodMk contDiff_const)


/-- Angular differentiation and the material observer jet commute with
their full operator norms. Only the outer family sees the sum of orders;
the host is charged through materialOrder alone. -/
theorem original_mixed_angular_material_jet_price
    (raw : Host×Angle → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host)
    (z : Space) (a : Angle) (angularOrder materialOrder : ℕ)
    {scale fee hostFee : ℝ} (positive : 0 < scale) (one : 1≤hostFee)
    (outer : ∀ l≤materialOrder,
      ‖iteratedFDeriv ℝ (angularOrder+l) raw (host z,a)‖≤fee)
    (inner : ∀ l,1≤l→l≤materialOrder→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    scale^materialOrder * ‖iteratedFDeriv ℝ angularOrder
      (originalMaterialAngularJet raw host z materialOrder) a‖ ≤
        (materialOrder.factorial:ℝ)*fee*hostFee^materialOrder := by
  let section₁ : Space → Angle [×angularOrder]→L[ℝ] Output :=
    fun x => originalOffsetDifferential raw angularOrder (host x,a)
  have regSection : ContDiff ℝ ∞ section₁ :=
    (originalOffsetDifferential_regular raw regular angularOrder).comp
      (smooth.prodMk contDiff_const)
  let swapped : Angle×Space → Output := fun p => raw (host p.2,p.1)
  have regSwapped : ContDiff ℝ ∞ swapped :=
    regular.comp ((smooth.comp contDiff_snd).prodMk contDiff_fst)
  have exchange (directions : Fin angularOrder → Angle) :
      iteratedFDeriv ℝ angularOrder (originalMaterialAngularJet raw host z materialOrder) a directions =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin angularOrder => Angle) Output directions).compContinuousMultilinearMap (iteratedFDeriv ℝ materialOrder section₁ z) := by
    have commute := (frozen_material_offset_exchange swapped regSwapped
      a z angularOrder materialOrder directions).symm
    let evaluation := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin angularOrder => Angle) Output directions
    change iteratedFDeriv ℝ angularOrder (originalMaterialAngularJet raw host z materialOrder) a directions =
      iteratedFDeriv ℝ materialOrder (evaluation ∘ section₁) z at commute
    exact commute.trans (evaluation.iteratedFDeriv_comp_left regSection.contDiffAt
      (i:=materialOrder) (by simp))
  have feeNonnegative : 0≤fee := (norm_nonneg _).trans (outer 0 (Nat.zero_le _))
  have hostNonnegative : 0≤hostFee := zero_le_one.trans one
  have scaleNonnegative : 0≤scale^materialOrder := pow_nonneg positive.le _
  have paid := original_frozen_angular_composite_price raw regular host smooth z a
    angularOrder materialOrder positive one outer inner
  have scaleNorm :
      scale^materialOrder * ‖iteratedFDeriv ℝ angularOrder
        (originalMaterialAngularJet raw host z materialOrder) a‖ =
      ‖scale^materialOrder • iteratedFDeriv ℝ angularOrder
        (originalMaterialAngularJet raw host z materialOrder) a‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg scaleNonnegative]
  rw [scaleNorm]
  apply ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) feeNonnegative) (pow_nonneg hostNonnegative _))
  intro directions
  rw [ContinuousMultilinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg scaleNonnegative,exchange]
  let evaluation := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin angularOrder => Angle) Output directions
  have evalNorm : ‖evaluation‖≤∏i,‖directions i‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg (fun _ _=>norm_nonneg _))
    intro T
    change ‖T directions‖≤(∏i,‖directions i‖)*‖T‖
    simpa only [mul_comm] using T.le_opNorm directions
  have read := (evaluation.norm_compContinuousMultilinearMap_le
    (iteratedFDeriv ℝ materialOrder section₁ z)).trans
      (mul_le_mul_of_nonneg_right evalNorm (norm_nonneg _))
  calc
    _ ≤ scale^materialOrder*((∏i,‖directions i‖)*‖iteratedFDeriv ℝ materialOrder section₁ z‖) :=
      mul_le_mul_of_nonneg_left read scaleNonnegative
    _ = (scale^materialOrder*‖iteratedFDeriv ℝ materialOrder section₁ z‖)*(∏i,‖directions i‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Finset.prod_nonneg (fun _ _=>norm_nonneg _))

end OriginalAngularMaterialPrices


section OriginalFixedMomentAngularRemainder

open Endpoint MeasureTheory Metric

variable {Space Index : Type} {Host Output Θ : Type*}
  [NormedAddCommGroup Space] [NormedSpace ℝ Space] [Fintype Index]
  [NormedAddCommGroup Host] [NormedSpace ℝ Host]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output] [CompleteSpace Output]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [CompactSpace Θ]
  {μ : Measure Θ} [IsProbabilityMeasure μ]

/-- The actual positive moment rule controls the complete material
observer tensor. Its high angular precision uses derivatives of the
outer raw family; the host retains its original material-order budget.
The price is independent of the number and positions of the nodes. -/
theorem original_fixed_moment_angular_remainder
    {degree nodes : ℕ} {coordinates : Θ → Index → ℝ}
    (rule : PositiveMomentRule μ
      (polynomialMoments (polynomialMomentExponent (σ:=Index) degree) coordinates) nodes)
    (continuousCoordinates : Continuous coordinates)
    (raw : Host×EuclideanSpace ℝ Index → Output) (regular : ContDiff ℝ ∞ raw)
    (host : Space → Host) (smooth : ContDiff ℝ ∞ host)
    (z : Space) (a : EuclideanSpace ℝ Index) (materialOrder : ℕ)
    {scale fee hostFee radius size : ℝ} (positive : 0 < scale) (one : 1≤hostFee)
    (nonnegative : 0≤fee) (radiusNonnegative : 0≤radius)
    (sizeBound : ∀ θ,‖angularVector coordinates θ‖≤size)
    (outer : ∀ θ,∀ t∈Icc (0:ℝ) 1,∀ l≤materialOrder,
      ‖iteratedFDeriv ℝ (degree+1+l) raw
        (host z,a+t • (radius • angularVector coordinates θ))‖≤fee)
    (inner : ∀ l,1≤l→l≤materialOrder→scale^l*‖iteratedFDeriv ℝ l host z‖≤hostFee) :
    let key := fun θ => a+radius • angularVector coordinates θ
    scale^materialOrder *
      ‖(∑ i,rule.weight i • originalMaterialAngularJet raw host z materialOrder (key (rule.node i)))-
        ∫ θ,originalMaterialAngularJet raw host z materialOrder (key θ) ∂μ‖ ≤
      (2*(materialOrder.factorial:ℝ)*fee*hostFee^materialOrder*size^(degree+1)/(degree.factorial:ℝ))*
        radius^(degree+1) := by
  intro key
  let jet := originalMaterialAngularJet raw host z materialOrder
  let field := fun p : EuclideanSpace ℝ Index => scale^materialOrder • jet p
  let price := (materialOrder.factorial:ℝ)*fee*hostFee^materialOrder
  have jetSmooth : ContDiff ℝ ∞ jet :=
    originalMaterialAngularJet_smooth raw regular host smooth z materialOrder
  have fieldSmooth : ContDiff ℝ ∞ field := jetSmooth.const_smul _
  have hostNonnegative : 0≤hostFee := zero_le_one.trans one
  have priceNonnegative : 0≤price := by dsimp only [price]; positivity
  have scaleNonnegative : 0≤scale^materialOrder := pow_nonneg positive.le _
  have derivative (θ : Θ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (degree+1) field
        (a+t • (radius • angularVector coordinates θ))‖≤price := by
    rw [iteratedFDeriv_const_smul_apply' (jetSmooth.contDiffAt.of_le (by simp)),
      norm_smul,Real.norm_eq_abs,abs_of_nonneg scaleNonnegative]
    exact original_mixed_angular_material_jet_price raw regular host smooth z
      (a+t • (radius • angularVector coordinates θ)) (degree+1) materialOrder
      positive one (outer θ t ht) inner
  have finite : (∑ i,rule.weight i • field (key (rule.node i))) =
      scale^materialOrder • ∑ i,rule.weight i • jet (key (rule.node i)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
  have integral : (∫ θ,field (key θ) ∂μ) =
      scale^materialOrder • ∫ θ,jet (key θ) ∂μ := integral_smul _ _
  have result := rule.angular_taylor_error continuousCoordinates field
    (fieldSmooth.of_le (by simp)) a radius size price radiusNonnegative priceNonnegative sizeBound derivative
  rw [finite,integral,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg scaleNonnegative] at result
  exact result.trans_eq (by dsimp only [price]; rw [mul_pow]; ring)

end OriginalFixedMomentAngularRemainder


#print axioms original_frozen_angular_composite_price
#print axioms originalMaterialAngularJet_smooth
#print axioms original_mixed_angular_material_jet_price
#print axioms original_fixed_moment_angular_remainder

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
