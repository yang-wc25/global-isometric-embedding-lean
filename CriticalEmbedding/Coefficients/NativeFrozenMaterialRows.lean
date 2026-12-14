import CriticalEmbedding.Convergence.Smoothing.FrozenProjectionPrice
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import GlobalEmbedding.Offline.LocalKernelGain
import GlobalEmbedding.Offline.LocalSmoothingEstimates
import GlobalEmbedding.Offline.FixedSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Frozen material rows and scale-normalized projection estimates. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle Manifold
open MeasureTheory
open scoped MeasureTheory
open CriticalEmbedding.Installation
open Endpoint Convergence NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open CriticalEmbedding.ThirdBatch06

set_option synthInstance.maxHeartbeats 280000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

/- Resolve the real Hessian spaces once, before taking operator and jet norms. -/
section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

section FrozenProjectionPrice

open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.FirstJetClass
  CriticalEmbedding.Installation.NativeAccelerationJets GlobalEmbedding.NormalPolar

private theorem budget_frozen_column {n₁ p₁ J : ℕ} (v : {s:ℝ // 0 < s}) {Ω B : Set (E n₁)}
    (opened : IsOpen Ω) (inside : B ⊆ Ω) (P : E n₁ → E p₁ →L[ℝ] E p₁)
    (u : E p₁) {C : ℝ} (price : JetBudget J v Ω B P C) :
    JetBudget J v Ω B (fun z => P z u) (‖u‖*C) := by
  refine ⟨price.1.clm_apply contDiffOn_const,mul_nonneg (norm_nonneg _) price.2.1,?_⟩
  intro k hk x hx
  have lift := norm_iteratedFDeriv_clm_apply_const (c:=u)
    (price.1.contDiffAt (opened.mem_nhds (inside hx))) (by exact_mod_cast hk : (k:ℕ∞ω)≤J)
  calc
    _ ≤ (v:ℝ)^k*(‖u‖*‖iteratedFDeriv ℝ k P x‖) := mul_le_mul_of_nonneg_left lift (pow_nonneg v.property.le _)
    _ = ‖u‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k P x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (price.2.2 k hk x hx) (norm_nonneg _)

/-- The projected frozen column sees the normalized ambient Hessian. The
curvature input concerns the original map in orders 2 through J+2 and
retains the normalization by sigma. -/
theorem frozen_normal_shape_row_budget {n₁ p₁ J : ℕ} {Ω B : Set (E n₁)}
    (opened : IsOpen Ω) (inside : B⊆Ω) (v : {s : ℝ // 0 < s}) (σ : ℝ)
    (F : E n₁ → E p₁) (sf : ContDiffOn ℝ ∞ F Ω) (u : E p₁) {C H : ℝ} (hH : 0≤H)
    (projector : JetBudget J v Ω B (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) C)
    (curvature : ∀ k≤J,∀ z∈B,(v:ℝ)^k*(|σ⁻¹| *‖iteratedFDeriv ℝ (k+2) F z‖)≤H) :
    JetBudget J v Ω B (NewBatch09.normalizedNormalShapeRow σ F
      (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection u)) (2^J*(‖u‖*C)*H) := by
  let ν := fun z => (firstJetNormal (fderiv ℝ F z)).starProjection u
  let hess := fderiv ℝ (fderiv ℝ F)
  have first := sf.fderiv_of_isOpen opened (m:=∞) (by simp)
  have second : ContDiffOn ℝ ∞ hess Ω := first.fderiv_of_isOpen opened (m:=∞) (by simp)
  have hessian : JetBudget J v Ω B ((σ⁻¹) • hess) H := by
    refine ⟨(second.const_smul σ⁻¹).of_le (by simp),hH,?_⟩
    intro k hk z hz
    have differentiable : ContDiffAt ℝ k hess z :=
      (second.contDiffAt (opened.mem_nhds (inside hz))).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply differentiable,norm_smul,Real.norm_eq_abs]
    simpa only [hess,norm_iteratedFDeriv_fderiv] using curvature k hk z hz
  have normal (z : E n₁) (_ : z∈Ω) : ν z ∈ firstJetNormal (fderiv ℝ F z) := by
    exact (firstJetNormal (fderiv ℝ F z)).starProjection_apply_mem u
  let pair := NewBatch09.normalHessianPair (X:=E n₁) (H:=E p₁)
  have small := NewBatch09.norm_normalHessianPair_le_one (X := E n₁) (H := E p₁)
  have product := JetBudget.bilinear opened inside pair small
    (budget_frozen_column v opened inside _ u projector) hessian
  have eq : EqOn (NewBatch09.normalizedNormalShapeRow σ F ν)
      (fun z => pair (ν z) (((σ⁻¹) • hess) z)) Ω := by
    intro z hz
    rw [NewBatch09.normalizedNormalShapeRow_eqOn_hessian σ F ν normal hz]
    exact ((pair (ν z)).map_smul (σ⁻¹) (hess z)).symm
  refine ⟨product.1.congr eq,product.2.1,?_⟩
  intro k hk x hx
  rw [((eq.eventuallyEq_of_mem (opened.mem_nhds (inside hx))).iteratedFDeriv ℝ k).eq_of_nhds]
  exact product.2.2 k hk x hx

/-- Insert one actual form into its named Euclidean output coordinate.
This fixed map depends on the prescribed stress coordinates and the output
label, independently of the material map, the width, or the frozen frame. -/
def materialRowInsertion {n₁ q₁ : ℕ} {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n₁)) (i : Fin q₁) :
    (E n₁ →L[ℝ] E n₁ →L[ℝ] ℝ) →L[ℝ] S →L[ℝ] E q₁ :=
  (ContinuousLinearMap.compL ℝ S ℝ (E q₁)
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ i))).comp
    (CriticalEmbedding.Convergence.integerFeedbackStressRead tensor)

/-- Realize and price the reference row used in the affine normal-mean
chart. The same frozen output map supplies every named column; the curvature
fee is for the actual normalized Hessian of the material map. -/
theorem exists_frozen_material_row_budget {n₁ p₁ q₁ : ℕ} {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n₁)) (J : ℕ) (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    ∃ C>0,∀ (v : {s:ℝ // 0 < s}) (Ω B : Set (E n₁)) (op : IsOpen Ω) (inside : B⊆Ω)
      (F : E n₁ → E p₁), ContDiffOn ℝ ∞ F Ω → (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,∀ t:E n₁,a*‖t‖≤‖fderiv ℝ F z t‖) → WeightedJetBound J v B (fderiv ℝ F) P →
      ∀ (σ H : ℝ), 0≤H → (∀ k≤J,∀ z∈B,(v:ℝ)^k*(|σ⁻¹| *‖iteratedFDeriv ℝ (k+2) F z‖)≤H) →
      ∀ (U : E q₁ →L[ℝ] E p₁) (G : ℝ), ‖U‖ ≤ G →
      let ref := fun z => (firstJetNormal (fderiv ℝ F z)).starProjection.comp U
      let id₀ := fun _ : E n₁ => ContinuousLinearMap.id ℝ (E q₁)
      let R := 2^J*(G*C)*H
      (∀ i,JetBudget J v Ω B (NewBatch09.normalizedNormalShapeRow σ F
        (CriticalEmbedding.Convergence.physicalShapeColumns ref id₀ i)) R) ∧
        WeightedJetBound J v B (CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor σ F ref id₀)
          (∑ i:Fin q₁,‖materialRowInsertion tensor i‖*R) := by
  classical
  obtain ⟨C,hC,buy⟩ := exists_weighted_frozen_projection_price n₁ p₁ J a P ha hP
  refine ⟨C,hC,?_⟩
  intro v Ω B op inside F smooth inject lower slopes σ H hH curvature U G frameCost ref id₀ R
  let row := CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor σ F ref id₀
  let forms := fun i => NewBatch09.normalizedNormalShapeRow σ F
    (CriticalEmbedding.Convergence.physicalShapeColumns ref id₀ i)
  let emit := fun i : Fin q₁ => materialRowInsertion tensor i
  have price := buy v Ω B op inside F smooth inject lower slopes
  have costs (i : Fin q₁) : JetBudget J v Ω B (forms i) R := by
    let unit := EuclideanSpace.basisFun (Fin q₁) ℝ i
    have hu : ‖U unit‖ ≤ G := by
      have n : ‖unit‖=1 := (EuclideanSpace.basisFun (Fin q₁) ℝ).norm_eq_one i
      exact ((U.le_opNorm unit).trans_eq (by rw [n,mul_one])).trans frameCost
    have paid := frozen_normal_shape_row_budget op inside v σ F smooth (U unit) hH price curvature
    have idForms : forms i=NewBatch09.normalizedNormalShapeRow σ F
        (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection (U unit)) := by
      simp only [forms,CriticalEmbedding.Convergence.physicalShapeColumns,ref,id₀,unit,
        EuclideanSpace.basisFun_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
      all_goals rfl
    rw [idForms]
    exact paid.le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu hC.le) (by positivity)) hH)
  refine ⟨costs,?_⟩
  have assemble : row = fun z => ∑ i,emit i (forms i z) := by
    funext z
    apply ContinuousLinearMap.ext
    intro t
    calc
      row z t = ∑ i,(row z t) i • EuclideanSpace.basisFun (Fin q₁) ℝ i := by
        simpa only [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin q₁) ℝ).sum_repr (row z t)).symm
      _ = _ := by
        rw [ContinuousLinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rfl
  change WeightedJetBound J v B row _
  rw [assemble]
  have hR : 0≤R := by
    dsimp [R]; exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg ((norm_nonneg _).trans frameCost) hC.le)) hH
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (emit i).opNorm_nonneg hR),?_⟩
  intro k hk x hx
  have hk' : (k:ℕ∞ω) ≤ J := by exact_mod_cast hk
  let f := fun i : Fin q₁ => (emit i) ∘ (forms i)
  have sf (i : Fin q₁) : ContDiffOn ℝ J (f i) Ω := (emit i).contDiff.comp_contDiffOn (costs i).1
  have jet (i : Fin q₁) : (v:ℝ)^k*‖iteratedFDeriv ℝ k (f i) x‖ ≤ ‖emit i‖*R := by
    have post := (emit i).norm_iteratedFDeriv_comp_left
      ((costs i).1.contDiffAt (op.mem_nhds (inside hx))) hk'
    calc
      _ ≤ (v:ℝ)^k*(‖emit i‖*‖iteratedFDeriv ℝ k (forms i) x‖) :=
        mul_le_mul_of_nonneg_left post (pow_nonneg v.property.le _)
      _ = ‖emit i‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k (forms i) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((costs i).2.2 k hk x hx) (emit i).opNorm_nonneg
  have sum := NewBatch08.weighted_finset_sum_jet_le Finset.univ op.uniqueDiffOn (inside hx) f
    (fun i _ => (sf i x (inside hx)).of_le hk') v.property.le (fun i => ‖emit i‖*R)
    (fun i _ => by simpa only [iteratedFDerivWithin_of_isOpen k op (inside hx)] using jet i)
  rw [iteratedFDerivWithin_of_isOpen k op (inside hx)] at sum
  exact sum

/-- The reference-row price in the affine calibration is paid from the
actual first derivative and normalized higher derivatives of F. The
isomorphism of stress coordinates, every native output label, and the
original observation set are preserved. -/
theorem exists_calibrated_material_row_price {n₁ p₁ q₁ : ℕ} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (E n₁)) (J : ℕ) (a P : ℝ) (ha : 0<a) (hP : 0≤P) :
    let I := max 1 J
    ∃ C>0,∀ (v : {s:ℝ // 0 < s}) (Ω B : Set (E n₁)) (op : IsOpen Ω) (inside : B⊆Ω)
      (F : E n₁→E p₁), ContDiffOn ℝ ∞ F Ω → (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,∀ t:E n₁,a*‖t‖≤‖fderiv ℝ F z t‖) → WeightedJetBound I v B (fderiv ℝ F) P →
      ∀ (σ H : ℝ), 0≤H → (∀ k≤I,∀ z∈B,(v:ℝ)^k*(|σ⁻¹| *‖iteratedFDeriv ℝ (k+2) F z‖)≤H) →
      ∀ (U : E q₁→L[ℝ]E p₁) (G : ℝ), ‖U‖≤G →
      let ref := fun z => (firstJetNormal (fderiv ℝ F z)).starProjection.comp U
      let id₀ := fun _ : E n₁ => ContinuousLinearMap.id ℝ (E q₁)
      let full := CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor σ F ref id₀
      let R := ∑ i:Fin q₁,‖materialRowInsertion tensor i‖*(2^I*(G*C)*H)
      ∀ (y : E n₁), y∈B → B⊆Metric.closedBall y (v:ℝ) →
      ∀ (metric : S≃L[ℝ] StrongDual ℝ S) (K : ℝ), FullMetricRowJetPrice metric J K (full y) →
      ∀ (measured : E n₁→S→L[ℝ] E q₁) (M : ℝ), (v:ℝ)*‖fderiv ℝ measured y‖≤M →
      ∀ L : E n₁→L[ℝ] E q₁→L[ℝ] E q₁,
      fderiv ℝ (fun z => (ContinuousLinearMap.id ℝ (E q₁)+L (z-y)).comp (full z)) y=fderiv ℝ measured y →
      WeightedJetBound J v B (fun z => (ContinuousLinearMap.id ℝ (E q₁)+L (z-y)).comp (full z))
        ((1+((J:ℝ)+1)*((M+R)*K))*R) := by
  intro I
  obtain ⟨C,hC,raw⟩ := exists_frozen_material_row_budget (p₁:=p₁) (q₁:=q₁) tensor I a P ha hP
  refine ⟨C,hC,?_⟩
  intro v Ω B op inside F sF inject lower slopes σ H hH curves U G cap ref id₀ full R
    y hy window metric K early measured M measuredJet L calibrated
  have original := (raw v Ω B op inside F sF inject lower slopes σ H hH curves U G cap).2
  have sA := sF.fderiv_of_isOpen op (m:=∞) (by simp)
  have sP : ContDiffOn ℝ ∞ (fun z => (firstJetNormal (fderiv ℝ F z)).starProjection) Ω :=
    smooth_normed_frame_normal_projection (fderiv ℝ F) sA inject
  have sRef : ContDiffOn ℝ ∞ ref Ω := sP.clm_comp contDiffOn_const
  have smooth : ContDiffOn ℝ ∞ full Ω := by
    apply CriticalEmbedding.Convergence.physicalMaterialShapeRow_smooth
    intro i
    apply contDiffOn_infty.mpr
    intro k
    let u := EuclideanSpace.single i (1:ℝ)
    have su : ContDiffOn ℝ ∞ (fun z => ref z u) Ω := sRef.clm_apply contDiffOn_const
    apply NewBatch09.contDiffOn_normalizedNormalShapeRow σ F _ op k (sF.of_le (by simp))
    · exact su.of_le (by simp)
    · intro z _
      exact (firstJetNormal (fderiv ℝ F z)).starProjection_apply_mem (U u)
  exact (weighted_calibrated_row_of_measured_jet metric full measured y L op smooth v J hy
    inside window original early measuredJet calibrated).2


/-- Only the positive jets of the frozen normal projection are needed
to offset a possibly large zeroth normalized Hessian. Enlarge the width
of the first-array estimate by the factor `1+H₀` before applying the
projection estimate. This pays that factor in each positive derivative. -/
theorem exists_scaled_normal_projection_jets (n₁ p₁ J:ℕ) (a P:ℝ) (ha:0<a) :
    ∃ C>0,∀ (v:{u:ℝ // 0<u}) (Ω B:Set (E n₁)) (op:IsOpen Ω) (inside:B⊆Ω)
      (F:E n₁→E p₁), ContDiffOn ℝ ∞ F Ω → (∀ z∈Ω,Injective (fderiv ℝ F z)) →
      (∀ z∈B,fderiv ℝ F z∈FirstJetClass.firstJets P a) →
      ∀ (μ H₀ H₁:ℝ),0<μ → ∀ h₀:0≤H₀,0≤H₁ →
      (v:ℝ)*μ*max H₀ H₁*(1+H₀)^J≤1 →
      (∀ z∈B,μ⁻¹*‖iteratedFDeriv ℝ 2 F z‖≤H₀) →
      (∀ k,0<k → k≤J → ∀ z∈B,(v:ℝ)^k*(μ⁻¹*‖iteratedFDeriv ℝ (k+2) F z‖)≤H₁) →
      JetBudget J ⟨(v:ℝ)*(1+H₀),mul_pos v.property (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right h₀))⟩
        Ω B (fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection) C := by
  obtain ⟨C,positive,buy⟩:=exists_weighted_frozen_projection_price n₁ p₁ J a (max P 1) ha
    (zero_le_one.trans (le_max_right _ _))
  refine ⟨C,positive,?_⟩
  intro v Ω B op inside F sf inj cls μ H₀ H₁ hμ h₀ h₁ small zero high
  let g:=1+H₀
  have hg:1≤g:=le_add_of_nonneg_right h₀
  let w:{u:ℝ // 0<u}:=⟨(v:ℝ)*g,mul_pos v.property (zero_lt_one.trans_le hg)⟩
  apply buy w Ω B op inside F sf inj (fun z hz=>(cls z hz).2)
  refine ⟨zero_le_one.trans (le_max_right _ _),?_⟩
  intro k hk z hz
  cases k with
  | zero =>
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using ((cls z hz).1.trans (le_max_left P 1))
  | succ i =>
    have curvature:(v:ℝ)^i*(μ⁻¹*‖iteratedFDeriv ℝ (i+2) F z‖)≤max H₀ H₁:=by
      cases i with
      | zero => simpa only [pow_zero,one_mul] using ((zero z hz).trans (le_max_left H₀ H₁))
      | succ i => exact (high _ (Nat.succ_pos _) (by omega) z hz).trans (le_max_right H₀ H₁)
    have gain:(v:ℝ)^i*‖iteratedFDeriv ℝ (i+2) F z‖≤μ*max H₀ H₁:=by
      have bound:=mul_le_mul_of_nonneg_left curvature hμ.le
      calc
        _=(μ*μ⁻¹)*((v:ℝ)^i*‖iteratedFDeriv ℝ (i+2) F z‖):=by rw [mul_inv_cancel₀ hμ.ne',one_mul]
        _=μ*((v:ℝ)^i*(μ⁻¹*‖iteratedFDeriv ℝ (i+2) F z‖)):=by ring
        _≤_:=bound
    rw [norm_iteratedFDeriv_fderiv]
    change ((v:ℝ)*g)^(i+1)*‖iteratedFDeriv ℝ (i+2) F z‖≤max P 1
    calc
      _=g^(i+1)*(v:ℝ)*((v:ℝ)^i*‖iteratedFDeriv ℝ (i+2) F z‖):=by rw [mul_pow,pow_succ (v:ℝ) i];ring
      _≤g^J*(v:ℝ)*(μ*max H₀ H₁):=mul_le_mul
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hk) v.property.le) gain
        (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _))
        (mul_nonneg (pow_nonneg (zero_le_one.trans hg) _) v.property.le)
      _≤1:=by dsimp only [g]; linarith only [small,show (1+H₀)^J*(v:ℝ)*(μ*max H₀ H₁)=(v:ℝ)*μ*max H₀ H₁*(1+H₀)^J by ring]
      _≤_:=le_max_right _ _

/-- The amplitude cap for the projection is available after the held
profile price and before the final amplitude and the single base choice. -/
theorem normalized_projection_amplitude_cap (J:ℕ) (H₀ H₁:ℝ) (h₀:0≤H₀) (h₁:0≤H₁) :
    ∃ cap>0,∀ v∈Ioc (0:ℝ) 1,∀ ratio∈Ioc (0:ℝ) 1,∀ A∈Ioo (0:ℝ) cap,
        v*(A*ratio)*max H₀ H₁*(1+H₀)^J≤1 := by
  let b:=max H₀ H₁*(1+H₀)^J
  have hb:0≤b:=mul_nonneg (h₀.trans (le_max_left _ _)) (pow_nonneg (by linarith) _)
  refine ⟨(1+b)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro v hv ratio hr A hA
  have small:A*(1+b)≤1:=(le_div_iff₀ (by linarith : 0<1+b)).mp (by simpa only [one_div] using hA.2.le)
  have shrink:v*(A*ratio)≤A:=(mul_le_of_le_one_left (mul_nonneg hA.1.le hr.1.le) hv.2).trans
      (mul_le_of_le_one_right hA.1.le hr.2)
  calc
    _=v*(A*ratio)*b:=by dsimp only [b];ring
    _≤A*b:=mul_le_mul_of_nonneg_right shrink hb
    _≤1:=by nlinarith [hA.1]


/-- Every positive jet of one actual normal shape row has a price
independent of the zeroth ambient Hessian once the preceding amplitude
cap has been paid. The binomial term containing that Hessian always
differentiates the frozen normal at least once. -/
theorem frozen_normal_positive_shape_jets {n₁ p₁ J:ℕ} (v:{r:ℝ // 0<r}) {Ω B:Set (E n₁)}
    (op:IsOpen Ω) (inside:B⊆Ω) (F:E n₁→E p₁) (sf:ContDiffOn ℝ ∞ F Ω)
    (μ H₀ H₁ C:ℝ) (hμ:0<μ) (h₀:0≤H₀) (h₁:0≤H₁)
    (proj:JetBudget J ⟨(v:ℝ)*(1+H₀),mul_pos v.property (by linarith)⟩ Ω B
      (fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection) C)
    (zero:∀ z∈B,μ⁻¹*‖iteratedFDeriv ℝ 2 F z‖≤H₀)
    (high:∀ k,0<k → k≤J → ∀ z∈B,(v:ℝ)^k*(μ⁻¹*‖iteratedFDeriv ℝ (k+2) F z‖)≤H₁)
    (u:E p₁) : ∀ k,0<k → k≤J → ∀ x∈B,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (NewBatch09.normalizedNormalShapeRow μ F
        (fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection u)) x‖≤(2:ℝ)^J*(‖u‖*C)*max H₁ 1 := by
  let g:=1+H₀
  have hg:1≤g:=le_add_of_nonneg_right h₀
  let w:{r:ℝ // 0<r}:=⟨(v:ℝ)*g,mul_pos v.property (zero_lt_one.trans_le hg)⟩
  let ν:=fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection u
  let hess:=fderiv ℝ (fderiv ℝ F)
  let H:=μ⁻¹ • hess
  let pair:=NewBatch09.normalHessianPair (X:=E n₁) (H:=E p₁)
  let R:=‖u‖*C
  have r0:0≤R:=mul_nonneg (norm_nonneg _) proj.2.1
  have sn:=budget_frozen_column w op inside _ u proj
  have sh:ContDiffOn ℝ ∞ hess Ω:=(sf.fderiv_of_isOpen op (m:=∞) (by simp)).fderiv_of_isOpen op (m:=∞) (by simp)
  have sh' : ContDiffOn ℝ ∞ H Ω:=sh.const_smul μ⁻¹
  have contract := NewBatch09.norm_normalHessianPair_le_one (X := E n₁) (H := E p₁)
  have same : EqOn (NewBatch09.normalizedNormalShapeRow μ F ν) (fun z=>pair (ν z) (H z)) Ω:=by
    intro z hz
    rw [NewBatch09.normalizedNormalShapeRow_eqOn_hessian μ F ν
      (fun p _=>(firstJetNormal (fderiv ℝ F p)).starProjection_apply_mem u) hz]
    exact ((pair (ν z)).map_smul μ⁻¹ (hess z)).symm
  intro k positive hk x hx
  have xo:=inside hx
  have njet (i:ℕ) (hi:i≤k):g^i*((v:ℝ)^i*‖iteratedFDeriv ℝ i ν x‖)≤R:=by
    have bound:=sn.2.2 i (hi.trans hk) x hx
    change ((v:ℝ)*g)^i*‖iteratedFDeriv ℝ i ν x‖≤R at bound
    rw [mul_pow] at bound
    calc
      _=(v:ℝ)^i*g^i*‖iteratedFDeriv ℝ i ν x‖:=by ring
      _≤_:=bound
  have curvature (i:ℕ):‖iteratedFDeriv ℝ i H x‖=μ⁻¹*‖iteratedFDeriv ℝ (i+2) F x‖:=by
    have reg:ContDiffAt ℝ i hess x:=(sh.contDiffAt (op.mem_nhds xo)).of_le (by simp)
    rw [show H=μ⁻¹ • hess from rfl,iteratedFDeriv_const_smul_apply reg,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hμ)]
    simp only [hess,norm_iteratedFDeriv_fderiv]
  have terms (i:ℕ) (hi:i≤k) :
      ((v:ℝ)^i*‖iteratedFDeriv ℝ i ν x‖)*((v:ℝ)^(k-i)*‖iteratedFDeriv ℝ (k-i) H x‖)≤R*max H₁ 1:=by
    let d:=(v:ℝ)^i*‖iteratedFDeriv ℝ i ν x‖
    have d0:0≤d:=mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)
    have dg:g^i*d≤R:=njet i hi
    have gd:1≤g^i:=one_le_pow₀ hg
    by_cases last:i=k
    · subst i
      rw [Nat.sub_self,pow_zero,one_mul,curvature]
      have large:H₀≤g^k:=(le_add_of_nonneg_left zero_le_one : H₀≤g).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hg (show 1≤k from positive))
      calc
        _≤d*H₀:=mul_le_mul_of_nonneg_left (zero x hx) d0
        _≤d*g^k:=mul_le_mul_of_nonneg_left large d0
        _≤R:=by simpa only [mul_comm] using dg
        _≤_:=le_mul_of_one_le_right r0 (le_max_right _ _)
    · have wherePos:0<k-i:=by omega
      rw [curvature]
      have dsmall:d≤R:=(le_mul_of_one_le_left d0 gd).trans dg
      exact mul_le_mul dsmall ((high _ wherePos (by omega) x hx).trans (le_max_left _ _))
        (mul_nonneg (pow_nonneg v.property.le _) (mul_nonneg (inv_nonneg.mpr hμ.le) (norm_nonneg _))) r0
  have product:=pair.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one sn.1
    (sh'.of_le (by simp : (J:ℕ∞ω)≤∞)) op.uniqueDiffOn xo (by exact_mod_cast hk : (k:ℕ∞ω)≤J) contract
  simp only [iteratedFDerivWithin_of_isOpen _ op xo] at product
  rw [((same.eventuallyEq_of_mem (op.mem_nhds xo)).iteratedFDeriv ℝ k).eq_of_nhds]
  calc
    _≤(v:ℝ)^k*∑ i∈Finset.range (k+1),(k.choose i:ℝ)*‖iteratedFDeriv ℝ i ν x‖*
        ‖iteratedFDeriv ℝ (k-i) H x‖:=mul_le_mul_of_nonneg_left product (pow_nonneg v.property.le _)
    _≤∑ i∈Finset.range (k+1),(k.choose i:ℝ)*(R*max H₁ 1):=by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have ik:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have power:(v:ℝ)^k=(v:ℝ)^i*(v:ℝ)^(k-i):=by rw [←pow_add,show i+(k-i)=k by omega]
      rw [power]
      calc
        _=(k.choose i:ℝ)*(((v:ℝ)^i*‖iteratedFDeriv ℝ i ν x‖)*((v:ℝ)^(k-i)*‖iteratedFDeriv ℝ (k-i) H x‖)):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (terms i ik) (by positivity)
    _=(2:ℝ)^k*(R*max H₁ 1):=by
      rw [←Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose k
    _≤_:=by
      rw [mul_assoc ((2:ℝ)^J)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk)
        (mul_nonneg r0 (h₁.trans (le_max_left _ _)))


/-- Assemble the positive-order estimate in every named output slot of
the same material row. The zeroth-order cost is the actual measured
row at the center and is not used in this estimate. -/
theorem frozen_material_positive_jets {n₁ p₁ q₁ J:ℕ} {S:Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (tensor:S≃ₗ[ℝ]SymmetricSquare (E n₁)) (v:{r:ℝ // 0<r}) {Ω B:Set (E n₁)}
    (op:IsOpen Ω) (inside:B⊆Ω) (F:E n₁→E p₁) (sf:ContDiffOn ℝ ∞ F Ω)
    (μ H₀ H₁ C:ℝ) (hμ:0<μ) (h₀:0≤H₀) (h₁:0≤H₁)
    (proj:JetBudget J ⟨(v:ℝ)*(1+H₀),mul_pos v.property (by linarith)⟩ Ω B
      (fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection) C)
    (zero:∀ z∈B,μ⁻¹*‖iteratedFDeriv ℝ 2 F z‖≤H₀)
    (high:∀ k,0<k → k≤J → ∀ z∈B,(v:ℝ)^k*(μ⁻¹*‖iteratedFDeriv ℝ (k+2) F z‖)≤H₁)
    (U:E q₁→L[ℝ] E p₁) (G:ℝ) (frame:‖U‖≤G) :
    let V:=fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection.comp U
    let row:=CriticalEmbedding.Convergence.physicalMaterialShapeRow tensor μ F V
      (fun _=>ContinuousLinearMap.id ℝ (E q₁))
    let fee:=(2:ℝ)^J*(G*C)*max H₁ 1
    ∀ k,0<k → k≤J → ∀ x∈B,(v:ℝ)^k*‖iteratedFDeriv ℝ k row x‖≤
      ∑ i:Fin q₁,‖materialRowInsertion tensor i‖*fee := by
  classical
  intro V row fee k positive hk x hx
  let id₀:=fun _:E n₁=>ContinuousLinearMap.id ℝ (E q₁)
  let forms:=fun i=>NewBatch09.normalizedNormalShapeRow μ F (CriticalEmbedding.Convergence.physicalShapeColumns V id₀ i)
  let emit:=fun i:Fin q₁=>materialRowInsertion tensor i
  let f:=fun i:Fin q₁=>(emit i) ∘ (forms i)
  have same (i:Fin q₁):forms i=NewBatch09.normalizedNormalShapeRow μ F
      (fun z=>(firstJetNormal (fderiv ℝ F z)).starProjection (U (EuclideanSpace.basisFun (Fin q₁) ℝ i))):=by
    simp only [forms,CriticalEmbedding.Convergence.physicalShapeColumns,V,id₀,EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    all_goals rfl
  have sm (i:Fin q₁):ContDiffOn ℝ J (forms i) Ω:=by
    rw [same i]
    apply NewBatch09.contDiffOn_normalizedNormalShapeRow μ F _ op J (sf.of_le (by simp))
    · exact proj.1.clm_apply contDiffOn_const
    · exact fun z _=>(firstJetNormal (fderiv ℝ F z)).starProjection_apply_mem _
  have assembled:row=fun z=>∑ i,f i z:=by
    funext z
    apply ContinuousLinearMap.ext
    intro t
    calc
      row z t=∑ i,(row z t) i • EuclideanSpace.basisFun (Fin q₁) ℝ i:=by
        simpa only [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin q₁) ℝ).sum_repr (row z t)).symm
      _=_:=by rw [ContinuousLinearMap.sum_apply];apply Finset.sum_congr rfl;intro i hi;rfl
  have sl (i:Fin q₁):(v:ℝ)^k*‖iteratedFDeriv ℝ k (forms i) x‖≤fee:=by
    rw [same]
    let unit:=EuclideanSpace.basisFun (Fin q₁) ℝ i
    have u0:‖unit‖=1:=(EuclideanSpace.basisFun (Fin q₁) ℝ).norm_eq_one i
    have ub:‖U unit‖≤G:=((U.le_opNorm unit).trans_eq (by rw [u0,mul_one])).trans frame
    exact (frozen_normal_positive_shape_jets v op inside F sf μ H₀ H₁ C hμ h₀ h₁ proj zero high
      (U unit) k positive hk x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ub proj.2.1) (by positivity))
        (h₁.trans (le_max_left _ _)))
  have ord:(k:ℕ∞ω)≤J:=by exact_mod_cast hk
  have jet (i:Fin q₁):(v:ℝ)^k*‖iteratedFDeriv ℝ k (f i) x‖≤‖emit i‖*fee:=by
    have bound:=(emit i).norm_iteratedFDeriv_comp_left ((sm i).contDiffAt (op.mem_nhds (inside hx))) ord
    calc
      _≤(v:ℝ)^k*(‖emit i‖*‖iteratedFDeriv ℝ k (forms i) x‖):=mul_le_mul_of_nonneg_left bound (pow_nonneg v.property.le _)
      _=‖emit i‖*((v:ℝ)^k*‖iteratedFDeriv ℝ k (forms i) x‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (sl i) (emit i).opNorm_nonneg
  have sum:=NewBatch08.weighted_finset_sum_jet_le Finset.univ op.uniqueDiffOn (inside hx) f
    (fun i _=>(((emit i).contDiff.comp_contDiffOn (sm i)) x (inside hx)).of_le ord) v.property.le
    (fun i=>‖emit i‖*fee) (fun i _=>by simpa only [iteratedFDerivWithin_of_isOpen k op (inside hx)] using jet i)
  rw [assembled]
  rw [iteratedFDerivWithin_of_isOpen k op (inside hx)] at sum
  exact sum

end FrozenProjectionPrice

#print axioms frozen_normal_shape_row_budget
#print axioms exists_frozen_material_row_budget
#print axioms exists_calibrated_material_row_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
