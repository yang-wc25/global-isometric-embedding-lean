import CriticalEmbedding.Endpoint.PhysicalSiteSummation
import CriticalEmbedding.Endpoint.WhitenedPrimaryCutoff

/-!
# Metric variation of the reconstructed finite primary field

All covectors in a sum belong to one material chart. The center weight
is a constant in the observation variable. Each observation cutoff
acts on its own covector before the linear normal reconstruction.
The derivative is taken at zero along the actual sum of positions.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical InnerProductSpace NNReal Matrix ComplexOrder
namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing PrimaryGaussianTransport CriticalEmbedding.Phase1
open CriticalEmbedding.Installation CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
@[reducible] private local instance sumChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance sumChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))
variable {n k : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Qn" => E k
local notation "Ix" => Fin n → ℤ
local notation "Pos" => {r : ℝ // 0<r}
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

section Linearity
variable {«ι» : Type*} [Fintype «ι»]

/-- The center multiplier is constant in the Levi-Civita derivative. -/
theorem homogeneousStress_constant_multiple (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (a : ℝ) (f : X → X) (x : X) (reg : DifferentiableAt ℝ f x) :
    homogeneousStress j G (fun y => a • f y) x=a • homogeneousStress j G f x := by
  rw [homogeneousStress_cutoff j G (fun _ => a) f (differentiableAt_const a) reg]
  simp [cutoffStress]


/-- The same center amplitude multiplies the whole first-order
covariant tensor, including its connection term. -/
theorem homogeneousStress_weighted_sum (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y)
    (a : «ι» → ℝ) (f : «ι» → X → X) (x : X) (reg : ∀ i,DifferentiableAt ℝ (f i) x) :
    homogeneousStress j G (fun y => ∑ i,a i • f i y) x=
      ∑ i,a i • homogeneousStress j G (f i) x := by
  rw [homogeneousStress_finset_sum j G Finset.univ (fun i y => a i • f i y) x
    (fun i _ => (reg i).const_smul (a i))]
  exact Finset.sum_congr rfl (fun i _ => homogeneousStress_constant_multiple j G _ _ x (reg i))

theorem reconstructedCoefficient_weighted_sum (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ) (G : X → Y)
    (frame : X → Qn →L[ℝ] Y) (strength : X → Qn →L[ℝ] Qn)
    (a : «ι» → ℝ) (f : «ι» → X → X) (x : X) (reg : ∀ i,DifferentiableAt ℝ (f i) x) :
    reconstructedCoefficient j σ G (fun y => ∑ i,a i • f i y) frame strength x=
      ∑ i,a i • reconstructedCoefficient j σ G (f i) frame strength x := by
  unfold reconstructedCoefficient
  rw [homogeneousStress_weighted_sum j G a f x reg]
  ext v
  simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]

/-- Reconstruction uses just one Gram right inverse and one normal
frame at the observer. Independent choices of normal lift at individual
sites would not give this identity. -/
theorem reconstructedPosition_weighted_sum (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ) (G : X → Y)
    (frame : X → Qn →L[ℝ] Y) (strength : X → Qn →L[ℝ] Qn)
    (a : «ι» → ℝ) (f : «ι» → X → X) (x : X) (reg : ∀ i,DifferentiableAt ℝ (f i) x) :
    reconstructedPosition j σ G (fun y => ∑ i,a i • f i y) frame strength x=
      ∑ i,a i • reconstructedPosition j σ G (f i) frame strength x := by
  unfold reconstructedPosition
  rw [reconstructedCoefficient_weighted_sum j σ G frame strength a f x reg]
  simp only [Finset.smul_sum,map_sum,map_smul,smul_add,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]

/-- The derivative of the induced metric at amplitude zero on a
weighted position sum. Both differential slots come from that sum. -/
theorem metricVariation_weighted_sum (G : X → Y) (a : «ι» → ℝ) (p : «ι» → X → Y)
    (u w x : X) (g : DifferentiableAt ℝ G x) (reg : ∀ i,DifferentiableAt ℝ (p i) x) :
    primaryMetricVariation G (fun y => ∑ i,a i • p i y) u w x=
      ∑ i,a i*primaryMetricVariation G (p i) u w x := by
  let Z := fun y => ∑ i,a i • p i y
  have dZ : DifferentiableAt ℝ Z x := DifferentiableAt.fun_sum (fun i _ => (reg i).const_smul (a i))
  have derivZ := (increments_inducedMetric_hasDerivAt G Z x u w g dZ).deriv
  have one (i : «ι») : primaryMetricVariation G (p i) u w x=
      inner ℝ (fderiv ℝ G x u) (fderiv ℝ (p i) x w)+inner ℝ (fderiv ℝ (p i) x u) (fderiv ℝ G x w) :=
    (increments_inducedMetric_hasDerivAt G (p i) x u w g (reg i)).deriv
  change primaryMetricVariation G Z u w x=_ at derivZ
  rw [derivZ]
  have jet : fderiv ℝ Z x=∑ i,a i • fderiv ℝ (p i) x :=
    (HasFDerivAt.fun_sum (fun i _ => (reg i).hasFDerivAt.const_smul (a i))).fderiv
  simp only [jet,one,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_add,Finset.sum_add_distrib]

/-- The first variation also supplies smoothness on the common buffer
from the two original maps. -/
theorem primaryMetricVariation_smoothOn (G p : X → Y) (O : Set X) (op : IsOpen O)
    (g : ContDiffOn ℝ ∞ G O) (reg : ContDiffOn ℝ ∞ p O) (u w : X) :
    ContDiffOn ℝ ∞ (primaryMetricVariation G p u w) O := by
  have dG := g.fderiv_of_isOpen op (m:=∞) (by simp)
  have dp := reg.fderiv_of_isOpen op (m:=∞) (by simp)
  have full := ((dG.clm_apply (g:=fun _ => u) contDiffOn_const).inner ℝ
    (dp.clm_apply (g:=fun _ => w) contDiffOn_const)).add
    ((dp.clm_apply (g:=fun _ => u) contDiffOn_const).inner ℝ (dG.clm_apply (g:=fun _ => w) contDiffOn_const))
  apply full.congr
  intro x hx
  exact (increments_inducedMetric_hasDerivAt G p x u w ((g.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((reg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))).deriv

theorem metricVariation_eq_of_position_germ (G p q : X → Y) (u w x : X)
    (same : p=ᶠ[𝓝 x] q) (g : DifferentiableAt ℝ G x) (dp : DifferentiableAt ℝ p x) :
    primaryMetricVariation G p u w x=primaryMetricVariation G q u w x := by
  have dq := dp.congr_of_eventuallyEq same.symm
  have read := (increments_inducedMetric_hasDerivAt G p x u w g dp).deriv
  have other := (increments_inducedMetric_hasDerivAt G q x u w g dq).deriv
  change primaryMetricVariation G p u w x=_ at read
  change primaryMetricVariation G q u w x=_ at other
  rw [read,other,same.fderiv_eq]

end Linearity

section Sample
variable {Θ V : Type*} [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {sites : Finset (Fin n → ℤ)} {N : ℕ}
namespace PhysicalSiteSampling
variable (R : PhysicalSiteSampling Θ V sites N)

/-- One product index refers literally to a physical center and its
positive corrected angular slot. -/
abbrev Slot (sites : Finset (Fin n → ℤ)) (N : ℕ) := ↥sites × Fin N

theorem field_slots {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (p : Slot sites N → X → B) :
    R.field r d χ t (fun i a => p (i,a))=
      fun y => ∑ l : Slot sites N,R.amplitude r d χ t l.1 l.2 • p l y := by
  funext y
  simp only [field,Fintype.sum_prod_type]

theorem field_smoothOn {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (p : Slot sites N → X → B) (O : Set X)
    (reg : ∀ l,ContDiffOn ℝ ∞ (p l) O) :
    ContDiffOn ℝ ∞ (R.field r d χ t (fun i a => p (i,a))) O := by
  rw [R.field_slots]
  exact ContDiffOn.sum (s := Finset.univ) (fun i _ => (reg i).const_smul (R.amplitude r d χ t i.1 i.2))

/-- Three identities for the same field on the common chart. Smoothness
of each original cut covector gives equality of the reconstructed germs. -/
theorem metric_reading_of_covector_sum (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nonzero : σ≠0)
    (G : X → Y) (frame : X → Qn →L[ℝ] Y) (strength : X → Qn →L[ℝ] Qn)
    (O : Set X) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ a : Qn,frame y (strength y a)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (r d : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (f : Slot sites N → X → X)
    (reg : ∀ i,ContDiffOn ℝ ∞ (f i) O) :
    let Z := R.field r d χ t (fun i a => f (i,a))
    let P := fun i => reconstructedPosition j σ G (f i) frame strength
    let V₀ := reconstructedPosition j σ G Z frame strength
    EqOn (homogeneousStress j G Z) (R.field r d χ t (fun i a => homogeneousStress j G (f (i,a)))) O ∧
      EqOn V₀ (R.field r d χ t (fun i a => P (i,a))) O ∧
      ∀ u w,EqOn (primaryMetricVariation G V₀ u w)
        (R.field r d χ t (fun i a => primaryMetricVariation G (P (i,a)) u w)) O := by
  intro Z P V₀
  let weight (i : Slot sites N) := R.amplitude r d χ t i.1 i.2
  have dg (x) (hx : x∈O) := (phys.regular x hx).differentiableAt (by simp)
  have dp (i) : ContDiffOn ℝ ∞ (P i) O :=
    (original_primary_metric_projection j σ α nonzero G (f i) frame strength op phys imm
      (reg i) hf hs normal).1
  have cov (i) (x) (hx : x∈O) := ((reg i).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have positions : EqOn V₀ (R.field r d χ t (fun i a => P (i,a))) O := by
    intro x hx
    change reconstructedPosition j σ G (R.field r d χ t (fun i a => f (i,a))) frame strength x=_
    rw [R.field_slots r d χ t f,R.field_slots r d χ t P]
    exact reconstructedPosition_weighted_sum j σ G frame strength weight f x (fun i => cov i x hx)
  refine ⟨?_,positions,?_⟩
  · intro x hx
    change homogeneousStress j G (R.field r d χ t (fun i a => f (i,a))) x=_
    rw [R.field_slots r d χ t f,R.field_slots r d χ t (fun l => homogeneousStress j G (f l))]
    exact homogeneousStress_weighted_sum j G weight f x (fun i => cov i x hx)
  · intro u w x hx
    have same := positions.eventuallyEq_of_mem (op.mem_nhds hx)
    have full := R.field_smoothOn r d χ t P O dp
    have regular := (full.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    rw [←metricVariation_eq_of_position_germ G _ _ u w x same.symm (dg x hx) regular]
    rw [R.field_slots r d χ t P,R.field_slots r d χ t (fun l => primaryMetricVariation G (P l) u w)]
    exact metricVariation_weighted_sum G weight P u w x (dg x hx)
      (fun i => ((dp i).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))

/-- Native jets from different basis buffers can be read on the same
underlying material chart when the summands are smooth on that chart.
Only the sample singleton is transported between windows. -/
theorem same_patch_metric_jet (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nonzero : σ≠0)
    (G : X → Y) (frame : X → Qn →L[ℝ] Y) (strength : X → Qn →L[ℝ] Qn)
    (O : Set X) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame strength O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ y∈O,∀ a : Qn,frame y (strength y a)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (r d v : Pos) (χ : X → ℝ) (t : X → ℝ≥0) (f : Slot sites N → X → X)
    (reg : ∀ i,ContDiffOn ℝ ∞ (f i) O) (u w x : X) (hx : x∈O) (J : ℕ)
    (win : Slot sites N → Set X) (price : Slot sites N → ℝ)
    (each : ∀ i,ForcingJet J v (win i) {x}
      (primaryMetricVariation G (reconstructedPosition j σ G (f i) frame strength) u w) (price i)) :
    let Z := R.field r d χ t (fun i a => f (i,a))
    ForcingJet J v O {x} (primaryMetricVariation G (reconstructedPosition j σ G Z frame strength) u w)
      (∑ i : ↥sites,∑ a,|R.amplitude r d χ t i a| * price (i,a)) := by
  intro Z
  have g : ContDiffOn ℝ ∞ G O := fun z hz => (phys.regular z hz).contDiffWithinAt
  let p := fun i => primaryMetricVariation G (reconstructedPosition j σ G (f i) frame strength) u w
  have unit (i) : ForcingJet J v O {x} (p i) (price i) := by
    have sr := (original_primary_metric_projection j σ α nonzero G (f i) frame strength op phys imm
      (reg i) hf hs normal).1
    have sm := primaryMetricVariation_smoothOn G _ O op g sr u w
    exact ⟨sm,sm.of_le (by simp),(each i).budget.2⟩
  have add := R.field_jet J v r d χ t (fun i a => p (i,a)) O op x hx (fun i a => price (i,a))
    (fun i a => unit (i,a))
  apply ForcingJet.congr op (singleton_subset_iff.mpr hx) add
  exact (R.metric_reading_of_covector_sum j σ α nonzero G frame strength O op phys imm hf hs normal
    r d χ t f reg).2.2 u w

end PhysicalSiteSampling
end Sample

section PhysicalPrices

theorem physicalCoframe_damping (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (y : X) :
    ‖physicalCoframe H hs hp y‖^2=2*primaryDamping H y := by
  rw [physicalCoframe,nativeDampingSqrt_norm,realDampingMatrix_form]
  change (materialPhaseBilinear H _ _).im=2*((materialPhaseBilinear H _ _).im/2)
  ring <;> rfl

/-- The damping floor in physical coordinates is pulled through the same
coframe as the phase. No new Gaussian or reference point is introduced. -/
theorem whitened_primary_damping (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose=H)
    (hp : (phaseImaginaryWeight H).PosDef) (u : X) :
    primaryDamping (whitenedHessian H) u=‖u‖^2/2 := by
  let W := physicalCoframe H hs hp
  have wave := congrArg norm (primaryCarrier_whitened H hs hp (0:StrongDual ℝ X) 0 (W.symm u) 1)
  simp only [primaryCarrier_norm,map_zero,primaryOffset,inv_one,one_smul,sub_zero,
    show physicalCoframe H hs hp (W.symm u)=u from W.apply_symm_apply u] at wave
  have e := Real.exp_injective wave
  have d := physicalCoframe_damping H hs hp (W.symm u)
  rw [show physicalCoframe H hs hp (W.symm u)=u from W.apply_symm_apply u] at d
  linarith

variable {κ : Type*} [Fintype κ]

/-- The scalar on the right is precisely the one charged by the
material cut metric theorem. Its coframe, number of columns and
observation cutoff are the ones in the original selected packet. -/
def cutSiteMetricFee (J s L «D» len : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (σ : ℝ) (W : X ≃L[ℝ] X) (H' : Matrix (Fin n) (Fin n) ℂ) (ξ' : StrongDual ℝ X)
    (z x : X) (v d b : Pos) (ρ C B c cut C₀ P Q A : ℝ) (i : Bool) (u w : X) (number : ℕ) : ℝ :=
  let Y₀ := primaryNormalized 1 (W z) d (W x)
  let M := (max 1 ‖W.toContinuousLinearMap‖)^J * physicalPrimaryStressPrice J s 1 H' ξ' (W z) (W x)
    d v b C C₀ (A*(1+‖Y₀‖)^«D»)
  let t := j.symm (symmetricSquareProduct X u w)
  let base := |2*σ| * (number:ℝ)*((2:ℝ)^J*(‖t‖*P)*M)
  let tail := whitenedCutStressPrice j W J L «D» len i d ρ B c A cut (primaryOffset z d x)
  (2:ℝ)^J*cut*base+|2*σ| * ((2:ℝ)^J*tail*(‖t‖*Q))

/-- Extract the dimensional powers of the differentiated observation
cutoff exactly. This includes the normal correction on its whole annulus. -/
theorem whitenedCutStressPrice_factor (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (W : X ≃L[ℝ] X) (J L «D» len : ℕ) (i : Bool) (d : Pos) (ρ B c A cut : ℝ) (y : X) :
    whitenedCutStressPrice j W J L «D» len i d ρ B c A cut y =
      (‖integerFeedbackStressRead j‖*(2:ℝ)^J*cut*channelBasisPrice n i*(2:ℝ)^J*B*
        (max 1 ‖W.toContinuousLinearMap‖)^J*(len:ℝ)*(max 1 (Real.sqrt (2*(1:ℝ))))^J*
          A*(coframeGrowth W)^«D»)*((d:ℝ)^3*ρ^(L+1))*Real.exp (-c*‖y‖^2) := by
  unfold whitenedCutStressPrice physicalAnnulusPrice
  rw [pow_succ ρ L]
  field_simp [d.property.ne']
  <;> ring

/-- A material family can prepay its single common geometry constant
before the lattice, the angular slots and all widths. The inputs are
raw coframe, transformed-symbol, matrix, coordinate and polynomial
bounds. The physical Gaussian floor is in the original coordinates. -/
theorem exists_uniform_cutSiteMetricFee_gaussian (J s L : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (σ g C B c cut C₀ P Q A V wCap : ℝ) (hg : 0<g) (hC : 0≤C) (hB : 0≤B) (hc : 0<c)
    (hcut : 0≤cut) (h₀ : 0≤C₀) (hP : 0≤P) (hQ : 0≤Q) (hA : 0≤A)
    (hV : 1≤V) (number : ℕ) :
    ∃ U > (0:ℝ),∀ (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose=H)
      (hp : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X),
      (∀ y : X,g*‖y‖^2≤primaryDamping H y) →
      let W := physicalCoframe H hs hp
      let H' := whitenedHessian H
      let ξ' := ξ.comp W.symm.toContinuousLinearMap
      1+‖ξ'‖+2*‖primaryHessian H'‖≤V → ‖W.toContinuousLinearMap‖≤wCap →
      ∀ z x : X,∀ v d b : Pos,(d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ ρ∈Icc (0:ℝ) 1,∀ i : Bool,∀ u w : X,
      cutSiteMetricFee J s L (3*s+1) (s+1) j σ W H' ξ' z x v d b ρ C B c cut C₀ P Q A i u w number ≤
        U*‖j.symm (symmetricSquareProduct X u w)‖*
          ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*Real.exp (-(min (g/2) c)*‖siteOffset d x z‖^2) := by
  obtain ⟨Z,hZ,stress⟩ := exists_physical_stress_gaussian_price (n:=n) J s 1 V (1/2) C C₀ A hV
    (by norm_num) hC h₀ hA
  let axis := fun i => ‖integerFeedbackStressRead j‖*(2:ℝ)^J*cut*channelBasisPrice n i*(2:ℝ)^J*B*
    (max 1 wCap)^J*((s+1:ℕ):ℝ)*(max 1 (Real.sqrt (2*(1:ℝ))))^J*A*(max 1 (Real.sqrt 2*wCap))^(3*s+1)
  let β := (2:ℝ)^J*cut*|2*σ| * (number:ℝ)*(2:ℝ)^J*P*(max 1 wCap)^J*Z
  let τ := fun i => |2*σ| * (2:ℝ)^J*axis i*Q
  have wm : 0≤max 1 wCap := zero_le_one.trans (le_max_left _ _)
  have hβ : 0≤β := by dsimp only [β]; positivity
  let U := 1+β+|τ false|+|τ true|
  have hU : 0<U := by dsimp [U]; positivity
  have major (i : Bool) : τ i≤U := by
    cases i <;> dsimp only [U] <;> linarith [le_abs_self (τ false),le_abs_self (τ true),abs_nonneg (τ false),abs_nonneg (τ true)]
  have bU : β≤U := by dsimp only [U]; linarith [abs_nonneg (τ false),abs_nonneg (τ true)]
  refine ⟨U,hU,?_⟩
  intro H hs hp ξ damp W H' ξ' freq wBound z x v d b d1 fast ρ hr i u w
  have w0 : 0≤wCap := (norm_nonneg W.toContinuousLinearMap).trans wBound
  have wj := pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max_left 1 wBound) J
  have wD := pow_le_pow_left₀ (le_max_of_le_left zero_le_one)
    (max_le_max_left 1 (mul_le_mul_of_nonneg_left wBound (Real.sqrt_nonneg 2))) (3*s+1)

  let y := primaryOffset z d x
  let e := Real.exp (-(min (g/2) c)*‖y‖^2)
  let t := j.symm (symmetricSquareProduct X u w)
  let F₀ := A*(1+‖primaryNormalized 1 (W z) d (W x)‖)^(3*s+1)
  let base := physicalPrimaryStressPrice J s 1 H' ξ' (W z) (W x) d v b C C₀ F₀
  let p := ((d:ℝ)/(b:ℝ))^s
  let q := ρ^(L+1)
  have hd : 0<(d:ℝ) := d.property
  have hb : 0<(b:ℝ) := b.property
  have p0 : 0≤p := pow_nonneg (div_nonneg hd.le hb.le) _
  have q0 : 0≤q := pow_nonneg hr.1 _
  have hρ : 0≤ρ := hr.1
  have e0 : 0≤e := (Real.exp_pos _).le
  have eq : siteOffset d (W x) (W z)=W y := by simp only [siteOffset,y,primaryOffset,map_smul,map_sub]
  have unit (y : X) : (1/2:ℝ)*‖y‖^2≤primaryDamping H' y := by
    rw [whitened_primary_damping H hs hp y]; linarith
  have power := stress H' ξ' freq unit (W z) (W x) d v b d1 fast
  have decay : Real.exp (-((1/2:ℝ)/2)*‖siteOffset d (W x) (W z)‖^2)≤e := by
    apply Real.exp_le_exp.mpr
    rw [eq,physicalCoframe_damping H hs hp]
    have reserve := mul_le_mul_of_nonneg_right (min_le_left (g/2) c) (sq_nonneg ‖y‖)
    dsimp only [e] at *
    linarith [damp y]
  have baseBound : base≤(d:ℝ)^3*p*Z*e := by
    apply power.trans
    calc
      _ ≤ ((d:ℝ)^2*p*(d:ℝ))*Z*e := mul_le_mul_of_nonneg_left decay (by positivity)
      _ = _ := by ring
  have cutDecay : Real.exp (-c*‖y‖^2)≤e := Real.exp_le_exp.mpr (by
    have := mul_le_mul_of_nonneg_right (min_le_right (g/2) c) (sq_nonneg ‖y‖)
    linarith)
  have channel : 0≤channelBasisPrice n i := by unfold channelBasisPrice; positivity
  have a0 : 0≤axis i := by dsimp only [axis]; positivity
  have tr := whitenedCutStressPrice_factor j W J L (3*s+1) (s+1) i d ρ B c A cut y
  have cb : whitenedCutStressPrice j W J L (3*s+1) (s+1) i d ρ B c A cut y≤axis i*((d:ℝ)^3*q)*e := by
    rw [tr]
    apply mul_le_mul _ cutDecay (Real.exp_pos _).le (mul_nonneg a0 (mul_nonneg (by positivity) q0))
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hd.le _) q0)
    dsimp only [axis,coframeGrowth]
    apply mul_le_mul _ wD (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_right _ hA
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left wj (by positivity)
  unfold cutSiteMetricFee
  change (2:ℝ)^J*cut*(|2*σ| * (number:ℝ)*((2:ℝ)^J*(‖t‖*P)*((max 1 ‖W.toContinuousLinearMap‖)^J*base)))+
      |2*σ| * ((2:ℝ)^J*whitenedCutStressPrice j W J L (3*s+1) (s+1) i d ρ B c A cut y*(‖t‖*Q))≤_
  calc
    _ ≤ (2:ℝ)^J*cut*(|2*σ| * (number:ℝ)*((2:ℝ)^J*(‖t‖*P)*
          ((max 1 wCap)^J*((d:ℝ)^3*p*Z*e))))+
          |2*σ| * ((2:ℝ)^J*(axis i*((d:ℝ)^3*q)*e)*(‖t‖*Q)) := by
      have wb : (max 1 ‖W.toContinuousLinearMap‖)^J*base ≤ (max 1 wCap)^J*((d:ℝ)^3*p*Z*e) :=
        (mul_le_mul_of_nonneg_left baseBound (by positivity)).trans
          (mul_le_mul_of_nonneg_right wj (by positivity))
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left wb (by positivity)) (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left cb (by positivity)) (by positivity)) (abs_nonneg _)
    _ = β*(‖t‖*((d:ℝ)^3*p)*e)+τ i*(‖t‖*((d:ℝ)^3*q)*e) := by dsimp only [β,τ]; ring
    _ ≤ U*(‖t‖*((d:ℝ)^3*p)*e)+U*(‖t‖*((d:ℝ)^3*q)*e) :=
      add_le_add (mul_le_mul_of_nonneg_right bU (by positivity)) (mul_le_mul_of_nonneg_right (major i) (by positivity))
    _ = _ := by change _=U*‖t‖*((d:ℝ)^3*(p+q))*e; ring

/-- Enlarge only the four raw material prices at a selected site.
This allows the fixed transported basis to use a preselected compact
bound instead of the individual prices returned by a local chart. -/
theorem cutSiteMetricFee_mono (J s L «D» len : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (σ : ℝ) (W : X ≃L[ℝ] X) (H : Matrix (Fin n) (Fin n) ℂ) (ξ : StrongDual ℝ X)
    (z x : X) (v d b : Pos) (ρ C B c cut : ℝ) (hr : 0≤ρ) (hC : 0≤C) (hB : 0≤B) (hcut : 0≤cut)
    {C₀ P Q A C₁ P₁ Q₁ A₁ : ℝ} (h₀ : 0≤C₀) (hP : 0≤P) (hQ : 0≤Q) (hA : 0≤A)
    (c0 : C₀≤C₁) (p0 : P≤P₁) (q0 : Q≤Q₁) (a0 : A≤A₁) (im : Bool) (u w : X) (number : ℕ) :
    cutSiteMetricFee J s L «D» len j σ W H ξ z x v d b ρ C B c cut C₀ P Q A im u w number≤
      cutSiteMetricFee J s L «D» len j σ W H ξ z x v d b ρ C B c cut C₁ P₁ Q₁ A₁ im u w number := by
  have hd := d.property
  have hb := b.property
  have h₁ := h₀.trans c0
  have hp₁ := hP.trans p0
  have hq₁ := hQ.trans q0
  have ha₁ := hA.trans a0
  have channel : 0≤channelBasisPrice n im := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold cutSiteMetricFee physicalPrimaryStressPrice whitenedCutStressPrice physicalAnnulusPrice
    observerGrowth coframeGrowth carrierJetRadius
  dsimp only
  gcongr <;> first | exact c0 | exact p0 | exact q0 | exact a0 | positivity

/-- Once the actual material basis and compact buffer have supplied
their numerical bounds, only these numbers enter the finite maximum;
the Gaussian exponent is still the common early material exponent. -/
theorem exists_cutSiteMetricFee_gaussian (J s L : ℕ) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (σ : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose=H) (hp : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X) (g C B c cut C₀ P Q A : ℝ)
    (hg : 0<g) (damp : ∀ y : X,g*‖y‖^2≤primaryDamping H y)
    (hC : 0≤C) (hB : 0≤B) (hc : 0<c) (hcut : 0≤cut) (h₀ : 0≤C₀)
    (hP : 0≤P) (hQ : 0≤Q) (hA : 0≤A) (number : ℕ) :
    let W := physicalCoframe H hs hp
    let H' := whitenedHessian H
    let ξ' := ξ.comp W.symm.toContinuousLinearMap
    ∃ U > (0:ℝ),∀ z x : X,∀ v d b : Pos,(d:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
      ∀ ρ∈Icc (0:ℝ) 1,∀ i : Bool,∀ u w : X,
      cutSiteMetricFee J s L (3*s+1) (s+1) j σ W H' ξ' z x v d b ρ C B c cut C₀ P Q A i u w number ≤
        U*‖j.symm (symmetricSquareProduct X u w)‖*
          ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*Real.exp (-(min (g/2) c)*‖siteOffset d x z‖^2) := by
  intro W H' ξ'
  let V := 1+‖ξ'‖+2*‖primaryHessian H'‖
  have hV : 1≤V := by dsimp [V]; linarith [norm_nonneg ξ',norm_nonneg (primaryHessian H')]
  obtain ⟨U,hU,buy⟩ := exists_uniform_cutSiteMetricFee_gaussian J s L j σ g C B c cut C₀ P Q A V
    ‖W.toContinuousLinearMap‖ hg hC hB hc hcut h₀ hP hQ hA hV number
  exact ⟨U,hU,buy H hs hp ξ damp le_rfl le_rfl⟩

end PhysicalPrices

section MaterialAssembly
open PhysicalSiteSampling
variable {M κ Θ V P : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype κ] [MeasurableSpace Θ] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace P] {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable (D₀ : NormalMeanChart S k F e σ)

/-- Cut the covector in its native annulus, before applying the
material reconstruction. The directional and oscillatory data are
those of the marked physical site. -/
def physicalCutChannel (χ : X → ℝ) (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose=H)
    (positive : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X) (z : X)
    (d ρ : ℝ) (vs : List Col) (im : Bool) (y : X) : X :=
  observationCut χ z d ρ y • covectorChannel im (pulledPrimary H symm positive ξ z d vs) y

theorem physicalCutChannel_smooth (χ : X → ℝ) (reg : ContDiff ℝ ∞ χ)
    (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose=H) (positive : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X) (z : X) (d ρ : ℝ) (vs : List Col) (im : Bool) :
    ContDiff ℝ ∞ (physicalCutChannel χ H symm positive ξ z d ρ vs im) :=
  (observationCut_smooth χ reg z d ρ).smul (covectorChannel_smooth im _ (pulledPrimary_smooth H symm positive ξ z d vs))

/-- Outside its actual observation support the entire reconstructed
position vanishes as a germ. Its metric variation then has zero jet
at every order, even outside the buffer used for that center's basis. -/
theorem inactive_cut_metric_jet (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ α : ℝ) (nonzero : σ≠0)
    (G : X → Y) (frame : X → Qn →L[ℝ] Y) (str : X → Qn →L[ℝ] Qn)
    (O : Set X) (op : IsOpen O) (phys : PhysicalShapeRowSource σ α G frame str O)
    (imm : ∀ y∈O,Function.Injective (fderiv ℝ G y)) (hf : ContDiffOn ℝ ∞ frame O)
    (hs : ContDiffOn ℝ ∞ str O)
    (normal : ∀ y∈O,∀ a : Qn,frame y (str y a)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ)
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (H : Matrix (Fin n) (Fin n) ℂ) (symm : H.transpose=H)
    (positive : (phaseImaginaryWeight H).PosDef) (ξ : StrongDual ℝ X) (z x : X) (hx : x∈O)
    (v d : Pos) (ρ : ℝ) (vs : List Col) (im : Bool) (u w : X) (J : ℕ)
    (off : ρ • primaryOffset z d x∉tsupport χ) :
    let C := physicalCutChannel χ H symm positive ξ z d ρ vs im
    let V₀ := reconstructedPosition j σ G C frame str
    ForcingJet J v O {x} (primaryMetricVariation G V₀ u w) 0 := by
  intro C V₀
  let U := (fun y => ρ • primaryOffset z d y) ⁻¹' (tsupport χ)ᶜ
  have opU : IsOpen U := (isClosed_tsupport χ).isOpen_compl.preimage
    (((continuous_id.sub continuous_const).const_smul (d:ℝ)⁻¹).const_smul ρ)
  have zeroCov : EqOn C (fun _ => 0) U := by
    intro y hy
    change χ (ρ • primaryOffset z d y) • _=0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have zeroPosition : EqOn V₀ (fun _ => 0) U := by
    intro y hy
    exact (reconstructedPosition_congr_germ j σ G frame str
      (zeroCov.eventuallyEq_of_mem (opU.mem_nhds hy))).trans (reconstructedPosition_zero j σ G frame str y)
  have diffG : ContDiffOn ℝ ∞ G O := fun y hy => (phys.regular y hy).contDiffWithinAt
  have sr := (original_primary_metric_projection j σ α nonzero G C frame str op phys imm
    (physicalCutChannel_smooth χ smooth H symm positive ξ z d ρ vs im).contDiffOn hf hs normal).1
  have regular := primaryMetricVariation_smoothOn G V₀ O op diffG sr u w
  have van : primaryMetricVariation G V₀ u w=ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [opU.mem_nhds (show x∈U from off),op.mem_nhds hx] with y hy inside
    have same := zeroPosition.eventuallyEq_of_mem (opU.mem_nhds hy)
    rw [metricVariation_eq_of_position_germ G V₀ (fun _ => 0) u w y same
      ((phys.regular y inside).differentiableAt (by simp))
      ((sr.contDiffAt (op.mem_nhds inside)).differentiableAt (by simp))]
    simp [primaryMetricVariation]
  refine ⟨regular,regular.of_le (by simp),le_rfl,?_⟩
  intro a ha y hy
  obtain rfl := mem_singleton_iff.mp hy
  rw [(van.iteratedFDeriv ℝ a).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]

/-- Price the original material chart and spatial Gaussian first. Each
chosen kernel basis supplies its own genuine compact coordinate price.
The finite maximum is taken before the observer, physical widths and
normalized columns, and does not charge the number of centers. -/
theorem exists_material_lattice_metric_variation (J s L : ℕ)
    (K : Set P) (compactK : IsCompact K) (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ X)
    (hH : ∀ i j,ContinuousOn (fun p => H p i j) K) (hξ : ContinuousOn ξ K)
    (symm : ∀ p∈K,(H p).transpose=H p) (pos : ∀ p∈K,(phaseImaginaryWeight (H p)).PosDef)
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ) (plateau : ∀ y,‖y‖<1 → χ y=1)
    (α : ℝ) (nonzero : σ≠0)
    (phys : PhysicalShapeRowSource σ α (F ∘ (e.symm : X → M)) D₀.frame
      (fun _ => ContinuousLinearMap.id ℝ Qn) D₀.domain)
    (imm : ∀ y∈D₀.domain,Function.Injective (fderiv ℝ (F ∘ (e.symm : X → M)) y))
    (body : Set X) (bodyCompact : IsCompact body) :
    let G := F ∘ (e.symm : X → M)
    let str := fun _ : X => ContinuousLinearMap.id ℝ Qn
    ∃ c > (0:ℝ),∃ mass > (0:ℝ),
    (∀ r d : Pos,(r:ℝ)≤d → (d:ℝ)≤1 → ∀ x : X,∀ sites : Finset Ix,
      (∀ i∈sites,physicalLatticeSite (r:ℝ) i∈body) →
      ((r:ℝ)/(d:ℝ))^n*(∑ i ∈ sites,Real.exp (-c*‖siteOffset d x (physicalLatticeSite (r:ℝ) i)‖^2))≤mass) ∧
    ∀ (r : Pos) (sites : Finset Ix),(∀ i∈sites,physicalLatticeSite (r:ℝ) i∈body) →
    ∀ (N : ℕ) (R : PhysicalSiteSampling Θ V sites N) (key : ↥sites → Θ → P),
    let z := fun l : Slot sites N => center r l.1
    let p := fun l : Slot sites N => key l.1 ((R.rule l.1).node l.2)
    ∀ hp : ∀ l,p l∈K,∀ hz : ∀ l,z l∈D₀.domain,
    ∀ basis : ∀ l,Module.Basis κ ℝ (D₀.row (z l)).ker,
    let W := fun l => physicalCoframe (H (p l)) (symm _ (hp l)) (pos _ (hp l))
    let T := fun l => (physicalStressArrays D₀.stress G (materialKernelRows D₀ (z l) (basis l)) (ξ (p l))).inCoframe
      (W l) (nativeRoot (H (p l)))
    ∃ O : Slot sites N → Set X,(∀ l,IsOpen (O l) ∧ z l∈O l ∧ O l⊆D₀.domain) ∧
    ∀ A : Slot sites N → Set X,(∀ l,A l⊆O l) → (∀ l,IsCompact (A l)) →
    ∀ normalizedPrice : Slot sites N → ℝ,(∀ l,0≤normalizedPrice l) →
    ∃ geom > (0:ℝ),∀ (v d b : Pos),(r:ℝ)≤d → (d:ℝ)≤b → (b:ℝ)≤1 → (v:ℝ)≤(d:ℝ)^2 →
    ∀ (cut : X → ℝ) (t : X → ℝ≥0) (A₀ : ℝ),0≤A₀ → (∀ i,R.centerPrice r cut t i≤A₀) →
    ∀ x∈D₀.domain,∀ ρ∈Icc (0:ℝ) 1,
    let live := fun l => ρ • primaryOffset (z l) d x∈tsupport χ
    (∀ l,live l → ∀ τ∈Icc (0:ℝ) 1,z l+τ • (x-z l)∈A l) →
    ∀ vs : Slot sites N → List Col,(∀ l,live l → (vs l).length=s+1) →
    (∀ l,live l → CoefficientsVanish ((T l).operators 1 (whitenedHessian (H (p l))) (W l (z l))) (vs l)) →
    (∀ l,live l → let Y₀ := primaryNormalized 1 (W l (z l)) d (W l x)
      PrimaryColumnJets J 1 (whitenedHessian (H (p l))) Y₀ b (vs l) (normalizedPrice l*(1+‖Y₀‖)^(3*s+1))) →
    ∀ im : Bool,
    let C := fun l => physicalCutChannel χ (H (p l)) (symm _ (hp l)) (pos _ (hp l)) (ξ (p l)) (z l) d ρ (vs l) im
    let Z := R.field r d cut t (fun i a => C (i,a))
    let P₀ := reconstructedPosition D₀.stress σ G Z D₀.frame str
    EqOn (homogeneousStress D₀.stress G Z) (R.field r d cut t (fun i a => homogeneousStress D₀.stress G (C (i,a)))) D₀.domain ∧
    EqOn P₀ (R.field r d cut t (fun i a => reconstructedPosition D₀.stress σ G (C (i,a)) D₀.frame str)) D₀.domain ∧
    ∀ u w : X,
      ForcingJet J v D₀.domain {x} (primaryMetricVariation G P₀ u w)
        ((A₀*Real.sqrt N*geom*‖D₀.stress.symm (symmetricSquareProduct X u w)‖*mass)*
          ((d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1)))*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)) := by
  classical
  intro G str
  obtain ⟨C,hC,c,hc,B,hB,cutCap,hCut,rows⟩ := exists_material_cut_metric_native_price (κ:=κ)
    D₀ J s L (3*s+1) K compactK H ξ hH hξ symm pos χ compactχ smoothχ plateau α nonzero phys imm
  obtain ⟨_,_,g,hg,hfloor⟩ := exists_primary_carrier_material_prices K compactK H ξ hH hξ symm pos
  let rate := min (g/2) c
  have hr : 0<rate := lt_min (half_pos hg) hc
  obtain ⟨mass,hMass,grid⟩ := exists_compact_physical_gaussian_mass body bodyCompact rate hr
  refine ⟨rate,hr,mass,hMass,grid,?_⟩
  intro r sites hits N R key z p hp hz basis W T
  choose O openO zO sub price using fun l => rows (p l) (hp l) (z l) (hz l) (basis l)
  refine ⟨O,fun l => ⟨openO l,zO l,sub l⟩,?_⟩
  intro A inside compact normalizedPrice normPos
  choose C₀ P₀ Q h₀ hP hQ read using fun l => price l (A l) (inside l) (compact l)
  choose U hu upper using fun l => exists_cutSiteMetricFee_gaussian J s L D₀.stress σ
    (H (p l)) (symm _ (hp l)) (pos _ (hp l)) (ξ (p l)) g C B c cutCap (C₀ l) (P₀ l) (Q l)
    (normalizedPrice l) hg (hfloor (p l) (hp l)).2 hC.le hB.le hc hCut (h₀ l) (hP l) (hQ l) (normPos l) (Fintype.card κ)
  obtain ⟨E,hE⟩ := (Set.finite_range U).bddAbove
  let geom := max 1 E
  have geom1 : 1≤geom := le_max_left _ _
  have cap (l) : U l≤geom := (hE ⟨l,rfl⟩).trans (le_max_right _ _)
  refine ⟨geom,zero_lt_one.trans_le geom1,?_⟩
  intro v d b rd db b1 fast cut t A₀ hA₀ centerCap x hx ρ hρ live track vs len cancel amps im f Z Psum
  have sf (l) : ContDiff ℝ ∞ (f l) := physicalCutChannel_smooth χ smoothχ _ _ _ _ _ d ρ _ im
  have normal (y : X) (hy : y∈D₀.domain) (q : Qn) :
      D₀.frame y (str y q)∈(LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ := D₀.normal y hy q
  have identity := R.metric_reading_of_covector_sum D₀.stress σ α nonzero G D₀.frame str D₀.domain
    D₀.openDomain phys imm D₀.frameSmooth contDiffOn_const normal r d cut t f (fun i => (sf i).contDiffOn)
  refine ⟨identity.1,identity.2.1,?_⟩
  intro u w
  let t₀ := D₀.stress.symm (symmetricSquareProduct X u w)
  let exactFee (l : Slot sites N) := cutSiteMetricFee J s L (3*s+1) (s+1) D₀.stress σ
    (W l) (whitenedHessian (H (p l))) ((ξ (p l)).comp (W l).symm.toContinuousLinearMap)
    (z l) x v d b ρ C B c cutCap (C₀ l) (P₀ l) (Q l) (normalizedPrice l) im u w (Fintype.card κ)
  let fee := fun l => if live l then exactFee l else 0
  have leaf (l) : ForcingJet J v (O l) {x} (primaryMetricVariation G
      (reconstructedPosition D₀.stress σ G (f l) D₀.frame str) u w) (fee l) := by
    by_cases hl : live l
    · have raw := (read l x v d b b1 db fast (track l hl) ρ hρ (vs l) (len l hl) (cancel l hl)
        (normalizedPrice l) (normPos l) (amps l hl) im).2 u w
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,len l hl] at raw
      rw [show fee l=exactFee l from if_pos hl]
      rw [← mul_assoc |2*σ| (Fintype.card κ : ℝ)] at raw
      exact raw
    · have zero := inactive_cut_metric_jet D₀.stress σ α nonzero G D₀.frame str D₀.domain D₀.openDomain
        phys imm D₀.frameSmooth contDiffOn_const normal χ smoothχ (H (p l)) (symm _ (hp l)) (pos _ (hp l))
        (ξ (p l)) (z l) x hx v d ρ (vs l) im u w J hl
      rw [show fee l=0 from if_neg hl]
      exact ⟨zero.smooth.mono (sub l),zero.budget.1.mono (sub l),zero.budget.2⟩
  have actual := R.same_patch_metric_jet D₀.stress σ α nonzero G D₀.frame str D₀.domain D₀.openDomain
    phys imm D₀.frameSmooth contDiffOn_const normal r d v cut t f (fun i => (sf i).contDiffOn) u w x hx J O fee leaf
  let gain := (d:ℝ)^3*(((d:ℝ)/(b:ℝ))^s+ρ^(L+1))
  have hd : 0<(d:ℝ) := d.property
  have hb : 0<(b:ℝ) := b.property
  have hρ₀ : 0≤ρ := hρ.1
  have gg : 0≤gain := by dsimp only [gain]; positivity
  have shape0 : 0≤geom := zero_le_one.trans geom1
  have per (l : Slot sites N) : fee l≤(geom*‖t₀‖*gain)*Real.exp (-rate*‖siteOffset d x (z l)‖^2) := by
    dsimp only [fee]
    split
    · apply (upper l (z l) x v d b (db.trans b1) fast ρ hρ im u w).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap l)
        (norm_nonneg _)) gg) (Real.exp_pos _).le
    · positivity
  have total := R.gaussian_sum_price r d cut t x rate A₀ (geom*‖t₀‖*gain) mass hA₀
    (mul_nonneg (mul_nonneg shape0 (norm_nonneg _)) gg) centerCap (grid r d rd (db.trans b1) x sites hits)
    (fun i a => fee (i,a)) (fun i a => per (i,a))
  apply actual.increase
  apply total.trans_eq
  change _=A₀*Real.sqrt N*geom*‖t₀‖*mass*gain*((d:ℝ)/(r:ℝ))^((n:ℝ)/2)
  ring

end MaterialAssembly

open CriticalEmbedding.Correction.Phase1

/-- The normal reconstruction vanishes under the adjoint of the reference
derivative. Thus either tangential pairing costs just the jet of the
input covector, even when the frame has no global derivative bound. -/
theorem reconstructed_tangent_pairing_jet
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ) (G : X → Y) (C : X → X)
    (frame : X → Qn →L[ℝ] Y) (str : X → Qn →L[ℝ] Qn)
    (V : X → Y) {m : ℕ} {δ : Pos} {O Z : Set X} {B : ℝ}
    (op : IsOpen O) (seen : Z ⊆ O)
    (imm : ∀ x ∈ O, Function.Injective (fderiv ℝ G x))
    (normal : ∀ x ∈ O, ∀ a : Qn, frame x (str x a) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (same : EqOn V (reconstructedPosition j σ G C frame str) O)
    (price : ForcingJet m δ O Z C B) (u : X) :
    ForcingJet m δ O Z (fun x ↦ inner ℝ (fderiv ℝ G x u) (V x)) (|σ| * B * ‖u‖) ∧
    ForcingJet m δ O Z (fun x ↦ inner ℝ (V x) (fderiv ℝ G x u)) (|σ| * B * ‖u‖) := by
  let L : X →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ X) u
  have normL : ‖L‖ = ‖u‖ := (InnerProductSpace.toDual ℝ X).norm_map u
  have jet : ForcingJet m δ O Z (σ • (L ∘ C)) (|σ| * B * ‖u‖) :=
    (ForcingJet.scale op seen σ (ForcingJet.linear op seen L price)).increase
      (le_of_eq (by rw [normL]; ring))
  have pair (x : X) (hx : x ∈ O) :
      inner ℝ (fderiv ℝ G x u) (V x) = (σ • (L ∘ C)) x := by
    let A := fderiv ℝ G x
    let a := (InnerProductSpace.toDual ℝ Qn).symm (reconstructedCoefficient j σ G C frame str x)
    have ortho := normal x hx a
    rw [ContinuousLinearMap.orthogonal_range] at ortho
    change A.adjoint (frame x (str x a)) = 0 at ortho
    have lower : A.adjoint (V x) = σ • C x := by
      rw [same hx]
      change A.adjoint (freeGramRightInverse A (σ • C x) + frame x (str x a)) = _
      rw [map_add, ortho, add_zero]
      exact (frame_gram_positive_invertible A (imm x hx)).2.2.self_apply_inverse _
    calc
      _ = inner ℝ (A.adjoint (V x)) u :=
        (real_inner_comm _ _).trans (A.adjoint_inner_left u (V x)).symm
      _ = σ * inner ℝ u (C x) := by rw [lower, real_inner_smul_left, real_inner_comm]
      _ = _ := rfl
  exact ⟨ForcingJet.congr op seen jet (fun x hx ↦ pair x hx),
    ForcingJet.congr op seen jet (fun x hx ↦ (real_inner_comm _ _).trans (pair x hx))⟩

#print axioms reconstructed_tangent_pairing_jet

end CriticalEmbedding.Endpoint
end
