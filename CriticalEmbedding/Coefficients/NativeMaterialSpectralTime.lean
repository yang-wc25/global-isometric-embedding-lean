import CriticalEmbedding.Coefficients.NativeShapeStressCoordinates
import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.SignedPencils.P04.StructuredCubicSubmersion
import CriticalEmbedding.Coefficients.NativeFullShapePencilReadings
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Coefficients.NativeNormalizedMaterialPhase
import CriticalEmbedding.Coefficients.NativePhysicalGradeBall
import CriticalEmbedding.NewBatch06.SmoothBracketTime

/-! Continue the quadratic target on the original normalized spectrum. The
time bracket and the grade-neighborhood price are paid on the full joint
parameter domain before the oscillator grade is chosen. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function CriticalEmbedding.NewBatch06
open scoped ComplexOrder Classical Topology ContDiff BigOperators Matrix.Norms.Elementwise

variable {X «ι» : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Fintype «ι»] [DecidableEq «ι»]
local notation "D" => X×ℝ
local notation "Cols" => Matrix «ι» (Fin 2) ℂ

/-- The root time is selected once over an open parameter set. The closed
bracket witnesses the inverse estimate; the price applies on balls in all
the parameter and time coordinates simultaneously. -/
def OriginalMaterialTimeWindow (pos neg : D → ℝ) (whereGood : D → Prop)
    (c : X) (oldL t₀ oldR : ℝ) (q : ℚ) : Prop :=
  let ratio (y : D) := pos y/|neg y|
  ∃ L R slope gap width price : ℝ,∃ O : Set X,∃ τ : X → ℝ,
    oldL<L ∧ L<t₀ ∧ t₀<R ∧ R<oldR ∧ 0<slope ∧ 0<gap ∧ 0<width ∧ 0<price ∧
      IsOpen O ∧ c∈O ∧ τ c=t₀ ∧ ContDiffOn ℝ ∞ τ O ∧
      ∀ x∈O,τ x∈Ioo L R ∧ ratio (x,τ x)=quadraticSurd q ∧
        ratio (x,L)+gap<quadraticSurd q ∧ quadraticSurd q+gap<ratio (x,R) ∧
        (∀ t∈Icc L R,whereGood (x,t) ∧ slope≤deriv (fun s => ratio (x,s)) t ∧
          (ratio (x,t)=quadraticSurd q ↔ t=τ x) ∧ |t-τ x|≤|ratio (x,t)-quadraticSurd q|/slope) ∧
        ∀ K : ℕ,0<K → ∀ y∈Metric.closedBall (x,τ x) (width/(K:ℝ)^2),
          neg y<0 ∧ ∀ a b : ℕ,a+1≤K →
            price/((a:ℝ)+1)≤|((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y| ∧
            0 < |((a:ℝ)+1)*pos y+((b:ℝ)+1)*neg y|

/-- Bring a transverse reference time germ into a joint normalized spectrum.
Every material point in the final open neighborhood shares the same bracket
and the same quadratic target. -/
theorem original_material_time_window (pos neg : D → ℝ) (good : D → Prop) (c : X) (q : ℚ)
    {L t₀ R σ : ℝ} (ltime : L<t₀) (rtime : t₀<R) (slope : 0<σ) (f₀ : ℝ → ℝ)
    (floor : ∀ t∈Icc L R,σ≤deriv f₀ t) (hit : f₀ t₀=quadraticSurd q)
    (germ : (fun t => pos (c,t)/|neg (c,t)|) =ᶠ[𝓝 t₀] f₀)
    («near» : ∀ᶠ y in 𝓝 (c,t₀),good y ∧ neg y<0 ∧ ContDiffAt ℝ ∞ neg y ∧
      ContDiffAt ℝ ∞ (fun v => pos v/|neg v|) y) :
    OriginalMaterialTimeWindow pos neg good c L t₀ R q := by
  let ratio (y : D) := pos y/|neg y|
  let center : D := (c,t₀)
  have at₀ := «near».self_of_nhds
  have floor₀ : σ≤deriv (fun s => ratio (c,s)) t₀ := by
    change σ≤deriv (fun s => pos (c,s)/|neg (c,s)|) t₀
    rw [germ.deriv_eq]
    exact floor _ ⟨ltime.le,rtime.le⟩
  have hd := eventually_partial_deriv_gt_half ratio c t₀ (at₀.2.2.2.of_le (by norm_num))
    (slope.trans_le floor₀)
  have common := «near».and (hd.mono fun y hy => (div_le_div_of_nonneg_right floor₀ (by norm_num : (0:ℝ)≤2)).trans_lt hy)
  rw [nhds_prod_eq] at common
  obtain ⟨Q,hQ,J,hJ,rect⟩ := Filter.eventually_prod_iff.mp common
  obtain ⟨l,r,η,oldL,lt,tr,oldR,hη,low,high,inside⟩ :=
    exists_inner_closed_bracket_at_same_center ltime rtime slope floor (hJ.and germ)
  have left := inside l (left_mem_Icc.mpr (lt.trans tr).le)
  have right := inside r (right_mem_Icc.mpr (lt.trans tr).le)
  have lc : ContinuousAt (fun x => ratio (x,l)) c :=
    (rect hQ.self_of_nhds left.1).1.2.2.2.continuousAt.comp (f := fun x : X => (x,l))
      (continuousAt_id.prodMk continuousAt_const)
  have rc : ContinuousAt (fun x => ratio (x,r)) c :=
    (rect hQ.self_of_nhds right.1).1.2.2.2.continuousAt.comp (f := fun x : X => (x,r))
      (continuousAt_id.prodMk continuousAt_const)
  have lo : ratio (c,l)+η<quadraticSurd q := by rw [show ratio (c,l)=f₀ l from left.2,←hit]; exact low
  have hi : quadraticSurd q+η<ratio (c,r) := by rw [show ratio (c,r)=f₀ r from right.2,←hit]; exact high
  have lnear : ∀ᶠ x in 𝓝 c,ratio (x,l)+η<quadraticSurd q := (lc.add continuousAt_const).eventually (Iio_mem_nhds lo)
  have rnear : ∀ᶠ x in 𝓝 c,quadraticSurd q+η<ratio (x,r) := rc.eventually (Ioi_mem_nhds hi)
  obtain ⟨O,sub,openO,cO⟩ := mem_nhds_iff.mp ((hQ.and lnear).and rnear)
  have point (x : X) (hx : x∈O) (s : ℝ) (hs : s∈Icc l r) :=
    rect (sub hx).1.1 (inside s hs).1
  obtain ⟨τ,sτ,cert⟩ := exists_contDiffOn_bracket_time_of_residual ratio openO l r (quadraticSurd q) (σ/2)
    (half_pos slope) (by
      intro x hx
      have endpoints := sub hx
      have below : ratio (x,l)<quadraticSurd q :=
        (lt_add_of_pos_right (ratio (x,l)) hη).trans endpoints.1.2
      have above : quadraticSurd q<ratio (x,r) :=
        (lt_add_of_pos_right (quadraticSurd q) hη).trans endpoints.2
      obtain ⟨t,ht,target,_,inv⟩ := exists_unique_interior_center_of_deriv_floor
        (f := fun s => ratio (x,s)) (α := quadraticSurd q) (lt.trans tr) (half_pos slope)
        (fun s hs => (point x hx s hs).2.le) below above
      have ht' := Ioo_subset_Icc_self ht
      exact ⟨t,ht,target,inv,(point x hx t ht').1.2.2.2,((half_pos slope).trans (point x hx t ht').2).ne'⟩)
  have base : τ c=t₀ := (((cert c cO).2.2.1 t₀ ⟨lt.le,tr.le⟩).mp (germ.eq_of_nhds.trans hit)).symm
  let bound := -neg center/2
  have bg : 0<bound := half_pos (neg_pos.mpr at₀.2.1)
  have negative : neg center<0 := at₀.2.1
  have below : neg center < -bound := by dsimp only [bound]; linarith only [negative]
  have ng : ∀ᶠ y in 𝓝 center,neg y < -bound := at₀.2.2.1.continuousAt.eventually (Iio_mem_nhds below)
  have grade := original_finite_grade_window pos neg center q bg ng at₀.2.2.2
  have τbase : (c,τ c)=center := Prod.ext rfl base
  have exacts : ∀ᶠ x in 𝓝 c,pos (x,τ x)/|neg (x,τ x)|=quadraticSurd q :=
    Filter.eventually_of_mem (openO.mem_nhds cO) fun x hx => (cert x hx).2.1
  obtain ⟨O',openO',memO',width,price,hw,hp,bands⟩ := grade.moving_centers (fun x => (x,τ x)) c
    τbase (continuousAt_id.prodMk (sτ.contDiffAt (openO.mem_nhds cO)).continuousAt) exacts
  refine ⟨l,r,σ/2,η,width,price,O∩O',τ,oldL,lt,tr,oldR,half_pos slope,hη,hw,hp,openO.inter openO',
    ⟨cO,memO'⟩,base,sτ.mono inter_subset_left,?_⟩
  intro x hx
  rcases hx with ⟨hx,hx'⟩
  obtain ⟨ht,target,unique,inv⟩ := cert x hx
  refine ⟨ht,target,(sub hx).1.2,(sub hx).2,?_,bands x hx'⟩
  intro s hs
  exact ⟨(point x hx s hs).1.1,(point x hx s hs).2.le,unique s hs,inv s hs⟩

/-- The actual phase graph and the exact old time trace supply a common
closed material-time room. The chosen imaginary weight belongs to the same
unscaled physical columns for every nearby material parameter. -/
theorem original_phase_material_time_price
    (P F : D → Cols) (s : ℝ → ℂ) (H₀ : ℝ → Matrix «ι» «ι» ℂ) (c : X) (t₀ : ℝ)
    (good : D → Prop) (localGood : ∀ᶠ y in 𝓝 (c,t₀),good y)
    (smooth : ∀ᶠ y in 𝓝 (c,t₀),ContDiffAt ℝ ∞ P y ∧ ContDiffAt ℝ ∞ F y)
    (ss : ∀ᶠ t in 𝓝 t₀,ContDiffAt ℝ ∞ s t) (small : ‖s t₀‖<1)
    (old : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let V := rightChartColumns (F (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      phaseCompatibilityMatrix U V=0 ∧ (phaseRowGram U V).PosDef ∧ twoColumnGram Z=phaseRowGram U V)
    (q : ℚ) {L R σ : ℝ} (hL : L<t₀) (hR : t₀<R) (hσ : 0<σ)
    (f₀ : ℝ → ℝ) (floor : ∀ t∈Icc L R,σ≤deriv f₀ t) (hit : f₀ t₀=quadraticSurd q)
    (trace : ∀ᶠ t in 𝓝 t₀,
      let U := rightChartColumns (P (c,t)) (s t)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H₀ t)) U
      spectralRatio (gramCross Z) (gramDet Z)=f₀ t) :
    ∃ (θ : D → ℂ) (H : D → Matrix «ι» «ι» ℂ),
      (∀ᶠ t in 𝓝 t₀,θ (c,t)=s t) ∧
      let U (y : D) := rightChartColumns (P y) (θ y)
      let Z (y : D) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
      OriginalMaterialTimeWindow (fun y => spectralPlus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => spectralMinus (gramCross (Z y)) (gramDet (Z y)))
        (fun y => good y ∧ OriginalMaterialPhaseAt P F θ H y) c L t₀ R q := by
  have irr := (trace.self_of_nhds.trans hit).symm ▸ quadraticSurd_irrational q
  obtain ⟨θ,H,phase,central⟩ := original_material_spectral_germ P F s H₀ c t₀ smooth ss small old irr
  refine ⟨θ,H,central.mono (fun _ h => h.1),?_⟩
  let U (y : D) := rightChartColumns (P y) (θ y)
  let Z (y : D) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let pos (y : D) := spectralPlus (gramCross (Z y)) (gramDet (Z y))
  let neg (y : D) := spectralMinus (gramCross (Z y)) (gramDet (Z y))
  apply original_material_time_window pos neg _ c q hL hR hσ f₀ floor hit
  · filter_upwards [central,trace] with t ht hg
    exact ht.2.2.2.2.trans hg
  · filter_upwards [phase,localGood] with y hy hg
    have hphase := hy
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,negative,_,_,_,sn,sr⟩ := hphase
    exact ⟨⟨hg,hy⟩,negative,sn,sr⟩

#print axioms original_material_time_window
#print axioms original_phase_material_time_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.MeasuredLemmas
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open NativeStress Stress GlobalEmbedding.Paper.SymmetricSquareNorms
open Set Module Function Filter Bundle Manifold Matrix MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open Endpoint Convergence
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise TensorProduct Bundle MeasureTheory
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

set_option quotPrecheck false
open CriticalEmbedding.ThirdBatch06 CriticalEmbedding.NewBatch06
theorem pairStructuredReading_prod {I : Type*} [Fintype I]
    (X F : Fin 2 → Matrix I (Fin 96) ℝ) :
    pairStructuredReading (X,F)=cubicStructuredReading (fun ν σ => (X ν).transpose * F σ) := by
  symm
  apply cubicStructuredReading_physical
  have E : (fun ν σ => (X ν).transpose*F σ)=
      ![![(X 0).transpose*F 0,(X 0).transpose*F 1],![(X 1).transpose*F 0,(X 1).transpose*F 1]] := by
    funext ν σ
    fin_cases ν <;> fin_cases σ <;> rfl
  rw [E,contractionReadings_physical]

section RowTransport
variable {S₁ N₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]

def fullRowDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  (metricRowCoefficient metric F demand).comp F

/-- Part of that demand evaluated on the actual weighted kernel projection. -/
def fullKernelDemand (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (F : S₁→L[ℝ] N₁)
    (demand : StrongDual ℝ S₁) : StrongDual ℝ S₁ :=
  demand.comp (metricKernelProjection metric F)
theorem fullMetricRow_transport {S₂ N₂ : Type*} [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
    [FiniteDimensional ℝ S₂] [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (pos₂ : ∀ Q:S₂,Q≠0→0<metric₂ Q Q)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v)) :
    (metricRowRightInverse metric₂ G).comp output.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricRowRightInverse metric F) ∧
      (metricKernelProjection metric₂ G).comp source.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricKernelProjection metric F) := by
  have full : Surjective G := by
    intro w
    obtain ⟨z,rfl⟩ := output.surjective w
    obtain ⟨v,rfl⟩ := onto z
    exact ⟨source v,rows v⟩
  have kernel (v : S₁) := metricKernelProjection_change metric metric₂ positive pos₂
    F G onto full source output energy rows v
  constructor
  · ext w
    obtain ⟨v,rfl⟩ := onto w
    let R := metricRowRightInverse metric F
    let S := metricRowRightInverse metric₂ G
    change S (output (F v))=source (R (F v))
    calc
      S (output (F v)) = source v-metricKernelProjection metric₂ G (source v) := by
        rw [←rows v]
        change S (G (source v))=source v-(source v-S (G (source v)))
        abel
      _ = source (v-metricKernelProjection metric F v) := by rw [map_sub,kernel v]
      _ = source (R (F v)) := congrArg source (show v-(v-R (F v))=R (F v) by abel)
  · ext Q
    exact (kernel Q).symm

/-- All three complete stress readings transport under the same row,
stress identification and transported original forcing. -/
theorem fullDemandParts_transport {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (positive : ∀ Q:S₁,Q≠0→0<metric Q Q) (pos₂ : ∀ Q:S₂,Q≠0→0<metric₂ Q Q)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (source : S₁≃L[ℝ] S₂) (output : N₁≃L[ℝ] N₂)
    (energy : ∀ v w,metric₂ (source v) (source w)=metric v w)
    (rows : ∀ v,G (source v)=output (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (source v)=T v) :
    (metricRowCoefficient metric₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      (fullRowDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand metric F T ∧
      (fullKernelDemand metric₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand metric F T := by
  obtain ⟨inv,proj⟩ := fullMetricRow_transport metric metric₂ positive pos₂ F G onto source output energy rows
  have ir (w : N₁) : metricRowRightInverse metric₂ G (output w)=source (metricRowRightInverse metric F w) :=
    DFunLike.congr_fun inv w
  have pr (v : S₁) : metricKernelProjection metric₂ G (source v)=source (metricKernelProjection metric F v) :=
    DFunLike.congr_fun proj v
  refine ⟨?_,?_,?_⟩
  · ext w
    change T₂ (metricRowRightInverse metric₂ G (output w))=T (metricRowRightInverse metric F w)
    rw [ir,same]
  · ext Q
    change T₂ (metricRowRightInverse metric₂ G (G (source Q)))=T (metricRowRightInverse metric F (F Q))
    rw [rows,ir,same]
  · ext Q
    change T₂ (metricKernelProjection metric₂ G (source Q))=T (metricKernelProjection metric F Q)
    rw [pr,same]
theorem fullDemandParts_sum (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (F : S₁→L[ℝ] N₁) (demand : StrongDual ℝ S₁) :
    fullRowDemand metric F demand+fullKernelDemand metric F demand=demand := by
  ext Q
  change demand (metricRowRightInverse metric F (F Q))+
    demand (Q-metricRowRightInverse metric F (F Q))=demand Q
  rw [map_sub]
  abel

theorem fullRowDemand_annihilator (metric : S₁≃L[ℝ] StrongDual ℝ S₁)
    (positive : ∀ v:S₁,v≠0→0<metric v v) (F : S₁→L[ℝ] N₁) (onto : Surjective F)
    (T : StrongDual ℝ S₁) (ann : ∀ v∈F.ker,T v=0) :
    fullKernelDemand metric F T=0 ∧ fullRowDemand metric F T=T ∧
      ∀ β:StrongDual ℝ N₁, β.comp F=T ↔ β=metricRowCoefficient metric F T := by
  have zero : fullKernelDemand metric F T=0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact ann _ (metricKernelProjection_mem metric positive F onto v)
  have total := fullDemandParts_sum metric F T
  rw [zero,add_zero] at total
  refine ⟨zero,total,?_⟩
  intro β
  constructor
  · intro lift
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := onto z
    exact (DFunLike.congr_fun lift v).trans (DFunLike.congr_fun total v).symm
  · rintro rfl
    exact total

/-- The same full detected demand has the same coefficient after source
and output changes. The two metrics here are independently prescribed
positive metrics. The argument uses the full kernel of the actual row. -/
theorem annihilatingRowCoefficient_transport {S₂ N₂ : Type*}
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S₁,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (F : S₁→L[ℝ] N₁) (G : S₂→L[ℝ] N₂) (onto : Surjective F)
    (E : S₁≃L[ℝ] S₂) (L : N₁≃L[ℝ] N₂) (rows : ∀ v,G (E v)=L (F v))
    (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂) (same : ∀ v,T₂ (E v)=T v)
    (ann : ∀ v∈F.ker,T v=0) :
    (metricRowCoefficient metric₂ G T₂).comp L.toContinuousLinearMap=metricRowCoefficient metric F T ∧
      fullRowDemand metric F T=T ∧ fullRowDemand metric₂ G T₂=T₂ := by
  have onto₂ : Surjective G := by
    intro w
    obtain ⟨z,rfl⟩ := L.surjective w
    obtain ⟨v,rfl⟩ := onto z
    exact ⟨E v,rows v⟩
  have ann₂ (w : S₂) (null : w∈G.ker) : T₂ w=0 := by
    obtain ⟨v,rfl⟩ := E.surjective w
    have hz : G (E v)=0 := null
    have fv : F v=0 := L.injective ((rows v).symm.trans (hz.trans (map_zero L).symm))
    exact (same v).trans (ann v fv)
  obtain ⟨_,old,uniq⟩ := fullRowDemand_annihilator metric pos F onto T ann
  have new := (fullRowDemand_annihilator metric₂ pos₂ G onto₂ T₂ ann₂).2.1
  refine ⟨(uniq _).mp ?_,old,new⟩
  apply ContinuousLinearMap.ext
  intro v
  change metricRowCoefficient metric₂ G T₂ (L (F v))=T v
  rw [←rows v]
  exact (DFunLike.congr_fun new (E v)).trans (same v)

/-- Chain rule for the whole operator on overlapping material
coordinates. The change in the stress coordinate contributes even on
the kernel of the shape. -/
theorem movingShapeChart_derivative {X Z S₂ N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [NormedAddCommGroup N₂] [NormedSpace ℝ N₂]
    (φ : Z→X) (F : X→S₁→L[ℝ] N₁) (G : Z→S₂→L[ℝ] N₂)
    (E : Z→S₁→L[ℝ] S₂) (L : Z→N₁→L[ℝ] N₂) (y : Z)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ E y) (ld : DifferentiableAt ℝ L y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v)) :
    (∀ η v,G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)+fderiv ℝ L y η (F (φ y) v)) ∧
    ∀ η (v : (F (φ y)).ker),G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v) := by
  have eqn : (fun z => (G z).comp (E z))=ᶠ[𝓝 y] fun z => (L z).comp (F (φ z)) :=
    germ.mono (fun _ h => ContinuousLinearMap.ext h)
  have left := gd.hasFDerivAt.clm_comp ed.hasFDerivAt
  have right := ld.hasFDerivAt.clm_comp (fd.hasFDerivAt.comp y pd.hasFDerivAt)
  have deriv (η : Z) (v : S₁) :=
    congrArg (fun C : Z→L[ℝ] S₁→L[ℝ] N₂ => C η v)
      (left.unique (right.congr_of_eventuallyEq eqn))
  refine ⟨deriv,?_⟩
  intro η v
  have zero : F (φ y) v=0 := v.property
  simpa only [zero,map_zero,add_zero] using
    (show G y (fderiv ℝ E y η v)+fderiv ℝ G y η (E y v)=
      L y (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)+fderiv ℝ L y η (F (φ y) v) from deriv η v)

/-- Full readings of the same kernel column in two material charts. Only
the derivative of the output gauge drops out. The change of the stress
basis is evaluated by the same physical mixed demand. -/
theorem movingAnnihilatingRead_chart {X Z S₂ N₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup N₂] [InnerProductSpace ℝ N₂] [FiniteDimensional ℝ N₂]
    (metric : S₁≃L[ℝ] StrongDual ℝ S₁) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S₁,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (φ : Z→X) (F : X→S₁→L[ℝ] N₁) (G : Z→S₂→L[ℝ] N₂)
    (E : Z→S₁≃L[ℝ] S₂) (L : Z→N₁≃L[ℝ] N₂) (y : Z)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ (fun z => (E z).toContinuousLinearMap) y)
    (ld : DifferentiableAt ℝ (fun z => (L z).toContinuousLinearMap) y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v))
    (onto : Surjective (F (φ y))) (T : StrongDual ℝ S₁) (T₂ : StrongDual ℝ S₂)
    (same : ∀ v,T₂ (E y v)=T v) (ann : ∀ v∈(F (φ y)).ker,T v=0) :
    ∀ η (v : (F (φ y)).ker),
      metricRowCoefficient metric₂ (G y) T₂ (fderiv ℝ G y η (E y v))=
        metricRowCoefficient metric (F (φ y)) T (fderiv ℝ F (φ y) (fderiv ℝ φ y η) v)-
        T₂ (fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η v) := by
  intro η v
  have differential := (movingShapeChart_derivative φ F G (fun z => (E z).toContinuousLinearMap)
    (fun z => (L z).toContinuousLinearMap) y pd fd gd ed ld germ).2 η v
  obtain ⟨co,_,new⟩ := annihilatingRowCoefficient_transport metric metric₂ pos pos₂ (F (φ y))
    (G y) onto (E y) (L y) germ.self_of_nhds T T₂ same ann
  let β := metricRowCoefficient metric₂ (G y) T₂
  let V := fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (v:S₁)
  let U := fderiv ℝ F (φ y) (fderiv ℝ φ y η) (v:S₁)
  have tt : β (G y V)=T₂ V := DFunLike.congr_fun new V
  have cc : β (L y U)=metricRowCoefficient metric (F (φ y)) T U := DFunLike.congr_fun co U
  have price : β (G y V+fderiv ℝ G y η (E y v))=β (L y U) := congrArg β differential
  rw [map_add,tt,cc] at price
  change β (fderiv ℝ G y η (E y v))=metricRowCoefficient metric (F (φ y)) T U-T₂ V
  linarith only [price]

end RowTransport

section CoordinateChanges
variable (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "SF₁" => SymmetricSquare Model
local notation "TrS" c => trivializationAt SF₁ (fun x : M => Old x) c
local notation "TrV" c => trivializationAt Model (TangentSpace IM) c
local notation "Anchored" c:arg x:arg => x∈(extChartAt IM c).source

private theorem spectral_stress_base {c x : M} (hx : Anchored c x) : x∈(TrS c).baseSet := by
  change x∈(chartAt Model c).source
  simpa only [extChartAt_source] using hx

private theorem spectral_tangent_base {c x : M} (hx : Anchored c x) : x∈(TrV c).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx

private theorem spectral_tangent_trivialization {c x : M} (hx : Anchored c x) (v : TangentSpace IM x) :
    (chart_tangent_equiv hx).choose v=(TrV c).continuousLinearEquivAt ℝ x (spectral_tangent_base hx) v := by
  let t := TrV c
  have ordinary : x∈(chartAt Model c).source := by simpa only [extChartAt_source] using hx
  have eq : t.continuousLinearMapAt ℝ x=mvfderiv IM (extChartAt IM c) x :=
    (TangentBundle.continuousLinearMapAt_trivializationAt (I:=IM) ordinary).trans
      (ContinuousLinearMap.ext fun _ => rfl)
  calc
    _ = mvfderiv IM (extChartAt IM c) x v := DFunLike.congr_fun (chart_tangent_equiv hx).choose_spec v
    _ = t.continuousLinearMapAt ℝ x v := DFunLike.congr_fun eq.symm v
    _ = _ := t.continuousLinearMapAt_apply_of_mem ℝ (spectral_tangent_base hx) v

private theorem spectral_tangent_change {a c x : M} (ha : Anchored a x) (hc : Anchored c x)
    (v : TangentSpace IM x) :
    (chart_tangent_equiv hc).choose v=(TrV a).coordChangeL ℝ (TrV c) x ((chart_tangent_equiv ha).choose v) := by
  rw [spectral_tangent_trivialization ha,spectral_tangent_trivialization hc,
    ←Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrV a) (TrV c)
      ⟨spectral_tangent_base ha,spectral_tangent_base hc⟩]
  exact congrArg _ (((TrV a).continuousLinearEquivAt ℝ x (spectral_tangent_base ha)).symm_apply_apply v).symm

private theorem spectral_stress_change {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (j : H ≃ₗ[ℝ] SF₁) {a c x : M} (ha : Anchored a x) (hc : Anchored c x)
    (v : StressCoordinateModel n) :
    originalChartTensorEquiv j hc (originalStressFrame b a x ha v)=
      chartMaterialStressFrame j b c ((NativeStress.coordinateEquiv b)
        ((TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v))) := by
  let ta := (TrS a).continuousLinearEquivAt ℝ x (spectral_stress_base ha)
  let tc := (TrS c).continuousLinearEquivAt ℝ x (spectral_stress_base hc)
  let e := NativeStress.coordinateEquiv b
  have eq : (TrS a).coordChangeL ℝ (TrS c) x ((NativeStress.coordinateEquiv b).symm v)=
      tc (ta.symm (e.symm v)) :=
    DFunLike.congr_fun (Trivialization.comp_continuousLinearEquivAt_eq_coord_change (R:=ℝ) (TrS a) (TrS c)
      ⟨spectral_stress_base ha,spectral_stress_base hc⟩).symm _
  rw [eq,←chartMaterialStressFrame_original j b hc]
  apply congrArg (originalChartTensorEquiv j hc)
  change ta.symm (e.symm v)=tc.symm (e.symm (e (tc (ta.symm (e.symm v)))))
  rw [e.symm_apply_apply,tc.symm_apply_apply]

end CoordinateChanges

section MeasuredMaterialNodes

variable {S Y : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (j : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) {c x : M} (hx : x∈(extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source)

local notation "tangAt" => (chart_tangent_equiv hx).choose
local notation "tenAt" => originalChartTensorEquiv j hx
local notation "pullAt" a:arg => (a : StrongDual ℝ Model).comp (tangAt).toContinuousLinearMap


/-- The two finite coordinate models label the same original tensor at the
overlap point. Continuity is taken between the two finite-dimensional
models. -/
def originalStressChartChange {S₂ : Type*} [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
    [FiniteDimensional ℝ S₂] (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M}
    (hx₂ : x∈(extChartAt IM c₂).source) : S≃L[ℝ] S₂ :=
  let e := originalChartTensorEquiv j hx
  let e₂ := originalChartTensorEquiv j₂ hx₂
  let f : S≃ₗ[ℝ] S₂ := {
    toFun := fun v => e₂ (e.symm v)
    invFun := fun w => e (e₂.symm w)
    left_inv := fun v => by simp only [e₂.symm_apply_apply,e.apply_symm_apply]
    right_inv := fun w => by simp only [e.symm_apply_apply,e₂.apply_symm_apply]
    map_add' := fun v w => by simp only [map_add]
    map_smul' := fun a v => by simp only [map_smul, RingHom.id_apply] }
  f.toContinuousLinearEquiv

theorem originalStressChartChange_original {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M}
    (hx₂ : x∈(extChartAt IM c₂).source) (Q : Old x) :
    originalStressChartChange j hx j₂ hx₂ (tenAt Q)=originalChartTensorEquiv j₂ hx₂ Q := by
  change originalChartTensorEquiv j₂ hx₂ ((tenAt).symm (tenAt Q))=_
  rw [(tenAt).symm_apply_apply]

/-- The full pairing of the prescribed stress metric in these particular
coordinates. Both arguments represent original tensors at this point. -/
def originalStressChartForm
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    S→L[ℝ] StrongDual ℝ S := by
  let a : S→ₗ[ℝ] Old x := (tenAt).symm.toLinearMap
  let e : S→L[ℝ] Old x := a.toContinuousLinearMap
  let B : Old x→L[ℝ] StrongDual ℝ (Old x) := stressMetricCLM g x
  let pre : StrongDual ℝ (Old x)→L[ℝ] StrongDual ℝ S :=
    (ContinuousLinearMap.compL ℝ S (Old x) ℝ).flip e
  exact pre.comp (B.comp e)

theorem originalStressChartForm_apply
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (v w : S) :
    originalStressChartForm j hx g v w=stressMetricForm g x ((tenAt).symm v) ((tenAt).symm w) := rfl

private theorem originalStressChartForm_positive
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (v : S) (hv : v≠0) : 0<originalStressChartForm j hx g v v := by
  rw [originalStressChartForm_apply]
  apply stressMetricForm_pos
  intro zero
  exact hv ((tenAt).symm.injective (zero.trans (map_zero (tenAt).symm).symm))

/-- Positivity of the prescribed metric and equality of the two finite
dimensions supply the metric equivalence used by the row projection. -/
def originalPrescribedStressMetric
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    S≃L[ℝ] StrongDual ℝ S := by
  let B := originalStressChartForm j hx g
  have kerB : B.toLinearMap.ker=⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    change v=0
    by_contra nz
    have vanish : B v=0 := hv
    have pos : 0<B v v := originalStressChartForm_positive j hx g v nz
    exact pos.ne' (congrArg (fun r : StrongDual ℝ S => r v) vanish)
  have hi : Injective B.toLinearMap := LinearMap.ker_eq_bot.mp kerB
  let dual : S ≃ₗᵢ[ℝ] StrongDual ℝ S := InnerProductSpace.toDual ℝ S
  have onto : Surjective B.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dual.toLinearEquiv.finrank_eq).mp hi
  exact (LinearEquiv.ofBijective B.toLinearMap ⟨hi,onto⟩).toContinuousLinearEquiv

theorem originalPrescribedStressMetric_apply
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (v w : S) :
    originalPrescribedStressMetric j hx g v w=stressMetricForm g x ((tenAt).symm v) ((tenAt).symm w) := rfl

/-- The full prescribed bilinear form agrees on the overlap for any two
original tensors, including mixed pairings. -/
theorem originalPrescribedStressMetric_change {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (v w : S) :
    originalPrescribedStressMetric j₂ hx₂ g (originalStressChartChange j hx j₂ hx₂ v)
        (originalStressChartChange j hx j₂ hx₂ w)=originalPrescribedStressMetric j hx g v w := by
  let t := originalChartTensorEquiv j₂ hx₂
  change stressMetricForm g x (t.symm (t ((tenAt).symm v))) (t.symm (t ((tenAt).symm w)))=_
  simpa only [t.symm_apply_apply] using (originalPrescribedStressMetric_apply j hx g v w).symm

/-- A supplied coordinate Riesz map represents the prescribed metric exactly
when it agrees on all mixed pairs of original tensors. -/
theorem originalPrescribedStressMetric_eq_iff
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (A : S≃L[ℝ] StrongDual ℝ S) :
    A=originalPrescribedStressMetric j hx g ↔
      ∀ Q V:Old x,A (tenAt Q) (tenAt V)=stressMetricForm g x Q V := by
  constructor
  · rintro rfl Q V
    simpa only [(tenAt).symm_apply_apply] using originalPrescribedStressMetric_apply j hx g (tenAt Q) (tenAt V)
  · intro compare
    apply DFunLike.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have h := compare ((tenAt).symm v) ((tenAt).symm w)
    simp only [(tenAt).apply_symm_apply] at h
    exact h.trans (originalPrescribedStressMetric_apply j hx g v w).symm

/-- A full original forcing uses the inverse tensor coordinate map. -/
def originalStressChartDemand (T : StrongDual ℝ (Old x)) : StrongDual ℝ S :=
  T.comp (tenAt).symm.toLinearMap.toContinuousLinearMap

theorem originalStressChartDemand_original (T : StrongDual ℝ (Old x)) (Q : Old x) :
    originalStressChartDemand j hx T (tenAt Q)=T Q := by
  change T ((tenAt).symm (tenAt Q))=T Q
  rw [(tenAt).symm_apply_apply]

/-- Reading an existing full coordinate demand on the original fiber gives
the unique original functional that returns this same coordinate demand. -/
theorem existsUnique_originalStressChartDemand (T₁ : StrongDual ℝ S) :
    ∃! T : StrongDual ℝ (Old x), originalStressChartDemand j hx T=T₁ := by
  let L := (tenAt).toLinearMap.toContinuousLinearMap
  let T := T₁.comp L
  refine ⟨T,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    change T₁ (tenAt ((tenAt).symm v))=T₁ v
    rw [(tenAt).apply_symm_apply]
  · intro A same
    apply ContinuousLinearMap.ext
    intro Q
    change A Q=T₁ (tenAt Q)
    exact (originalStressChartDemand_original j hx A Q).symm.trans
      (DFunLike.congr_fun same (tenAt Q))

/-- On an actual overlap the right inverse, kernel projector, transpose
coefficient and both summands of the forcing all use the prescribed
metric on the same original stress fiber. Rows are compared by applying
them to each original tensor once. -/
theorem originalPrescribedRow_change {S₂ Y₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [NormedAddCommGroup Y₂]
    [InnerProductSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (F : S→L[ℝ] Y) (G : S₂→L[ℝ] Y₂) (output : Y≃L[ℝ] Y₂)
    (onto : Surjective F) (rows : ∀ Q:Old x,G (originalChartTensorEquiv j₂ hx₂ Q)=output (F (tenAt Q)))
    (T : StrongDual ℝ (Old x)) :
    let source := originalStressChartChange j hx j₂ hx₂
    let m₁ := originalPrescribedStressMetric j hx g
    let m₂ := originalPrescribedStressMetric j₂ hx₂ g
    let T₁ := originalStressChartDemand j hx T
    let T₂ := originalStressChartDemand j₂ hx₂ T
    (metricRowRightInverse m₂ G).comp output.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricRowRightInverse m₁ F) ∧
      (metricKernelProjection m₂ G).comp source.toContinuousLinearMap=
        source.toContinuousLinearMap.comp (metricKernelProjection m₁ F) ∧
      (metricRowCoefficient m₂ G T₂).comp output.toContinuousLinearMap=metricRowCoefficient m₁ F T₁ ∧
      (fullRowDemand m₂ G T₂).comp source.toContinuousLinearMap=fullRowDemand m₁ F T₁ ∧
      (fullKernelDemand m₂ G T₂).comp source.toContinuousLinearMap=fullKernelDemand m₁ F T₁ := by
  intro source m₁ m₂ T₁ T₂
  have pos₁ (v:S) (nz:v≠0) : 0<m₁ v v := originalStressChartForm_positive j hx g v nz
  have pos₂ (v:S₂) (nz:v≠0) : 0<m₂ v v := originalStressChartForm_positive j₂ hx₂ g v nz
  have eqRow (v:S) : G (source v)=output (F v) := by
    obtain ⟨Q,rfl⟩ := (tenAt).surjective v
    rw [show source (tenAt Q)=_ from originalStressChartChange_original j hx j₂ hx₂ Q]
    exact rows Q
  have eqT (v:S) : T₂ (source v)=T₁ v := by
    obtain ⟨Q,rfl⟩ := (tenAt).surjective v
    rw [show source (tenAt Q)=_ from originalStressChartChange_original j hx j₂ hx₂ Q]
    exact (originalStressChartDemand_original j₂ hx₂ T Q).trans (originalStressChartDemand_original j hx T Q).symm
  have energy := originalPrescribedStressMetric_change j hx j₂ hx₂ g
  obtain ⟨inv,proj⟩ := fullMetricRow_transport m₁ m₂ pos₁ pos₂ F G onto source output energy eqRow
  exact ⟨inv,proj,fullDemandParts_transport m₁ m₂ pos₁ pos₂ F G onto source output energy eqRow T₁ T₂ eqT⟩


/-- The physical polar read in the chosen independent stress and tangent
coordinates. -/
def originalMixedChartDemand (A V : StrongDual ℝ (TangentSpace IM x)) : StrongDual ℝ S :=
  mixedStressCovector j (A.comp (tangAt).symm.toContinuousLinearMap)
    (V.comp (tangAt).symm.toContinuousLinearMap)

theorem originalMixedChartDemand_original (A V : StrongDual ℝ (TangentSpace IM x)) (Q : Old x) :
    originalMixedChartDemand j hx A V (tenAt Q)=pencilPolarRow x A V Q := by
  have pull (u : StrongDual ℝ (TangentSpace IM x)) :
      (u.comp (tangAt).symm.toContinuousLinearMap).comp (tangAt).toContinuousLinearMap=u := by
    apply ContinuousLinearMap.ext
    intro v
    change u ((tangAt).symm (tangAt v))=u v
    rw [(tangAt).symm_apply_apply]
  have compare := originalChartTensorEquiv_mixed j hx Q
    (A.comp (tangAt).symm.toContinuousLinearMap) (V.comp (tangAt).symm.toContinuousLinearMap)
  simp only [pull] at compare
  exact compare

theorem originalMixedChartDemand_change {S₂ : Type*} [NormedAddCommGroup S₂]
    [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model)
    {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source) (A V : StrongDual ℝ (TangentSpace IM x)) (v : S) :
    originalMixedChartDemand j₂ hx₂ A V (originalStressChartChange j hx j₂ hx₂ v)=
      originalMixedChartDemand j hx A V v := by
  obtain ⟨Q,rfl⟩ := (tenAt).surjective v
  rw [originalStressChartChange_original]
  exact (originalMixedChartDemand_original j₂ hx₂ A V Q).trans
    (originalMixedChartDemand_original j hx A V Q).symm

/-- The detected physical right contributes the same transpose on both
charts, even when each chart keeps its own fixed positive Riesz map.
For the complete derivative the stress-coordinate correction is the
original mixed polar row evaluated on the transported stress increment. -/
theorem movingOriginalMixedRead_chart {Z X S₂ Y₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂] [FiniteDimensional ℝ Y₂]
    (j₂ : S₂≃ₗ[ℝ] SymmetricSquare Model) {c₂ : M} (hx₂ : x∈(extChartAt IM c₂).source)
    (metric : S≃L[ℝ] StrongDual ℝ S) (metric₂ : S₂≃L[ℝ] StrongDual ℝ S₂)
    (pos : ∀ v:S,v≠0→0<metric v v) (pos₂ : ∀ v:S₂,v≠0→0<metric₂ v v)
    (φ : Z→X) (F : X→S→L[ℝ] Y) (G : Z→S₂→L[ℝ] Y₂)
    (E : Z→S≃L[ℝ] S₂) (L : Z→Y≃L[ℝ] Y₂) (y : Z)
    (center : E y=originalStressChartChange j hx j₂ hx₂)
    (pd : DifferentiableAt ℝ φ y) (fd : DifferentiableAt ℝ F (φ y))
    (gd : DifferentiableAt ℝ G y) (ed : DifferentiableAt ℝ (fun z => (E z).toContinuousLinearMap) y)
    (ld : DifferentiableAt ℝ (fun z => (L z).toContinuousLinearMap) y)
    (germ : ∀ᶠ z in 𝓝 y,∀ v,G z (E z v)=L z (F (φ z) v))
    (onto : Surjective (F (φ y))) (A V : StrongDual ℝ (TangentSpace IM x))
    (right : V.comp (tangAt).symm.toContinuousLinearMap ∈
      (normedMixedStressPencil j (F (φ y)) (A.comp (tangAt).symm.toContinuousLinearMap)).ker) :
    let t₂ := originalChartTensorEquiv j₂ hx₂
    let β := metricRowCoefficient metric (F (φ y)) (originalMixedChartDemand j hx A V)
    let γ := metricRowCoefficient metric₂ (G y) (originalMixedChartDemand j₂ hx₂ A V)
    γ.comp (L y).toContinuousLinearMap=β ∧
    ∀ (Q : Old x),tenAt Q∈(F (φ y)).ker → ∀ η,
      γ (fderiv ℝ G y η (t₂ Q))=β (fderiv ℝ F (φ y) (fderiv ℝ φ y η) (tenAt Q))-
        pencilPolarRow x A V (t₂.symm (fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (tenAt Q))) := by
  intro t₂ β γ
  let T := originalMixedChartDemand j hx A V
  let T₂ := originalMixedChartDemand j₂ hx₂ A V
  have ann : ∀ v∈(F (φ y)).ker,T v=0 :=
    (mem_normedMixedStressPencil_ker_iff j (F (φ y)) (A.comp (tangAt).symm.toContinuousLinearMap)
      (V.comp (tangAt).symm.toContinuousLinearMap)).mp right
  have same (v : S) : T₂ (E y v)=T v := by
    rw [center]
    exact originalMixedChartDemand_change j hx j₂ hx₂ A V v
  refine ⟨(annihilatingRowCoefficient_transport metric metric₂ pos pos₂ (F (φ y)) (G y) onto
    (E y) (L y) germ.self_of_nhds T T₂ same ann).1,?_⟩
  intro Q null η
  let Δ := fderiv ℝ (fun z => (E z).toContinuousLinearMap) y η (tenAt Q)
  have old := movingAnnihilatingRead_chart metric metric₂ pos pos₂ φ F G E L y pd fd gd ed ld
    germ onto T T₂ same ann η ⟨tenAt Q,null⟩
  have point : E y (tenAt Q)=t₂ Q :=
    (congrArg (fun e : S≃L[ℝ] S₂ => e (tenAt Q)) center).trans (originalStressChartChange_original j hx j₂ hx₂ Q)
  have corr : T₂ Δ=pencilPolarRow x A V (t₂.symm Δ) := by
    exact (congrArg (fun d => T₂ d) (t₂.apply_symm_apply Δ).symm).trans
      (originalMixedChartDemand_original j₂ hx₂ A V (t₂.symm Δ))
  change γ (fderiv ℝ G y η (E y (tenAt Q)))=
    β (fderiv ℝ F (φ y) (fderiv ℝ φ y η) (tenAt Q))-T₂ Δ at old
  simpa only [point,corr] using old

/-- Unit normalization in the prescribed metric on the original stress fiber. -/
def prescribedStressDirection
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (x : M) (Q : Old x) : Old x :=
  (Real.sqrt (stressMetricForm g x Q Q))⁻¹ • Q

theorem prescribedStressDirection_kernel_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (Q : Old x) (nz : Q≠0) (rowOp : S→L[ℝ] Y) (null : tenAt Q∈rowOp.ker) :
    let a := Real.sqrt (stressMetricForm g x Q Q)
    let q := prescribedStressDirection g x Q
    0<a ∧ a • q=Q ∧ tenAt q∈rowOp.ker ∧ stressMetricForm g x q q=1 := by
  intro a q
  have pos : 0<stressMetricForm g x Q Q := by
    apply stressMetricForm_pos
    exact nz
  have ha : 0<a := Real.sqrt_pos.mpr pos
  have sq : a^2=stressMetricForm g x Q Q := Real.sq_sqrt pos.le
  have scale : q=a⁻¹ • Q := rfl
  refine ⟨ha,by rw [scale,smul_smul,mul_inv_cancel₀ ha.ne',one_smul],?_,?_⟩
  · rw [scale,map_smul]
    exact rowOp.ker.smul_mem _ null
  · rw [scale]
    change stressMetricCLM g x (a⁻¹ • Q) (a⁻¹ • Q)=1
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change a⁻¹ * (a⁻¹ * stressMetricForm g x Q Q)=1
    rw [← sq]
    field_simp [ha.ne']

/-- The chosen finite-source event may be retained, including the same recovered
old stress and the two signed Haar cells, while testing a nonzero original tensor. -/
theorem on_full_original_kernel_of_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (rowOp : S→L[ℝ] Y)
    (event : S→Prop)
    (onUnit : ∀ v∈rowOp.ker,stressMetricForm g x ((tenAt).symm v) ((tenAt).symm v)=1 → event v)
    (Q : Old x) (nz : Q≠0) (null : tenAt Q∈rowOp.ker) :
    let a := Real.sqrt (stressMetricForm g x Q Q)
    let v := tenAt (prescribedStressDirection g x Q)
    0<a ∧ a • v=tenAt Q ∧ event v := by
  intro a v
  obtain ⟨ha,scale,member,unit⟩ := prescribedStressDirection_kernel_unit j hx g Q nz rowOp null
  refine ⟨ha,((tenAt).map_smul a _).symm.trans (congrArg tenAt scale),onUnit v member ?_⟩
  simpa only [v,(tenAt).symm_apply_apply] using unit

/-- Pull the full derivative at this point back in both of its arguments. -/
def originalSampleJetAt (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (v : TangentSpace IM x) (Q : Old x) : Y :=
  rowJet (tangAt v) (tenAt Q)

/-- The two real tables on the original material tangent space. The second table
tests the supplied full derivative on each actual stress, at this material point. -/
def originalSampleTables (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a v : StrongDual ℝ Model) (Q : Fin 2→Old x) :
    Matrix (Fin n) (Fin 2) ℝ × Matrix (Fin n) (Fin 2) ℝ :=
  (fun i k => e.coord i (tangAt (pencilStressTangent x (Q k) (pullAt v))),
   fun i k => metricRowCoefficient metric rowOp (mixedStressCovector j a v)
     (originalSampleJetAt j hx rowJet ((tangAt).symm (e i)) (Q k)))

theorem full_table_original_sample (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a v : StrongDual ℝ Model) (left : Fin 2→S) :
    fullShapeJetTable j metric e (rowOp,rowJet) a v left=
      originalSampleTables j hx metric e rowOp rowJet a v (fun k => (tenAt).symm (left k)) := by
  apply Prod.ext
  · funext i k
    have h := originalChartTensorEquiv_position j hx e ((tenAt).symm (left k)) v i
    rw [show pencilChartEquiv j hx = (tenAt) from rfl,(tenAt).apply_symm_apply] at h
    exact h
  · funext i k
    change _ = metricRowCoefficient metric rowOp (mixedStressCovector j a v)
      (rowJet (tangAt ((tangAt).symm (e i))) (tenAt ((tenAt).symm (left k))))
    rw [(tangAt).apply_symm_apply,(tenAt).apply_symm_apply]
    rfl

/-- Transport of the actual ordinary mixed equations to intrinsic cotangents
and tensors. The signed margin scales with the norm of the input tensor in
the prescribed metric. Both real first-order tables use the same full jet. -/
theorem source_sample_original_signed_rows
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a : StrongDual ℝ Model) (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S)
    (H : Matrix (Fin n) (Fin n) ℂ) (physical : NativePhysicalSampleAt j metric e rowOp rowJet a right left H)
    (Q : Old x) (nz : Q≠0) (sg r : ℝ)
    (signed : r<sg*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q))) :
    let angle := pullAt a
    let rights := fun k => pullAt (right k)
    let actual := fun k => (tenAt).symm (left k)
    let tables := fun k => originalSampleTables j hx metric e rowOp rowJet a (right k) actual
    r*Real.sqrt (stressMetricForm g x Q Q)<sg*pencilPolarRow x angle angle Q ∧
    (∀ k (P : Old x),tenAt P∈rowOp.ker → pencilPolarRow x angle (rights k) P=0) ∧
    (∀ k,tenAt (actual k)∈rowOp.ker ∧
      ∀ v : StrongDual ℝ (TangentSpace IM x),pencilPolarRow x angle v (actual k)=0) ∧
    nativePhysicalPair j metric e rowOp rowJet a right left=
      (openedRightTable (fun k => (tables k).1),openedRightTable (fun k => (tables k).2)) := by
  intro angle rights actual tables
  have pos : 0<stressMetricForm g x Q Q := by
    apply stressMetricForm_pos
    exact nz
  let length := Real.sqrt (stressMetricForm g x Q Q)
  have hlen : 0<length := Real.sqrt_pos.mpr pos
  have unitRep : length • prescribedStressDirection g x Q=Q := by
    change length • (length⁻¹ • Q)=Q
    rw [smul_smul,mul_inv_cancel₀ hlen.ne',one_smul]
  refine ⟨?_,?_,?_,?_⟩
  · have eval : length*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q))=
        pencilPolarRow x angle angle Q := by
      calc
        _ = mixedStressCovector j a a (tenAt (length • prescribedStressDirection g x Q)) := by
          rw [map_smul,map_smul,smul_eq_mul]
        _ = _ := by
          rw [unitRep]
          exact originalChartTensorEquiv_mixed j hx Q a a
    change r*length<sg*pencilPolarRow x angle angle Q
    rw [← eval]
    calc
      _ < (sg*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q)))*length :=
        mul_lt_mul_of_pos_right signed hlen
      _ = _ := by ring
  · intro k P member
    have killed : right k∈(normedMixedStressPencil j rowOp a).ker := physical.1 k
    exact (originalChartTensorEquiv_mixed j hx P a (right k)).symm.trans
      ((mem_normedMixedStressPencil_ker_iff j rowOp a (right k)).mp killed _ member)
  · intro k
    have hleft := physical.2.1 k
    refine ⟨by simpa only [actual,(tenAt).apply_symm_apply] using hleft.1,?_⟩
    intro v
    let w := v.comp (tangAt).symm.toContinuousLinearMap
    have back : pullAt w=v := by
      ext t
      change v ((tangAt).symm (tangAt t))=v t
      rw [(tangAt).symm_apply_apply]
    have mixed := originalChartTensorEquiv_mixed j hx (actual k) a w
    rw [back] at mixed
    rw [←mixed]
    simpa only [actual,show pencilChartEquiv j hx = (tenAt) from rfl,(tenAt).apply_symm_apply] using hleft.2 w
  · change (openedRightTable _,openedRightTable _)=_
    have each (k : Fin 2) : fullShapeJetTable j metric e (rowOp,rowJet) a (right k) left=tables k :=
      full_table_original_sample j hx metric e rowOp rowJet a (right k) left
    simp only [each]

/-- On a surjective full row, P04's metric coefficient is the unique
transpose solution for the indicated pair of original material covectors. -/
theorem original_sample_metric_row_eq
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S,v≠0→0<metric v v)
    (rowOp : S→L[ℝ] Y) (onto : Surjective rowOp) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j rowOp a v=0) (reader : StrongDual ℝ Y) :
    (∀ Q : Old x,reader (rowOp (tenAt Q))=pencilPolarRow x (pullAt a) (pullAt v) Q) ↔
    reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) := by
  have compare : (reader.comp rowOp=mixedStressCovector j a v) ↔
      reader=metricRowCoefficient metric rowOp (mixedStressCovector j a v) :=
    mixedStressCovector_coefficient_iff j rowOp onto metric positive a v null reader
  rw [← compare]
  constructor
  · intro h
    ext s
    obtain ⟨Q,rfl⟩ := (tenAt).surjective s
    exact (h Q).trans (originalChartTensorEquiv_mixed j hx Q a v).symm
  · intro h Q
    exact (DFunLike.congr_fun h (tenAt Q)).trans (originalChartTensorEquiv_mixed j hx Q a v)


/-- Both real matrices of an ordinary node expressed on original material
tangents and stresses, followed by the very same complex change of right pair. -/
def originalOpenedPair (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (a : StrongDual ℝ Model) (right : Fin 2→StrongDual ℝ Model) (actual : Fin 2→Old x) :
    Matrix (Fin n) (Fin 2) ℂ × Matrix (Fin n) (Fin 2) ℂ :=
  let t := fun k => originalSampleTables j hx metric e rowOp rowJet a (right k) actual
  (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))

/-- A measured node on the normalized chart tensor gives the actual intrinsic
signed reading on the input tensor. The interpolation, two positive matrices,
irrational rate and opened correction all use the original sample's Hessian. -/
theorem measured_signed_node_on_original_cone
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (metric : S≃L[ℝ] StrongDual ℝ S) (e : Basis (Fin n) ℝ Model)
    (rowOp : S→L[ℝ] Y) (rowJet : Model→L[ℝ] S→L[ℝ] Y)
    (Q : Old x) (nz : Q≠0) (sg r : ℝ)
    (node : ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ left : Fin 2→S,
      ∃ H : Matrix (Fin n) (Fin n) ℂ,
        let tab := nativePhysicalPair j metric e rowOp rowJet a right left
        let rate := nativePhysicalRatio j metric e rowOp rowJet a right left H
        r<sg*mixedStressCovector j a a (tenAt (prescribedStressDirection g x Q)) ∧
        finrank ℝ (mixedStressPencil j rowOp a).ker=2 ∧ NativePhysicalSampleAt j metric e rowOp rowJet a right left H ∧
        (phaseImaginaryWeight H).PosDef ∧ (phaseRowGram tab.1 tab.2).PosDef ∧
        Irrational rate ∧ OpenedScalarCorrection e a H tab.1 tab.2) :
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 2→Old x,∃ H : Matrix (Fin n) (Fin n) ℂ,
      let angle := pullAt a
      let left := fun k => tenAt (actual k)
      let tab := originalOpenedPair j hx metric e rowOp rowJet a right actual
      let rate := nativePhysicalRatio j metric e rowOp rowJet a right left H
      r*Real.sqrt (stressMetricForm g x Q Q)<sg*pencilPolarRow x angle angle Q ∧
      (∀ k (P : Old x),tenAt P∈rowOp.ker → pencilPolarRow x angle (pullAt (right k)) P=0) ∧
      (∀ k,tenAt (actual k)∈rowOp.ker ∧
        ∀ v : StrongDual ℝ (TangentSpace IM x),pencilPolarRow x angle v (actual k)=0) ∧
      finrank ℝ (mixedStressPencil j rowOp a).ker=2 ∧ NativePhysicalSampleAt j metric e rowOp rowJet a right left H ∧
      H.transpose=H ∧ H*tab.1=tab.2 ∧ (phaseImaginaryWeight H).PosDef ∧
      (phaseRowGram tab.1 tab.2).PosDef ∧ Irrational rate ∧ OpenedScalarCorrection e a H tab.1 tab.2 := by
  obtain ⟨a,b₁,L,H,floor,rank,atNode,imag,gram,irr,correct⟩ := node
  let actual := fun k => (tenAt).symm (L k)
  have back : (fun k => tenAt (actual k))=L := funext (fun k => (tenAt).apply_symm_apply (L k))
  obtain ⟨intrinsic,rightKernel,leftKernel,tabEq⟩ :=
    source_sample_original_signed_rows j hx g metric e rowOp rowJet a b₁ L H atNode Q nz sg r floor
  change nativePhysicalPair j metric e rowOp rowJet a b₁ L=originalOpenedPair j hx metric e rowOp rowJet a b₁ actual at tabEq
  refine ⟨a,b₁,actual,H,?_⟩
  dsimp only
  rw [back,←tabEq]
  exact ⟨intrinsic,rightKernel,leftKernel,rank,atNode,atNode.2.2.1,atNode.2.2.2.1,imag,gram,irr,correct⟩


section PhysicalNamedOutput
variable {h : ℕ}
local notation "OutAt" => CriticalEmbedding.E h

/-- Coordinates of the full metric transpose solution in the actual ordered
Euclidean row space. -/
def namedMixedStressRow (metric : S≃L[ℝ] StrongDual ℝ S) (C₁ : S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) : Fin h→ℝ :=
  fun i => metricRowCoefficient metric C₁ (mixedStressCovector j a v)
    ((EuclideanSpace.basisFun (Fin h) ℝ) i)

theorem chartOutputCovector_coordinates (e : Fin h→ℝ) (i : Fin h) :
    chartOutputCovector e ((EuclideanSpace.basisFun (Fin h) ℝ) i)=e i := by
  simp [chartOutputCovector_apply,EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem namedMixedStressRow_covector (metric : S≃L[ℝ] StrongDual ℝ S) (C₁ : S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) :
    chartOutputCovector (namedMixedStressRow j metric C₁ a v)=metricRowCoefficient metric C₁ (mixedStressCovector j a v) := by
  let basis := EuclideanSpace.basisFun (Fin h) ℝ
  apply ContinuousLinearMap.ext
  intro y
  have lin : (chartOutputCovector (namedMixedStressRow j metric C₁ a v)).toLinearMap=
      (metricRowCoefficient metric C₁ (mixedStressCovector j a v)).toLinearMap :=
    basis.toBasis.ext (fun i => chartOutputCovector_coordinates _ i)
  exact DFunLike.congr_fun lin y

/-- The all-tensor equation characterizes the entire tuple of named rows.
It is obtained from the two kernel tests and the actual onto shape, without
supplying a separate physical transpose solution. -/
theorem named_full_transpose_iff
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (C₁ : S→L[ℝ] OutAt) (onto : Surjective C₁) (a v : StrongDual ℝ Model)
    (null : mixedStressPencil j C₁ a v=0) (e : Fin h→ℝ) :
    (∀ Q : Old x,∑ i,e i*(C₁ (tenAt Q)) i=pencilPolarRow x (pullAt a) (pullAt v) Q) ↔
      e=namedMixedStressRow j metric C₁ a v := by
  have row := original_sample_metric_row_eq j hx metric positive C₁ onto a v null (chartOutputCovector e)
  simp only [chartOutputCovector_apply] at row
  rw [row]
  constructor
  · intro eq
    funext i
    have same := DFunLike.congr_fun eq ((EuclideanSpace.basisFun (Fin h) ℝ) i)
    simpa only [chartOutputCovector_coordinates,namedMixedStressRow] using same
  · rintro rfl
    exact namedMixedStressRow_covector j metric C₁ a v

/-- Real position and named velocity coefficients for every left tensor,
before either high-group or two-column complex assembly. -/
def namedOriginalJetTable {J : Type*} (coords : Basis (Fin n) ℝ Model)
    (rowJet : Model→L[ℝ] S→L[ℝ] OutAt) (v : StrongDual ℝ Model) (Q : J→Old x) (e : Fin h→ℝ) :
    Matrix (Fin n) J ℝ × Matrix (Fin n) J ℝ :=
  (fun i k => coords.coord i (tangAt (pencilStressTangent x (Q k) (pullAt v))),
   fun i k => ∑ l,e l*(originalSampleJetAt j hx rowJet ((tangAt).symm (coords i)) (Q k)) l)

theorem fullShapeJetTableFor_named {J : Type*} (metric : S≃L[ℝ] StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (D₁ : Model→L[ℝ] S→L[ℝ] OutAt)
    (a v : StrongDual ℝ Model) (Q : J→Old x) :
    fullShapeJetTableFor j metric coords (C₁,D₁) a v (fun i => tenAt (Q i)) =
      namedOriginalJetTable j hx coords D₁ v Q (namedMixedStressRow j metric C₁ a v) := by
  apply Prod.ext
  · funext i k
    exact originalChartTensorEquiv_position j hx coords (Q k) v i
  · funext i k
    let e := namedMixedStressRow j metric C₁ a v
    change metricRowCoefficient metric C₁ (mixedStressCovector j a v) (D₁ (coords i) (tenAt (Q k))) =
      ∑ l,e l*(D₁ (tangAt ((tangAt).symm (coords i))) (tenAt (Q k))) l
    rw [(tangAt).apply_symm_apply,←namedMixedStressRow_covector j metric C₁ a v,chartOutputCovector_apply]

/-- Both ordinary rows are bought from the current full shape, on every
original stress. The interpolation equation and the derivative table use the
same sampled node and the same full output, including off-kernel readings. -/
theorem actual_sample_named_transpose
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (onto : Surjective C₁)
    (D₁ : Model→L[ℝ] S→L[ℝ] OutAt) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (sample : NativePhysicalSampleAt j metric coords C₁ D₁ a right left H) :
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j metric C₁ a (right k)
    let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ k (P : Old x),∑ i,e k i*(C₁ (tenAt P)) i=
        pencilPolarRow x (pullAt a) (pullAt (right k)) P) ∧
    (∀ k (f : Fin h→ℝ),(∀ P : Old x,∑ i,f i*(C₁ (tenAt P)) i=
        pencilPolarRow x (pullAt a) (pullAt (right k)) P) → f=e k) ∧
    nativePhysicalPair j metric coords C₁ D₁ a right left=pair ∧
    H*pair.1=pair.2 := by
  intro actual e t pair
  have iffRow (k : Fin 2) := named_full_transpose_iff j hx metric positive C₁ onto a (right k) (sample.1 k)
  have sameLeft : (fun k => tenAt (actual k))=left := funext (fun k => (tenAt).apply_symm_apply (left k))
  have table (k : Fin 2) : fullShapeJetTable j metric coords (C₁,D₁) a (right k) left=t k := by
    have eq := fullShapeJetTableFor_named j hx metric coords C₁ D₁ a (right k) actual
    rw [sameLeft] at eq
    exact eq
  have pairEq : nativePhysicalPair j metric coords C₁ D₁ a right left=pair := by
    change (openedRightTable _,openedRightTable _)=_
    simp only [table,pair]
  refine ⟨fun k => (iffRow k (e k)).mpr rfl,fun k f => (iffRow k f).mp,pairEq,?_⟩
  rw [←pairEq]
  exact sample.2.2.2.1

/-- The two full-transpose equations and all 96 original material tensors
of one installed structured target. The actual target, charged Gram rank,
surjective normal block and three independent reading forms stay on the
input high group. -/
theorem installed_high_named_transpose
    (metric : S≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S,s≠0 → 0<metric s s)
    (coords : Basis (Fin n) ℝ Model) (C₁ : S→L[ℝ] OutAt) (D₁ : Model→L[ℝ] S→L[ℝ] OutAt)
    (stress : Old x) (sg : ℝ) (success : InstalledCubicSuccess j metric coords C₁ D₁ (tenAt stress) sg) :
    ∃ a : StrongDual ℝ Model,∃ right : Fin 2→StrongDual ℝ Model,∃ actual : Fin 96→Old x,
      let left := fun k => tenAt (actual k)
      let e := fun k => namedMixedStressRow j metric C₁ a (right k)
      let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
      let X₁ := columnsOfRealImag (t 0).1 (t 1).1
      let F₁ := columnsOfRealImag (t 0).2 (t 1).2
      let rawTables := fun k => fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) left
      (∀ k (P : Old x),∑ i,e k i*(C₁ (tenAt P)) i=pencilPolarRow x (pullAt a) (pullAt (right k)) P) ∧
      (∀ k (r₁ : Fin h→ℝ),(∀ P : Old x,∑ i,r₁ i*(C₁ (tenAt P)) i=
        pencilPolarRow x (pullAt a) (pullAt (right k)) P) → r₁=e k) ∧
      (∀ k,rawTables k=t k) ∧
      pairStructuredReading (fun k => (rawTables k).1,fun k => (rawTables k).2)=
        cubicStructuredReading (fun ν σ => (t ν).1.transpose*(t σ).2) ∧
      0<sg*pencilPolarRow x (pullAt a) (pullAt a) stress ∧ finrank ℝ (mixedStressPencil j C₁ a).ker=96 ∧
      Surjective C₁ ∧ (∀ k,mixedStressPencil j C₁ a (right k)=0) ∧
      (∀ k,left k∈C₁.ker ∧ ∀ v,mixedStressCovector j a v (left k)=0) ∧
      LinearIndependent ℝ right ∧ LinearIndependent ℝ actual ∧
      Surjective ((rankQNormalBlock (mixedStressRieszPencil j C₁ a)).comp (mixedStressRieszPencil j C₁)) ∧
      9≤((phaseRowGram X₁ F₁).map Complex.re).rank ∧
      ∃ v : Fin 96→ℝ, LinearIndependent ℝ (fun k => physicalReadingForms X₁ F₁ k v) := by
  obtain ⟨a,right,source,full,rank,sign,rightNull,leftNull,rightInd,leftInd,normal,gram,read⟩ := success
  let actual := fun k => (tenAt).symm (source k)
  let e := fun k => namedMixedStressRow j metric C₁ a (right k)
  let t := fun k => namedOriginalJetTable j hx coords D₁ (right k) actual (e k)
  have left : (fun k => tenAt (actual k))=source := funext (fun k => (tenAt).apply_symm_apply (source k))
  have eq (k : Fin 2) : fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) source=t k := by
    have h₁ := fullShapeJetTableFor_named j hx metric coords C₁ D₁ a (right k) actual
    rwa [left] at h₁
  have name (k : Fin 2) := named_full_transpose_iff j hx metric positive C₁ full a (right k) (rightNull k)
  have actualInd : LinearIndependent ℝ actual :=
    leftInd.map' (tenAt).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (tenAt).symm.injective)
  refine ⟨a,right,actual,?_⟩
  intro left' e' t' X₁ F₁ rawTables
  have tt (k : Fin 2) : rawTables k=t' k := by
    change fullShapeJetTableFor j metric coords (C₁,D₁) a (right k) (fun i => tenAt (actual i))=t k
    rw [left]
    exact eq k
  refine ⟨fun k => (name k (e k)).mpr rfl,fun k f => (name k f).mp,tt,?_,?_,rank,full,
    rightNull,?_,rightInd,actualInd,normal,?_,?_⟩
  · rw [pairStructuredReading_prod]
    simp only [tt]
  · rwa [←originalChartTensorEquiv_mixed j hx stress a a]
  · intro k
    change tenAt ((tenAt).symm (source k))∈C₁.ker ∧
      ∀ v,mixedStressCovector j a v (tenAt ((tenAt).symm (source k)))=0
    simpa only [(tenAt).apply_symm_apply] using leftNull k
  · simpa only [X₁,F₁,eq] using gram
  · simpa only [X₁,F₁,eq] using read

/-- Every output covector is determined by its coefficients in the actual
named orthonormal basis. -/
theorem named_output_from_basis (r : StrongDual ℝ OutAt) :
    chartOutputCovector (fun i => r ((EuclideanSpace.basisFun (Fin h) ℝ) i))=r := by
  let basis := EuclideanSpace.basisFun (Fin h) ℝ
  have eq : (chartOutputCovector (fun i => r (basis i))).toLinearMap=r.toLinearMap :=
    basis.toBasis.ext (fun i => chartOutputCovector_coordinates _ i)
  exact ContinuousLinearMap.ext (fun y => DFunLike.congr_fun eq y)

/-- Named coordinates of the actual mean coefficient. The factor comes from
the real normal strain; forcing is any covector on the complete stress space. -/
def namedMeanRow (metric : S≃L[ℝ] StrongDual ℝ S) (row : S→L[ℝ] OutAt) (forcing : StrongDual ℝ S) :
    Fin h→ℝ :=
  fun i => ((-1/2 : ℝ) • metricRowCoefficient metric row forcing) ((EuclideanSpace.basisFun (Fin h) ℝ) i)

theorem original_named_mean_decomposition
    (metric : S≃L[ℝ] StrongDual ℝ S) (row : S→L[ℝ] OutAt) (forcing : StrongDual ℝ S) (A : Old x) :
    let Q := tenAt A
    let e := namedMeanRow metric row forcing
    forcing Q= -2*(∑ i,e i*(row Q) i)+forcing (metricKernelProjection metric row Q) := by
  intro Q e
  have rep := DFunLike.congr_fun (named_output_from_basis ((-1/2 : ℝ) • metricRowCoefficient metric row forcing))
    (row Q)
  change chartOutputCovector e (row Q)=((-1/2 : ℝ) • metricRowCoefficient metric row forcing) (row Q) at rep
  rw [chartOutputCovector_apply] at rep
  rw [rep]
  change forcing Q= -2*((-1/2 : ℝ)*forcing (metricRowRightInverse metric row (row Q)))+
    forcing (Q-metricRowRightInverse metric row (row Q))
  rw [map_sub]
  ring

/-- The full spatial jet of a calibrated kernel frame can be tested without
choosing a continuation of any of its vectors. Differentiating the weighted
kernel projection of the given chart supplies that continuation. -/
theorem original_named_projection_differential
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    (onto : ∀ z∈Ω,Surjective (row z)) {y : Model} (inside : y∈Ω)
    (a v : StrongDual ℝ Model) (u : Model) (Q : S) (null : Q∈(row y).ker) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let read := namedMixedStressRow j (met y) (row y) a v
    (-pencilPolarRow x (pullAt a) (pullAt v) ((tenAt).symm (fderiv ℝ proj y u Q))) =
      ∑ l,read l*(fderiv ℝ row y u Q) l := by
  intro proj read
  have derivative := fderiv_metricKernelProjection_apply_of_mem opened met row smoothMet smoothRow
    positive onto inside u Q null
  have polar := originalChartTensorEquiv_mixed j hx ((tenAt).symm (fderiv ℝ proj y u Q)) a v
  rw [show pencilChartEquiv j hx = (tenAt) from rfl,(tenAt).apply_symm_apply] at polar
  calc
    _ = -mixedStressCovector j a v (fderiv ℝ proj y u Q) := congrArg (fun w : ℝ => -w) polar.symm
    _ = metricRowCoefficient (met y) (row y) (mixedStressCovector j a v) (fderiv ℝ row y u Q) := by
      rw [show fderiv ℝ proj y u Q= -metricRowRightInverse (met y) (row y) (fderiv ℝ row y u Q)
        from derivative,map_neg,neg_neg]
      rfl
    _ = _ := by
      rw [←namedMixedStressRow_covector j (met y) (row y) a v,chartOutputCovector_apply]

/-- Read the same sampled node in a smooth normal mean chart. Its forcing
keeps its kernel component on every stress. Both mixed readers annihilate
that component, and the derivative of the true weighted kernel projection
gives every entry of the opened velocity table at this material point. -/
theorem original_normal_mean_sample_readings
    (Ω : Set Model) (opened : IsOpen Ω) (met : Model→S≃L[ℝ] StrongDual ℝ S)
    (row : Model→S→L[ℝ] OutAt) (smoothMet : ContDiffOn ℝ 1 (fun z => (met z).toContinuousLinearMap) Ω)
    (smoothRow : ContDiffOn ℝ 1 row Ω) (positive : ∀ z∈Ω,∀ Q:S,Q≠0 → 0<met z Q Q)
    (onto : ∀ z∈Ω,Surjective (row z)) {y : Model} (inside : y∈Ω) (forcing : StrongDual ℝ S)
    (coords : Basis (Fin n) ℝ Model) (a : StrongDual ℝ Model)
    (right : Fin 2→StrongDual ℝ Model) (left : Fin 2→S) (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt j (met y) coords (row y) (fderiv ℝ row y) a right left H) :
    let proj := fun z => metricKernelProjection (met z) (row z)
    let means := namedMeanRow (met y) (row y) forcing
    let actual := fun k => (tenAt).symm (left k)
    let e := fun k => namedMixedStressRow j (met y) (row y) a (right k)
    let t := fun k => namedOriginalJetTable j hx coords (fderiv ℝ row y) (right k) actual (e k)
    let pair := (openedRightTable (fun k => (t k).1),openedRightTable (fun k => (t k).2))
    (∀ A : Old x,let Q := tenAt A
      forcing Q= -2*(∑ i,means i*(row y Q) i)+forcing (proj y Q)) ∧
    (∀ k (A : Old x),pencilPolarRow x (pullAt a) (pullAt (right k)) ((tenAt).symm (proj y (tenAt A)))=0) ∧
    (∀ k (f₁ : Fin h→ℝ),
      (∀ A : Old x,∑ i,f₁ i*(row y (tenAt A)) i=pencilPolarRow x (pullAt a) (pullAt (right k)) A) ↔
        f₁=e k) ∧
    (∀ k i l,(t k).2 i l= -pencilPolarRow x (pullAt a) (pullAt (right k))
      ((tenAt).symm (fderiv ℝ proj y (coords i) (left l)))) ∧
    nativePhysicalPair j (met y) coords (row y) (fderiv ℝ row y) a right left=pair ∧ H*pair.1=pair.2 := by
  intro proj means actual e t pair
  obtain ⟨_,_,pairEq,hess⟩ := actual_sample_named_transpose j hx (met y) (positive y inside)
    coords (row y) (onto y inside) (fderiv ℝ row y) a right left H physical
  refine ⟨original_named_mean_decomposition j hx (met y) (row y) forcing,?_,?_,?_,pairEq,hess⟩
  · intro k A
    let Q := proj y (tenAt A)
    have null : Q∈(row y).ker :=
      metricKernelProjection_mem (met y) (positive y inside) (row y) (onto y inside) (tenAt A)
    have killed := (mem_normedMixedStressPencil_ker_iff j (row y) a (right k)).mp (physical.1 k) Q null
    have polar := originalChartTensorEquiv_mixed j hx ((tenAt).symm Q) a (right k)
    rw [show pencilChartEquiv j hx = (tenAt) from rfl,(tenAt).apply_symm_apply] at polar
    exact polar.symm.trans killed
  · intro k f₁
    exact named_full_transpose_iff j hx (met y) (positive y inside) (row y) (onto y inside)
      a (right k) (physical.1 k) f₁
  · intro k i l
    change (∑ z,(e k z)*(fderiv ℝ row y (tangAt ((tangAt).symm (coords i))) (tenAt ((tenAt).symm (left l)))) z)=_
    rw [(tangAt).apply_symm_apply,(tenAt).apply_symm_apply]
    exact (original_named_projection_differential j hx Ω opened met row smoothMet smoothRow positive onto inside
      a (right k) (coords i) (left l) (physical.2.1 l).1).symm


end PhysicalNamedOutput
end MeasuredMaterialNodes
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.MeasuredLemmas
