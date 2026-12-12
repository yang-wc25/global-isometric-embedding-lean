import CriticalEmbedding.Coefficients.NativeMovingKernelAtlas
import CriticalEmbedding.SignedPencils.P04.NormalizedStressTransport
import CriticalEmbedding.Convergence.PhysicalTerminalReferenceJets
import CriticalEmbedding.Convergence.PhysicalAnalyticClass
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.NewBatch08.PacketFamilyJets
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import CriticalEmbedding.Convergence.PhysicalFeedbackWindows
import CriticalEmbedding.Coefficients.NativeNormalizedPacketPrice
import CriticalEmbedding.Coefficients.KernelJetTransport
import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Coefficients.NativePolarSeedElection
import CriticalEmbedding.Coefficients.NativeElectedTerminalDisplacement
import GlobalEmbedding.Offline.LocalKernelGain
import GlobalEmbedding.Offline.LocalSmoothingEstimates
import GlobalEmbedding.Offline.FixedSmoothingKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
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

/- Check the terminal packet and prefix price proofs without
the pending elected material data. This isolated branch is not for merging. -/
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.TerminalLemmas
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Set Module Function Filter Bundle Manifold Matrix MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open Endpoint Convergence Convergence.Smoothing NewBatch01 NewBatch06 NewBatch09 Correction.IntegerCarriers Reference Installation
open Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open NativeStress NativeStress.ElectedRows NativeStress.ElectedRows.PacketColumns
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise TensorProduct Bundle MeasureTheory

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 2400000

section TerminalRadiusCancellation

open CriticalEmbedding.Installation CriticalEmbedding.Installation.FiniteInstallationFamily
  CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing

/-- A paid displacement with slope `L * r` at radius `r` is read at the final
radius `s` with slope `L * s`. The second derivative has factor one.
Every further derivative contributes one factor `s / r`. The array is
the full ambient derivative of the maps on their common physical chart. -/
theorem normalized_native_increment_at_terminal {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (before after:X→Y) (c y:X)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ)
    (Z:ContinuousMultilinearMap ℝ (fun _:Fin (k+2)=>X) Y)
    (old:ContDiffAt ℝ (k+2:ℕ) before (c+(s:ℝ) • y))
    (next:ContDiffAt ℝ (k+2:ℕ) after (c+(s:ℝ) • y))
    (increment : let x:=c+(s:ℝ) • y
      iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
        iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=(L*(r:ℝ)) • Z) :
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition after c s) y-
        iteratedFDeriv ℝ (k+2) (nativePosition before c s) y)=((s:ℝ)/(r:ℝ))^k • Z := by
  let x:=c+(s:ℝ) • y
  let gap:=iteratedFDeriv ℝ (k+2) after x-iteratedFDeriv ℝ (k+2) before x
  have atRadius (f:X→Y) (reg:ContDiffAt ℝ (k+2:ℕ) f x) :
      iteratedFDeriv ℝ (k+2) (nativePosition f x r) 0=
        (r:ℝ)^(k+1) • iteratedFDeriv ℝ (k+2) f x := by
    have reg₀:ContDiffAt ℝ (k+2:ℕ) f (x+(r:ℝ) • (0:X)):=by simpa only [smul_zero,add_zero] using reg
    simpa only [smul_zero,add_zero] using iteratedFDeriv_nativePosition_succ f x r (k+1) 0 reg₀
  have fromStage : (r:ℝ)^(k+1) • gap=(L*(r:ℝ)) • Z := by
    change iteratedFDeriv ℝ (k+2) (nativePosition after x r) 0-
      iteratedFDeriv ℝ (k+2) (nativePosition before x r) 0=_ at increment
    simpa only [atRadius after next,atRadius before old,←smul_sub,gap] using increment
  rw [iteratedFDeriv_nativePosition_succ after c s (k+1) y next,
    iteratedFDeriv_nativePosition_succ before c s (k+1) y old,←smul_sub,smul_smul]
  change (μ⁻¹*(s:ℝ)^(k+1)) • gap=_
  have factor: μ⁻¹*(s:ℝ)^(k+1)=(((s:ℝ)/(r:ℝ))^k*(L*(r:ℝ))⁻¹)*(r:ℝ)^(k+1):=by
    rw [slope,div_pow,pow_succ,pow_succ]
    field_simp [pos.ne',s.property.ne',r.property.ne']
    <;> ring
  rw [factor,mul_smul,fromStage,smul_smul]
  simp only [mul_assoc,inv_mul_cancel₀ (mul_pos pos r.property).ne',mul_one]

private theorem added_profile_positive_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F G Z:X→Y) (v:Y) (a:ℝ) (k:ℕ) {atX:X}
    (f:ContDiffAt ℝ (k+2:ℕ) F atX) (z:ContDiffAt ℝ (k+2:ℕ) Z atX)
    (eqn:G =ᶠ[𝓝 atX] fun t=>F t+a • Z t-v) :
    iteratedFDeriv ℝ (k+2) G atX-iteratedFDeriv ℝ (k+2) F atX=
      a • iteratedFDeriv ℝ (k+2) Z atX := by
  have sm : ContDiffAt ℝ (k+2:ℕ) (F+a • Z) atX := f.add (z.const_smul a)
  have «near» : G=ᶠ[𝓝 atX] (F+a • Z)-fun _=>v :=eqn
  rw [(«near».iteratedFDeriv ℝ (k+2)).eq_of_nhds,iteratedFDeriv_sub_apply sm contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero (k+1)) v,Pi.zero_apply,sub_zero,
    iteratedFDeriv_add_apply (f:=F) (g:=a • Z) f (z.const_smul a),iteratedFDeriv_const_smul_apply (a:=a) (f:=Z) z]
  abel

/-- The entire ordinary update, including tangential components in the
original target, has this normalization at any later terminal radius. -/
theorem original_ordinary_increment_normalized {n₁ N m k₀:ℕ} {X:Type*} [TopologicalSpace X]
    [ChartedSpace (CriticalEmbedding.E n₁) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X]
    (data:Recipe X m k₀) (cols:InitialColumns X N m k₀) (h:FiniteInstallationFamily.State X N) (i:Fin m)
    (e:OpenPartialHomeomorph X (CriticalEmbedding.E n₁)) (c y:CriticalEmbedding.E n₁)
    (s r:{u:ℝ // 0<u}) (L μ:ℝ) (pos:0<L) (slope:μ=L*(s:ℝ)) (k:ℕ) :
    let x:=c+(s:ℝ) • y
    let prior:=h.F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F ∘ (e.symm:CriticalEmbedding.E n₁→X)
    let Z:=chartCircle data cols h i e x r
    ContDiffAt ℝ (k+2:ℕ) prior x → ContDiffAt ℝ (k+2:ℕ) next x →
    ContDiffAt ℝ (k+2:ℕ) Z 0 →
    μ⁻¹ • (iteratedFDeriv ℝ (k+2) (nativePosition next c s) y-
      iteratedFDeriv ℝ (k+2) (nativePosition prior c s) y)=
        ((s:ℝ)/(r:ℝ))^k • iteratedFDeriv ℝ (k+2) Z 0 := by
  intro x prior next Z hold hnext hz
  apply normalized_native_increment_at_terminal prior next c y s r L μ pos slope k _ hold hnext
  have aff : ContDiffAt ℝ (k+2:ℕ) (fun t:CriticalEmbedding.E n₁=>x+(r:ℝ) • t) 0 :=
    contDiffAt_const.add (contDiffAt_id.const_smul (r:ℝ))
  have scaled:ContDiffAt ℝ (k+2:ℕ) (nativePosition prior x r) 0 := by
    change ContDiffAt ℝ (k+2:ℕ) (fun t => (r:ℝ)⁻¹ • (prior (x+(r:ℝ) • t)-prior x)) 0
    have oldAt:ContDiffAt ℝ (k+2:ℕ) prior (x+(r:ℝ) • (0:CriticalEmbedding.E n₁)) := by
      simpa only [smul_zero,add_zero] using hold
    exact ((oldAt.comp 0 aff).sub contDiffAt_const).const_smul ((r:ℝ)⁻¹)
  apply added_profile_positive_jet (nativePosition prior x r) (nativePosition next x r) Z
    ((L*(r:ℝ)) • Z 0) (L*(r:ℝ)) k scaled hz
  exact Filter.Eventually.of_forall (fun t=>ordinaryStep_native data cols h i r (L*(r:ℝ)) e x t)


/-- A smooth initial graph, after it has been chosen, imposes one upper
bound on the base width for all its charts and all orders through the
specified grade. It can be intersected with the bounds for the same
purchase. The normalized Hessian and all these derivatives cost one. -/
theorem initial_graph_normalized_jets {n₁ N:ℕ} {X I:Type*}
    [TopologicalSpace X] [ChartedSpace (CriticalEmbedding.E n₁) X] [Fintype I]
    (F:X→CriticalEmbedding.E N) (reg:ContMDiff 𝓘(ℝ,CriticalEmbedding.E n₁) 𝓘(ℝ,CriticalEmbedding.E N) ∞ F)
    (e:I→OpenPartialHomeomorph X (CriticalEmbedding.E n₁))
    (he:∀ i,e i∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n₁) ∞ X)
    (K:I→Set (CriticalEmbedding.E n₁)) (compact:∀ i,IsCompact (K i)) (inside:∀ i,K i⊆(e i).target)
    (A:ℝ) (amp:0<A) (J:ℕ) :
    ∃ baseCap>0,∀ (base s:{u:ℝ // 0<u}) (μ:ℝ), (base:ℝ)≤baseCap → (s:ℝ)≤1 →
      0<μ → (s:ℝ)*A=(base:ℝ)*μ → ∀ i k,k≤J → ∀ c y,c+(s:ℝ) • y∈K i →
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) (nativePosition (F ∘ ((e i).symm : CriticalEmbedding.E n₁→X)) c s) y‖≤1 := by
  classical
  choose C nn price using fun i=>exists_native_chart_jet_bounds F reg (e i) (he i) (K i) (compact i) (inside i)
  let H:=∑ i:I,∑ j∈Finset.range (J+1),C i (j+2)
  have hH:0≤H:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>nn i _))
  have one (i:I) (k:ℕ) (hk:k≤J):C i (k+2)≤H:=by
    have first:=Finset.single_le_sum (f:=fun j=>C i (j+2)) (fun j _=>nn i _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    have second:=Finset.single_le_sum (f:=fun i:I=>∑ j∈Finset.range (J+1),C i (j+2))
      (fun i _=>Finset.sum_nonneg (fun j _=>nn i _)) (Finset.mem_univ i)
    exact first.trans second
  refine ⟨A/(1+H),div_pos amp (by linarith),?_⟩
  intro base s μ bound small pos balance i k hk c y hy
  have atOrder:=price i c s (k+1) y hy
  have hbase:(base:ℝ)*H≤A:=by
    have h: (base:ℝ)*(1+H)≤A:=(le_div_iff₀ (by linarith : 0<1+H)).mp bound
    nlinarith [base.property]
  have ratio:μ⁻¹*(s:ℝ)=(base:ℝ)/A:=by
    apply (eq_div_iff amp.ne').mpr
    rw [mul_assoc,balance,mul_comm (base:ℝ),←mul_assoc,inv_mul_cancel₀ pos.ne',one_mul]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  calc
    _≤μ⁻¹*((s:ℝ)^(k+1)*C i (k+2)) :=mul_le_mul_of_nonneg_left atOrder (inv_nonneg.mpr pos.le)
    _=(μ⁻¹*(s:ℝ))*((s:ℝ)^k*C i (k+2)) :=by rw [pow_succ];ring
    _≤((base:ℝ)/A)*H :=by
      rw [ratio]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (nn i _) (pow_le_one₀ s.property.le small)).trans
        (one i k hk)) (div_nonneg base.property.le amp.le)
    _≤1 :=by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ amp).mpr
      simpa only [one_mul] using hbase


open Installation.FiniteStageMetricBudget
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
set_option quotPrecheck false
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily


local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

open CriticalEmbedding.NewBatch09
open Convergence Convergence.Smoothing Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.TerminalMetricBudget.InstalledPacket
local notation "ord₄" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
set_option quotPrecheck true

section TerminalPacketPrices

private local instance spectralNormalComplete (x : M) : CompleteSpace (Nrm x) :=
  FiniteDimensional.complete ℝ _
open Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.NativeCircleJets Installation.DonorGramJets CriticalEmbedding.ThirdBatch07.TerminalMixedGram CriticalEmbedding.NewBatch09

private def terminalMaterialFee (V τ P : ℝ) := min P (max V (τ*P))

private theorem terminal_material_fee_at_scale {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {J : ℕ} {s r : TerminalMetricBudget.Scale} {Ω S : Set X} {f : X → Y} {P V τ : ℝ}
    (old : JetBudget J r Ω S f P) (vals : ∀ x∈S, ‖f x‖≤V)
    (vpos : 0≤V) (unit : τ≤1) (ratio : (s:ℝ)/(r:ℝ)≤τ) :
    JetBudget J s Ω S f (terminalMaterialFee V τ P) := by
  let a:ℝ:=(s:ℝ)/(r:ℝ)
  have ha:0<a:=div_pos s.property r.property
  have a1:a≤1:=ratio.trans unit
  refine ⟨old.1,le_min old.2.1 (vpos.trans (le_max_left _ _)),?_⟩
  intro k hk x hx
  have byScale : (s:ℝ)^k*‖iteratedFDeriv ℝ k f x‖≤a^k*P:=by
    have factor:(s:ℝ)^k=a^k*(r:ℝ)^k:=by
      rw [←mul_pow]
      simp [a,r.property.ne']
    rw [factor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (old.2.2 k hk x hx) (pow_nonneg ha.le _)
  refine le_min (byScale.trans (mul_le_of_le_one_left old.2.1 (pow_le_one₀ ha.le a1))) ?_
  cases k with
  | zero =>
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (vals x hx).trans (le_max_left V (τ*P))
  | succ k =>
    have small : a^(k+1)≤τ:=by
      rw [pow_succ]
      exact (mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le a1)).trans ratio
    exact byScale.trans ((mul_le_mul_of_nonneg_right small old.2.1).trans (le_max_right _ _))

private theorem terminal_three_fees {V τ a b c : ℝ} (v : 0≤V) (t : 0≤τ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    terminalMaterialFee V τ a * terminalMaterialFee V τ b * terminalMaterialFee V τ c
      ≤ V^3+τ*(a*b*c) := by
  let f:=terminalMaterialFee V τ
  have nn {x:ℝ} (hx:0≤x) : 0≤f x:=le_min hx (v.trans (le_max_left _ _))
  have old (x:ℝ) : f x≤x:=min_le_left _ _
  have cheap {x:ℝ} (h : τ*x≤V) : f x≤V:=by
    simpa only [f,terminalMaterialFee,max_eq_left h] using (min_le_right x (max V (τ*x)))
  have slow {x:ℝ} (h : V≤τ*x) : f x≤τ*x:=by
    simpa only [f,terminalMaterialFee,max_eq_right h] using (min_le_right x (max V (τ*x)))
  have paid:τ*(a*b*c)≤V^3+τ*(a*b*c):=le_add_of_nonneg_left (pow_nonneg v _)
  change f a*f b*f c≤_
  by_cases sa : τ*a≤V
  · by_cases sb : τ*b≤V
    · by_cases sc : τ*c≤V
      · have h:=mul_le_mul (mul_le_mul (cheap sa) (cheap sb) (nn hb) v) (cheap sc)
          (nn hc) (mul_nonneg v v)
        exact h.trans (by simpa [pow_succ] using (le_add_of_nonneg_right (mul_nonneg t (mul_nonneg (mul_nonneg ha hb) hc)) : V^3≤V^3+τ*(a*b*c)))
      · have h:=mul_le_mul (mul_le_mul (old a) (old b) (nn hb) ha)
          (slow (le_of_not_ge sc)) (nn hc) (mul_nonneg ha hb)
        exact h.trans (by convert paid using 1 <;> ring)
    · have h:=mul_le_mul (mul_le_mul (old a) (slow (le_of_not_ge sb)) (nn hb) ha)
        (old c) (nn hc) (mul_nonneg ha (mul_nonneg t hb))
      exact h.trans (by convert paid using 1 <;> ring)
  · have h:=mul_le_mul (mul_le_mul (slow (le_of_not_ge sa)) (old b) (nn hb) (mul_nonneg t ha))
      (old c) (nn hc) (mul_nonneg (mul_nonneg t ha) hb)
    exact h.trans (by convert paid using 1 <;> ring)

private def terminalMainPrices {Lab₁ : Type*} (pr : PacketPrices Lab₁) (s : TerminalMetricBudget.Scale) (V τ : ℝ) :
    PacketPrices Lab₁ where
  mask i := terminalMaterialFee V τ (pr.mask i)
  transport i := terminalMaterialFee V τ (pr.transport i)
  accel i := terminalMaterialFee V τ (pr.accel i)
  rMask _ := s
  rTransport _ := s
  rAccel _ := s

/-- At the actual terminal width each row either uses its three value
bounds or saves a factor of the already chosen ratio against the old
three-factor price of that same label. -/
theorem original_terminal_main_repriced {Reg Lab₁ : Type*} [Fintype Lab₁] {n₁ d N J : ℕ}
    (p : MainPacket Reg Lab₁ n₁ d N) (pr : PacketPrices Lab₁)
    (c : E n₁) (s : TerminalMetricBudget.Scale) (Ω S : Set (E n₁)) (τ V : ℝ)
    (vpos : 0≤V) (nonneg : 0≤τ) (unit : τ≤1) (old : pr.Valid p J Ω S c s τ)
    (vals : ∀ i y, y∈S → let x:=c+(s:ℝ) • y
      ‖p.mask i x‖≤V ∧ ‖p.transport i x‖≤V ∧ ‖p.accel i x‖≤V) :
    let fresh:=terminalMainPrices pr s V τ
    fresh.Valid p J Ω S c s 1 ∧ fresh.total≤(Fintype.card Lab₁:ℝ)*V^3+τ*pr.total := by
  intro fresh
  have self : (s:ℝ)/(s:ℝ)≤1 := by simp [s.property.ne']
  constructor
  · refine ⟨fun _=>⟨self,self,self⟩,?_,?_,?_⟩
    · intro i
      exact terminal_material_fee_at_scale (old.masks i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).1) vpos unit (old.widths i).1
    · intro i
      exact terminal_material_fee_at_scale (old.transports i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).2.1) vpos unit (old.widths i).2.1
    · intro i
      exact terminal_material_fee_at_scale (old.accelerations i) (by
        rintro _ ⟨y,hy,rfl⟩; exact (vals i y hy).2.2) vpos unit (old.widths i).2.2
  · change (∑ i,terminalMaterialFee V τ (pr.mask i)*terminalMaterialFee V τ (pr.transport i)*
        terminalMaterialFee V τ (pr.accel i))≤_
    calc
      _≤∑ i:Lab₁,(V^3+τ*(pr.mask i*pr.transport i*pr.accel i)):=Finset.sum_le_sum
        (fun i _=>terminal_three_fees vpos nonneg (old.masks i).2.1 (old.transports i).2.1
          (old.accelerations i).2.1)
      _=_:=by simp [PacketPrices.total,Finset.sum_add_distrib,Finset.mul_sum]

/-- The old stopping history enters only the allowable terminal ratio and
amplitude. The price of the divided *whole* displacement is chosen before
the history. It uses the original finite phase functions and the bounds
on the material values of the installed packet. -/
theorem exists_original_divided_terminal_price {Reg Lab₁ Donor Copy : Type*}
    [Fintype Lab₁] [Fintype Donor] [Fintype Copy] {n₁ d : ℕ} (J : ℕ)
    (φ : Lab₁→E n₁→ℝ) (ψ : MainPacket.Event Lab₁ d→E n₁→ℝ)
    (val₀ : MainPacket.Event Lab₁ d→ℝ) (K Ω : Set (E n₁))
    (compact : IsCompact K) (opened : IsOpen Ω) (inside : K⊆Ω)
    (smooth : ∀ i,ContDiffOn ℝ ∞ (φ i) Ω) (events : ∀ i,ContDiffOn ℝ ∞ (ψ i) Ω)
    (nonnegValue : ∀ i,0≤val₀ i) (V : ℝ) (hV : 0≤V) :
    ∃ B>0,∀ hist : HistoryPrices, ∃ ratioCap>0,∃ amplitudeCap>0,
      ∀ w : Window Reg Lab₁ Donor Copy n₁ d (criticalDim n₁),
      w.main.phase=φ → w.main.eventPhase=ψ → w.Valid J K Ω val₀ → hist.Covers w →
      w.t≤ratioCap → w.μ≤amplitudeCap →
      (∀ i y,y∈w.observations → let x:=w.point y
        ‖w.main.mask i x‖≤V ∧ ‖w.main.transport i x‖≤V ∧ ‖w.main.accel i x‖≤V) →
      JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B := by
  classical
  let C:ℝ:=(Fintype.card Lab₁:ℝ)*V^3+1
  have cpos:0≤C:=by dsimp [C];positivity
  let fixed:HistoryPrices:=⟨⟨C,cpos⟩,1,0,1,0,0⟩
  obtain ⟨B,hB,paid⟩:=Convergence.exists_terminal_divided_position_price (Reg:=Reg)
    (Donor:=Donor) (Copy:=Copy) J φ ψ val₀ K Ω compact opened inside smooth events nonnegValue fixed
  refine ⟨B,hB,?_⟩
  intro hist
  let oldM:ℝ:=hist.main
  let oldT:ℝ:=hist.tangent
  let oldD:ℝ:=hist.columnPositive
  have hm:0≤oldM:=hist.main.property
  have ht:0≤oldT:=hist.tangent.property
  have hd:0≤oldD:=hist.columnPositive.property
  refine ⟨(1+oldM+oldD)⁻¹,inv_pos.mpr (by linarith),
    (1+oldT)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro w ph pe valid costs ratio amp vals
  have bounded {x p H:ℝ} (hx:0≤x) (hp:0≤p) (hpH:p≤H) (hH:0<H) (cap:x≤H⁻¹) :
      x*p≤1:=by
    apply (mul_le_mul_of_nonneg_left hpH hx).trans
    simpa only [inv_mul_cancel₀ hH.ne'] using mul_le_mul_of_nonneg_right cap hH.le
  have mainCap:w.t*w.mainPrices.total≤1:=by
    apply (mul_le_mul_of_nonneg_left costs.1 valid.t_nonneg).trans
    exact bounded valid.t_nonneg hm (by linarith) (by linarith) ratio
  have donorCap (j:Donor):w.t*w.columnPrice j≤1:=by
    apply (mul_le_mul_of_nonneg_left (costs.2.2.2.1 j) valid.t_nonneg).trans
    exact bounded valid.t_nonneg hd (by linarith) (by linarith) ratio
  have tanCap:w.μ*w.tangentPrices.total≤1:=by
    apply (mul_le_mul_of_nonneg_left costs.2.1 valid.μ_pos.le).trans
    exact bounded valid.μ_pos.le ht (by linarith) (by linarith) amp
  obtain ⟨mainBudget,mainSum⟩:=original_terminal_main_repriced w.main w.mainPrices w.center
    w.scale Ω w.observations w.t V hV valid.t_nonneg valid.t_le valid.regularMain vals
  let tang:PacketPrices (MainPacket.Event Lab₁ d):={w.tangentPrices with
    transport:=fun i=>w.μ*w.tangentPrices.transport i}
  let aux:Window Reg Lab₁ Donor Copy n₁ d (criticalDim n₁):={w with
    mainPrices:=terminalMainPrices w.mainPrices w.scale V w.t
    tangentPrices:=tang
    lift:=fun x=>w.μ • w.lift x
    μ:=1
    t:=1
    columnPrice:=fun _=>1
    oldPrice:=0
    coeffPrice:=fun _=>0
    donorError:=fun _=>0}
  have sign:|w.μ|=w.μ:=abs_of_pos valid.μ_pos
  have materialSubset:w.point '' w.observations⊆Ω:=by
    rintro _ ⟨z,hz,rfl⟩
    exact valid.material (valid.observed hz)
  have tangBudget:tang.Valid aux.tangent J Ω w.observations w.center w.scale 1:=by
    refine ⟨fun i=>⟨((valid.regularTangent.widths i).1.trans valid.t_le),
      ((valid.regularTangent.widths i).2.1.trans valid.t_le),
      ((valid.regularTangent.widths i).2.2.trans valid.t_le)⟩,
      valid.regularTangent.masks,?_,valid.regularTangent.accelerations⟩
    intro i
    have hraw : JetBudget (J+1) (w.tangentPrices.rTransport i) Ω
        (w.point '' w.observations) w.lift (w.tangentPrices.transport i) :=
      valid.regularTangent.transports i
    have scaled := JetBudget.const_smul opened materialSubset w.μ hraw
    rw [sign] at scaled
    exact scaled
  have tangentSum:tang.total=w.μ*w.tangentPrices.total:=by
    dsimp only [tang,PacketPrices.total]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have cover : fixed.Covers aux:=by
    refine ⟨mainSum.trans (add_le_add le_rfl mainCap),?_,le_rfl,
      fun _=>le_rfl,?_,fun _=>le_rfl⟩
    · change tang.total≤1
      rwa [tangentSum]
    · change (∑ i:Lab₁×Fin d,(0:ℝ)*w.mainError i)≤0
      simp
  have inputs : Convergence.TerminalPositionInputs aux J K Ω val₀:=by
    refine ⟨valid.openDomain,valid.observed,valid.material,valid.compactMaterial,valid.scale_le,
      zero_lt_one,le_rfl,valid.C_ge,le_rfl,mainBudget,tangBudget,valid.regularDonor,
      valid.donorUnit,fun _=>zero_le_one,?_,valid.regularAmplitude,valid.boundedAmplitude,
      valid.positiveAmplitudePrice,valid.slowAmplitude,valid.amplitudeRatio⟩
    intro j
    change positiveJets J w.observations (w.donorColumn j) (1*1)
    rw [one_mul]
    exact ⟨zero_le_one,fun k hk y hy=>((valid.slowColumn j).2 k hk y hy).trans (donorCap j)⟩
  have tangentEq:aux.tangent.position aux.center aux.scale=w.μ • w.tangent.position w.center w.scale:=by
    funext y
    change (∑ i:MainPacket.Event Lab₁ d,(1:ℝ) • ((w.μ • w.lift (w.point y))
      (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
        ((w.tangent.accel i (w.point y)).1) ((w.tangent.accel i (w.point y)).2)
        (nativePhase (w.tangent.phase i) w.center w.scale y)))) =
      w.μ • ∑ i:MainPacket.Event Lab₁ d,(1:ℝ) • w.lift (w.point y)
        (harmonicPrimitive Finset.univ TerminalFourierData.harmonicOrder
          ((w.tangent.accel i (w.point y)).1) ((w.tangent.accel i (w.point y)).2)
          (nativePhase (w.tangent.phase i) w.center w.scale y))
    simp only [one_smul,ContinuousLinearMap.smul_apply,Finset.smul_sum]
  have split : aux.μ⁻¹ • aux.Z=w.μ⁻¹ • w.Z:=by
    change (1:ℝ)⁻¹ • ((1:ℝ) • w.main.position w.center w.scale+
      (1/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn+
      (1:ℝ)^2 • aux.tangent.position aux.center aux.scale)=
      w.μ⁻¹ • (w.μ • w.main.position w.center w.scale+
        (w.μ/(2*w.C)) • packetPosition Finset.univ w.b w.donorColumn+
        w.μ^2 • w.tangent.position w.center w.scale)
    rw [tangentEq]
    have strong : w.μ⁻¹*(w.μ/(2*w.C))=(2*w.C)⁻¹ := by
      rw [div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ valid.μ_pos.ne',one_mul]
    have tangentSlope : w.μ⁻¹*w.μ^2=w.μ := by field_simp [valid.μ_pos.ne']
    simp only [inv_one,one_pow,one_smul,one_div,one_mul,smul_add,smul_smul,
      inv_mul_cancel₀ valid.μ_pos.ne',strong,tangentSlope]
  have done:=paid aux ph pe inputs cover
  rwa [split] at done

private theorem finite_material_scalar_bound {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [Fintype I] (f:I→X→ℝ) (smooth:∀i,Continuous (f i)) :
    ∃ H≥0,∀ i x,‖f i x‖≤H := by
  classical
  choose price paid using fun i=>isCompact_univ.exists_bound_of_continuousOn (smooth i).continuousOn
  let H:=∑ i:I,max 0 (price i)
  have nn (i:I):0≤max 0 (price i):=le_max_left _ _
  refine ⟨H,Finset.sum_nonneg (fun i _=>nn i),?_⟩
  intro i x
  exact ((paid i x (mem_univ x)).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (fun k _=>nn k) (Finset.mem_univ i))

private theorem unit_energy_fourier_values {Y : Type*} [NormedAddCommGroup Y]
    (U W:Fin 2→Y)
    (energy : (1/2:ℝ)*∑ k:Fin 2,(‖U k‖^2+‖W k‖^2)/(TerminalFourierData.harmonicOrder k:ℝ)^2=1) :
    ∀ k,‖U k‖≤3 ∧ ‖W k‖≤3 := by
  have amounts:=energy
  norm_num [Fin.sum_univ_two,TerminalFourierData.harmonicOrder] at amounts
  intro k
  have hk : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hk k with rfl | rfl <;> constructor <;>
    linarith only [amounts,
      sq_nonneg ‖U 0‖, sq_nonneg ‖U 1‖, sq_nonneg ‖W 0‖, sq_nonneg ‖W 1‖,
      sq_nonneg (‖U 0‖ - 3), sq_nonneg (‖U 1‖ - 3),
      sq_nonneg (‖W 0‖ - 3), sq_nonneg (‖W 1‖ - 3)]

/-- The pointwise material inputs to the complete position estimate are
paid by the original integer masks, master code and unit residual
energies. These bounds precede the held strength, the selected slice
of the pulse, and the chosen final normal splitting. -/
theorem elected_terminal_packet_value_bound
    (sfReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (dsReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (dReg:∀i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) :
    ∃ V>0,∀ (held:ℝ) (rat:Fin «D».beforePulse→ℝ) (pRat tRat:ℝ)
      (pulse:M→Icc (0:ℝ) 1) (B:M×ℝ→Arr)
      (fixedSpray:SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord₄
        (fun _ _=>1) B) (q₁:Parameter) (inv:Model→M)
      (Q₁:(y:Model)→Nrm (inv y) →ₗᵢ[ℝ] E (criticalDim n))
      (axis : Fin («D».beforePulse+1)→Model→E (criticalDim n)) (x:Model),
      let H:=receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
        (fun _ _=>1) rat pRat tRat held
      let T:=SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄
        (fun _ _=>1) B fixedSpray (materialRawDecode (n := n) q₁) pulse
      let cH:=terminalDebitChartData H inv
      let packet:=InstalledPacket.packet (terminalFourierChartData T inv) cH Q₁ axis
      (∀ i,‖axis i x‖=1) → ∀ i:InstalledPacket.Label cH,
        ‖packet.mask i x‖≤V ∧ ‖packet.transport i x‖≤V ∧ ‖packet.accel i x‖≤V := by
  classical
  obtain ⟨Lm,hm,mask⟩:=finite_material_scalar_bound (installedOptionalMask «D» sf ds)
    (fun i=>(installedOptionalMask_smooth «D» sf ds sfReg dsReg i).continuous)
  obtain ⟨Ld,hd,cut⟩:=finite_material_scalar_bound d (fun i=>(dReg i).continuous)
  let seedH:=receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code σ weight weak fields
    (fun _ _=>1) (fun _=>1) 1 1 1
  let coef:=fun (i:Fin («D».beforePulse+1)) (l:PublicMode n)=>‖δ*seedH.code i l‖
  let Mcode:=∑ i,∑ l,coef i l
  have posCode:0≤Mcode:=Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun l _=>norm_nonneg _
  have codeAt (i) (l):coef i l≤Mcode:=by
    exact (Finset.single_le_sum (f:=coef i) (fun _ _=>norm_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f:=fun k=>∑ j,coef k j)
        (fun k _=>Finset.sum_nonneg fun _ _=>norm_nonneg _) (Finset.mem_univ i))
  let V:=3+Lm+Ld+Mcode
  have triple:3≤V:=by dsimp [V];linarith
  have hV:0≤V:=by linarith
  have one:1≤V:=by linarith
  refine ⟨V,by linarith,?_⟩
  intro held rat pRat tRat pulse B fixedSpray q₁ inv Q₁ axis x H T cH packet unit i
  cases i with
  | inl a =>
    have p:‖(Q₁ x).toContinuousLinearMap‖≤1:=by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      change ‖Q₁ x u‖≤1*‖u‖
      rw [LinearIsometry.norm_map,one_mul]
    have pr:‖packet.transport (.inl a) x‖≤1:=by
      change ‖(Q₁ x).toContinuousLinearMap.comp (Q₁ x).toContinuousLinearMap.adjoint‖≤1
      apply ((Q₁ x).toContinuousLinearMap.opNorm_comp_le _).trans
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_of_le_one_right (Q₁ x).toContinuousLinearMap.opNorm_nonneg p).trans p
    have ene:(1/2:ℝ)*∑ k:Fin 2,(‖T.cosAccel a (inv x) k‖^2+‖T.sinAccel a (inv x) k‖^2)/
          (TerminalFourierData.harmonicOrder k:ℝ)^2=1:=by
      simpa only [one_pow] using SliceCoordinates.electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code
        ord₄ (fun _ _=>1) B fixedSpray (materialRawDecode (n := n) q₁) pulse a (inv x)
    have four:=unit_energy_fourier_values (T.cosAccel a (inv x)) (T.sinAccel a (inv x)) ene
    refine ⟨(mask a (inv x)).trans (by dsimp [V];linarith),pr.trans one,?_⟩
    change max ‖fun k:Fin 2=>Q₁ x (T.cosAccel a (inv x) k)‖
      ‖fun k:Fin 2=>Q₁ x (T.sinAccel a (inv x) k)‖≤V
    apply max_le
    · exact (pi_norm_le_iff_of_nonneg hV).mpr fun k=>by
        rw [LinearIsometry.norm_map];exact (four k).1.trans triple
    · exact (pi_norm_le_iff_of_nonneg hV).mpr fun k=>by
        rw [LinearIsometry.norm_map];exact (four k).2.trans triple
  | inr a =>
    have pr:‖packet.transport (.inr a) x‖≤1:=by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro u
      change ‖(inner ℝ (axis a.1 x) u) • axis a.1 x‖≤1*‖u‖
      simpa only [norm_smul,unit,one_mul,mul_one] using
        (norm_inner_le_norm (axis a.1 x) u : ‖inner ℝ (axis a.1 x) u‖≤_)
    have word:‖H.masterAmplitude*H.code a.1 a.2.2.1‖≤V:=
      (codeAt a.1 a.2.2.1).trans (by dsimp [V];linarith)
    refine ⟨(cut a.2.1 (inv x)).trans (by dsimp [V];linarith),pr.trans one,?_⟩
    change max ‖fun k:Fin 2=>if k=0 then -(H.masterAmplitude*H.code a.1 a.2.2.1) • axis a.1 x
            else 0‖ ‖(0:Fin 2→E (criticalDim n))‖≤V
    refine max_le ((pi_norm_le_iff_of_nonneg hV).mpr ?_) (by simpa only [norm_zero] using hV)
    intro k
    by_cases h:k=0
    · simpa only [if_pos h,norm_smul,norm_neg,unit,mul_one] using word
    · simpa only [if_neg h,norm_zero] using hV


section OriginalChartPrices

open Endpoint Installation.TerminalMetricBudget.InstalledPacket

variable {I₁:Type*} [Fintype I₁] (atlas₁:BufferedScalarAtlas I₁ n M)
    (B₁:M×ℝ→(FourColumnFamily n (ReferenceAmbient n)))
    (spr₁:SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) (le_of_lt (And.left (And.right (materialPulseInterval 4))))
      (fun _ _=>1) B₁) (q₁:(Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ))

set_option quotPrecheck false
local notation "WindowDebit₁" o:arg p:arg r:arg h:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code
  σ weight weak fields (fun _ _=>1) o p r h
local notation "WindowTable₁" t:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord₄
  (fun _ _=>1) B₁ spr₁ (materialRawDecode (n := n) q₁) t
local notation "pSource₁" a:arg => ((atlas₁.chart a).symm:Model→M)
local notation "chartTable₁" a:arg t:arg => terminalFourierChartData (WindowTable₁ t) (pSource₁ a)
local notation "chartDebit₁" a:arg o:arg p:arg r:arg h:arg => terminalDebitChartData (WindowDebit₁ o p r h) (pSource₁ a)
local notation "originDebit₁" a:arg => chartDebit₁ a (fun _=>1) 1 1 1
local notation "originTable₁" a:arg => chartTable₁ a (fun _ : M=>(⟨0,by simp⟩:Pulse))
local notation "currentWindow₁" a:arg => Window (Register n)
  (InstalledPacket.Label (originDebit₁ a)) (Fin «D».beforePulse) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "currentSplit₁" => (∀ x:M,WithLp 2 (E («D».beforePulse+1)×Nrm x) →ₗᵢ[ℝ] E (criticalDim n))

set_option quotPrecheck true
private theorem common_terminal_cap {I:Type*} [Fintype I] (p:I→ℝ) (pos:∀ i,0<p i) :
    ∃ u>0,∀ i,u≤p i:=by
  classical
  have finite (F:Finset I):∃u>0,∀i∈F,u≤p i:=by
    induction F using Finset.induction_on with
    | empty=>exact ⟨1,zero_lt_one,by simp⟩
    | @insert a F ha ih=>
      obtain ⟨u,hu,small⟩:=ih
      refine ⟨min (p a) u,lt_min (pos a) hu,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | prior
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (small i prior)
  obtain ⟨u,hu,small⟩:=finite Finset.univ
  exact ⟨u,hu,fun i=>small i (Finset.mem_univ i)⟩

/-- A single full terminal-position price on the purchased chart collars is fixed
before any held history. The history then determines two positive ceilings.
The phases, amplitudes, axes and terminal splitting in every accepted window
are those of the same elected physical packet. -/
theorem elected_original_atlas_terminal_price_before_history (J:ℕ)
    (U:PrefixChartCollars atlas₁ «D».beforePulse) (charge:ℝ) (chargeNN:0≤charge)
    (rawReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (sfReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (dReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (dsReg:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ bill>0,∀ hist:I₁→HistoryPrices,∃ ratioCap>0,∃ amplitudeCap>0,
      ∀ (a:I₁) (o:Fin «D».beforePulse→ℝ) (up rt held:ℝ) (t:M→Pulse)
        (L:currentSplit₁) (w:currentWindow₁ a),
        w.main=InstalledPacket.packet (chartTable₁ a t) (chartDebit₁ a o up rt held)
          (fun y=>fundedTerminalWeakReader (L ((pSource₁ a) y)))
          (fun i y=>fundedTerminalNamedAxis (L ((pSource₁ a) y)) i) →
        w.Valid J (tsupport (atlas₁.cutoff a)) (U.patch a) (fun _=>charge) → (hist a).Covers w →
        w.t≤ratioCap → w.μ≤amplitudeCap →
        JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill := by
  classical
  obtain ⟨V,positive,values⟩:=elected_terminal_packet_value_bound («D»:=«D»)
    (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C)
    (code:=code) (seed:=seed) (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) sfReg dsReg dReg
  have phase (a:I₁) (i):ContDiffOn ℝ ∞ (materialPhase (originTable₁ a) (originDebit₁ a) i) (U.patch a):=
    chart_reading_smooth («D»:=«D») (atlas:=atlas₁) (seed:=seed) (spray:=spr₁) (q:=materialRawDecode (n := n) q₁) rawReg a
      (baseRow (originTable₁ a) (originDebit₁ a) i) (U.patch a) (U.patch_target a)
  have event (a:I₁) (i):ContDiffOn ℝ ∞ (materialEventPhase (originTable₁ a) (originDebit₁ a) i) (U.patch a):=by
    unfold materialEventPhase
    exact chart_reading_smooth («D»:=«D») (atlas:=atlas₁) (seed:=seed) (spray:=spr₁) (q:=materialRawDecode (n := n) q₁) rawReg a _ _ (U.patch_target a)
  have buy (a:I₁):=exists_original_divided_terminal_price (Reg:=Register n)
    (Donor:=Fin «D».beforePulse) (Copy:=Fin 2) J (materialPhase (originTable₁ a) (originDebit₁ a))
    (materialEventPhase (originTable₁ a) (originDebit₁ a)) (fun _=>charge) (tsupport (atlas₁.cutoff a))
    (U.patch a) (atlas₁.compactCutoff a) (U.patch_open a) (U.observes a) (phase a) (event a)
    (fun _=>chargeNN) V positive.le
  choose B hB before using buy
  let bill:=1+∑ a,B a
  refine ⟨bill,by dsimp [bill]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hB i).le)],?_⟩
  intro hist
  choose ratio hr amp ha accepted using fun a=>before a (hist a)
  obtain ⟨r,hr₀,rmin⟩:=common_terminal_cap ratio hr
  obtain ⟨s,hs,smin⟩:=common_terminal_cap amp ha
  refine ⟨r,hr₀,s,hs,?_⟩
  intro a o up rt held t L w main valid covered ratioSmall ampSmall
  have labels:=elected_packet_fixed_phases («D»:=«D») (seed:=seed) (spray:=spr₁) (q:=materialRawDecode (n := n) q₁)
    (σ:=σ) (weight:=weight) (weak:=weak) (fields:=fields) (atlas:=atlas₁) a t o up rt held L
  have price:=accepted a w ((congrArg MainPacket.phase main).trans labels.1) ((congrArg MainPacket.eventPhase main).trans labels.2) valid covered
    (ratioSmall.trans (rmin a)) (ampSmall.trans (smin a)) (by
      intro i y hy
      rw [main]
      exact values held o up rt t B₁ spr₁ q₁ (pSource₁ a) (fun v=>fundedTerminalWeakReader (L ((pSource₁ a) v)))
        (fun i v=>fundedTerminalNamedAxis (L ((pSource₁ a) v)) i) (w.point y) (fun i=>fundedTerminalNamedAxis_norm _ _) i)
  have limit:B a≤bill:=by
    have h:=Finset.single_le_sum (fun i _=>(hB i).le) (Finset.mem_univ a)
    dsimp only [bill];linarith
  exact ⟨price.1,price.2.1.trans limit,fun j hj y hy=>(price.2.2 j hj y hy).trans limit⟩

end OriginalChartPrices

end TerminalPacketPrices


section PrefixProfilePrices

open Installation.NativeAccelerationJets Installation.NativeCircleJets
  Installation.PulseStageMetricBudget Installation.DonorGramJets
  Installation.PulseCompanion Installation.PulsePrimitive Installation.PulseStage Installation.PulseMetric

private theorem restrict_prefix_weighted {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j g:ℕ} {r s:TerminalMetricBudget.Scale}
    {U S:Set X} {a b:ℝ} {F:X→Y} (grade:j≤g) (width:(s:ℝ)≤r) (inside:S⊆U)
    (fee:a≤b) (old:WeightedJetBound g r U F a) : WeightedJetBound j s S F b :=
  ⟨old.1.trans fee,fun k hk x hx=>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le width k) (norm_nonneg _)).trans
      ((old.2 k (hk.trans grade) x (inside hx)).trans fee)⟩

private theorem ratio_power_fee {s r:TerminalMetricBudget.Scale} {τ B:ℝ}
    (ratio:(s:ℝ)/(r:ℝ)≤τ) (small:τ≤1) (b:0≤B) (k:ℕ) (hk:0<k) :
    ((s:ℝ)/(r:ℝ))^k*B≤τ*B:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (div_nonneg s.property.le r.property.le)
    (pow_le_one₀ (div_nonneg s.property.le r.property.le) (ratio.trans small))).trans ratio) b

/-- At a fixed pulse phase and finite old class, buy one native profile
price for every location, width, height and slope. Both the normal and
the tangential components of the actual physical pulse are measured.
At the final window every order above the Hessian earns a factor s/r. -/
theorem exists_preterminal_pulse_increment_price {n₁ N k:ℕ} (J:ℕ) (ψ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ ψ Ω) (upper lower R:ℝ) (low:0<lower) (money:0≤R) :
    ∃ H>0,∀ (F:E n₁→E N) (p:E n₁→E N) (weights:Fin k→E n₁→ℝ)
      (vec:Fin k→E n₁→E N) (amp:E n₁→ℝ) (P:Set (E n₁)),
      let raw:=fun z:E n₁=>((p z,(fun i=>weights i z),(fun i=>weights i z • vec i z),amp z):
        PulseProfileBudget.Raw (E N) k)
      IsOpen P → P⊆K → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ raw Ω →
      (∀ x∈Ω,fderiv ℝ F x∈FirstJetClass.firstJets upper lower) →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → L*(r:ℝ)≤1 → μ=L*(s:ℝ) →
      (s:ℝ)/(r:ℝ)≤τ → τ≤1 → WeightedJetBound (J+3) r₀ P (fderiv ℝ F) R →
      WeightedJetBound (J+3) r₀ P raw R →
      let κ:=pulseAcceleration p weights vec
      let next:=PulsePhysicalStage.physicalMap F (2*Real.pi) κ amp ψ r (L*(r:ℝ))
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨M₀,hM,buyMat⟩:=exists_material_lift_price (N:=N) (J+2) k ψ K Ω hK hΩ sub reg
    upper lower R low money
  obtain ⟨H,hH,buyJoint⟩:=exists_joint_prices (jD:=N) (J+2) k ψ K Ω hK hΩ sub reg M₀ hM.le
  refine ⟨2*H,by positivity,?_⟩
  intro F p weights vec amp P raw hP PK fReg rawReg class₀ r₀ r s L μ τ hr₀ hr hL la slope
    hτ τ₁ fBudget rawBudget κ next c y x hx nextReg j hj
  let pulseSlope₀:=L*(r:ℝ)
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have smoothA:ContDiff ℝ ∞ a:=contDiff_const.add (contDiff_id.const_smul (r:ℝ))
  have op:IsOpen O:=hP.preimage smoothA.continuous
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  have toK:MapsTo a O K:=fun _ hu=>PK hu
  let mat:=fun z=>(raw z,TangentPrimitive.coefficient F (fderiv ℝ ψ) z)
  obtain ⟨matReg,matFee⟩:=buyMat F raw x r r₀ O toK hr₀ fReg rawReg class₀
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl fBudget)
    (restrict_prefix_weighted (by omega) le_rfl inside le_rfl rawBudget)
  let θ₀:=nativePhase ψ x r
  let pair:=fun u=>jointPosition («V»:=E N) (m:=k) (mat (a u),θ₀ u)
  have pairs:JetBudget (J+2) nativeScale O O pair H:=
    (buyJoint x r r₀ O O mat op Subset.rfl (toK.mono_right sub) toK hr hr₀ matReg matFee).1
  let read:(E N×E N)→L[ℝ] E N:=ContinuousLinearMap.fst ℝ _ _+pulseSlope₀ • ContinuousLinearMap.snd ℝ _ _
  have readCost:‖read‖≤2:=by
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (mul_pos hL r.property).le]
    linarith [ContinuousLinearMap.norm_fst_le ℝ (E N) (E N),
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ (E N) (E N))
        (mul_pos hL r.property).le]
  have atPair:=pairs.1.contDiffAt (op.mem_nhds zero)
  have order:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  let profile:=read ∘ pair
  have profReg:ContDiffAt ℝ (j+2:ℕ) profile 0:=read.contDiff.contDiffAt.comp 0 (atPair.of_le order)
  have profBound:‖iteratedFDeriv ℝ (j+2) profile 0‖≤2*H:=by
    have h:=read.norm_iteratedFDeriv_comp_left atPair order
    have hp:‖iteratedFDeriv ℝ (j+2) pair 0‖≤H:=by
      simpa only [nativeScale,one_pow,one_mul] using pairs.2.2 (j+2) (by omega) 0 zero
    exact h.trans (mul_le_mul readCost hp (norm_nonneg _) (by norm_num))
  have oldReg:ContDiffAt ℝ (j+2:ℕ) F x:=(fReg.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have scaled:ContDiffAt ℝ (j+2:ℕ) (nativePosition F x r) 0:=by
    change ContDiffAt ℝ _ (fun u=>(r:ℝ)⁻¹ • (F (a u)-F x)) 0
    have atZero:ContDiffAt ℝ (j+2:ℕ) F (a 0):=by simpa only [a,smul_zero,add_zero] using oldReg
    exact ((atZero.comp 0 (smoothA.contDiffAt.of_le (by simp))).sub contDiffAt_const).const_smul ((r:ℝ)⁻¹)
  let npos:=fun u=>amp (a u) • twicePrimitive (2*Real.pi) (fun t=>κ (a u,t)) (θ₀ u)
  let tpos:=fun u=>tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
    TangentPrimitive.coefficient F (fderiv ℝ ψ) (a u)
  have exactPair (u:E n₁):pair u=(npos u,tpos u):=by
    dsimp only [pair,mat,raw,jointPosition]
    rw [PulseProfileBudget.fields_actual] <;> rfl
  have actual:PulsePhysicalStage.localMap F (2*Real.pi) κ amp ψ x r pulseSlope₀=
      nativePosition F x r+pulseSlope₀ • profile:=by
    funext u
    change nativePosition F x r u+pulseSlope₀ • npos u+
      pulseSlope₀^2 • (tangentProfile (2*Real.pi) (fun t=>κ (a u,t)) (amp (a u)) (θ₀ u) •
        TangentPrimitive.coefficient (nativePosition F x r) (fderiv ℝ (nativePhase ψ x r)) u)=
      nativePosition F x r u+pulseSlope₀ • read (pair u)
    rw [PulsePhysicalStage.dual_coefficient_matches,exactPair]
    change nativePosition F x r u+pulseSlope₀ • npos u+pulseSlope₀^2 • tpos u=
      nativePosition F x r u+pulseSlope₀ • (npos u+pulseSlope₀ • tpos u)
    rw [smul_add, pow_two, mul_smul pulseSlope₀ pulseSlope₀ (tpos u), add_assoc]
  have atOwn:iteratedFDeriv ℝ (j+2) (nativePosition next x r) 0-
      iteratedFDeriv ℝ (j+2) (nativePosition F x r) 0=
      pulseSlope₀ • iteratedFDeriv ℝ (j+2) profile 0:=by
    rw [PulsePhysicalStage.native_positive_jets F (2*Real.pi) κ amp ψ x r pulseSlope₀ (j+1) 0,
      actual,iteratedFDeriv_add_apply (g:=pulseSlope₀ • profile) scaled (profReg.const_smul pulseSlope₀),
      iteratedFDeriv_const_smul_apply (a:=pulseSlope₀) (f:=profile) profReg]
    abel
  have same:=normalized_native_increment_at_terminal F next c y s r L μ hL slope j _
    oldReg (nextReg.of_le order) atOwn
  rw [same,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases first:j=0
  · simp only [if_pos first,first,if_true,pow_zero,one_mul] at profBound ⊢
    exact profBound
  · rw [if_neg first]
    exact (mul_le_mul_of_nonneg_left profBound (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee hτ τ₁ (by positivity) j (Nat.pos_of_ne_zero first))

/-- The actual circle at its own width is priced once from the old scalar
and two transported columns. On the same observation its jth further
derivative costs (s/r)^j at the final width. -/
theorem exists_preterminal_circle_increment_price {n₁ N m k:ℕ} (J:ℕ) (φ:E n₁→ℝ)
    (K Ω:Set (E n₁)) (hK:IsCompact K) (hΩ:IsOpen Ω) (sub:K⊆Ω)
    (reg:ContDiffOn ℝ ∞ φ Ω) (R:ℝ) (money:0≤R) :
    ∃ H>0,∀ (data:Recipe (E n₁) m k) (cols:InitialColumns (E n₁) N m k)
      (h:FiniteInstallationFamily.State (E n₁) N) (i:Fin m) (P:Set (E n₁)),
      data.phase i=φ → IsOpen P → P⊆K → ContDiffOn ℝ ∞ h.F Ω →
      ContDiffOn ℝ ∞ (data.amplitude i) Ω → ContDiffOn ℝ ∞ (h.read (cols.measured i)) Ω →
      ContDiffOn ℝ ∞ (h.read cols.spare) Ω →
      ∀ (r₀ r s:TerminalMetricBudget.Scale) (L μ τ:ℝ),
      (r₀:ℝ)≤1 → (r:ℝ)≤r₀ → 0<L → μ=L*(s:ℝ) → (s:ℝ)/(r:ℝ)≤τ → τ≤1 →
      WeightedJetBound (J+2) r₀ P (data.amplitude i) R →
      WeightedJetBound (J+2) r₀ P (h.read (cols.measured i)) R →
      WeightedJetBound (J+2) r₀ P (h.read cols.spare) R →
      let next:=(ordinaryStep (n:=n₁) data cols h i r (L*(r:ℝ))).F
      ∀ c y,let x:=c+(s:ℝ) • y
        x∈P → ContDiffAt ℝ (J+2:ℕ) next x → ∀ j≤J,
          ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition next c s) y-
            iteratedFDeriv ℝ (j+2) (nativePosition h.F c s) y)‖ ≤
              (if j=0 then 1 else τ)*H := by
  obtain ⟨H,hH,buy⟩:=NativeCircleProfilePrice.exists_unit_circle_jets (n:=n₁) (N:=N)
    (J+2) φ hK hΩ sub reg R money
  refine ⟨H,hH,?_⟩
  intro data cols h i P phase hP PK old regAmp regFirst regSpare r₀ r s L μ τ hr₀
    hr hL slope ratio τ₁ ampFee firstFee spareFee next c y x hx hnext j hj
  let a:=fun u:E n₁=>x+(r:ℝ) • u
  let O:=a⁻¹' P
  have op:IsOpen O:=hP.preimage (continuous_const.add (continuous_id.const_smul (r:ℝ)))
  have zero:0∈O:=by simpa [O,a] using hx
  have inside:a '' O⊆P:=by rintro _ ⟨u,hu,rfl⟩;exact hu
  let e:=OpenPartialHomeomorph.refl (E n₁)
  let Z:=chartCircle data cols h i e x r
  have cost:ContDiffOn ℝ ∞ Z O ∧ WeightedJetBound (J+2) nativeScale O Z H:=by
    rw [←phase] at buy
    exact buy x r r₀ (hr.trans hr₀) hr O op (data.amplitude i) (h.read (cols.measured i))
      (h.read cols.spare) (fun _ hu=>PK hu) regAmp regFirst regSpare
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl ampFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl firstFee)
      (restrict_prefix_weighted le_rfl le_rfl inside le_rfl spareFee)
  have zAt:ContDiffAt ℝ (j+2:ℕ) Z 0:=(cost.1.contDiffAt (op.mem_nhds zero)).of_le (by simp)
  have oldAt:ContDiffAt ℝ (j+2:ℕ) h.F x:=(old.contDiffAt (hΩ.mem_nhds (sub (PK hx)))).of_le (by simp)
  have ord:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right hj 2
  have eqn:=original_ordinary_increment_normalized data cols h i e c y s r L μ hL slope j
    oldAt (hnext.of_le ord) zAt
  have pure:‖iteratedFDeriv ℝ (j+2) Z 0‖≤H:=by
    simpa only [nativeScale,one_pow,one_mul] using cost.2.2 (j+2) (by omega) 0 zero
  change μ⁻¹ • (_-_) = ((s:ℝ)/(r:ℝ))^j • iteratedFDeriv ℝ (j+2) Z 0 at eqn
  change ‖μ⁻¹ • (iteratedFDeriv ℝ (j+2) (nativePosition (next ∘ (e.symm:E n₁→E n₁)) c s) y-
    iteratedFDeriv ℝ (j+2) (nativePosition (h.F ∘ (e.symm:E n₁→E n₁)) c s) y)‖≤_
  rw [eqn,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg s.property.le r.property.le) _)]
  by_cases zeroOrder:j=0
  · simpa only [if_pos zeroOrder,zeroOrder,if_true,pow_zero,one_mul] using pure
  · rw [if_neg zeroOrder]
    exact (mul_le_mul_of_nonneg_left pure (pow_nonneg (div_nonneg s.property.le r.property.le) _)).trans
      (ratio_power_fee ratio τ₁ hH.le j (Nat.pos_of_ne_zero zeroOrder))


private theorem prior_width_mono {m₀:ℕ} (base:TerminalMetricBudget.Scale)
    (r:Fin m₀→TerminalMetricBudget.Scale) (down:∀ i,(r i:ℝ)≤previousWidth base r i.val)
    {a k:ℕ} (ak:a≤k) (km:k≤m₀) : (previousWidth base r k:ℝ)≤previousWidth base r a := by
  induction k with
  | zero =>
    have h:a=0:=by omega
    subst a
    exact le_rfl
  | succ k ih =>
    by_cases h:a=k+1
    · subst a; exact le_rfl
    · let i:Fin m₀:=⟨k,by omega⟩
      change (previousWidth base r (i.val+1):ℝ)≤_
      rw [previousWidth_succ]
      exact (down i).trans (ih (by omega) (by omega))

private theorem native_position_jet_congr_on_chart {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g:X→Y} (c y:X) (s:TerminalMetricBudget.Scale) (j:ℕ)
    (same:f =ᶠ[𝓝 (c+(s:ℝ) • y)] g) (reg:ContDiffAt ℝ (j+2:ℕ) g (c+(s:ℝ) • y)) :
    iteratedFDeriv ℝ (j+2) (nativePosition f c s) y =
      iteratedFDeriv ℝ (j+2) (nativePosition g c s) y := by
  rw [iteratedFDeriv_nativePosition_succ f c s (j+1) y (reg.congr_of_eventuallyEq same),
    iteratedFDeriv_nativePosition_succ g c s (j+1) y reg,(same.iteratedFDeriv ℝ (j+2)).eq_of_nhds]

/-- On the originally chosen compact collars, the whole physical circle and pulse
history has a single terminal increment estimate. The price precedes every ratio,
every envelope width, and the responding horizontal map. Only the Hessian
requires the undiminished profile price. -/
theorem exists_original_preterminal_history_price_at_payment_grade {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  classical
  let S:=max R P
  have rs:R≤S:=le_max_left _ _
  have ps:P≤S:=le_max_right _ _
  have money:=initialMoney.trans rs
  have nested (l:I₀) {a j:ℕ} (aj:a≤j) (jm:j≤m₀) : U.domain l j⊆U.domain l a := by
    induction j with
    | zero =>
      have h:a=0:=by omega
      subst a
      exact Subset.rfl
    | succ j ih =>
      by_cases h:a=j+1
      · subst a; exact Subset.rfl
      · let i:Fin m₀:=⟨j,by omega⟩
        exact ((U.next_inside l i).trans (U.stage_inside l i)).trans (ih (by omega) (by omega))
  have inverse (l:I₀):=contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart l)
  have circ (l:I₀) (i:Fin m₀):=exists_preterminal_circle_increment_price (N:=criticalDim n)
    (m:=m₀) (k:=k) J ((data.inChart (atlas.chart l)).phase i) (U.compactStage l i)
    (U.domain l i.val) (U.stage_compact l i) (U.domain_open l _) (U.stage_inside l i)
    (((phase i).comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l i.val)) S money
  choose H hH circle using circ
  have floorPos (j:ℕ):0<(ordinaryReserves upper lower j).2:=by
    induction j with
    | zero=>exact lowerPos
    | succ j ih=>exact div_pos ih (by norm_num)
  have pul (l:I₀):=exists_preterminal_pulse_increment_price (N:=criticalDim n) (k:=k) J
    (data.inChart (atlas.chart l)).pulsePhase (U.pulse l) (U.domain l m₀)
    (U.pulse_compact l) (U.domain_open l _) (U.pulse_domain l)
    ((pulsePhase.comp_contMDiffOn (inverse l)).contDiffOn.mono (U.domain_target l m₀))
    (ordinaryReserves upper lower m₀).1 (ordinaryReserves upper lower m₀).2 S (floorPos _) money
  choose Hp hHp pulse using pul
  let group:=fun l:I₀=>Hp l+∑ i,H l i
  let fee:=1+∑ l,group l
  have nn (l:I₀):0≤group l:=add_nonneg (hHp l).le (Finset.sum_nonneg (fun i _=>(hH l i).le))
  have big (l:I₀):group l≤fee:=by
    have h:=Finset.single_le_sum (fun u _=>nn u) (Finset.mem_univ l)
    dsimp only [fee];linarith
  have feePos:0<fee:=by dsimp only [fee]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun l _=>nn l)]
  refine ⟨((m₀+1:ℕ):ℝ)*fee,mul_pos (by positivity) feePos,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed payGrade win actual l c y inPatch j jJ
  let e₀:=atlas.chart l
  let d₀:=data.inChart e₀
  let bank₀:=bank.inChart e₀
  let init:=F ∘ (e₀.symm:E n→M)
  let L:=A/(base:ℝ)
  let μ:=A*totalRatio τ t
  let old:=ordinaryPrefix (n:=n) d₀ bank₀ init r (fun i=>L*(r i:ℝ))
  let last:=(pulseStep (n:=n) d₀ bank₀ (old m₀) p (L*(p:ℝ))).F
  let qjet:=(fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (j+2) (nativePosition g c s) y)
  let factor:=if j=0 then (1:ℝ) else τ
  let x:=c+(s:ℝ) • y
  have factorNN:0≤factor:=by dsimp only [factor];split <;> linarith [tau.1]
  have lPos:0<L:=div_pos aSmall.1 base.property
  have cancel (a:ℝ):L*((base:ℝ)*a)=A*a:=by
    dsimp only [L];rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  have rates:(fun i:Fin m₀=>L*(r i:ℝ))=(fun i=>A*prefixRatio t i.castSucc):=by
    funext i;rw [win.ordinary_width i,cancel]
  have pr:L*(p:ℝ)=A*prefixRatio t (Fin.last m₀):=by rw [win.pulse_width,cancel]
  have sr:μ=L*(s:ℝ):=by rw [win.terminal_width,cancel]
  have rho:(s:ℝ)/(p:ℝ)=τ:=by rw [win.terminal_to_pulse];field_simp [p.property.ne']
  have leBase (i:ℕ) (hi:i≤m₀):(previousWidth base r i:ℝ)≤base:=
    prior_width_mono base r win.ordinary_nesting (a:=0) (by omega) hi
  have inDomain (i:ℕ) (hi:i≤m₀):U.patch l⊆U.domain l i:=U.patch_subset_domain l hi
  obtain ⟨start,weights,ampReg,ampFee,_⟩:=initial l
  obtain ⟨history,cap,charts⟩:=fixed
  have chart:=(charts l).2
  rw [←rates,←pr] at chart
  have localReg:ContDiffAt ℝ (J+2:ℕ) last x :=
    (chart.post_smooth.contDiffAt ((U.patch_open l).mem_nhds inPatch)).of_le (by simp)
  have boundOrder:(j+2:ℕ∞ω)≤(J+2:ℕ):=by exact_mod_cast Nat.add_le_add_right jJ 2
  have circleStep (i:Fin m₀):‖qjet (old (i.val+1)).F-qjet (old i.val).F‖≤factor*fee := by
    have prior:=history l i.val i.isLt.le
    have next:=history l (i.val+1) (Nat.succ_le_of_lt i.isLt)
    have nextEq:(old (i.val+1)).F=(ordinaryStep (n:=n) d₀ bank₀ (old i.val) i (r i) (L*(r i:ℝ))).F:=by
      change (ordinaryPrefix (n:=n) d₀ bank₀ init r (fun t=>L*(r t:ℝ)) (i.val+1)).F=_
      rw [ordinaryPrefix,dif_pos i.isLt]
    have nextReg:ContDiffAt ℝ (J+2:ℕ) (old (i.val+1)).F x:=
      (next.smooth.contDiffAt ((U.domain_open l _).mem_nhds
        (inDomain _ (Nat.succ_le_of_lt i.isLt) inPatch))).of_le (by simp)
    rw [nextEq] at nextReg
    have branchPrev:(p:ℝ)≤r i:=by
      have b:=prior_width_mono base r win.ordinary_nesting (k:=m₀) (a:=i.val+1) (by omega) le_rfl
      rw [previousWidth_succ] at b
      exact win.pulse_nesting.trans b
    have ratio:(s:ℝ)/(r i:ℝ)≤τ:=(div_le_iff₀ (r i).property).mpr (by
      rw [win.terminal_to_pulse,mul_comm τ]
      exact mul_le_mul_of_nonneg_right branchPrev tau.1.le)
    have earlier:=nested l (a:=0) (j:=i.val) (by omega) i.isLt.le
    have g₁:J+2≤ordinaryGrade G m₀ 0:=by unfold ordinaryGrade;omega
    have g₂:J+2≤ordinaryGrade G m₀ i.val:=by unfold ordinaryGrade; omega
    have measured:=prior.materials (.inl i)
    have spare:=prior.materials (.inr (.inl ()))
    have p₁:=leBase i.val i.isLt.le
    have b:=circle l i d₀ bank₀ (old i.val) i (U.patch l) rfl (U.patch_open l)
      ((inDomain _ (Nat.succ_le_of_lt i.isLt)).trans (U.next_inside l i)) prior.smooth
      ((start.amplitude i).1.mono earlier) measured.1 spare.1
      (previousWidth base r i.val) (r i) s L μ τ (p₁.trans baseSmall) (win.ordinary_nesting i) lPos sr ratio tau.2
      (restrict_prefix_weighted g₁ p₁ (inDomain 0 (by omega)) rs (start.amplitude i).2)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps measured.2.1)
      (restrict_prefix_weighted g₂ le_rfl (inDomain _ i.isLt.le) ps spare.2.1)
      c y inPatch nextReg j jJ
    have hsum:H l i≤∑ k,H l k:=Finset.single_le_sum (fun k _=>(hH l k).le) (Finset.mem_univ i)
    have limit:H l i≤fee:=(show H l i≤group l by dsimp only [group];linarith [hHp l]).trans (big l)
    rw [nextEq]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b.trans (mul_le_mul_of_nonneg_left limit factorNN)
  have pulseStepBound:‖qjet last-qjet (old m₀).F‖≤factor*fee := by
    have prior:=history l m₀ le_rfl
    have enter:=nested l (a:=0) (j:=m₀) (by omega) le_rfl
    have sub:=inDomain m₀ le_rfl
    let r₀:=previousWidth base r m₀
    have prev:(r₀:ℝ)≤base:=leBase m₀ le_rfl
    have oldGrade:J+3≤ordinaryGrade G m₀ m₀:=by unfold ordinaryGrade;omega
    have rawBudget:=pulse_raw_of_transported_columns (J+3) k r₀ (U.domain l m₀) (U.patch l)
      (U.domain_open l _) sub S money (old m₀).G bank₀.spare d₀.weight bank₀.weak d₀.pulseAmplitude
      (prior.materials (.inr (.inl ()))).1 (fun i=>(weights i).1.mono enter)
      (fun i=>(prior.materials (.inr (.inr i))).1) (ampReg.mono enter)
      (restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inl ()))).2.1)
      (fun i=>restrict_prefix_weighted (by omega) prev (sub.trans enter) rs (weights i).2)
      (fun i=>restrict_prefix_weighted oldGrade le_rfl sub ps (prior.materials (.inr (.inr i))).2.1)
      (restrict_prefix_weighted (by omega) prev (sub.trans enter) rs ampFee)
    have eqn:last=PulsePhysicalStage.physicalMap (old m₀).F (2*Real.pi) (pulseK d₀ bank₀ (old m₀))
        d₀.pulseAmplitude d₀.pulsePhase p (L*(p:ℝ)):=pulseStep_euclidean n (criticalDim n) m₀ k _ _ _ _ _
    have lp:L*(p:ℝ)≤1:=by
      calc L*(p:ℝ)≤L*(base:ℝ):=mul_le_mul_of_nonneg_left (win.pulse_nesting.trans prev) lPos.le
           _=A:=div_mul_cancel₀ _ base.property.ne'
           _≤1:=aSmall.2
    have nextReg:=localReg
    rw [eqn] at nextReg
    have b:=pulse l (old m₀).F ((old m₀).read bank₀.spare) d₀.weight
      (fun i=>(old m₀).read (bank₀.weak i)) d₀.pulseAmplitude (U.patch l)
      (U.patch_open l) (U.patch_pulse l) prior.smooth rawBudget.2.2.1 prior.first
      r₀ p s L μ τ (prev.trans baseSmall) win.pulse_nesting lPos lp sr rho.le tau.2
      (restrict_prefix_weighted oldGrade le_rfl sub ps prior.raw) rawBudget.2.2.2 c y inPatch nextReg j jJ
    have limit:Hp l≤fee:=(show Hp l≤group l by
      dsimp only [group];linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(hH l i).le)]).trans (big l)
    rw [eqn]
    dsimp only [qjet]
    rw [←smul_sub]
    exact b.trans (mul_le_mul_of_nonneg_left limit factorNN)
  have accu (d:ℕ) (dm:d≤m₀):‖qjet (old d).F-qjet init‖≤(d:ℝ)*(factor*fee):=by
    induction d with
    | zero => simp [old, ordinaryPrefix, FiniteInstallationFamily.start]
    | succ d ih=>
      let i:Fin m₀:=⟨d,by omega⟩
      calc ‖qjet (old (d+1)).F-qjet init‖≤‖qjet (old (d+1)).F-qjet (old d).F‖+
                ‖qjet (old d).F-qjet init‖ := by
                  simpa only [dist_eq_norm] using (dist_triangle (qjet (old (d+1)).F) (qjet (old d).F) (qjet init))
           _≤factor*fee+(d:ℝ)*(factor*fee):=add_le_add (circleStep i) (ih (by omega))
           _=_:=by push_cast;ring
  have «near»:actual ∘ (e₀.symm:E n→M) =ᶠ[𝓝 x] last:=by
    have reading:=chart.after.map_eq.eventuallyEq_of_mem ((U.patch_open l).mem_nhds inPatch)
    simpa only [actual,←rates,←pr] using reading
  change ‖μ⁻¹ • (_-_)‖≤factor*_
  rw [smul_sub,native_position_jet_congr_on_chart c y s j «near» (localReg.of_le boundOrder)]
  calc ‖qjet last-qjet init‖≤‖qjet last-qjet (old m₀).F‖+‖qjet (old m₀).F-qjet init‖:=by
         simpa only [dist_eq_norm] using dist_triangle (qjet last) (qjet (old m₀).F) (qjet init)
       _≤factor*fee+(m₀:ℝ)*(factor*fee):=add_le_add pulseStepBound (accu _ le_rfl)
       _=_:=by push_cast;ring

theorem exists_original_preterminal_history_price {m₀ k:ℕ} {I₀:Type*} [Fintype I₀]
    {atlas:BufferedScalarAtlas I₀ n M} (U:PrefixChartCollars atlas m₀) (data:Recipe M m₀ k)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower R P:ℝ) (lowerPos:0<lower) (initialMoney:0≤R) (stageMoney:0≤P) :
    ∃ fee>0,∀ G:ℕ,J≤G → ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ k) (F:M→E (criticalDim n))
        (base:TerminalMetricBudget.Scale) (r:Fin m₀→TerminalMetricBudget.Scale)
        (p s:TerminalMetricBudget.Scale),(base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower R err →
      FixedPrefixChartPrices U data bank F G t τ target A base r p upper lower P column err →
      NativePrefixPayment U data bank F G t τ target A base r p s →
      let actual:=(realize (n:=n) data bank F r (fun i=>A*prefixRatio t i.castSucc) p
        (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ l:I₀,∀ c y:E n,c+(s:ℝ) • y∈U.patch l → ∀ j≤J,
        ‖(A*totalRatio τ t)⁻¹ • (iteratedFDeriv ℝ (j+2)
          (nativePosition (actual ∘ ((atlas.chart l).symm:E n→M)) c s) y-
          iteratedFDeriv ℝ (j+2) (nativePosition (F ∘ ((atlas.chart l).symm:E n→M)) c s) y)‖≤
            (if j=0 then 1 else τ)*fee := by
  obtain ⟨H,hH,priced⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase
    J upper lower R P lowerPos initialMoney stageMoney
  refine ⟨H,hH,?_⟩
  intro G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win
  exact priced G grade A τ target err column t aSmall tau bank F base r p s baseSmall initial fixed win

end PrefixProfilePrices

section OriginalTerminalCurvature

open Installation.NativeAccelerationJets Installation.TerminalMetricBudget
  Installation.NativeCircleJets Installation.DonorGramJets Convergence.Smoothing
  Installation.PolarGap Installation.FirstJetClass GlobalEmbedding.NormalPolar

private theorem divided_window_curvature {Reg Lab Donor Copy:Type*}
    [Fintype Lab] [Fintype Donor] [Fintype Copy] {n₁ d N grade J:ℕ}
    (w:Window Reg Lab Donor Copy n₁ d N) {K Ω:Set (CriticalEmbedding.E n₁)}
    {invoice:MainPacket.Event Lab d→ℝ} (valid:w.Valid grade K Ω invoice)
    (F:CriticalEmbedding.E n₁→CriticalEmbedding.E N) (offset:CriticalEmbedding.E N)
    (same:EqOn F (fun x=>(w.old+w.Z) x-offset) w.domain)
    (bill:ℝ) (paid:JetBudget (J+1) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) bill)
    (k:ℕ) (order:k+1≤J) (x:CriticalEmbedding.E n₁) (seen:x∈w.observations)
    (before:ContDiffAt ℝ (k+2:ℕ) w.old x) :
    ‖w.μ⁻¹ • (iteratedFDeriv ℝ (k+2) F x-iteratedFDeriv ℝ (k+2) w.old x)‖≤bill := by
  let delta:=w.μ⁻¹ • w.Z
  have here:=valid.openDomain.mem_nhds (valid.observed seen)
  have horder:k+2≤J+1:=by omega
  have sm:ContDiffAt ℝ (k+2:ℕ) delta x:=
    (paid.1.contDiffAt here).of_le (by exact_mod_cast horder)
  have «near»:F =ᶠ[𝓝 x] fun z=>w.old z+w.μ • delta z-offset:=by
    filter_upwards [same.eventuallyEq_of_mem here] with z eq
    simpa only [delta,Pi.add_apply,Pi.smul_apply,smul_smul,mul_inv_cancel₀ valid.μ_pos.ne',
      one_smul] using eq
  rw [added_profile_positive_jet w.old F delta offset w.μ k before sm «near»,
    smul_smul,inv_mul_cancel₀ valid.μ_pos.ne',one_smul]
  simpa only [nativeScale,one_pow,one_mul] using paid.2.2 (k+2) horder x seen

/-- The original graph, its entire prefix, and the terminal packet on the
same chart and scale. The graph is allowed to fix its base ceiling after
its amplitude is known. A single ratio ceiling pays every positive
derivative of the prefix, before the responding graph is chosen. -/
theorem original_prefix_window_before_chart_grade {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN : 0 ≤ initPrice) (stageNN : 0 ≤ stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ (A τ:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (G:ℕ),J+1≤G → ∀ (target err column:ℝ),∀ (base:TerminalMetricBudget.Scale) (width:Fin m₀→TerminalMetricBudget.Scale) (p s:TerminalMetricBudget.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,history⟩:=exists_original_preterminal_history_price_at_payment_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,(1+H)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro A τ t aSmall tSmall ratio rates bank F hF
  obtain ⟨cap,hcap,graph⟩:=initial_graph_normalized_jets F hF atlas.chart atlas.smoothChart
    U.initial U.initial_compact U.initial_target A aSmall.1 J
  refine ⟨cap,hcap,?_⟩
  intro G gJ target err column base width p s limited small ini fixed payGrade win μ pre i center Reg Lab Donor Copy _ _ _
    w K Ω invoice valid which old out offset same B bill z hz material k hk
  let coords : E n → M := (atlas.chart i).symm
  let native:=fun g:M→E (criticalDim n)=>nativePosition (g ∘ coords) center s
  let jet:=fun g:E n→E (criticalDim n)=>μ⁻¹ • iteratedFDeriv ℝ (k+2) g z
  have μpos:0<μ:=which ▸ valid.μ_pos
  have balance:(s:ℝ)*A=(base:ℝ)*μ:=by dsimp only [μ];rw [win.terminal_width];ring
  have buffered: center+(s:ℝ) • z∈U.initial i:=
    U.starts_inside i (U.patch_subset_domain i (Nat.zero_le _) material)
  have start:‖jet (native F)‖≤1:=graph base s μ limited (win.terminal_below_base.trans small)
    μpos balance i k hk center z buffered
  have move:=history G (by omega) A τ target err column t aSmall tSmall bank F base width p s
    small ini fixed win i center z material k hk
  have ratioPrice:τ*H≤1:=by
    have h:τ*(1+H)≤1:=by
      apply (le_div_iff₀ (by linarith : 0<1+H)).mp
      simpa only [one_div] using ratio
    nlinarith only [h,tSmall.1]
  have prefixBound : ‖jet (native pre)-jet (native F)‖≤(if k=0 then H else 1):=by
    dsimp only [jet]
    rw [←smul_sub]
    by_cases h:k=0
    · simpa only [if_pos h,one_mul] using move
    · rw [if_neg h]
      exact move.trans (by simpa only [if_neg h] using ratioPrice)
  have actual:ContDiffAt ℝ (k+2:ℕ) w.old z:=by
    rw [old]
    let x:=center+(s:ℝ) • z
    have targetHit:x∈(atlas.chart i).target:=U.patch_target i material
    have chart:ContDiffAt ℝ (k+2:ℕ) (pre ∘ coords) x:=
      ((((win.smooth_immersed (m₀+1)).1 (coords x)).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas (atlas.smoothChart i) targetHit)).contDiffAt).of_le (by simp)
    have affine:ContDiffAt ℝ (k+2:ℕ) (fun y:E n=>center+(s:ℝ) • y) z:=
      contDiffAt_const.add (contDiffAt_id.const_smul (s:ℝ))
    exact ((chart.comp z affine).sub contDiffAt_const).const_smul ((s:ℝ)⁻¹)
  have terminal:=divided_window_curvature (J:=J+1) w valid out offset same B bill k (by omega) z hz actual
  rw [which,old,smul_sub] at terminal
  have triangle:‖jet out‖≤‖jet out-jet (native pre)‖+
      ‖jet (native pre)-jet (native F)‖+‖jet (native F)‖:=by
    calc ‖jet out‖=‖((jet out-jet (native pre))+(jet (native pre)-jet (native F)))+jet (native F)‖:=by
           apply congrArg norm;abel
         _≤_ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have final:‖jet out-jet (native pre)‖≤B:=terminal
  exact triangle.trans (by linarith only [final,prefixBound,start])


theorem original_prefix_window_curvature {m₀ degrees:ℕ} {Idx:Type*} [Fintype Idx]
    {atlas:BufferedScalarAtlas Idx n M} (U:PrefixChartCollars atlas m₀)
    (data:Recipe M m₀ degrees)
    (phase:∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase i))
    (pulsePhase:ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (J:ℕ)
    (upper lower initPrice stagePrice:ℝ) (lowerPos:0<lower) (initNN : 0 ≤ initPrice) (stageNN : 0 ≤ stagePrice) :
    ∃ H>0,∃ ratioCap>0,∀ G:ℕ,J+1≤G →
      ∀ (A τ target err column:ℝ) (t:Fin (m₀+1)→ℝ),A∈Ioc (0:ℝ) 1 → τ∈Ioc (0:ℝ) 1 →
      τ≤ratioCap → (∀ i,t i∈Ioc (0:ℝ) 1) →
      ∀ (bank:InitialColumns M (criticalDim n) m₀ degrees) (F:M→E (criticalDim n)),
      ContMDiff IM 𝓘(ℝ,E (criticalDim n)) ∞ F → ∃ baseCap>0,
      ∀ (base:TerminalMetricBudget.Scale) (width:Fin m₀→TerminalMetricBudget.Scale) (p s:TerminalMetricBudget.Scale), (base:ℝ)≤baseCap → (base:ℝ)≤1 →
      PrefixInitialData U data bank F G A base upper lower initPrice err →
      FixedPrefixChartPrices U data bank F G t τ target A base width p upper lower stagePrice column err →
      ∀ {payGrade:ℕ},NativePrefixPayment U data bank F payGrade t τ target A base width p s →
      let μ:=A*totalRatio τ t
      let pre:=(realize (n:=n) data bank F width (fun i=>A*prefixRatio t i.castSucc)
        p (A*prefixRatio t (Fin.last m₀)) (m₀+1)).F
      ∀ i:Idx,∀ center:E n,∀ (Reg Lab Donor Copy:Type*) [Fintype Lab] [Fintype Donor] [Fintype Copy],
      ∀ (w:Window Reg Lab Donor Copy n (criticalDim n) (criticalDim n)) (K Ω:Set (E n))
        (invoice:MainPacket.Event Lab (criticalDim n)→ℝ), w.Valid G K Ω invoice →
        w.μ=μ → w.old=nativePosition (pre ∘ ((atlas.chart i).symm:E n→M)) center s →
        ∀ (out:E n→E (criticalDim n)) (offset:E (criticalDim n)),
        EqOn out (fun z=>(w.old+w.Z) z-offset) w.domain →
        ∀ B:ℝ,JetBudget (J+2) nativeScale w.domain w.observations (w.μ⁻¹ • w.Z) B →
        ∀ z∈w.observations,center+(s:ℝ) • z∈U.patch i → ∀ k≤J,
          ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) out z‖≤B+1+(if k=0 then H else 1) := by
  obtain ⟨H,hH,ratio,hRatio,use⟩:=original_prefix_window_before_chart_grade U data phase pulsePhase J
    upper lower initPrice stagePrice lowerPos initNN stageNN
  refine ⟨H,hH,ratio,hRatio,?_⟩
  intro G enough A τ target err column t aSmall tau ratioSmall rates bank F hF
  obtain ⟨cap,hcap,atBase⟩:=use A τ t aSmall tau ratioSmall rates bank F hF
  exact ⟨cap,hcap,atBase G enough target err column⟩

end OriginalTerminalCurvature
end TerminalRadiusCancellation
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.TerminalLemmas
